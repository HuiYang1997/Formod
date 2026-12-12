"""ForMod end to end: ontology + signatures -> modules.

    python run.py init <ontology.owl> [--el-plus] [--preprocess] [--name <name>]   (once per ontology)
    python run.py <ontology.owl> <signature file or folder> [--name <name>] [--out <dir>]
    python run.py serve <ontology.owl> [--name <name>]   (keeps the cache loaded; used by the Protégé plugin)

`init` copies the ontology to workspace/<name>/ (name: file name without .owl), checks it and builds the cache.
--preprocess first merges equivalent names and removes repeated axioms and tautologies (preprocess.py).
A run takes the same ontology file (and --name, if init had one) and one signature file, or a folder whose files
are all signatures; it stops if the ontology file changed since its init. Each signature gets a folder in <out>
(default workspace/<name>/results/<run>/):
  module.owl              the module computed by ForMod (a subset of the ontology)
  minimal_modules.txt     pseudo-minimal modules found by the SAT step (smallest first)
and <out>/summary.csv lists all signatures.
`serve` loads the cache once and then reads requests from standard input, one JSON object per line
({"target": <signature file or folder>, "out": <dir or null>}); each is answered like a run, followed by the
line "\x1eFORMOD-REPLY <exit code>". It ends at the end of its input.
"""
import csv
import hashlib
import json
import re
import os
import shutil
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
SAT_JAR = os.path.join(HERE, 'pakages', 'cnf_to_module', 'cnf_to_module_tool.jar')


def formod(name, *args, run_dir=None):
    env = dict(os.environ, **({'FORMOD_RUN_DIR': run_dir} if run_dir else {}))
    env.setdefault('PYTHONHASHSEED', '0')  # as ForMod.py pins it; it then need not restart itself
    return subprocess.run([sys.executable, 'ForMod.py', name, *args], cwd=HERE, env=env).returncode


def ontology_name(owl, name):
    name = name or os.path.splitext(os.path.basename(owl))[0]
    if name in ('.', '..') or name.startswith('--') or not re.fullmatch(r'[\w.-]+', name):
        sys.exit(f'ontology name {name!r}: use letters, digits, ".", "-", "_" (or give --name)')
    return name, os.path.join(HERE, 'workspace', name, 'formod_init.json')


def sha1(path):
    with open(path, 'rb') as f:
        return hashlib.sha1(f.read()).hexdigest()


def cache_sha1(name):
    meta = os.path.join(HERE, 'workspace', name, 'data', 'formod_preprocess_meta.json')
    if os.path.isfile(meta):
        with open(meta) as f:
            return json.load(f).get('owl_sha1')


def init(owl, el_plus, pre, name0=None):
    name, record = ontology_name(owl, name0)
    if os.path.exists(record):
        os.remove(record)  # a failed init leaves the ontology uninitialised
    d = os.path.join(HERE, 'workspace', name)
    target = os.path.join(d, name + '.owl')
    os.makedirs(d, exist_ok=True)
    if not os.path.exists(target) or not os.path.samefile(owl, target):
        if not os.path.exists(target) or open(owl, 'rb').read() != open(target, 'rb').read():
            for old in ('data_preprocess/subsumption_direct_terminology.owl', 'preprocess_map.json'):
                if os.path.exists(os.path.join(d, old)):  # belongs to the file replaced here
                    os.replace(os.path.join(d, old), os.path.join(d, old) + '.old')
        shutil.copyfile(owl, target)
    digest = sha1(target)
    supplied = os.path.join(d, 'data_preprocess', 'subsumption_direct_terminology.owl')
    if os.path.isfile(supplied) and cache_sha1(name) not in (None, digest):
        os.replace(supplied, supplied + '.old')
    if pre:
        if subprocess.run([sys.executable, 'preprocess.py', name], cwd=HERE).returncode:
            sys.exit('preprocessing failed')
        name += '_pre'
    if formod(name, '--init', *(['--el-plus'] if el_plus else [])):
        sys.exit('initialisation failed' + ('' if pre else ' (if the ontology has equivalent names, repeated '
                                                           'axioms or tautologies, rerun with --preprocess)'))
    with open(record, 'w') as f:
        json.dump({'source': os.path.abspath(owl), 'sha1': digest, 'use': name, 'el_plus': el_plus,
                   'cache_sha1': cache_sha1(name),
                   'map_sha1': sha1(os.path.join(d + '_pre', 'preprocess_map.json')) if pre else None}, f)
    print(f'ready: python run.py {owl}{" --name " + name0 if name0 else ""} <signature file or folder>')


def signature_mapper(name):  # after --preprocess: signatures name the representative of merged names
    path = os.path.join(HERE, 'workspace', name, 'preprocess_map.json')
    if not os.path.exists(path):
        return lambda text: text
    sys.path.insert(0, HERE)
    from preprocess import NAME, local_names, map_signature
    with open(path) as f:
        groups = json.load(f)
    rep = {n: g[0] for k in ('concept_groups', 'role_groups') for g in groups[k].values() for n in g[1:]}
    with open(os.path.join(HERE, 'workspace', name, name + '.owl'), encoding='utf-8') as f:
        local = local_names(NAME.findall(f.read()) + list(rep))
    return lambda text: map_signature(text, rep, local)


def run(owl, target, name, out, engine=None):
    base, record = ontology_name(owl, name)
    if not os.path.exists(record):
        sys.exit(f'{owl} is not initialised as {base!r}: run `python run.py init {owl}` first')
    with open(record) as f:
        rec = json.load(f)
    if rec['sha1'] != sha1(owl):
        sys.exit(f'{owl} differs from the ontology initialised as {base!r} ({rec["source"]}): run init again, '
                 f'or give --name for a second ontology with the same file name')
    name, el_plus = rec['use'], rec['el_plus']
    cached_owl = os.path.join(HERE, 'workspace', name, name + '.owl')
    if (not rec.get('cache_sha1') or rec['cache_sha1'] != cache_sha1(name)
            or engine and (not os.path.isfile(cached_owl) or rec['cache_sha1'] != sha1(cached_owl))):
        sys.exit(f'cache {name} changed or missing: run init again')
    if name != base:
        mapping = os.path.join(HERE, 'workspace', name, 'preprocess_map.json')
        if not os.path.isfile(mapping) or rec.get('map_sha1') != sha1(mapping):
            sys.exit(f'preprocessing map for {name} changed or missing: run init again')
    files = [target] if os.path.isfile(target) else sorted((
        os.path.join(target, f) for f in os.listdir(target) if not f.startswith('.')
        and os.path.isfile(os.path.join(target, f))), key=lambda f: [int(t) if t.isdigit() else t for t in
                                                                     re.split(r'(\d+)', os.path.basename(f))])
    if not files:
        sys.exit(f'no signature file in {target}')
    print(f'ontology {name} ({"EL+" if el_plus else "EL"}), {len(files)} signature(s)', flush=True)
    label = re.sub(r'[^\w.-]', '_', os.path.basename(os.path.normpath(target))) + time.strftime('_%Y%m%d-%H%M%S')
    if engine and not out:
        label += f'_{time.time_ns()}'  # successive requests can finish within the same second
    out = os.path.abspath(out or os.path.join(HERE, 'workspace', name, 'results', label))
    if os.path.exists(out) and os.listdir(out):
        sys.exit(f'output folder {out} is not empty')
    if ' ' in out:
        sys.exit(f'output folder {out}: no spaces, please (use --out)')
    if any(os.path.basename(path) in ('.formod', 'summary.csv') for path in files):
        sys.exit('reserved signature file name (.formod or summary.csv)')
    work = os.path.join(out, '.formod')
    os.makedirs(os.path.join(work, 'sig'))
    mapper = signature_mapper(name) if name != base else lambda text: text
    for k, path in enumerate(files):
        with open(path, encoding='utf-8-sig') as f:
            text = f.read()
        with open(os.path.join(work, 'sig', str(k)), 'w', encoding='utf-8') as f:
            f.write(mapper(text))
    if engine(rec, work) if engine else formod(name, *(['--el-plus'] if el_plus else []), run_dir=work):
        sys.exit(f'ForMod failed (see the messages above); intermediate files in {work}')

    with open(cached_owl, encoding='utf-8-sig') as f:
        prefixes = [' '.join(p.split()) + '\n' for p in re.findall(r'(?m)^[ \t]*Prefix\(\s*[\w.-]*:\s*=\s*<[^>]*>\s*\)', f.read())]
    status = {}
    if os.path.exists(os.path.join(work, 'formod_status.csv')):
        with open(os.path.join(work, 'formod_status.csv'), newline='', encoding='utf-8') as f:
            status = {r['k']: r for r in csv.DictReader(f)}
    timeout = max(1, round(float(os.environ.get('FORMOD_TIMEOUT', '60')) * 1000))
    rows = []
    for k, path in enumerate(files):
        sig = os.path.basename(path)
        d, q = os.path.join(out, sig), os.path.join(work, 'query_sig', str(k))
        os.makedirs(d, exist_ok=True)
        r = status.get(str(k), {'status': 'error', 'message': 'no result'})
        module, minimal, n_min, sat = [], [], '', ''
        if r['status'] == 'ok':
            with open(os.path.join(q, 'approximate_module.txt'), encoding='utf-8') as f:
                module = [l.split(': ', 1)[1] for l in f.read().splitlines() if ': ' in l]
            with open(os.path.join(d, 'module.owl'), 'w', encoding='utf-8') as f:
                f.write(''.join(prefixes) + 'Ontology(\n' + ''.join(a + '\n' for a in module) + ')\n')
            if not module:
                n_min, sat = 1, 'ok'  # the empty module is the only one
            else:  # SAT step: pseudo-minimal modules from the Horn clauses
                sat_dir = os.path.join(work, 'sat', str(k))
                p = subprocess.run(['java', '-Dfile.encoding=UTF-8', *os.environ.get('FORMOD_SAT_JAVA_OPTS', '').split(), '-jar', SAT_JAR,
                                    '--cnf-folder', q, '--output-dir', sat_dir, '--query-id', '0',
                                    '--timeout-ms', str(timeout), '--selection', 'THRESHOLD'],
                                   capture_output=True, encoding='utf-8', errors='replace')
                listing, record = os.path.join(sat_dir, 'module_list.txt'), os.path.join(sat_dir, 'record.csv')
                if os.path.exists(listing):
                    with open(listing, encoding='utf-8') as f:
                        for l in f.read().splitlines():
                            if l.startswith('Justification'):  # header: Justification i | query=0 | size=n
                                minimal.append(re.sub(r'^Justification (\d+) \| query=\S+ \|', r'Module \1 |', l))
                            elif l.startswith('  '):
                                minimal.append(l.split(': ', 1)[1])
                    n_min = sum(l.startswith('Module ') for l in minimal)
                timed_out = os.path.exists(record) and 'TRUE' in open(record).read().split('\n')[1].split(',')[1:2][0]
                if timed_out:
                    sat = 'timeout (modules found so far)' if n_min else 'timeout (none found)'
                elif p.returncode == 0 and os.path.exists(listing):
                    sat = 'ok'
                else:
                    sat = 'error: ' + (p.stderr.strip().splitlines() or ['no output'])[-1][:200]
            if minimal or not module:
                with open(os.path.join(d, 'minimal_modules.txt'), 'w', encoding='utf-8') as f:
                    f.write('\n'.join(minimal) + '\n' if module else 'Module 1 | size=0\n')
        rows.append({'signature': sig, 'status': r['status'], 'module_size': len(module) if r['status'] == 'ok' else '',
                     'pseudo_minimal_modules': n_min, 'sat_step': sat, 'time_s': r.get('time_total_s', ''),
                     'message': r.get('message', '')})
    with open(os.path.join(out, 'summary.csv'), 'w', newline='', encoding='utf-8') as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    if not os.environ.get('FORMOD_KEEP'):
        shutil.rmtree(work)
    good = sum(r['status'] == 'ok' and r['sat_step'] == 'ok' for r in rows)
    display = out.replace('\x1e', r'\x1e') if engine else out
    print(f'{good}/{len(rows)} signature(s) done completely; results in {display}')
    if good < len(rows):
        sys.exit(1)


def serve(owl, name0):
    sys.stdout.reconfigure(encoding='utf-8', errors='backslashreplace')
    base, record = ontology_name(owl, name0)
    if not os.path.exists(record):
        sys.exit(f'{owl} is not initialised as {base!r}: run `python run.py init {owl}` first')
    with open(record) as f:
        loaded = json.load(f)
    meta = os.path.join(HERE, 'workspace', loaded['use'], 'data', 'formod_preprocess_meta.json')
    loaded_meta = sha1(meta)
    env = dict(os.environ, PYTHONHASHSEED=os.environ.get('PYTHONHASHSEED', '0'), PYTHONIOENCODING='utf-8')
    env['FORMOD_COOKIE'] = os.urandom(16).hex()  # distinguish control lines from helper diagnostics
    child = subprocess.Popen([sys.executable, 'ForMod.py', loaded['use'], '--serve',
                              *(['--el-plus'] if loaded['el_plus'] else [])], cwd=HERE, env=env,
                             stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, encoding='utf-8',
                             errors='replace', stderr=subprocess.STDOUT)

    def diagnostic(text):
        return text.replace('\x1e', r'\x1e')

    def answer(marker):  # passes ForMod's output on until its marker line; returns the code after the marker
        marker += env['FORMOD_COOKIE']
        for line in child.stdout:
            if line.startswith(marker):
                return int(line.split()[-1]) if line.split()[1:] else 0
            print(diagnostic(line), end='', flush=True)
        sys.exit('ForMod stopped')

    def engine(rec, work):
        if rec != loaded or sha1(meta) != loaded_meta:  # direct ForMod.py --init only changes the metadata
            sys.exit(f'cache {rec["use"]} changed or missing: run init again')
        child.stdin.write(json.dumps(work) + '\n')  # a path can itself contain CR or LF
        child.stdin.flush()
        return answer('\x1eFORMOD-DONE')

    answer('\x1eFORMOD-READY')
    print('\x1eFORMOD-READY', flush=True)
    for line in sys.stdin.buffer:  # json.loads decodes each UTF-8 request independently
        try:
            request = json.loads(line)
            run(owl, request['target'], name0, request.get('out'), engine)
            code = 0
        except SystemExit as e:
            if e.code not in (None, 0):
                print(diagnostic(e.code) if isinstance(e.code, str) else '', flush=True)
            code = e.code if isinstance(e.code, int) else 1
        except Exception as e:  # a bad request must not end the server
            print(diagnostic(f'{e.__class__.__name__}: {e}'), flush=True)
            code = 1
        if child.poll() is not None:
            sys.exit('ForMod stopped')
        print(f'\x1eFORMOD-REPLY {code}', flush=True)
    child.stdin.close()
    child.wait()


if __name__ == '__main__':
    os.environ['PYTHONUTF8'] = '1'  # helpers exchange UTF-8 files, including on legacy locales
    args, opts = [], {}
    it = iter(sys.argv[1:])
    for a in it:
        if a.startswith('--') and a.split('=', 1)[0] in opts:
            sys.exit(f'duplicate option {a}')
        if '=' in a and a.startswith('--'):
            a, v = a.split('=', 1)
            if a in ('--preprocess', '--el-plus'):
                sys.exit(f'{a} does not take a value')
            opts[a] = v
        elif a in ('--out', '--name'):
            opts[a] = next(it, None)
            if opts[a] and opts[a].startswith('--'):
                sys.exit(f'{a} needs a value')
        elif a.startswith('--'):
            opts[a] = True
        else:
            args.append(a)
    for key in ('--out', '--name'):
        if key in opts and not opts[key]:
            sys.exit(f'{key} needs a value')
    allowed = {'--name', '--el-plus', '--preprocess'} if args[:1] == ['init'] else {'--name'} if args[:1] == [
        'serve'] else {'--name', '--out'}
    unknown = set(opts) - allowed
    if unknown:
        sys.exit(f'unknown option(s) {sorted(unknown)}\n' + __doc__)
    token = os.environ.pop('FORMOD_PLUGIN_TOKEN', None)
    if token and len(args) == 2:
        # Keep ownership until this process exits, even if the desktop is killed.
        owl = args[1] if args[0] in ('init', 'serve') else args[0]
        worker = open(owl + '.worker', 'r+b')
        if os.name == 'nt':
            import msvcrt
            msvcrt.locking(worker.fileno(), msvcrt.LK_NBLCK, 1)
        else:
            import fcntl
            fcntl.lockf(worker, fcntl.LOCK_EX | fcntl.LOCK_NB, 1)
        if worker.read() != token.encode('ascii'):
            sys.exit('This ForMod launch was superseded')
    if len(args) == 2 and args[0] == 'init':
        if not os.path.isfile(args[1]):
            sys.exit(f'no ontology file {args[1]}')
        init(args[1], '--el-plus' in opts, '--preprocess' in opts, opts.get('--name'))
    elif len(args) == 2 and args[0] == 'serve' and os.path.isfile(args[1]):
        serve(args[1], opts.get('--name'))
    elif len(args) == 2 and os.path.isfile(args[0]) and os.path.exists(args[1]):
        run(args[0], args[1], opts.get('--name'), opts.get('--out'))
    else:
        sys.exit(__doc__)
