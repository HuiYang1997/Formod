"""ForMod end to end: ontology + signatures -> modules.

    python run.py init <ontology.owl> [--el-plus] [--preprocess] [--name <name>]   (once per ontology)
    python run.py <signature file or folder> [--ontology <name>] [--out <dir>]

`init` copies the ontology to workspace/<name>/ (name: file name without .owl), checks it and builds the cache.
--preprocess first merges equivalent names and removes repeated axioms and tautologies (preprocess.py).
A run takes one signature file, or a folder whose files are all signatures, and uses the ontology of the last
`init` unless --ontology is given. Each signature gets a folder in <out> (default workspace/<name>/results/<run>/):
  module.owl              the module computed by ForMod (a subset of the ontology)
  minimal_modules.txt     pseudo-minimal modules found by the SAT step (smallest first)
and <out>/summary.csv lists all signatures.
"""
import csv
import json
import re
import os
import shutil
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
LAST = os.path.join(HERE, 'workspace', '.last_init.json')
SAT_JAR = os.path.join(HERE, 'pakages', 'cnf_to_module', 'cnf_to_module_tool.jar')


def formod(name, *args, run_dir=None):
    env = dict(os.environ, **({'FORMOD_RUN_DIR': run_dir} if run_dir else {}))
    return subprocess.run([sys.executable, 'ForMod.py', name, *args], cwd=HERE, env=env).returncode


def init(owl, el_plus, pre, name=None):
    name = name or os.path.splitext(os.path.basename(owl))[0]
    if os.path.exists(LAST):
        os.remove(LAST)  # a failed init leaves no ontology selected
    if not re.fullmatch(r'[\w.-]+', name):
        sys.exit(f'ontology name {name!r}: use letters, digits, ".", "-", "_" (or give --name)')
    d = os.path.join(HERE, 'workspace', name)
    target = os.path.join(d, name + '.owl')
    os.makedirs(d, exist_ok=True)
    if not os.path.exists(target) or not os.path.samefile(owl, target):
        if not os.path.exists(target) or open(owl, 'rb').read() != open(target, 'rb').read():
            for old in ('data_preprocess/subsumption_direct_terminology.owl', 'preprocess_map.json'):
                if os.path.exists(os.path.join(d, old)):  # belongs to the file replaced here
                    os.replace(os.path.join(d, old), os.path.join(d, old) + '.old')
        shutil.copyfile(owl, target)
    if pre:
        if subprocess.run([sys.executable, 'preprocess.py', name], cwd=HERE).returncode:
            sys.exit('preprocessing failed')
        name += '_pre'
    if formod(name, '--init', *(['--el-plus'] if el_plus else [])):
        sys.exit('initialisation failed' + ('' if pre else ' (if the ontology has equivalent names, repeated '
                                                           'axioms or tautologies, rerun with --preprocess)'))
    with open(LAST, 'w') as f:
        json.dump({'name': name, 'el_plus': el_plus}, f)
    print(f'ready: python run.py <signature file or folder>   (ontology {name})')


def signature_mapper(name):  # after --preprocess: signatures name the representative of merged names
    path = os.path.join(HERE, 'workspace', name, 'preprocess_map.json')
    if not os.path.exists(path):
        return lambda text: text
    sys.path.insert(0, HERE)
    from preprocess import NAME, local_names, map_signature
    with open(path) as f:
        groups = json.load(f)
    rep = {n: g[0] for k in ('concept_groups', 'role_groups') for g in groups[k].values() for n in g[1:]}
    with open(os.path.join(HERE, 'workspace', name, name + '.owl')) as f:
        local = local_names(NAME.findall(f.read()) + list(rep))
    return lambda text: map_signature(text, rep, local)


def run(target, name, out):
    last = json.load(open(LAST)) if os.path.exists(LAST) else {}
    name = name or last.get('name')
    if not name:
        sys.exit('run `python run.py init <ontology.owl>` first')
    meta = os.path.join(HERE, 'workspace', name, 'data', 'formod_preprocess_meta.json')
    if not os.path.exists(meta):
        sys.exit(f'ontology {name} is not initialised: run `python run.py init` first')
    el_plus = json.load(open(meta)).get('el_plus', False)
    files = [target] if os.path.isfile(target) else sorted((
        os.path.join(target, f) for f in os.listdir(target) if not f.startswith('.')
        and os.path.isfile(os.path.join(target, f))), key=lambda f: [int(t) if t.isdigit() else t for t in
                                                                     re.split(r'(\d+)', os.path.basename(f))])
    if not files:
        sys.exit(f'no signature file in {target}')
    print(f'ontology {name} ({"EL+" if el_plus else "EL"}), {len(files)} signature(s)', flush=True)
    label = re.sub(r'[^\w.-]', '_', os.path.basename(os.path.normpath(target))) + time.strftime('_%Y%m%d-%H%M%S')
    out = os.path.abspath(out or os.path.join(HERE, 'workspace', name, 'results', label))
    if os.path.exists(out) and os.listdir(out):
        sys.exit(f'output folder {out} is not empty')
    if ' ' in out:
        sys.exit(f'output folder {out}: no spaces, please (use --out)')
    if any(os.path.basename(path) in ('.formod', 'summary.csv') for path in files):
        sys.exit('reserved signature file name (.formod or summary.csv)')
    work = os.path.join(out, '.formod')
    os.makedirs(os.path.join(work, 'sig'))
    mapper = signature_mapper(name)
    for k, path in enumerate(files):
        with open(path, encoding='utf-8-sig') as f:
            text = f.read()
        with open(os.path.join(work, 'sig', str(k)), 'w') as f:
            f.write(mapper(text))
    if formod(name, *(['--el-plus'] if el_plus else []), run_dir=work):
        sys.exit(f'ForMod failed (see the messages above); intermediate files in {work}')

    with open(os.path.join(HERE, 'workspace', name, name + '.owl'), encoding='utf-8-sig') as f:
        prefixes = [' '.join(p.split()) + '\n' for p in re.findall(r'(?m)^[ \t]*Prefix\(\s*[\w.-]*:\s*=\s*<[^>]*>\s*\)', f.read())]
    status = {}
    if os.path.exists(os.path.join(work, 'formod_status.csv')):
        with open(os.path.join(work, 'formod_status.csv'), newline='') as f:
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
            with open(os.path.join(q, 'approximate_module.txt')) as f:
                module = [l.split(': ', 1)[1] for l in f.read().splitlines() if ': ' in l]
            with open(os.path.join(d, 'module.owl'), 'w') as f:
                f.write(''.join(prefixes) + 'Ontology(\n' + ''.join(a + '\n' for a in module) + ')\n')
            if not module:
                n_min, sat = 1, 'ok'  # the empty module is the only one
            else:  # SAT step: pseudo-minimal modules from the Horn clauses
                sat_dir = os.path.join(work, 'sat', str(k))
                p = subprocess.run(['java', *os.environ.get('FORMOD_SAT_JAVA_OPTS', '').split(), '-jar', SAT_JAR,
                                    '--cnf-folder', q, '--output-dir', sat_dir, '--query-id', '0',
                                    '--timeout-ms', str(timeout), '--selection', 'THRESHOLD'],
                                   capture_output=True, text=True)
                listing, record = os.path.join(sat_dir, 'module_list.txt'), os.path.join(sat_dir, 'record.csv')
                if os.path.exists(listing):
                    with open(listing) as f:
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
                with open(os.path.join(d, 'minimal_modules.txt'), 'w') as f:
                    f.write('\n'.join(minimal) + '\n' if module else 'Module 1 | size=0\n')
        rows.append({'signature': sig, 'status': r['status'], 'module_size': len(module) if r['status'] == 'ok' else '',
                     'pseudo_minimal_modules': n_min, 'sat_step': sat, 'time_s': r.get('time_total_s', ''),
                     'message': r.get('message', '')})
    with open(os.path.join(out, 'summary.csv'), 'w', newline='') as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    if not os.environ.get('FORMOD_KEEP'):
        shutil.rmtree(work)
    good = sum(r['status'] == 'ok' and r['sat_step'] == 'ok' for r in rows)
    print(f'{good}/{len(rows)} signature(s) done completely; results in {out}')
    if good < len(rows):
        sys.exit(1)


if __name__ == '__main__':
    args, opts = [], {}
    it = iter(sys.argv[1:])
    for a in it:
        if '=' in a and a.startswith('--'):
            a, v = a.split('=', 1)
            opts[a] = v
        elif a in ('--ontology', '--out', '--name'):
            opts[a] = next(it, None)
        elif a.startswith('--'):
            opts[a] = True
        else:
            args.append(a)
    for key in ('--ontology', '--out', '--name'):
        if key in opts and not opts[key]:
            sys.exit(f'{key} needs a value')
    unknown = set(opts) - {'--ontology', '--out', '--name', '--el-plus', '--preprocess'}
    if unknown:
        sys.exit(f'unknown option(s) {sorted(unknown)}\n' + __doc__)
    if len(args) == 2 and args[0] == 'init':
        init(args[1], '--el-plus' in opts, '--preprocess' in opts, opts.get('--name'))
    elif len(args) == 1 and os.path.exists(args[0]):
        run(args[0], opts.get('--ontology'), opts.get('--out'))
    else:
        sys.exit(__doc__)
