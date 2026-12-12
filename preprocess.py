"""Optional preprocessing for ForMod.

ForMod requires an ontology without equivalent concept or role names, repeated axioms and tautologies (X <= X).

    python preprocess.py <name> [<new name>]

reads workspace/<name>/<name>.owl and writes workspace/<new name>/ (default: <name>_pre) with
  - <new name>.owl: every group of equivalent concept names (from the ELK classification) and of equivalent role
    names (roles that include each other) replaced by one representative, repeated axioms and tautologies removed;
  - the signature folders (sig, sig_*) with the names replaced in the same way;
  - preprocess_map.json: the groups, the removed axioms, and for every changed axiom the input axioms it comes from.
Modules computed on the new ontology are sub-ontologies of the new ontology.
"""
import json
import os
import re
import subprocess
import sys

from src.tools import read_owl_lines, _role_cycles

LOGICAL = ('SubClassOf(', 'EquivalentClasses(', 'SubObjectPropertyOf(', 'TransitiveObjectProperty(',
           'EquivalentObjectProperties(')
NAME = re.compile(r'<([^>]*)>')
OWL = 'http://www.w3.org/2002/07/owl#'


def concept_groups(taxonomy):
    groups = []
    with open(taxonomy) as f:
        for row in f:
            if row.startswith('EquivalentClasses(<') and row.count('(') == 1:
                names = NAME.findall(row)
                if OWL + 'Nothing' in names:  # EL has no bottom
                    sys.exit(f'{taxonomy}: unsatisfiable named classes are not supported: {row.strip()}')
                g = sorted(n for n in names if n != OWL + 'Thing')
                if len(g) > 1:
                    groups.append(g)
    return groups


def main(name, new):
    src_dir, out_dir = f'workspace/{name}/', f'workspace/{new}/'
    sources, removed = {}, []
    lines = read_owl_lines(f'{src_dir}{name}.owl', strict=False, sources=sources, removed=removed)
    os.makedirs(out_dir + 'data_preprocess', exist_ok=True)

    taxonomy = src_dir + 'data_preprocess/subsumption_direct_terminology.owl'
    if not os.path.exists(taxonomy):  # classify the axioms ForMod reads with the bundled ELK
        taxonomy = out_dir + 'data_preprocess/source_taxonomy.owl'
        with open(out_dir + 'data_preprocess/source_el.owl', 'w') as f:
            f.writelines(lines)
        subprocess.run(f'java {os.environ.get("FORMOD_ELK_JAVA_OPTS", "")} -jar pakages/elk-tools/elk-standalone.jar '
                       f'-i {out_dir}data_preprocess/source_el.owl -c -o {taxonomy}', shell=True, check=True)
    groups_c = concept_groups(taxonomy)
    inclusions = [NAME.findall(a) for a in lines if a.startswith('SubObjectPropertyOf(<')]  # r <= s (no chains)
    for a in lines:
        if a.startswith('EquivalentObjectProperties('):
            n = NAME.findall(a)
            inclusions += [x for m in n[1:] for x in ([n[0], m], [m, n[0]])]
    groups_r = _role_cycles([[f'<{p}>', f'<{q}>'] for p, q in (x for x in inclusions if len(x) == 2)])
    rep = {n: g[0] for g in groups_c + groups_r for n in g[1:]}  # representative: first name in sorted order
    roles = {n for a in lines for n in re.findall(r'ObjectSomeValuesFrom\(<([^>]*)>', a)} | {
        n for a in lines if a.startswith(LOGICAL[2:] + ('Declaration(ObjectProperty(',)) for n in NAME.findall(a)}
    classes = {n for a in lines if a.startswith(LOGICAL[:2]) for n in NAME.findall(re.sub(
        r'ObjectSomeValuesFrom\(<[^>]*>', '', a))}
    pun = [n for g in groups_c + groups_r for n in g if n in roles and n in classes]
    if pun:  # one IRI as class and role: a textual renaming would also rename the role
        sys.exit(f'{pun[0]} is used as a class and as a role; preprocess.py does not support this')

    def rename(text):
        return NAME.sub(lambda m: f'<{rep.get(m.group(1), m.group(1))}>', text) if rep else text

    out, origin, seen = [], {}, {}  # seen: output axiom -> its first input text
    dropped = [m for m in removed if 'repeated' in m or 'tautology' in m]
    for line in lines:
        if line.startswith('Declaration('):
            names = NAME.findall(line)
            if names and names[0] in rep:
                continue
        elif line.startswith(LOGICAL):
            new_line = rename(line)
            names = NAME.findall(new_line)
            if line.startswith('Equivalent') and new_line.count('(') == 1:  # names only: drop repeated operands
                names = list(dict.fromkeys(names))
                new_line = f'{new_line.split("(")[0]}({" ".join(f"<{n}>" for n in names)})\n'
                if len(names) < 2:
                    dropped.append(f'tautology after merging: {sources.get(line, line.strip())}')
                    continue
            elif new_line.count('(') == 1 and len(names) == 2 and names[0] == names[1]:
                dropped.append(f'tautology after merging: {sources.get(line, line.strip())}')
                continue
            text = sources.get(line, line.strip())
            if new_line in seen:
                dropped.append(f'repeated after merging: {text}')
                origin.setdefault(new_line, [seen[new_line]]).append(text)
                continue
            seen[new_line] = text
            if new_line != line or line in sources:
                origin[new_line] = [text]
            line = new_line
        out.append(line)

    with open(f'{out_dir}{new}.owl', 'w') as f:
        f.writelines(out)
    local = {}  # local name -> IRI, None if ambiguous in the ontology
    for n in {n for a in lines for n in NAME.findall(a)}:
        k = re.split('[#/:]', n)[-1]
        local[k] = n if k not in local else None
    for d in sorted(os.listdir(src_dir)):
        if d == 'sig' or d.startswith('sig_'):
            os.makedirs(out_dir + d, exist_ok=True)
            for fn in os.listdir(src_dir + d):
                with open(f'{src_dir}{d}/{fn}', encoding='utf-8-sig') as f:
                    rows = f.read().split('\n')
                new_rows = []
                for row in rows:
                    tokens = []
                    for t in row.split():
                        bare = t.strip('<>')
                        iri = bare if bare in rep else local.get(bare)  # full IRI or unique local name
                        if iri in rep:
                            t = f'<{rep[iri]}>'  # full IRI: the representative's local name may be ambiguous
                        if t not in tokens:
                            tokens.append(t)
                    new_rows.append(' '.join(tokens))
                with open(f'{out_dir}{d}/{fn}', 'w') as f:
                    f.write('\n'.join(new_rows))
    with open(out_dir + 'preprocess_map.json', 'w') as f:
        json.dump({'source': f'{src_dir}{name}.owl',
                   'concept_groups': {g[0]: g for g in groups_c}, 'role_groups': {g[0]: g for g in groups_r},
                   'removed': dropped,
                   'changed_axioms': [{'axiom': a.strip(), 'from': o} for a, o in origin.items()],
                   'note': 'axioms not listed under changed_axioms are written as in the source'}, f, indent=1)
    print(f'{out_dir}{new}.owl: {len(groups_c)} concept and {len(groups_r)} role group(s) merged, '
          f'{len(dropped)} axiom(s) removed, {len(origin)} axiom(s) changed; map: {out_dir}preprocess_map.json')
    print(f'next: python ForMod.py {new} --init')


if __name__ == '__main__':
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    main(sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else sys.argv[1] + '_pre')
