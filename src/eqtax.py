"""Named-taxonomy expansion (quotient by the equivalence groups) for the ELK taxonomy."""
from collections import defaultdict, deque


def expanded_named_taxonomy(direct, equivalences, names):
    # FIX(eqtax): merge equivalent names before taking strict superclass closure.
    parent = {}

    def root(name):
        parent.setdefault(name, name)
        while name != parent[name]:
            parent[name] = parent[parent[name]]
            name = parent[name]
        return name

    for members in equivalences:
        anchor = root(members[0])
        for n in members[1:]:
            parent[root(n)] = anchor
    # FIX(eqtax): keep every taxonomy edge and drop unknown names only at the end, so that x <= X, X == A,
    # X <= B with X outside `names` still gives x <= A, B.
    groups = defaultdict(set)
    supers = defaultdict(set)
    children = defaultdict(set)
    for a, targets in direct.items():
        left = root(a)
        for b in targets:
            right = root(b)
            if left != right:
                supers[left].add(right)
                children[right].add(left)
    for n in list(parent):
        g = groups[root(n)]
        if n in names:
            g.add(n)
    # Process the quotient from top to bottom. Inter-member edges are never fed
    # into this DAG and no class ever becomes its own proper superclass.
    remaining = {n: len(supers[n]) for n in groups}
    queue = deque(n for n in groups if not remaining[n])
    above = {}
    while queue:
        n = queue.popleft()
        above[n] = set().union(*(above[m] | groups[m] for m in supers[n]))
        for child in children[n]:
            remaining[child] -= 1
            if not remaining[child]:
                queue.append(child)
    if len(above) != len(groups):
        raise ValueError('Cyclic quotient in the supplied ELK named taxonomy')
    return {name: (above[g] | members) - {name} for g, members in groups.items() for name in members}
