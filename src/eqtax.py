"""Named-taxonomy expansion (quotient by the equivalence groups) for the ELK taxonomy."""
from collections import defaultdict, deque


def expanded_named_taxonomy(direct, equivalences, names):
    # FIX(eqtax): merge equivalent names before taking strict superclass closure.
    parent = {}  # only names of an equivalence group have an entry

    def root(name):
        while name in parent:
            name = parent[name]
        return name

    for members in equivalences:
        anchor = root(members[0])
        for n in members[1:]:
            r = root(n)
            if r != anchor:
                parent[r] = anchor
    multi = defaultdict(set)  # root -> known members, for the groups only
    for members in equivalences:
        for n in members:
            if n in names:
                multi[root(n)].add(n)
    # FIX(eqtax): keep every taxonomy edge and drop unknown names only at the end, so that x <= X, X == A,
    # X <= B with X outside `names` still gives x <= A, B.
    supers = defaultdict(set)
    children = defaultdict(set)
    nodes = set(root(n) for members in equivalences for n in members)
    for a, targets in direct.items():
        left = root(a) if parent else a
        nodes.add(left)
        for b in targets:
            right = root(b) if parent else b
            if left != right:
                supers[left].add(right)
                children[right].add(left)
                nodes.add(right)
    # Process the quotient from top to bottom. Inter-member edges are never fed
    # into this DAG and no class ever becomes its own proper superclass.
    remaining = {n: len(supers[n]) for n in nodes if n in supers}
    queue = deque(n for n in nodes if n not in remaining)
    above = {}
    while queue:
        n = queue.popleft()
        s = above[n] = set()  # grown in place: no temporary set per edge
        for m in supers.get(n, ()):
            s |= above[m]
            g = multi.get(m)
            if g:
                s |= g
            elif m in names:
                s.add(m)
        for child in children.get(n, ()):
            remaining[child] -= 1
            if not remaining[child]:
                queue.append(child)
    if len(above) != len(nodes):
        raise ValueError('Cyclic quotient in the supplied ELK named taxonomy')
    result = {}
    for g in nodes:
        members = multi.get(g)
        if not members:  # the usual case: a single name; the closure set itself (never its own superclass)
            if g in names:
                result[g] = above[g]
        else:
            for name in members:
                result[name] = (above[g] | members) - {name}
    return result
