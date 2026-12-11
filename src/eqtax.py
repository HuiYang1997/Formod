"""Optional named-taxonomy expansion for ELK Functional Syntax output."""
import re
from collections import defaultdict, deque


def expanded_named_taxonomy(path, names):
    # FIX(eqtax): merge equivalent names before taking strict superclass closure.
    parent = {}

    def root(name):
        parent.setdefault(name, name)
        while name != parent[name]:
            parent[name] = parent[parent[name]]
            name = parent[name]
        return name

    edges = []
    with open(path) as stream:
        for line in stream:
            match = re.fullmatch(r'(SubClassOf|EquivalentClasses)\(((?:<[^>]+>\s*)+)\)\s*', line.strip())
            if not match:
                continue
            members = [n for n in re.findall(r'<([^>]+)>', match[2]) if n in names]
            if match[1] == 'SubClassOf':
                if len(members) == 2:
                    edges.append(members)
            elif members:
                anchor = root(members[0])
                for n in members[1:]:
                    parent[root(n)] = anchor
    groups = defaultdict(set)
    for n in set(parent).union(n for edge in edges for n in edge):
        groups[root(n)].add(n)
    supers = defaultdict(set)
    children = defaultdict(set)
    for a, b in edges:
        left, right = root(a), root(b)
        if left != right:
            supers[left].add(right)
            children[right].add(left)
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
