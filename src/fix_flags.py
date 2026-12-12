"""Author-review switches, evaluated once at process startup."""
import os

# FIX(switches): an explicit allowlist makes typos visible at startup.
TAGS = frozenset("edgedir terminal conjunction goalpairs leftgci tracebranch joinid loop tupleiri cnfseen multidef sigorder cycleleaf nestedterminal horncheck absorbed chainid placeholder".split())
value = os.environ.get("FORMOD_FIX", "all").strip()
# FIX(eqtax): the optional importer is excluded from the default set.
requested = frozenset(t.strip() for t in value.split(","))
FIX = (requested - {"all"}) | TAGS if "all" in requested else frozenset() if value == "none" else requested
# FIX(leftgci): its conjunction rules need the tracebranch premise check and its reverse edges the multidef append.
if "leftgci" in FIX:
    FIX = FIX | {"tracebranch", "multidef"}
unknown = FIX - TAGS - {"eqtax"}
if unknown:
    raise ValueError(f"Unknown FORMOD_FIX tags: {sorted(unknown)}")
