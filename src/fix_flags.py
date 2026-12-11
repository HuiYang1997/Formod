"""Author-review switches, evaluated once at process startup."""
import os

# FIX(switches): an explicit allowlist makes typos visible at startup.
TAGS = frozenset("terminal conjunction goalpairs leftgci tracebranch joinid loop tupleiri cnfseen multidef sigorder cycleleaf nestedterminal horncheck absorbed".split())
value = os.environ.get("FORMOD_FIX", "all").strip()
# FIX(eqtax): the optional importer is excluded from the default set.
requested = frozenset(value.split(","))
FIX = (requested - {"all"}) | TAGS if "all" in requested else frozenset() if value == "none" else requested
unknown = FIX - TAGS - {"eqtax"}
if unknown:
    raise ValueError(f"Unknown FORMOD_FIX tags: {sorted(unknown)}")
