# ForMod

This is a prototype implementation of the algorithm ForMod. Given an EL or EL+ ontology and a signature Σ, it computes a module of the ontology for Σ (a subset of its axioms) and the pseudo-minimal modules within it.

## Requirements

- Python 3.8+ with `pip install halp tqdm line_profiler func_timeout psutil` (without `psutil` a timeout stops only the `java` process ForMod started; where `java` is a launcher, as Oracle's on Windows, the JVM it starts can then keep running);
- Java 17 or later (ELK and the SAT tool are bundled in `pakages/`).

Run all commands from the repository root.

## Quick start

```bash
# once per ontology: copy it to workspace/<name>/, check it and build the cache
python run.py init path/to/ontology.owl            # add --el-plus for role chains, --preprocess if needed (see Input)

# then, with the same ontology file, for one signature file or for every file in a folder
python run.py path/to/ontology.owl path/to/signature.txt
python run.py path/to/ontology.owl path/to/signatures/
```

`init` names the ontology after its file (`--name <name>` sets another name, e.g. for two files with the same name; give it to the runs as well; with `--preprocess` the cache is kept under `<name>_pre`). A run stops if the ontology file differs from the one given to `init`. It reads non-hidden files directly in the folder. Use an empty or new output directory with no spaces in its absolute path. `--out <dir>` overrides the default `workspace/<name>/results/<signature or folder>_<time>/` (under `<name>_pre` after preprocessing). Example with the bundled ontology:

```bash
python run.py init workspace/test/test.owl
python run.py workspace/test/test.owl workspace/test/sig
```

## Output

For each completed signature `<s>` the output folder contains `<s>/module.owl`, the module computed by ForMod in OWL functional syntax, and `<s>/minimal_modules.txt`, the pseudo-minimal modules found in it by the SAT step (smallest first). `summary.csv` lists, per signature, the status, the module size, the number of pseudo-minimal modules, the state of the SAT step (`timeout` if not all were found within the time limit) and the time of the module computation. `run.py` exits with code 1 if a signature failed.

## Input

**Signature file:** two lines, the concept names on the first and the role names on the second (either may be empty), separated by spaces. Names are full IRIs (with or without `<>`) or local names, if these are unique in the ontology.

**Ontology:** OWL functional syntax.
- Axioms must be in EL normal form (at most one `ObjectSomeValuesFrom`/`ObjectIntersectionOf` per axiom, no `owl:Thing` on the left); role chains must be binary. Use `--el-plus` for role inclusions or chains. This mode rejects recursive chains such as `r ∘ s ⊑ r` and role names containing `+` or `-`. Run GALEN in EL mode with `--preprocess` to omit the EL+ inference step. `TransitiveObjectProperty` is not supported yet (EL+ rejects it as a recursive chain, EL mode stops with an error for each signature); in EL mode write it as `SubObjectPropertyOf(ObjectPropertyChain(r r) r)`. Other axioms stop `init` with a message naming them; axioms outside EL/EL+ (e.g. `DisjointClasses`, `ObjectUnionOf`) are skipped with a warning.
- Prefixes, annotations, comments between axioms (`#` at the start of a line or after a space), missing declarations and axioms over several lines are handled; each axiom must start on its own line. Modules list the axioms as they are written in the input file (an axiom over several lines on one line).
- The ontology must not contain equivalent concept names (as found by ELK), equivalent roles (`EquivalentObjectProperties`, or roles that include each other), repeated axioms or tautologies such as `SubClassOf(A A)`; unsatisfiable named classes are not supported. `init` stops if it finds one. With `--preprocess`, `init` first replaces every group of equivalent concept or role names by one representative and removes repeated axioms and tautologies (`preprocess.py`). The modules are then subsets of this preprocessed ontology, `workspace/<name>_pre/<name>_pre.owl`; signatures are mapped automatically, and `workspace/<name>_pre/preprocess_map.json` lists the groups and the input axioms of every changed axiom. A name used both as a class and as a role cannot be merged. GALEN and SNOMED CT need `--preprocess`.

## Options

Environment variables:
- `FORMOD_TIMEOUT`: time limit in seconds per signature, for the module and for the SAT step each (default 60).
- `FORMOD_ELK_JAVA_OPTS`, `FORMOD_NUMJUST_JAVA_OPTS`, `FORMOD_SAT_JAVA_OPTS`: JVM options, e.g. `-Xmx8g`.
- `FORMOD_NO_TERM_OPT=1` switches off the optimisation for acyclic terminologies; `FORMOD_DEBUG=1` prints debugging output; `FORMOD_KEEP=1` keeps the intermediate files of a run (`.formod/` in the output folder, with the Horn clauses `encoding.*` per signature).

`python run.py serve <ontology.owl> [--name <name>]` loads the cache once and answers requests on standard input (one JSON line `{"target": <signature file or folder>, "out": <dir>}` each, answered like a run), so that a caller such as the Protégé plugin does not reload the cache for every query.

`init` must be repeated when the ontology file changes or ForMod is updated (some older caches still load). `PYTHONHASHSEED` is pinned to `0` (unless set), so repeated runs give the same modules.

## Steps run by `run.py`

1. `init`: `preprocess.py <name>` (with `--preprocess`), then `ForMod.py <name> --init [--el-plus]`: ELK classification (or `workspace/<name>/data_preprocess/subsumption_direct_terminology.owl`, if present: ELK's output for the same ontology) and the cache in `workspace/<name>/data/`.
2. Per signature: `ForMod.py <name>` computes the module and the Horn clause set $\mathcal{C}_\Sigma$ (`encoding.cnf`, `encoding.q`, `encoding.assumptions`); the SAT resolution of [pinpointing-experiments](https://github.com/liveontologies/pinpointing-experiments) (`pakages/cnf_to_module/cnf_to_module_tool.jar`, Apache License 2.0) enumerates the pseudo-minimal modules.

`ForMod.py` can also be run directly: `python ForMod.py <name> [start end] [--init] [--el-plus]` reads `workspace/<name>/<name>.owl` and the signatures `workspace/<name>/sig/0, 1, ...` (optionally only `start <= k < end`) and writes `workspace/<name>/query_sig/<k>/` (or `$FORMOD_RUN_DIR/query_sig/<k>/`).
