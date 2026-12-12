# ForMod

This is a prototype implementation of the algorithm ForMod.

## Prerequisites: ontology data

To use this code, put the ontology in its own directory under `workspace`. For example, for the ontology `test`:

1. `workspace/test/test.owl` is in OWL functional syntax (no KRSS copy is needed);
2. `workspace/test/data_preprocess/subsumption_direct_terminology.owl` holds the direct subsumptions of `test.owl` computed by ELK (if the file is missing, the bundled ELK writes `data_preprocess/auto_taxonomy.owl` instead, rebuilt at every `--init`).

## Step 1: generate the Horn clauses

We assume all signatures have been provided as follows:

1. all signatures are in the directory `workspace/<name>/sig/`, with names `0, 1, 2, ...`;
2. each signature file consists of two lines: (i) `"A B C ... D\n"` (concept names); (ii) `"r1 r2 ... rn\n"` (role names).

Then obtain the clause set for each signature by running:

``python ForMod.py <name> [--init] [--el-plus]``

where `<name>` is the subdirectory under `workspace/` (also used as the ontology base name).

> **Note:** `--init` is **required on the first run**. It builds the hypergraph representation from the ontology. On subsequent runs it can be omitted to reuse the cached hypergraph.

**Optional flags:**
- `--init`: build (or rebuild) the hypergraph from scratch.
- `--el-plus`: enable EL⁺ mode (supports role chains and other EL⁺ constructs).

**Examples:**

```bash
# First run — --init is required
python ForMod.py test --init

# Subsequent runs
python ForMod.py test

# EL+ ontology, first run
python ForMod.py test --init --el-plus
```

The result is saved in `workspace/<name>/query_sig/`.

Note: the algorithm produces the clause set $\mathcal{C}_\Sigma$. To obtain pseudo-minimal modules, use the resolution algorithm in the next step.

## Step 2: resolution over Horn clauses

We use the resolution algorithm provided at:
> https://github.com/liveontologies/pinpointing-experiments

For convenience, a Docker image of the resolution algorithm is also available:

1. Download the image: ``docker pull yh1997/resolution``
2. Check the image ID: ``docker images``
3. Run the container: ``docker run -it <image_id> /bin/bash``
4. Navigate to the working directory: ``cd pinpointing-experiments``
5. Place all generated Horn-clause files in a single folder (e.g. `query`), list their names in a text file (e.g. `queries`), then run:

``./bin/run_justification_experiments.sh -t 60000 record.csv queries org.liveontologies.pinpointing.experiments.SatResolutionJustificationExperiment -- query THRESHOLD``

The statistical results of the resulting pseudo-modules are saved in `record.csv`.

## Input

- The ontology must not contain equivalent concept names (as found by the ELK classification; a supplied taxonomy file must be ELK's output for the same ontology, with its `EquivalentClasses` rows), equivalent roles (`EquivalentObjectProperties`, or roles that include each other), repeated axioms or tautologies such as `SubClassOf(A A)`. ForMod stops with a message if it finds one. To prepare such an ontology, run

  ``python preprocess.py <name>``

  It replaces every group of equivalent concept or role names by one representative, removes repeated axioms and tautologies, and writes `workspace/<name>_pre/` (the new ontology, the signatures with the names replaced, and `preprocess_map.json`, which lists the groups and the input axioms of every changed axiom). Then run ForMod on `<name>_pre`; its modules are subsets of the new ontology. A name used both as a class and as a role cannot be merged; unsatisfiable named classes (equivalent to `owl:Nothing`) are not supported. GALEN and SNOMED CT need this step (`preprocess.py` classifies the ontology with the bundled ELK itself).
- Axioms must be in EL normal form (at most one `ObjectSomeValuesFrom`/`ObjectIntersectionOf` per axiom, no `owl:Thing` on the left); role chains must be binary. Other axioms stop the run with a message naming them.
- Axioms outside EL/EL+ (e.g. `DisjointClasses`, `ObjectUnionOf`) are skipped with a warning.
- Prefixes, annotations, comments between axioms (`#` at the start of a line or after a space), missing declarations and axioms over several lines are handled; each axiom must start on its own line. The module files list the axioms as they are written in the input file (an axiom over several lines on one line).
- Signature files may use full IRIs (with or without `<>`) or local names, if these are unique.
- After updating ForMod, rerun `--init` once: older caches are rejected.

## Run options

- `python ForMod.py <name> <start> <end>` processes only the signatures `sig/<k>` with `start <= k < end`.
- `FORMOD_FIX`: the repairs of December 2026 are on by default (`all`); `FORMOD_FIX=none` gives the previous behaviour (no input checks), a comma list (e.g. `terminal,loop`) only the listed repairs; tag names are in `src/fix_flags.py`. `FORMOD_FIX=all,eqtax` accepts equivalent concept names without preprocessing (they are merged in the taxonomy).
- `FORMOD_TIMEOUT`: time limit per signature in seconds (default 60).
- `FORMOD_RUN_DIR`: directory with its own `sig/` folder and the per-signature results (default: the workspace), so several runs can share one `--init` cache.
- `FORMOD_ELK_JAVA_OPTS`, `FORMOD_NUMJUST_JAVA_OPTS`: JVM options for the ELK and helper calls, e.g. `-Xmx8g`.
- `FORMOD_NO_TERM_OPT=1`: switch off the optimisation for acyclic terminologies.
- `FORMOD_DEBUG=1`: print the debugging output.

The cache written by `--init` records the ontology file and the mode; a run on another file or mode asks for `--init` again. `PYTHONHASHSEED` is pinned to `0` (unless set), so repeated runs give the same modules.
