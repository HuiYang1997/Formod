# ForMod

This is a prototype implementation of the algorithm ForMod.

## Prerequisites: ontology data

To use this code, put the ontology in the directory `workspace`. For example, assume the ontology is `test.owl`. We require that:

1. `test.owl` is of FSS format, and there is a copy `test.krss.owl` of KRSS format;
2. there is a classification result of direct subsumptions of `test.owl` saved in the path `workspace/test/data_preprocess`.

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

## Repairs and run options (December 2026)

This version repairs several cases in which the clause set $\mathcal{C}_\Sigma$ missed derivations, so that some pseudo-minimal modules were not found. The repairs are on by default. Each one can be switched off with the environment variable `FORMOD_FIX`:

- `FORMOD_FIX=all` (default): all repairs;
- `FORMOD_FIX=none`: the behaviour of the previous version;
- `FORMOD_FIX=terminal,loop,...`: only the listed repairs.

The repair names are `terminal`, `conjunction`, `goalpairs`, `leftgci`, `tracebranch`, `joinid`, `loop`, `tupleiri`, `multidef`, `sigorder`, `cycleleaf`, `nestedterminal`, `absorbed`, `cnfseen` and `horncheck`; the optional `eqtax` (merge equivalent names in the taxonomy) is off unless listed. An unknown name stops the program at startup.

Further options:

- `python ForMod.py <name> <start> <end>` processes only the signatures `sig/<k>` with `start <= k < end`.
- The cache written by `--init` records the ontology file and the mode; a later run on a different file or mode stops and asks for `--init`.
- `PYTHONHASHSEED` is pinned to `0` (unless set), so repeated runs give the same modules.
- `FORMOD_TIMEOUT`: time limit per signature in seconds (default 60).
- `FORMOD_RUN_DIR`: directory for the per-signature results (default: the workspace), so several runs can share one `--init` cache.
- `FORMOD_NO_TERM_OPT=1`: switch off the optimisation for acyclic terminologies.
- `FORMOD_ELK_JAVA_OPTS`, `FORMOD_NUMJUST_JAVA_OPTS`: JVM options for the ELK and helper calls, e.g. `-Xmx8g`.
- `FORMOD_DEBUG=1`: print the debugging output.
