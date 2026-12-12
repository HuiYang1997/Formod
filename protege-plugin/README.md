# ForMod Protégé plugin

A view for Protégé Desktop 5.6 (tested with 5.6.7, Linux and Windows) that computes, for a signature, the ForMod module of the active ontology and its pseudo-minimal modules. It runs `run.py` of this repository (Python), so ForMod must work from the command line first (see the main README).

## Build and install

```bash
cd protege-plugin
mvn package                       # JDK 11+; writes target/formod-protege-plugin-1.0.0.jar
```

Copy the jar into the `plugins/` folder of Protégé and restart it. The view is under **Window ▸ Views ▸ Ontology views ▸ ForMod modules**; put it into a tab (e.g. a new tab from **Window ▸ Create new tab**).

## Use

1. Set **ForMod folder** to this repository (the folder with `run.py`) and **Python** to the interpreter with the requirements installed (default `python3`, `python` on Windows). `FORMOD_HOME` sets the default folder.
2. Add concept and role names: select an entity in Protégé and press **Add selected entity**, or type names (full IRI, label or short name; a label with spaces in quotes, e.g. `'heart disease'`) and press Enter, or **Load signature file…** (the format of the main README). Switching ontologies clears the signature. Editing it cancels the current query and clears its results.
3. **Compute modules**. The plugin runs `run.py init` before the query if the cache is missing or the exported bytes, **EL+** or **Preprocess** changed. Check **EL+** after editing role axioms. The default is set when the ontology becomes active. Use **Preprocess** for equivalent names, remaining repeated axioms or tautologies.
4. **Results** lists the ForMod module and the pseudo-minimal modules; select one to see its axioms. **Create ontology from module** makes a new ontology of these axioms in Protégé, **Save module as…** writes it in functional syntax. **Log** shows the output of `run.py` and the time of each step.
5. **Keep cache loaded** (on by default): after the first query a ForMod process (`run.py serve`) keeps this ontology's cache in memory, so later queries skip loading it (here GALEN 1–1.5 s instead of 2–4 s per query, NCI 1.5–2 s instead of about 8 s). The status line shows the cache in memory and its size (GALEN about 250 MB, NCI 1.1 GB, SNOMED CT about 10 GB). One cache is kept at a time, and one query runs at a time in a Protégé (another view reports that ForMod is busy); another ontology, an edit, or a change of **EL+**, **Preprocess**, time limit, folder or Python replaces it. **Release cache** (or unticking the box) ends the process and frees the memory, after a running query finishes; a second Protégé can use the same ontology only after the first released its cache; Cancel during a query ends it too, and the next query loads the cache again. Closing Protégé ends it.

The plugin flattens the imports closure and sorts and deduplicates the unannotated export of `SubClassOf`, `EquivalentClasses`, role inclusions and chains, `TransitiveObjectProperty` and `EquivalentObjectProperties`. Annotation-only edits that leave this export unchanged reuse the cache. To compare with the CLI, use this export. The original file can contain imports, annotations or repeated lines that the CLI handles differently. **Save module as…** writes the returned lines. **Create ontology from module** reuses one original axiom per matching line, including its annotations. **Preprocess** merges equivalent names and records changed lines and their sources in `preprocess_map.json`; the module is then a subset of the preprocessed ontology: lines marked `[preprocessed, from …]` use the first name of each merged group and are saved or created as they are, without the merged equivalences (their source axioms are shown in the list).

Limits are those of ForMod (main README): axioms must be in EL normal form, EL+ mode rejects role chains such as `r ∘ s ⊑ r` (GALEN: untick EL+), and the ForMod folder must have a space-free path because the plugin writes results below it. Avoid `(` in IRIs. `TransitiveObjectProperty` is not supported yet (see the main README). Recovery can repeat init and retry the query. The step timeout covers module extraction and SAT, excluding initialization and loading.

Use a separate cache name for simultaneous command-line work. Tested with Protégé 5.6.7 on Linux and on Windows (Python 3.12 for Windows; there a run takes about twice as long). Cancel stops the process group when /usr/bin/setsid and /bin/kill are available. Elsewhere it requests termination of Python and the descendants it has seen. A child that detaches between checks can survive and keep the query waiting by holding the output pipe open.

Files: the exported ontology is `workspace/.protege/<name>.owl`, the cache `workspace/<name>/` (`<name>_pre` with Preprocess), the results `workspace/<name>/results/protege_<time>/`, with `<name>` made from the ontology's file name and a hash.

## Tests

```bash
mvn package                                  # unit tests
mvn package -Dformod.home=/path/to/a/copy/of/this/repository   # also runs run.py (writes into that copy)
```
`uitest/` holds a test-only bundle that drives the view inside a running Protégé from a script; it is not part of the plugin.
