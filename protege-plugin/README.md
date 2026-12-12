# ForMod Protégé plugin

A view for Protégé Desktop 5.6 (tested with 5.6.7) that computes, for a signature, the ForMod module of the active ontology and its pseudo-minimal modules. It runs `run.py` of this repository (Python), so ForMod must work from the command line first (see the main README).

## Build and install

```bash
cd protege-plugin
mvn package                       # JDK 11+; writes target/formod-protege-plugin-1.0.0.jar
```

Copy the jar into the `plugins/` folder of Protégé and restart it. The view is under **Window ▸ Views ▸ Ontology views ▸ ForMod modules**; put it into a tab (e.g. a new tab from **Window ▸ Create new tab**).

## Use

1. Set **ForMod folder** to this repository (the folder with `run.py`) and **Python** to the interpreter with the requirements installed (default `python3`, `python` on Windows). `FORMOD_HOME` sets the default folder.
2. Add concept and role names: select an entity in Protégé and press **Add selected entity**, or type names (full IRI, label or short name; a label with spaces in quotes, e.g. `'heart disease'`) and press Enter, or **Load signature file…** (the format of the main README).
3. **Compute modules**. The first run on an ontology, and the first run after it changed, also runs `run.py init` (seconds for small ontologies, minutes for SNOMED CT); later runs reuse its cache. **EL+** is ticked when the ontology has role inclusions or chains; **Preprocess** is needed when it has equivalent names, repeated axioms or tautologies (the message says so).
4. **Results** lists the ForMod module and the pseudo-minimal modules; select one to see its axioms. **Create ontology from module** makes a new ontology of these axioms in Protégé, **Save module as…** writes it in functional syntax. **Log** shows the output of `run.py` and the time of each step.

The plugin passes the axioms of the imports closure that ForMod reads (`SubClassOf`, `EquivalentClasses`, role inclusions and chains, `TransitiveObjectProperty`, `EquivalentObjectProperties`, without annotations) in a fixed order, so an unchanged ontology is not initialised again. Module axioms are the ontology's own axioms. With **Preprocess** the modules are subsets of the preprocessed ontology (equivalent names merged into one, listed in the log); such axioms are marked with the input axioms they were made from.

Limits are those of ForMod (main README): axioms must be in EL normal form, EL+ mode rejects role chains such as `r ∘ s ⊑ r` (GALEN: untick EL+), and the output folder must not contain spaces. Each run is one call of `run.py`, which loads the cache of the ontology again: about 1 s for GALEN, 5 s for NCI and 60 s for SNOMED CT, on top of the module computation.

Files: the exported ontology is `workspace/.protege/<name>.owl`, the cache `workspace/<name>/` (`<name>_pre` with Preprocess), the results `workspace/<name>/results/protege_<time>/`, with `<name>` made from the ontology's file name and a hash.

## Tests

```bash
mvn package                                  # unit tests
mvn package -Dformod.home=/path/to/a/copy/of/this/repository   # also runs run.py (writes into that copy)
```
`uitest/` holds a test-only bundle that drives the view inside a running Protégé from a script; it is not part of the plugin.
