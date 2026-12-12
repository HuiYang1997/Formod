package org.formod.protege;

import java.awt.BorderLayout;
import java.awt.Component;
import java.awt.FlowLayout;
import java.awt.GridLayout;
import java.io.File;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Set;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import java.util.stream.Collectors;

import javax.swing.BorderFactory;
import javax.swing.Box;
import javax.swing.DefaultListCellRenderer;
import javax.swing.DefaultListModel;
import javax.swing.JButton;
import javax.swing.JCheckBox;
import javax.swing.JComponent;
import javax.swing.JFileChooser;
import javax.swing.JLabel;
import javax.swing.JList;
import javax.swing.JOptionPane;
import javax.swing.JPanel;
import javax.swing.JScrollPane;
import javax.swing.JSpinner;
import javax.swing.JSplitPane;
import javax.swing.JTabbedPane;
import javax.swing.JTextArea;
import javax.swing.JTextField;
import javax.swing.SpinnerNumberModel;
import javax.swing.SwingUtilities;

import org.protege.editor.core.prefs.Preferences;
import org.protege.editor.core.prefs.PreferencesManager;
import org.protege.editor.owl.model.OWLModelManager;
import org.protege.editor.owl.model.event.EventType;
import org.protege.editor.owl.model.event.OWLModelManagerListener;
import org.protege.editor.owl.ui.view.AbstractOWLViewComponent;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.io.StringDocumentSource;
import org.semanticweb.owlapi.model.AddAxiom;
import org.semanticweb.owlapi.model.AxiomType;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLAxiom;
import org.semanticweb.owlapi.model.OWLEntity;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyChange;
import org.semanticweb.owlapi.model.OWLOntologyChangeListener;
import org.semanticweb.owlapi.model.OWLOntologyID;

/** Protégé view: signature in, ForMod module and pseudo-minimal modules out. */
public class FormodView extends AbstractOWLViewComponent {

    private static final long serialVersionUID = 1L;
    private static final String PREFS = "org.formod.protege";

    final DefaultListModel<OWLEntity> concepts = new DefaultListModel<>(), roles = new DefaultListModel<>();
    final JTextField names = new JTextField(), home = new JTextField(), python = new JTextField();
    final JCheckBox elPlus = new JCheckBox("EL+ (role inclusions and chains)"),
            preprocess = new JCheckBox("Preprocess (merge equivalent names)"),
            keep = new JCheckBox("Keep cache loaded (faster repeated queries)");
    final JSpinner timeout = new JSpinner(new SpinnerNumberModel(60, 1, 86400, 10));
    final JButton run = new JButton("Compute modules"), cancel = new JButton("Cancel"),
            create = new JButton("Create ontology from module"), save = new JButton("Save module as…"),
            release = new JButton("Release cache");
    final JLabel status = new JLabel(" ");
    final DefaultListModel<FormodEngine.Module> modules = new DefaultListModel<>();
    final JList<FormodEngine.Module> moduleList = new JList<>(modules);
    final DefaultListModel<String> axioms = new DefaultListModel<>();
    final JTextArea log = new JTextArea();
    final JTabbedPane tabs = new JTabbedPane();

    private volatile FormodEngine engine;
    private FormodEngine.Result result;
    private OntologyExport export, resultExport;
    private long clicked;
    private java.util.Map<String, Set<OWLEntity>> shortNames;
    private OWLOntology exported;
    private final OWLModelManagerListener modelListener = e -> {
        if (e.isType(EventType.ACTIVE_ONTOLOGY_CHANGED)) {
            ontologyChanged();
        }
    };
    private final OWLOntologyChangeListener changeListener = changes -> {
        Runnable invalidate = () -> {
            Set<OWLOntology> closure = getOWLModelManager().getActiveOntology().getImportsClosure();
            if (changes.stream().anyMatch(c -> closure.contains(c.getOntology()))) {
                invalidateResults();
            }
        };
        if (SwingUtilities.isEventDispatchThread()) {
            invalidate.run();
        } else {
            SwingUtilities.invokeLater(invalidate);
        }
    };

    @Override
    protected void initialiseOWLView() {
        setLayout(new BorderLayout(4, 4));
        JPanel sig = new JPanel(new GridLayout(2, 1, 4, 4));
        sig.add(listPanel("Concept names", concepts));
        sig.add(listPanel("Role names", roles));
        JPanel add = new JPanel(new BorderLayout(4, 4));
        add.add(names, BorderLayout.NORTH);
        names.setToolTipText("Names separated by spaces: IRI, <IRI>, label or short name; Enter adds them");
        names.addActionListener(e -> addNames());
        add.add(row(button("Add", e -> addNames()), button("Add selected entity", e -> addSelected()),
                button("Load signature file…", e -> loadSignature())), BorderLayout.SOUTH);
        JPanel options = new JPanel(new GridLayout(0, 1, 2, 2));
        options.add(row(elPlus));
        options.add(row(preprocess));
        options.add(row(new JLabel("Time limit per step (s):"), timeout));
        options.add(row(keep, release));
        keep.setToolTipText("After the first query, ForMod stays running with this ontology's cache in memory, so "
                + "later queries skip loading it. One cache is kept at a time.");
        release.setToolTipText("End the ForMod process that keeps a cache in memory and free its memory");
        options.add(labeled("ForMod folder:", home, button("Browse…", e -> chooseHome())));
        options.add(labeled("Python:", python, null));
        options.add(row(run, cancel));
        options.add(status);
        JPanel south = new JPanel(new BorderLayout(4, 4));
        south.add(add, BorderLayout.NORTH);
        south.add(options, BorderLayout.SOUTH);
        JPanel left = new JPanel(new BorderLayout(4, 4));
        left.setBorder(BorderFactory.createTitledBorder("Signature"));
        left.add(sig, BorderLayout.CENTER);
        left.add(south, BorderLayout.SOUTH);

        JList<String> axiomList = new JList<>(axioms);
        moduleList.addListSelectionListener(e -> showModule());
        moduleList.setCellRenderer(new DefaultListCellRenderer() {
            private static final long serialVersionUID = 1L;

            @Override
            public Component getListCellRendererComponent(JList<?> l, Object v, int i, boolean s, boolean f) {
                FormodEngine.Module m = (FormodEngine.Module) v;
                return super.getListCellRendererComponent(l, m.title + " (" + m.lines.size() + " axioms)", i, s, f);
            }
        });
        JSplitPane lists = new JSplitPane(JSplitPane.VERTICAL_SPLIT, new JScrollPane(moduleList), new JScrollPane(axiomList));
        lists.setResizeWeight(0.25);
        JPanel results = new JPanel(new BorderLayout(4, 4));
        results.add(lists, BorderLayout.CENTER);
        results.add(row(create, save), BorderLayout.SOUTH);
        log.setEditable(false);
        tabs.addTab("Results", results);
        tabs.addTab("Log", new JScrollPane(log));
        JSplitPane main = new JSplitPane(JSplitPane.HORIZONTAL_SPLIT, new JScrollPane(left), tabs);
        main.setResizeWeight(0.35);
        add(main, BorderLayout.CENTER);

        javax.swing.event.ListDataListener signature = new javax.swing.event.ListDataListener() {
            public void intervalAdded(javax.swing.event.ListDataEvent e) { clearQuery(); }
            public void intervalRemoved(javax.swing.event.ListDataEvent e) { clearQuery(); }
            public void contentsChanged(javax.swing.event.ListDataEvent e) { clearQuery(); }
        };
        concepts.addListDataListener(signature);
        roles.addListDataListener(signature);
        elPlus.addItemListener(e -> clearQuery());
        preprocess.addItemListener(e -> clearQuery());
        run.addActionListener(e -> compute());
        cancel.addActionListener(e -> {
            FormodEngine en = engine;
            if (en != null) {
                en.cancel();
            }
        });
        create.addActionListener(e -> createOntology());
        save.addActionListener(e -> saveModule());
        keep.addItemListener(e -> {
            prefs().putBoolean("keepLoaded", keep.isSelected());
            if (!keep.isSelected()) {
                releaseCache();
            }
        });
        release.addActionListener(e -> releaseCache());
        name(this);
        Preferences p = prefs();
        String env = System.getenv("FORMOD_HOME");
        home.setText(p.getString("home", env == null ? "" : env));
        python.setText(p.getString("python", System.getProperty("os.name", "").startsWith("Windows") ? "python" : "python3"));
        timeout.setValue(p.getInt("timeout", 60));
        preprocess.setSelected(p.getBoolean("preprocess", false));
        keep.setSelected(p.getBoolean("keepLoaded", true));
        setBusy(false);
        getOWLModelManager().addListener(modelListener);
        getOWLModelManager().addOntologyChangeListener(changeListener);
        ontologyChanged();
    }

    @Override
    protected void disposeOWLView() {
        getOWLModelManager().removeListener(modelListener);
        getOWLModelManager().removeOntologyChangeListener(changeListener);
        FormodEngine en = engine;
        engine = null;
        if (en != null) {
            en.cancel();
        }
    }

    /** Ends the kept ForMod process (off the EDT: it may take a few seconds). */
    private void releaseCache() {
        String was = FormodEngine.loaded();
        Thread t = new Thread(() -> {
            FormodEngine.releaseAll();
            SwingUtilities.invokeLater(() -> {
                if (!was.isEmpty()) {
                    append("[plugin] cache released: " + was);
                    status.setText("cache released");
                }
            });
        }, "formod-release");
        t.setDaemon(true);
        t.start();
    }

    // ---- signature ------------------------------------------------------------------------

    private void invalidateResults() {
        export = null;
        exported = null;
        shortNames = null;
        clearQuery();
    }

    private void clearQuery() {
        if (engine != null) {
            engine.cancel();
            engine = null;
        }
        resultExport = null;
        result = null;
        modules.clear();
        axioms.clear();
        setBusy(false);
        status.setText(" ");
        status.setToolTipText(null);
    }

    private void ontologyChanged() {
        if (!SwingUtilities.isEventDispatchThread()) {
            SwingUtilities.invokeLater(this::ontologyChanged);
            return;
        }
        invalidateResults();
        concepts.clear();
        roles.clear();
        names.setText("");
        log.setText("");
        OWLOntology o = getOWLModelManager().getActiveOntology();
        boolean roleAxioms = false;
        for (OWLOntology x : o.getImportsClosure()) {
            for (AxiomType<?> t : List.of(AxiomType.SUB_OBJECT_PROPERTY, AxiomType.SUB_PROPERTY_CHAIN_OF,
                    AxiomType.TRANSITIVE_OBJECT_PROPERTY, AxiomType.EQUIVALENT_OBJECT_PROPERTIES)) {
                roleAxioms |= x.getAxiomCount(t) > 0;
            }
        }
        elPlus.setSelected(roleAxioms);
    }

    private void addSelected() {
        OWLEntity e = getOWLWorkspace().getOWLSelectionModel().getSelectedEntity();
        if (e != null && e.isOWLClass() && !concepts.contains(e)) {
            concepts.addElement(e);
        } else if (e != null && e.isOWLObjectProperty() && !roles.contains(e)) {
            roles.addElement(e);
        } else if (e == null || !(e.isOWLClass() || e.isOWLObjectProperty())) {
            error("Select a class or an object property in Protégé first.");
        }
    }

    private void addNames() {
        List<String> missing = new ArrayList<>();
        try {
            Matcher m = Pattern.compile("'[^']*'|\"[^\"]*\"|\\S+").matcher(names.getText());
            while (m.find()) {  // a label with spaces is written in quotes, as Protégé shows it
                if (!add(m.group())) {
                    missing.add(m.group());
                }
            }
        } catch (IllegalArgumentException ex) {
            error(ex.getMessage());
            return;
        }
        names.setText(String.join(" ", missing));
        if (!missing.isEmpty()) {
            error("Not a class or object property of the active ontology: " + String.join(", ", missing));
        }
    }

    /** Adds a class or object property named by IRI, {@code <IRI>}, rendering or short name. */
    boolean add(String text) {
        return add(text, -1);
    }

    private boolean add(String text, int row) {
        OWLEntity e = resolve(text, row);
        if (e == null) {
            return false;
        }
        DefaultListModel<OWLEntity> m = e.isOWLClass() ? concepts : roles;
        if (!m.contains(e)) {
            m.addElement(e);
        }
        return true;
    }

    private OWLEntity resolve(String text, int row) {
        String w = text.length() > 1 && (text.startsWith("<") && text.endsWith(">")
                || row < 0 && (text.startsWith("'") && text.endsWith("'")
                || text.startsWith("\"") && text.endsWith("\""))) ? text.substring(1, text.length() - 1) : text;
        OWLModelManager mm = getOWLModelManager();
        Set<OWLEntity> found = new LinkedHashSet<>();
        for (OWLOntology o : mm.getActiveOntology().getImportsClosure()) {  // full IRI: index lookup
            for (OWLEntity e : o.getEntitiesInSignature(IRI.create(w))) {
                if (e.isOWLClass() || e.isOWLObjectProperty()) {
                    found.add(e);
                }
            }
        }
        if (row < 0 && found.isEmpty()) {  // Protégé's rendering (label), through its own index
            for (String r : List.of(w, "'" + w + "'")) {
                OWLEntity c = mm.getOWLEntityFinder().getOWLClass(r), p = mm.getOWLEntityFinder().getOWLObjectProperty(r);
                if (c != null) {
                    found.add(c);
                }
                if (p != null) {
                    found.add(p);
                }
            }
        }
        if (found.isEmpty()) {  // short name (IRI fragment): table built once per ontology version
            if (shortNames == null) {
                shortNames = new HashMap<>();
                for (OWLOntology o : mm.getActiveOntology().getImportsClosure()) {
                    for (OWLEntity e : o.getSignature()) {
                        if ((e.isOWLClass() || e.isOWLObjectProperty()) && !e.isBuiltIn()) {
                            String iri = e.getIRI().toString();
                            int cut = Math.max(iri.lastIndexOf(':'), Math.max(iri.lastIndexOf('/'), iri.lastIndexOf('#')));
                            shortNames.computeIfAbsent(iri.substring(cut + 1), k -> new LinkedHashSet<>()).add(e);
                        }
                    }
                }
            }
            found.addAll(shortNames.getOrDefault(w, Set.of()));
        }
        found.removeIf(OWLEntity::isBuiltIn);
        if (found.size() > 1 && found.stream().map(OWLEntity::getIRI).distinct().count() == 1) {
            if (row < 0) {
                throw new IllegalArgumentException("'" + text + "' is both a class and a role. Use Add selected entity or a signature file.");
            }
            found.removeIf(e -> e.isOWLClass() != (row == 0));
        }
        if (found.size() > 1) {
            throw new IllegalArgumentException("'" + text + "' is ambiguous; use the full IRI: "
                    + found.stream().map(e -> e.getIRI().toString()).collect(Collectors.joining(", ")));
        }
        return found.isEmpty() ? null : found.iterator().next();
    }

    private void loadSignature() {
        JFileChooser fc = new JFileChooser();
        if (fc.showOpenDialog(this) != JFileChooser.APPROVE_OPTION) {
            return;
        }
        try {
            List<String> lines = Files.readAllLines(fc.getSelectedFile().toPath(), StandardCharsets.UTF_8);
            List<String> missing = new ArrayList<>();
            for (int row = 0; row < Math.min(2, lines.size()); row++) {
                String line = lines.get(row);
                for (String n : line.replace("﻿", "").trim().split("\\s+")) {
                    if (!n.isEmpty() && !add(n, row)) {
                        missing.add(n);
                    }
                }
            }
            if (!missing.isEmpty()) {
                error("Not in the active ontology (left out): " + String.join(", ", missing));
            }
        } catch (Exception ex) {
            error("Could not read the signature file: " + ex.getMessage());
        }
    }

    // ---- running ForMod -------------------------------------------------------------------

    void compute() {
        if (concepts.isEmpty() && roles.isEmpty()) {
            error("Add concept or role names to the signature first.");
            return;
        }
        FormodEngine.Settings s = new FormodEngine.Settings();
        s.home = Paths.get(home.getText().trim());
        s.python = python.getText().trim();
        s.elPlus = elPlus.isSelected();
        s.preprocess = preprocess.isSelected();
        s.timeoutS = ((Number) timeout.getValue()).doubleValue();
        s.keepLoaded = keep.isSelected();
        Preferences p = prefs();
        p.putBoolean("keepLoaded", s.keepLoaded);
        p.putString("home", home.getText().trim());
        p.putString("python", s.python);
        p.putInt("timeout", (int) s.timeoutS);
        p.putBoolean("preprocess", s.preprocess);
        OWLModelManager mm = getOWLModelManager();
        OWLOntology o = mm.getActiveOntology();
        long t0 = System.nanoTime();
        clicked = t0;
        OntologyExport cached = exported == o ? export : null;
        List<OntologyExport.Part> input = cached == null ? OntologyExport.snapshot(o) : null;
        String doc = String.valueOf(mm.getOWLOntologyManager().getOntologyDocumentIRI(o));
        String name = FormodEngine.cacheName(doc, o.isAnonymous() ? doc : o.getOntologyID() + " " + doc);
        List<String> c = entities(concepts), r = entities(roles);
        modules.clear();
        axioms.clear();
        result = null;
        log.setText("");
        java.util.function.Consumer<String> progress = line -> SwingUtilities.invokeLater(() -> {
            if (engine != null && clicked == t0) {
                append(line);
            }
        });
        FormodEngine en = new FormodEngine(s, progress);
        engine = en;
        setBusy(true);
        status.setText("running…");
        Thread worker = new Thread(() -> {
            FormodEngine.Result res = null;
            String failure = null;
            long w0 = System.nanoTime();
            progress.accept(String.format("[plugin] T+%.2f s worker started", (w0 - t0) / 1e9));
            try {
                // Only an isolated manager and the immutable snapshot are used off the EDT.
                OntologyExport ex = cached != null ? cached
                        : new OntologyExport(OWLManager.createOWLOntologyManager().createOntology(), input);
                double seconds = (System.nanoTime() - t0) / 1e9;
                SwingUtilities.invokeLater(() -> {
                    if (engine == en) {
                        export = ex;
                        exported = o;
                        append(String.format("[plugin] %d axioms exported in %.2f s", ex.axiomCount, seconds));
                    }
                });
                if (!en.isCancelled()) {
                    res = en.run(ex, name, c, r);
                }
            } catch (Exception | StackOverflowError e) {
                failure = e.getMessage() == null ? e.toString() : e.getMessage();
            }
            FormodEngine.Result fres = res;
            String ffail = failure;
            SwingUtilities.invokeLater(() -> finished(en, export, fres, ffail));
        }, "formod-run");
        worker.setDaemon(true);
        worker.start();
    }

    private void finished(FormodEngine en, OntologyExport ex, FormodEngine.Result res, String failure) {
        if (engine != en) {
            return; // ontology changed or the view was disposed
        }
        append(String.format("[plugin] T+%.2f s finished, showing results", (System.nanoTime() - clicked) / 1e9));
        engine = null;
        if (en.isCancelled()) {
            res = new FormodEngine.Result();
            res.status = "cancelled";
        }
        setBusy(false);
        if (res == null) {
            status.setText("failed");
            append("[plugin] " + failure);
            tabs.setSelectedIndex(1);
            error(failure);
            return;
        }
        result = res;
        resultExport = ex;
        if (!res.merged.isEmpty()) {
            append("[plugin] preprocessing merged equivalent names (the module uses the first of each group): " + res.merged);
        }
        res.modules.forEach(modules::addElement);
        status.setText((res.merged.isEmpty() ? "" : res.merged.size() + " group(s) of equivalent names merged (see Log) · ")
                + "status " + res.status + (res.satStep.isEmpty() ? "" : " · minimal modules: " + res.satStep)
                + (res.timeS.isEmpty() ? "" : " · " + res.timeS + " s") + (res.message.isEmpty() ? "" : " · " + res.message)
                + (FormodEngine.loaded().isEmpty() ? "" : " · cache in memory: " + FormodEngine.loaded()));
        status.setToolTipText(res.outDir == null ? null : "results in " + res.outDir);
        if (!modules.isEmpty()) {
            moduleList.setSelectedIndex(0);
            tabs.setSelectedIndex(0);
        } else {
            tabs.setSelectedIndex(1);
        }
    }

    private void showModule() {
        axioms.clear();
        FormodEngine.Module m = moduleList.getSelectedValue();
        if (m == null) {
            return;
        }
        for (String line : m.lines) {
            OWLAxiom ax = resultExport.axiom(line);
            List<String> from = result.changed.get(OntologyExport.normalize(line));
            String text = ax != null ? getOWLModelManager().getRendering(ax) : line;
            axioms.addElement(text + (from != null ? "    [preprocessed, from " + String.join(" ; ", from) + "]"
                    : ax == null ? "    [not in the ontology]" : ""));
        }
        create.setEnabled(true);
        save.setEnabled(true);
    }

    // ---- results ----------------------------------------------------------------------------

    /** Axioms of a module: the ontology's own axiom objects; lines changed by preprocessing are parsed. */
    List<OWLAxiom> moduleAxioms(FormodEngine.Module m) throws Exception {
        List<OWLAxiom> out = new ArrayList<>();
        List<String> other = new ArrayList<>();
        for (String line : m.lines) {
            OWLAxiom ax = resultExport.axiom(line);
            if (ax != null) {
                out.add(ax);
            } else {
                other.add(line);
            }
        }
        for (String line : other) {  // one by one: two lines can be the same axiom (operand order)
            OWLOntology parsed = OWLManager.createOWLOntologyManager().loadOntologyFromOntologyDocument(
                    new StringDocumentSource(document(List.of(line))));
            if (parsed.getLogicalAxiomCount() != 1) {
                throw new IllegalStateException("could not read the module axiom " + line);
            }
            out.addAll(parsed.getLogicalAxioms());
        }
        return out;
    }

    static String document(List<String> lines) {
        return OntologyExport.PREFIXES + "Ontology(\n" + String.join("\n", lines) + (lines.isEmpty() ? "" : "\n") + ")\n";
    }

    private void createOntology() {
        FormodEngine.Module m = moduleList.getSelectedValue();
        if (m == null) {
            return;
        }
        JFileChooser fc = new JFileChooser();
        fc.setDialogTitle("Where the new ontology will be saved (use File > Save)");
        fc.setSelectedFile(new File("module.owl"));
        if (fc.showSaveDialog(this) != JFileChooser.APPROVE_OPTION) {
            return;
        }
        try {
            OWLModelManager mm = getOWLModelManager();
            List<OWLAxiom> axs = moduleAxioms(m);
            IRI iri = IRI.create("http://formod.org/module/" + System.currentTimeMillis());
            OWLOntology ont = mm.createNewOntology(new OWLOntologyID(iri), fc.getSelectedFile().toURI());
            List<OWLOntologyChange> changes = new ArrayList<>();
            for (OWLAxiom ax : axs) {
                for (OWLEntity e : ax.getSignature()) {
                    if (!e.isBuiltIn()) {
                        changes.add(new AddAxiom(ont, mm.getOWLDataFactory().getOWLDeclarationAxiom(e)));
                    }
                }
                changes.add(new AddAxiom(ont, ax));
            }
            mm.applyChanges(changes);
            mm.setActiveOntology(ont);
        } catch (Exception ex) {
            error("Could not create the ontology: " + ex.getMessage());
        }
    }

    private void saveModule() {
        FormodEngine.Module m = moduleList.getSelectedValue();
        if (m == null) {
            return;
        }
        JFileChooser fc = new JFileChooser();
        fc.setSelectedFile(new File("module.owl"));
        if (fc.showSaveDialog(this) == JFileChooser.APPROVE_OPTION) {
            try {
                Files.write(fc.getSelectedFile().toPath(), document(m.lines).getBytes(StandardCharsets.UTF_8));
            } catch (Exception ex) {
                error("Could not save: " + ex.getMessage());
            }
        }
    }

    // ---- helpers ----------------------------------------------------------------------------

    private static List<String> entities(DefaultListModel<OWLEntity> m) {
        List<String> out = new ArrayList<>();
        for (int i = 0; i < m.size(); i++) {
            out.add(m.get(i).getIRI().toString());
        }
        return out;
    }

    private void setBusy(boolean busy) {
        run.setEnabled(!busy);
        cancel.setEnabled(busy);
        keep.setEnabled(!busy);
        release.setEnabled(!busy);
        create.setEnabled(!busy && moduleList.getSelectedValue() != null);
        save.setEnabled(!busy && moduleList.getSelectedValue() != null);
    }

    private void append(String line) {
        log.append(line + "\n");
        if (log.getDocument().getLength() > 2_000_000) {
            log.replaceRange("", 0, log.getDocument().getLength() / 2);
        }
    }

    private void error(String message) {
        JOptionPane.showMessageDialog(this, message, "ForMod", JOptionPane.ERROR_MESSAGE);
    }

    private void chooseHome() {
        JFileChooser fc = new JFileChooser(home.getText());
        fc.setFileSelectionMode(JFileChooser.DIRECTORIES_ONLY);
        if (fc.showOpenDialog(this) == JFileChooser.APPROVE_OPTION) {
            home.setText(fc.getSelectedFile().getPath());
        }
    }

    private static Preferences prefs() {
        return PreferencesManager.getInstance().getApplicationPreferences(PREFS);
    }

    private JPanel listPanel(String title, DefaultListModel<OWLEntity> model) {
        JList<OWLEntity> list = new JList<>(model);
        list.setCellRenderer(new DefaultListCellRenderer() {
            private static final long serialVersionUID = 1L;

            @Override
            public Component getListCellRendererComponent(JList<?> l, Object v, int i, boolean s, boolean f) {
                OWLEntity e = (OWLEntity) v;
                return super.getListCellRendererComponent(l, getOWLModelManager().getRendering(e) + "   <" + e.getIRI() + ">", i, s, f);
            }
        });
        JPanel p = new JPanel(new BorderLayout());
        list.setVisibleRowCount(4);
        p.add(new JLabel(title), BorderLayout.NORTH);
        p.add(new JScrollPane(list), BorderLayout.CENTER);
        p.add(row(button("Remove", e -> list.getSelectedValuesList().forEach(model::removeElement)),
                button("Clear", e -> model.clear())), BorderLayout.SOUTH);
        return p;
    }

    private static JButton button(String text, java.awt.event.ActionListener a) {
        JButton b = new JButton(text);
        b.addActionListener(a);
        return b;
    }

    private static JPanel row(JComponent... parts) {
        JPanel p = new JPanel(new FlowLayout(FlowLayout.LEFT, 4, 0));
        for (JComponent c : parts) {
            p.add(c);
        }
        return p;
    }

    private static JPanel labeled(String label, JComponent field, JComponent extra) {
        JPanel p = new JPanel(new BorderLayout(4, 0));
        p.add(new JLabel(label), BorderLayout.WEST);
        p.add(field, BorderLayout.CENTER);
        if (extra != null) {
            p.add(extra, BorderLayout.EAST);
        }
        p.add(Box.createHorizontalStrut(4), BorderLayout.SOUTH);
        return p;
    }

    /** Component names (for UI tests): every button and field gets its text as name. */
    private static void name(java.awt.Container c) {
        for (Component x : c.getComponents()) {
            if (x instanceof JButton) {
                x.setName(((JButton) x).getText());
            } else if (x instanceof JCheckBox) {
                x.setName(((JCheckBox) x).getText());
            }
            if (x instanceof java.awt.Container) {
                name((java.awt.Container) x);
            }
        }
    }

    Path lastOutDir() {
        return result == null ? null : result.outDir;
    }
}
