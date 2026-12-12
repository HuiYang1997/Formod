package org.formod.protege;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.List;
import java.util.Set;
import java.util.TreeSet;
import java.util.concurrent.TimeUnit;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.condition.EnabledIfSystemProperty;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.AddAxiom;
import org.semanticweb.owlapi.model.OWLDataFactory;
import org.semanticweb.owlapi.model.OWLOntology;

/** The plugin core against the real run.py: mvn -Dformod.home=<copy of ForMod> verify. */
@EnabledIfSystemProperty(named = "formod.home", matches = ".+")
class FormodEngineIT {

    static final Path HOME = Paths.get(System.getProperty("formod.home", ""));
    final List<String> log = new ArrayList<>();

    FormodEngine engine(boolean elPlus, boolean pre) {
        FormodEngine.Settings s = new FormodEngine.Settings();
        s.home = HOME;
        s.elPlus = elPlus;
        s.preprocess = pre;
        s.timeoutS = 60;
        return new FormodEngine(s, log::add);
    }

    static Set<String> moduleOf(Path out) throws IOException {
        Set<String> lines = new TreeSet<>();
        for (String l : Files.readAllLines(out)) {
            if (!l.startsWith("Prefix(") && !l.equals("Ontology(") && !l.equals(")")) {
                lines.add(l);
            }
        }
        return lines;
    }

    /** run.py from the command line on the same exported file, under another name. */
    static Set<String> cli(Path owl, String name, boolean elPlus, String concepts, String roles) throws Exception {
        Path sig = Files.createTempDirectory("sig").resolve("s");
        Files.write(sig, (concepts + "\n" + roles + "\n").getBytes(StandardCharsets.UTF_8));
        Path out = Files.createTempDirectory("out").resolve("o");
        List<String> init = new ArrayList<>(List.of("python3", "run.py", "init", owl.toString(), "--name", name));
        if (elPlus) {
            init.add("--el-plus");
        }
        assertEquals(0, new ProcessBuilder(init).directory(HOME.toFile()).inheritIO().start().waitFor());
        new ProcessBuilder("python3", "run.py", owl.toString(), sig.toString(), "--name", name, "--out", out.toString())
                .directory(HOME.toFile()).inheritIO().start().waitFor();
        return moduleOf(out.resolve("s").resolve("module.owl"));
    }

    @Test
    void bundledTestOntologyAsTheCommandLine() throws Exception {
        OWLOntology o = OWLManager.createOWLOntologyManager().loadOntologyFromOntologyDocument(
                HOME.resolve("workspace/test/test.owl").toFile());
        OntologyExport e = new OntologyExport(o);
        String name = FormodEngine.cacheName("test", "it-test-" + System.nanoTime());
        FormodEngine.Result r = engine(false, false).run(e, name, List.of("1", "2", "3", "5"), List.of("01"));
        assertEquals("ok", r.status, String.join("\n", log));
        assertEquals("ok", r.satStep);
        assertTrue(r.initialised);
        FormodEngine.Module m = r.modules.get(0);
        assertEquals(5, m.lines.size());
        m.lines.forEach(l -> assertNotNull(e.axiom(l), l));  // every module line is an axiom of the ontology
        assertTrue(r.modules.size() >= 2, "minimal modules");
        Set<String> cli = cli(HOME.resolve("workspace/.protege/" + name + ".owl"), name + "_cli", false, "1 2 3 5", "01");
        assertEquals(cli, new TreeSet<>(m.lines));

        FormodEngine.Result again = engine(false, false).run(new OntologyExport(o), name, List.of("1", "2", "3", "5"), List.of("01"));
        assertFalse(again.initialised, "unchanged ontology: no second init");
        assertEquals(m.lines, again.modules.get(0).lines);

        OWLDataFactory df = o.getOWLOntologyManager().getOWLDataFactory();
        o.getOWLOntologyManager().applyChange(new AddAxiom(o, df.getOWLSubClassOfAxiom(df.getOWLClass(org.semanticweb.owlapi.model.IRI.create("1")), df.getOWLClass(org.semanticweb.owlapi.model.IRI.create("5")))));
        FormodEngine.Result changed = engine(false, false).run(new OntologyExport(o), name, List.of("1", "5"), List.of());
        assertTrue(changed.initialised, "changed ontology: init again");
        assertTrue(changed.modules.get(0).lines.contains("SubClassOf(<1> <5>)"));
    }

    @Test
    void roleChainsInElPlusMode() throws Exception {
        OWLOntology o = OntologyExportTest.load(String.join("\n",
                "SubClassOf(:A ObjectSomeValuesFrom(:r :B))", "SubClassOf(:B ObjectSomeValuesFrom(:s :C))",
                "SubObjectPropertyOf(ObjectPropertyChain(:r :s) :t)", "SubClassOf(ObjectSomeValuesFrom(:t :C) :D)",
                "SubClassOf(:X :Y)"));
        OntologyExport e = new OntologyExport(o);
        String name = FormodEngine.cacheName("chain", "it-chain-" + System.nanoTime());
        FormodEngine.Result r = engine(true, false).run(e, name, List.of("http://x/A", "http://x/D"), List.of());
        assertEquals("ok", r.status, String.join("\n", log));
        assertEquals(4, r.modules.get(0).lines.size(), r.modules.get(0).lines.toString());
        assertTrue(r.modules.get(0).lines.contains("SubObjectPropertyOf(ObjectPropertyChain(<http://x/r> <http://x/s>) <http://x/t>)"));
        Set<String> cli = cli(HOME.resolve("workspace/.protege/" + name + ".owl"), name + "_cli", true, "http://x/A http://x/D", "");
        assertEquals(cli, new TreeSet<>(r.modules.get(0).lines));
        FormodEngine.Result el = engine(false, false).run(e, name, List.of("http://x/A", "http://x/D"), List.of());
        assertTrue(el.initialised, "mode changed: init again");
    }

    @Test
    void equivalentNamesNeedPreprocessing() throws Exception {
        OWLOntology o = OntologyExportTest.load("EquivalentClasses(:A :B)\nSubClassOf(:B :C)\nSubClassOf(:C :D)");
        OntologyExport e = new OntologyExport(o);
        String name = FormodEngine.cacheName("eq", "it-eq-" + System.nanoTime());
        IOException ex = assertThrows(IOException.class,
                () -> engine(false, false).run(e, name, List.of("http://x/A", "http://x/C"), List.of()));
        assertTrue(ex.getMessage().contains("Tick 'Preprocess'"), ex.getMessage());
        assertFalse(ex.getMessage().contains("python "), ex.getMessage());
        FormodEngine.Result r = engine(false, true).run(e, name, List.of("http://x/A", "http://x/C"), List.of());
        assertEquals("ok", r.status, String.join("\n", log));
        assertEquals(List.of("SubClassOf(<http://x/A> <http://x/C>)"), r.modules.get(0).lines);
        assertEquals(List.of("SubClassOf(<http://x/B> <http://x/C>)"),
                r.changed.get("SubClassOf(<http://x/A> <http://x/C>)"));
    }

    @Test
    void emptyModuleAndUnknownName() throws Exception {
        OWLOntology o = OntologyExportTest.load("SubClassOf(:A :B)\nSubClassOf(:C :D)");
        OntologyExport e = new OntologyExport(o);
        String name = FormodEngine.cacheName("empty", "it-empty-" + System.nanoTime());
        FormodEngine.Result r = engine(false, false).run(e, name, List.of("http://x/A", "http://x/D"), List.of());
        assertEquals("ok", r.status, String.join("\n", log));
        assertTrue(r.modules.get(0).lines.isEmpty());
        assertThrows(IllegalArgumentException.class, () -> engine(false, false).run(e, name, List.of("a b"), List.of()));
        assertThrows(IllegalArgumentException.class, () -> engine(false, false).run(e, name, List.of(), List.of()));
    }

    @Test
    void cancelStopsPythonAndItsChildren() throws Exception {
        Path fake = Files.createTempDirectory("fake");
        Files.write(fake.resolve("run.py"), new byte[0]);
        Path py = fake.resolve("python");
        Files.write(py, "#!/bin/sh\nsleep 300 &\necho started $!\nwait\n".getBytes(StandardCharsets.UTF_8));
        py.toFile().setExecutable(true);
        FormodEngine.Settings s = new FormodEngine.Settings();
        s.home = fake;
        s.python = py.toString();
        FormodEngine en = new FormodEngine(s, log::add);
        OntologyExport e = new OntologyExport(OntologyExportTest.load("SubClassOf(:A :B)"));
        Thread t = new Thread(() -> {
            try {
                en.run(e, "x", List.of("http://x/A"), List.of());
            } catch (Exception ignored) {
                // cancelled
            }
        });
        t.start();
        for (int i = 0; i < 100 && log.stream().noneMatch(l -> l.startsWith("started")); i++) {
            Thread.sleep(50);
        }
        long child = Long.parseLong(log.stream().filter(l -> l.startsWith("started")).findFirst().orElseThrow().split(" ")[1]);
        en.cancel();
        t.join(TimeUnit.SECONDS.toMillis(5));
        assertFalse(t.isAlive(), "run returns after cancel");
        Thread.sleep(500);
        assertFalse(ProcessHandle.of(child).map(ProcessHandle::isAlive).orElse(false), "child process stopped");
    }

    @Test
    void wrongFolderIsReported() {
        FormodEngine.Settings s = new FormodEngine.Settings();
        s.home = Paths.get("/nonexistent");
        IOException ex = assertThrows(IOException.class, () -> new FormodEngine(s, log::add)
                .run(new OntologyExport(OntologyExportTest.load("SubClassOf(:A :B)")), "x", List.of("http://x/A"), List.of()));
        assertTrue(ex.getMessage().contains("run.py not found"));
    }

    /** The kept ForMod process: reused for the same ontology, restarted after an edit, released on request. */
    @Test
    void keptProcessIsReusedRestartedAndReleased() throws Exception {
        OWLOntology o = OWLManager.createOWLOntologyManager().loadOntologyFromOntologyDocument(
                HOME.resolve("workspace/test/test.owl").toFile());
        String name = FormodEngine.cacheName("test", "it-kept-" + System.nanoTime());
        List<String> sig = List.of("1", "2", "3", "5");
        FormodEngine.Result first = engine(false, false).run(new OntologyExport(o), name, sig, List.of("01"));
        assertEquals("ok", first.status, String.join("\n", log));
        assertTrue(FormodEngine.loaded().contains(name));
        log.clear();
        FormodEngine.Result again = engine(false, false).run(new OntologyExport(o), name, sig, List.of("01"));
        assertEquals(first.modules.get(0).lines, again.modules.get(0).lines);
        assertFalse(again.initialised);
        assertTrue(log.stream().noneMatch(l -> l.contains("cache loaded and kept")), String.join("\n", log));
        assertTrue(log.stream().anyMatch(l -> l.contains("cache kept loaded")));
        OWLDataFactory df = o.getOWLOntologyManager().getOWLDataFactory();
        o.getOWLOntologyManager().applyChange(new AddAxiom(o, df.getOWLSubClassOfAxiom(
                df.getOWLClass(org.semanticweb.owlapi.model.IRI.create("1")), df.getOWLClass(org.semanticweb.owlapi.model.IRI.create("5")))));
        log.clear();
        FormodEngine.Result edited = engine(false, false).run(new OntologyExport(o), name, List.of("1", "5"), List.of("01"));
        assertTrue(edited.initialised);
        assertTrue(log.stream().anyMatch(l -> l.contains("cache loaded and kept")), String.join("\n", log));
        assertEquals(6, edited.modules.get(0).lines.size());
        FormodEngine.releaseAll();
        assertEquals("", FormodEngine.loaded());
        long serving = ProcessHandle.allProcesses().filter(p -> p.info().commandLine().orElse("").contains("serve")
                && p.info().commandLine().orElse("").contains(name)).count();
        assertEquals(0, serving);
    }
}
