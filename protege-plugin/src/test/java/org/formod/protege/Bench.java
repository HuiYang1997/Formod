package org.formod.protege;

import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.List;

import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.OWLOntology;

/** Timing outside Protégé: java Bench <ontology> <ForMod folder> [el+|el] [pre|nopre] [signature files...]. */
public final class Bench {
    public static void main(String[] a) throws Exception {
        long t = System.nanoTime();
        OWLOntology o = OWLManager.createOWLOntologyManager().loadOntologyFromOntologyDocument(Paths.get(a[0]).toFile());
        System.out.printf("load (OWL API): %.2f s, %d axioms%n", (System.nanoTime() - t) / 1e9, o.getAxiomCount());
        t = System.nanoTime();
        OntologyExport e = new OntologyExport(o);
        System.out.printf("export: %.2f s, %d axioms, %d MB, skipped %s%n", (System.nanoTime() - t) / 1e9, e.axiomCount,
                e.text.length() >> 20, e.skipped);
        t = System.nanoTime();
        OntologyExport e2 = new OntologyExport(o);
        System.out.printf("export again: %.2f s, same=%b%n", (System.nanoTime() - t) / 1e9, e.text.equals(e2.text));
        Runtime rt = Runtime.getRuntime();
        System.out.printf("heap used: %d MB%n", (rt.totalMemory() - rt.freeMemory()) >> 20);
        if (a.length < 3) {
            return;
        }
        FormodEngine.Settings s = new FormodEngine.Settings();
        s.home = Paths.get(a[1]);
        s.elPlus = a[2].equals("el+");
        s.preprocess = a[3].equals("pre");
        String name = FormodEngine.cacheName(a[0], "bench " + a[0]);
        for (int i = 4; i < a.length; i++) {
            List<String> lines = Files.readAllLines(Path.of(a[i]));
            List<String> c = names(lines, 0), r = names(lines, 1);
            t = System.nanoTime();
            FormodEngine.Result res = new FormodEngine(s, l -> {
                if (l.startsWith("[plugin]") || l.contains("loading done") || l.startsWith("all done")) {
                    System.out.println("   " + l);
                }
            }).run(e, name, c, r);
            System.out.printf("signature %s: %.2f s, status %s, module %d, init %b%n", a[i], (System.nanoTime() - t) / 1e9,
                    res.status, res.modules.isEmpty() ? -1 : res.modules.get(0).lines.size(), res.initialised);
        }
    }

    static List<String> names(List<String> lines, int k) {
        List<String> out = new ArrayList<>();
        if (lines.size() > k) {
            for (String n : lines.get(k).trim().split("\\s+")) {
                if (!n.isEmpty()) {
                    out.add(n.replaceAll("^<(.*)>$", "$1"));
                }
            }
        }
        return out;
    }
}
