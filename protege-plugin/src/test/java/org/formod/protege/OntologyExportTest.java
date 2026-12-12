package org.formod.protege;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.List;

import org.junit.jupiter.api.Test;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.io.StringDocumentSource;
import org.semanticweb.owlapi.model.OWLAxiom;
import org.semanticweb.owlapi.model.OWLOntology;

class OntologyExportTest {

    static OWLOntology load(String body) throws Exception {
        return OWLManager.createOWLOntologyManager().loadOntologyFromOntologyDocument(new StringDocumentSource(
                "Prefix(:=<http://x/>)\nPrefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\nOntology(<http://x/o>\n" + body + "\n)"));
    }

    static final String BODY = String.join("\n",
            "Declaration(Class(:Z))",
            "SubClassOf(Annotation(rdfs:comment \"a\nb\") :A :B)",
            "SubClassOf(:A :B)",
            "SubClassOf(:B ObjectIntersectionOf(:C ObjectSomeValuesFrom(:r :D)))",
            "EquivalentClasses(:E ObjectSomeValuesFrom(:r :A))",
            "SubObjectPropertyOf(ObjectPropertyChain(:r :s) :t)",
            "DisjointClasses(:A :D)",
            "ObjectPropertyDomain(:r :A)",
            "AnnotationAssertion(rdfs:label :A \"x\ny\")");

    @Test
    void exportsReadableAxiomsWithFullIrisInFixedOrder() throws Exception {
        OntologyExport e = new OntologyExport(load(BODY));
        List<String> lines = List.of(e.text.split("\n"));
        assertTrue(lines.contains("Declaration(Class(<http://x/Z>))"));
        assertTrue(lines.contains("SubClassOf(<http://x/A> <http://x/B>)"));
        assertTrue(lines.contains("SubObjectPropertyOf(ObjectPropertyChain(<http://x/r> <http://x/s>) <http://x/t>)"));
        assertTrue(lines.contains("SubClassOf(<http://x/B> ObjectIntersectionOf(<http://x/C> ObjectSomeValuesFrom(<http://x/r> <http://x/D>)))"));
        assertEquals(4, e.axiomCount, "annotated duplicate is one line, other types left out");
        assertEquals(1, (int) e.skipped.get("DisjointClasses"));
        assertEquals(1, (int) e.skipped.get("ObjectPropertyDomain"));
        assertTrue(e.roleAxioms);
        assertFalse(e.text.contains("comment") || e.text.contains("label") || e.text.contains("x\ny"));
        assertEquals(e.text, new OntologyExport(load(BODY)).text, "same ontology, same bytes");
        String plain = BODY.replace("\"a\nb\"", "\"ab\"").replace("\"x\ny\"", "\"xy\"");
        List<String> rev = new java.util.ArrayList<>(List.of(plain.split("\n")));
        java.util.Collections.reverse(rev);
        assertEquals(new OntologyExport(load(plain)).text, new OntologyExport(load(String.join("\n", rev))).text,
                "order of the source does not matter");
    }

    @Test
    void mapsModuleLinesBackToAxioms() throws Exception {
        OntologyExport e = new OntologyExport(load(BODY));
        OWLAxiom ax = e.axiom("SubClassOf(<http://x/A>   <http://x/B>)");
        assertNotNull(ax);
        assertEquals("SubClassOf", ax.getAxiomType().getName());
        assertNotNull(e.axiom("EquivalentClasses(<http://x/E> ObjectSomeValuesFrom(<http://x/r> <http://x/A>))"));
        assertNull(e.axiom("SubClassOf(<http://x/A> <http://x/C>)"));
    }

    @Test
    void cacheNamesAreSafeAndDistinct() {
        String a = FormodEngine.cacheName("http://x/onto.owl", "http://x/onto.owl file:/a/onto.owl");
        String b = FormodEngine.cacheName("http://x/onto.owl", "http://x/onto.owl file:/b/onto.owl");
        assertTrue(a.matches("onto_[0-9a-f]{10}"), a);
        assertFalse(a.equals(b));
        assertTrue(FormodEngine.cacheName("urn:x:..", "1").matches("[\\w][\\w.-]*"));
        assertTrue(FormodEngine.cacheName("file:/C:/My Docs/pizza ont.owl", "2").startsWith("pizza_ont_"));
        assertTrue(FormodEngine.cacheName("http://x/", "3").matches("[\\w][\\w.-]*"));
    }

    @Test
    void readsCsvWithQuotes() {
        List<List<String>> rows = FormodEngine.Csv.parse("a,b,message\r\n0,ok,\"x, \"\"y\"\"\nz\"\r\n");
        assertEquals(List.of("0", "ok", "x, \"y\"\nz"), rows.get(1));
    }
}
