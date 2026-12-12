package org.formod.protege;

import java.io.StringWriter;
import java.util.HashMap;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;

import org.semanticweb.owlapi.formats.FunctionalSyntaxDocumentFormat;
import org.semanticweb.owlapi.functional.renderer.FunctionalSyntaxObjectRenderer;
import org.semanticweb.owlapi.model.AxiomType;
import org.semanticweb.owlapi.model.OWLAxiom;
import org.semanticweb.owlapi.model.OWLDataFactory;
import org.semanticweb.owlapi.model.OWLEntity;
import org.semanticweb.owlapi.model.OWLObject;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.util.DefaultPrefixManager;

/**
 * The input file of ForMod for an ontology open in Protégé: the axioms of its imports closure that
 * ForMod reads (EL/EL+ axiom types, without annotations), one per line with full IRIs, in sorted order,
 * so that the same ontology always gives the same bytes (run.py then keeps its cache). Remembers
 * which axiom gave which line, to map the module lines that ForMod returns back to axioms.
 */
public final class OntologyExport {

    static final String PREFIXES = "Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n"
            + "Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)\n"
            + "Prefix(xml:=<http://www.w3.org/XML/1998/namespace>)\n"
            + "Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n"
            + "Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\n";

    /** Axiom types ForMod reads; the others it would ignore anyway. */
    static final Set<AxiomType<?>> TYPES = Set.of(AxiomType.SUBCLASS_OF, AxiomType.EQUIVALENT_CLASSES,
            AxiomType.SUB_OBJECT_PROPERTY, AxiomType.SUB_PROPERTY_CHAIN_OF,
            AxiomType.TRANSITIVE_OBJECT_PROPERTY, AxiomType.EQUIVALENT_OBJECT_PROPERTIES);

    // Unsupported expressions can occur inside an otherwise supported axiom type.
    private static final java.util.regex.Pattern OUTSIDE_EL = java.util.regex.Pattern.compile(
            "[ (](?:Data\\w+|Object(?:UnionOf|ComplementOf|AllValuesFrom|OneOf|HasValue|HasSelf|InverseOf|"
            + "(?:Min|Max|Exact)Cardinality))\\(");

    private final StringWriter buffer = new StringWriter();
    private final FunctionalSyntaxObjectRenderer renderer;
    private final Map<String, OWLAxiom> index = new HashMap<>();
    /** Number of logical axioms not passed to ForMod, per type. */
    final Map<String, Integer> skipped = new TreeMap<>();
    final String text;
    final int axiomCount;
    final boolean roleAxioms;

    // Copy the collections on the model thread. OWL entities and axioms are immutable.
    static final class Part {
        final java.util.List<OWLEntity> signature;
        final java.util.List<OWLAxiom> logical;

        Part(OWLOntology o) {
            signature = new java.util.ArrayList<>(o.getSignature());
            logical = new java.util.ArrayList<>(o.getLogicalAxioms());
        }
    }

    static java.util.List<Part> snapshot(OWLOntology root) {
        java.util.List<Part> parts = new java.util.ArrayList<>();
        root.getImportsClosure().forEach(o -> parts.add(new Part(o)));
        return parts;
    }

    public OntologyExport(OWLOntology root) {
        this(root, snapshot(root));
    }

    OntologyExport(OWLOntology root, java.util.List<Part> parts) {
        renderer = new FunctionalSyntaxObjectRenderer(root, new FunctionalSyntaxDocumentFormat(), buffer);
        DefaultPrefixManager none = new DefaultPrefixManager();
        none.clear();  // full IRIs everywhere: names in the file, the signature and the results agree
        renderer.setPrefixManager(none);
        OWLDataFactory df = root.getOWLOntologyManager().getOWLDataFactory();
        TreeSet<String> declarations = new TreeSet<>(), axioms = new TreeSet<>();
        boolean roles = false;
        for (Part part : parts) {
            for (OWLEntity e : part.signature) {
                if ((e.isOWLClass() || e.isOWLObjectProperty()) && !e.isBuiltIn()) {
                    declarations.add(render(df.getOWLDeclarationAxiom(e)));
                }
            }
            for (OWLAxiom ax : part.logical) {
                String line = TYPES.contains(ax.getAxiomType()) ? render(ax.getAxiomWithoutAnnotations()) : null;
                if (line == null || OUTSIDE_EL.matcher(line).find() || line.indexOf('\n') >= 0 || line.indexOf('\r') >= 0) {
                    skipped.merge(ax.getAxiomType().getName(), 1, Integer::sum);
                    continue;
                }
                roles |= !ax.isOfType(AxiomType.SUBCLASS_OF, AxiomType.EQUIVALENT_CLASSES);
                // The CLI's normal-form checks and built-in IDs use these spellings.
                if (line.contains("<http://www.w3.org/2002/07/owl#")) {
                    for (String builtIn : java.util.List.of("Thing", "Nothing", "topObjectProperty", "bottomObjectProperty")) {
                        line = line.replace("<http://www.w3.org/2002/07/owl#" + builtIn + ">", "owl:" + builtIn);
                    }
                }
                axioms.add(line);
                index.putIfAbsent(normalize(line), ax);
            }
        }
        StringBuilder sb = new StringBuilder(PREFIXES).append("\nOntology(\n");
        declarations.forEach(d -> sb.append(d).append('\n'));
        axioms.forEach(a -> sb.append(a).append('\n'));
        text = sb.append(")\n").toString();
        axiomCount = axioms.size();
        roleAxioms = roles;
    }

    String render(OWLObject object) {
        buffer.getBuffer().setLength(0);
        object.accept(renderer);
        return buffer.toString().trim();
    }

    static String normalize(String line) {
        return line.trim().replaceAll("\\s+", " ");
    }

    /** The axiom of the ontology that gave this line of a module, or null. */
    public OWLAxiom axiom(String line) {
        return index.get(normalize(line));
    }
}
