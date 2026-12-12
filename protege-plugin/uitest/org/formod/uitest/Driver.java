package org.formod.uitest;

import java.awt.Component;
import java.awt.Container;
import java.awt.Window;
import java.io.File;
import java.io.PrintWriter;
import java.lang.reflect.Field;
import java.lang.reflect.Method;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Paths;
import java.util.List;
import java.util.concurrent.atomic.AtomicReference;

import javax.imageio.ImageIO;
import javax.swing.AbstractButton;
import javax.swing.DefaultListModel;
import javax.swing.JDialog;
import javax.swing.JLabel;
import javax.swing.JList;
import javax.swing.JOptionPane;
import javax.swing.JSpinner;
import javax.swing.JTextArea;
import javax.swing.JTextField;
import javax.swing.SwingUtilities;

import org.osgi.framework.BundleActivator;
import org.osgi.framework.BundleContext;
import org.protege.editor.core.ProtegeManager;
import org.protege.editor.core.editorkit.EditorKit;
import org.protege.editor.owl.OWLEditorKit;
import org.protege.editor.owl.model.OWLModelManager;
import org.protege.editor.core.ui.workspace.Workspace;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.io.StringDocumentSource;
import org.semanticweb.owlapi.model.AddAxiom;
import org.semanticweb.owlapi.model.OWLAxiom;
import org.semanticweb.owlapi.model.OWLOntology;

/**
 * Test-only bundle (not part of the plugin): drives the ForMod view inside a running Protégé from a
 * script (-Dformod.uitest.script=file) and writes what the view shows to -Dformod.uitest.out.
 */
public class Driver implements BundleActivator {

    private PrintWriter out;
    private OWLEditorKit kit;
    private Object view;

    @Override
    public void start(BundleContext context) {
        String script = System.getProperty("formod.uitest.script");
        if (script == null) {
            return;
        }
        Thread t = new Thread(() -> {
            try (PrintWriter w = new PrintWriter(Files.newBufferedWriter(Paths.get(System.getProperty("formod.uitest.out")),
                    StandardCharsets.UTF_8), true)) {
                out = w;
                try {
                    run(Files.readAllLines(Paths.get(script)));
                } catch (Throwable e) {
                    w.println("DRIVER-ERROR " + e);
                    e.printStackTrace(w);
                }
                w.println("END");
            } catch (Exception e) {
                e.printStackTrace();
            }
            if (!Boolean.getBoolean("formod.uitest.keep")) {
                Runtime.getRuntime().halt(0);
            }
        }, "formod-uitest");
        t.setDaemon(true);
        t.start();
    }

    @Override
    public void stop(BundleContext context) {
    }

    private void run(List<String> lines) throws Exception {
        for (int i = 0; i < 600; i++) {  // Protégé is ready once a workspace frame shows
            boolean ready = false;
            for (Window w : Window.getWindows()) {
                ready |= w.isShowing() && w.getClass().getName().contains("WorkspaceFrame");
                if (w.isShowing() && w instanceof JDialog && "Automatic Update".equals(((JDialog) w).getTitle())) {
                    out.println("DIALOG Automatic Update");
                    SwingUtilities.invokeLater(w::dispose);
                }
            }
            if (ready) {
                break;
            }
            Thread.sleep(500);
        }
        for (int i = 0; i < 2400 && kit == null; i++) {
            for (EditorKit k : ProtegeManager.getInstance().getEditorKitManager().getEditorKits()) {
                if (k instanceof OWLEditorKit && ((OWLEditorKit) k).getModelManager().getActiveOntology() != null
                        && ((OWLEditorKit) k).getWorkspace() != null && ((OWLEditorKit) k).getWorkspace().isShowing()) {
                    kit = (OWLEditorKit) k;
                }
            }
            if (kit == null && i % 20 == 19) {
                dialogs();  // e.g. the plugin update dialog can hold back the workspace of a large ontology
            }
            Thread.sleep(500);
        }
        if (kit == null) {
            throw new IllegalStateException("no workspace");
        }
        Thread.sleep(3000);
        out.println("ONTOLOGY " + kit.getModelManager().getActiveOntology().getOntologyID() + " axioms="
                + kit.getModelManager().getActiveOntology().getAxiomCount());
        edt(() -> kit.getOWLWorkspace().showResultsView("formod-protege-plugin.FormodViewComponent", true,
                Workspace.BOTTOM_RESULTS_VIEW));
        for (int i = 0; i < 40 && view == null; i++) {
            Thread.sleep(250);
            edt(() -> view = find(kit.getOWLWorkspace()));
            if (view == null) {
                for (Window w : Window.getWindows()) {
                    Object v = find(w);
                    view = view == null ? v : view;
                }
            }
        }
        if (view == null) {
            throw new IllegalStateException("ForMod view not found");
        }
        out.println("VIEW " + view.getClass().getName());
        for (String line : lines) {
            if (line.isBlank() || line.startsWith("#")) {
                continue;
            }
            String[] p = line.trim().split("\\s+", 2);
            String arg = p.length > 1 ? p[1] : "";
            out.println("> " + line);
            switch (p[0]) {
                case "text":  // text <field> <value>
                    String[] fv = arg.split("\\s+", 2);
                    edt(() -> ((JTextField) field(fv[0])).setText(fv.length > 1 ? fv[1] : ""));
                    break;
                case "sigfile":  // names of a signature file (line 1 concepts, line 2 roles) into the view
                    List<String> sl = Files.readAllLines(Paths.get(arg));
                    String all = String.join(" ", sl.subList(0, Math.min(2, sl.size())));
                    edt(() -> ((JTextField) field("names")).setText(all.trim()));
                    SwingUtilities.invokeLater(() -> ((JTextField) field("names")).postActionEvent());
                    break;
                case "procs":  // processes started below Protégé that are still alive
                    out.println("PROCS " + ProcessHandle.current().descendants().filter(ProcessHandle::isAlive)
                            .map(h -> h.info().command().orElse("?")).collect(java.util.stream.Collectors.toList()));
                    break;
                case "clear":
                    edt(() -> {
                        ((DefaultListModel<?>) field("concepts")).clear();
                        ((DefaultListModel<?>) field("roles")).clear();
                    });
                    break;
                case "enter":  // press Enter in a text field
                    SwingUtilities.invokeLater(() -> ((JTextField) field(arg)).postActionEvent());
                    break;
                case "click":
                    click(arg);
                    break;
                case "check":  // check elPlus true
                    String[] cv = arg.split("\\s+");
                    edt(() -> ((AbstractButton) field(cv[0])).setSelected(Boolean.parseBoolean(cv[1])));
                    break;
                case "timeout":
                    edt(() -> ((JSpinner) field("timeout")).setValue(Integer.parseInt(arg)));
                    break;
                case "compute":  // click and wait until finished
                    long t0 = System.nanoTime();
                    click("run");
                    Thread.sleep(500);
                    waitIdle(Integer.parseInt(arg.isEmpty() ? "1800" : arg));
                    out.printf("WALL %.2f s%n", (System.nanoTime() - t0) / 1e9);
                    break;
                case "cancelafter":
                    click("run");
                    Thread.sleep((long) (Double.parseDouble(arg) * 1000));
                    long c0 = System.nanoTime();
                    click("cancel");
                    waitIdle(60);
                    out.printf("CANCELLED after %.2f s%n", (System.nanoTime() - c0) / 1e9);
                    break;
                case "state":
                    dump(false);
                    break;
                case "dump":
                    dump(true);
                    break;
                case "addaxiom":  // functional syntax with full IRIs
                    OWLModelManager mm = kit.getModelManager();
                    OWLOntology parsed = OWLManager.createOWLOntologyManager().loadOntologyFromOntologyDocument(
                            new StringDocumentSource("Ontology(\n" + arg + "\n)"));
                    for (OWLAxiom ax : parsed.getAxioms()) {
                        edt(() -> mm.applyChange(new AddAxiom(mm.getActiveOntology(), ax)));
                    }
                    break;
                case "moduleaxioms":  // what "Create ontology" would add, without the file dialog
                    edt(() -> {
                        try {
                            Object m = ((JList<?>) field("moduleList")).getSelectedValue();
                            Method ma = view.getClass().getDeclaredMethod("moduleAxioms", m.getClass());
                            ma.setAccessible(true);
                            List<?> axs = (List<?>) ma.invoke(view, m);
                            out.println("MODULE-AXIOMS " + axs.size());
                            axs.forEach(a -> out.println("  " + a));
                        } catch (Exception e) {
                            out.println("MODULE-AXIOMS-ERROR " + e);
                        }
                    });
                    break;
                case "select":
                    edt(() -> ((JList<?>) field("moduleList")).setSelectedIndex(Integer.parseInt(arg)));
                    break;
                case "shot":  // the window painted by Swing (screen capture is black under WSLg)
                    edt(() -> SwingUtilities.getWindowAncestor((Component) view).setSize(1500, 1000));
                    Thread.sleep(1500);
                    edt(() -> {
                        Window w = SwingUtilities.getWindowAncestor((Component) view);
                        java.awt.image.BufferedImage img = new java.awt.image.BufferedImage(w.getWidth(), w.getHeight(),
                                java.awt.image.BufferedImage.TYPE_INT_RGB);
                        java.awt.Graphics2D g = img.createGraphics();
                        w.printAll(g);
                        g.dispose();
                        try {
                            ImageIO.write(img, "png", new File(arg));
                        } catch (java.io.IOException e) {
                            out.println("SHOT-ERROR " + e);
                        }
                    });
                    break;
                case "sleep":
                    Thread.sleep((long) (Double.parseDouble(arg) * 1000));
                    break;
                default:
                    out.println("UNKNOWN " + line);
            }
            dialogs();
        }
    }

    private void waitIdle(int seconds) throws Exception {
        for (int i = 0; i < seconds * 4; i++) {
            AtomicReference<Boolean> idle = new AtomicReference<>();
            dialogs();
            SwingUtilities.invokeAndWait(() -> idle.set(((AbstractButton) field("run")).isEnabled()));
            if (idle.get()) {
                return;
            }
            Thread.sleep(250);
        }
        out.println("TIMEOUT waiting for the run");
    }

    /** Records and closes message dialogs (they are modal, so never wait on the EDT while one is open). */
    private void dialogs() throws Exception {
        Thread.sleep(300);
        for (Window w : Window.getWindows()) {
            if (w instanceof JDialog && w.isShowing()) {
                JOptionPane op = findPane(w);
                out.println("DIALOG " + ((JDialog) w).getTitle() + ": " + (op == null ? "?" : String.valueOf(op.getMessage())));
                SwingUtilities.invokeLater(w::dispose);
            }
        }
    }

    private static JOptionPane findPane(Container c) {
        for (Component x : c.getComponents()) {
            if (x instanceof JOptionPane) {
                return (JOptionPane) x;
            }
            if (x instanceof Container) {
                JOptionPane p = findPane((Container) x);
                if (p != null) {
                    return p;
                }
            }
        }
        return null;
    }

    private void dump(boolean modules) throws Exception {
        edt(() -> {
            out.println("STATUS " + ((JLabel) field("status")).getText());
            out.println("ELPLUS " + ((AbstractButton) field("elPlus")).isSelected() + " PREPROCESS "
                    + ((AbstractButton) field("preprocess")).isSelected());
            DefaultListModel<?> c = (DefaultListModel<?>) field("concepts"), r = (DefaultListModel<?>) field("roles");
            out.println("SIGNATURE concepts=" + c + " roles=" + r);
        });
        if (!modules) {
            return;
        }
        JList<?> list = (JList<?>) field("moduleList");
        int n = list.getModel().getSize();
        for (int i = 0; i < n; i++) {
            int k = i;
            edt(() -> list.setSelectedIndex(k));
            edt(() -> {
                Object m = list.getModel().getElementAt(k);
                try {
                    out.println("MODULE " + m.getClass().getField("title").get(m) + " size="
                            + ((List<?>) m.getClass().getField("lines").get(m)).size());
                } catch (Exception e) {
                    out.println("MODULE ? " + e);
                }
                DefaultListModel<?> ax = (DefaultListModel<?>) field("axioms");
                for (int j = 0; j < ax.size(); j++) {
                    out.println("  " + ax.get(j));
                }
            });
        }
        edt(() -> out.println("LOG-BEGIN\n" + ((JTextArea) field("log")).getText() + "LOG-END"));
    }

    private void click(String f) throws Exception {
        SwingUtilities.invokeLater(() -> ((AbstractButton) field(f)).doClick());
        Thread.sleep(200);
    }

    private Object field(String name) {
        try {
            Field f = view.getClass().getDeclaredField(name);
            f.setAccessible(true);
            return f.get(view);
        } catch (ReflectiveOperationException e) {
            throw new IllegalStateException(e);
        }
    }

    private static Object find(Component c) {
        if (c.getClass().getName().equals("org.formod.protege.FormodView")) {
            return c;
        }
        if (c instanceof Container) {
            for (Component x : ((Container) c).getComponents()) {
                Object v = find(x);
                if (v != null) {
                    return v;
                }
            }
        }
        return null;
    }

    private static void edt(Runnable r) throws Exception {
        SwingUtilities.invokeAndWait(r);
    }
}
