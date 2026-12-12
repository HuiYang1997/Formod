package org.formod.uitest;

import java.util.HashMap;
import java.util.Map;
import java.util.prefs.AbstractPreferences;
import java.util.prefs.Preferences;
import java.util.prefs.PreferencesFactory;

/**
 * Test-only: preferences kept in memory, so a Protégé under test never touches the real ones (on Windows they
 * are in the registry). Use -Djava.util.prefs.PreferencesFactory=org.formod.uitest.MemoryPreferencesFactory
 * with this class on the JVM class path.
 */
public class MemoryPreferencesFactory implements PreferencesFactory {
    private static final Preferences USER = new Node(null, ""), SYSTEM = new Node(null, "");

    @Override
    public Preferences userRoot() {
        return USER;
    }

    @Override
    public Preferences systemRoot() {
        return SYSTEM;
    }

    static final class Node extends AbstractPreferences {
        private final Map<String, String> values = new HashMap<>();
        private final Map<String, Node> children = new HashMap<>();

        Node(Node parent, String name) {
            super(parent, name);
        }

        @Override protected void putSpi(String k, String v) { values.put(k, v); }
        @Override protected String getSpi(String k) { return values.get(k); }
        @Override protected void removeSpi(String k) { values.remove(k); }
        @Override protected void removeNodeSpi() {
            ((Node) parent()).children.remove(name());
        }
        @Override protected String[] keysSpi() { return values.keySet().toArray(new String[0]); }
        @Override protected String[] childrenNamesSpi() { return children.keySet().toArray(new String[0]); }
        @Override protected AbstractPreferences childSpi(String n) { return children.computeIfAbsent(n, x -> new Node(this, x)); }
        @Override protected void syncSpi() { }
        @Override protected void flushSpi() { }
    }
}
