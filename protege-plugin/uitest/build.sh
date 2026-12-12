#!/bin/sh
# Builds the test-only driver bundle formod-uitest.jar (not part of the plugin) into $1.
set -e
D=$(cd "$(dirname "$0")" && pwd); OUT=${1:-$D/../target}; M=$HOME/.m2/repository; W=$(mktemp -d)
CP=$(ls $M/edu/stanford/protege/protege-editor-core/5.6.6/*.jar $M/edu/stanford/protege/protege-editor-owl/5.6.6/*.jar \
     $M/net/sourceforge/owlapi/owlapi-distribution/4.5.29/*.jar | grep -v sources | tr '\n' ':')
CP=$CP$(find $M/org/osgi $M/org/apache/felix -name "*.jar" 2>/dev/null | tr '\n' ':')
javac --release 11 -nowarn -cp "$CP" -d $W $D/org/formod/uitest/Driver.java && rm -f $W/org/formod/uitest/MemoryPreferencesFactory*.class
cat > $W/MANIFEST.MF <<MF
Bundle-ManifestVersion: 2
Bundle-SymbolicName: formod-uitest
Bundle-Version: 1.0.0
Bundle-Activator: org.formod.uitest.Driver
Import-Package: org.osgi.framework,org.protege.editor.core,org.protege.editor.core.editorkit,org.protege.editor.core.ui.workspace,org.protege.editor.owl,org.protege.editor.owl.model,org.semanticweb.owlapi.apibinding,org.semanticweb.owlapi.io,org.semanticweb.owlapi.model,javax.swing,javax.imageio
MF
jar cfm $OUT/formod-uitest.jar $W/MANIFEST.MF -C $W org
rm -rf $W
# memory-only preferences for the JVM class path (keeps the real Protégé preferences untouched)
W=$(mktemp -d); javac --release 11 -nowarn -d $W $D/org/formod/uitest/MemoryPreferencesFactory.java
jar cf $OUT/memory-prefs.jar -C $W org; rm -rf $W
