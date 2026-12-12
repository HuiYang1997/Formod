package org.formod.protege;

import java.io.BufferedReader;
import java.io.IOException;
import java.io.InputStreamReader;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.security.MessageDigest;
import java.security.NoSuchAlgorithmException;
import java.text.SimpleDateFormat;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.Date;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.concurrent.TimeUnit;
import java.util.function.Consumer;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import java.util.stream.Collectors;

/**
 * Runs ForMod's run.py for one signature: exports the ontology to a fixed file, runs
 * {@code run.py init} only when that file (or the mode) changed since the last init, then
 * {@code run.py <file> <signature> --name <name> --out <dir>}, and reads the results.
 * No GUI code: the view and the tests use it alike.
 */
public final class FormodEngine {

    /** Settings of one run. */
    public static final class Settings {
        public Path home;               // folder with run.py
        public String python = "python3";
        public boolean elPlus, preprocess;
        public double timeoutS = 60;
        /** Keep the ontology's cache loaded in a ForMod process between queries ({@code run.py serve}). */
        public boolean keepLoaded = true;
    }

    /** One computed module: a title and its axiom lines as ForMod wrote them. */
    public static final class Module {
        public final String title;
        public final List<String> lines;

        Module(String title, List<String> lines) {
            this.title = title;
            this.lines = lines;
        }
    }

    /** What a run gives back. */
    public static final class Result {
        public String status = "error", satStep = "", message = "", timeS = "";
        public Path outDir;
        public boolean initialised;     // run.py init was run (first use or the ontology changed)
        public final List<Module> modules = new ArrayList<>();  // the ForMod module first, then the minimal ones
        /** Groups of equivalent names merged by preprocessing, as "kept = merged, …" (only with preprocessing). */
        public final List<String> merged = new ArrayList<>();
        /** Preprocessed axiom line -> the source axioms it was made from (only with preprocessing). */
        public final Map<String, List<String>> changed = new LinkedHashMap<>();
    }

    // One kept process across all views and folders. Reserve it before preparing or loading a cache.
    private static final java.util.concurrent.Semaphore SLOT = new java.util.concurrent.Semaphore(1);

    /** A {@code run.py serve} process holding one ontology's cache in memory. */
    private static final class Server {
        final Process process;
        final String key, name;
        final java.io.Writer in;
        final BufferedReader out;
        volatile String memory = "";

        Server(Process process, String key, String name) {
            this.process = process;
            this.key = key;
            this.name = name;
            in = new java.io.OutputStreamWriter(process.getOutputStream(), StandardCharsets.UTF_8);
            out = new BufferedReader(new InputStreamReader(process.getInputStream(), StandardCharsets.UTF_8));
        }

        void stop() {
            try {
                in.close();  // run.py and ForMod.py end at the end of their input
            } catch (IOException ignored) {
                // already gone
            }
            try {
                if (!process.waitFor(5, TimeUnit.SECONDS)) {
                    process.descendants().forEach(ProcessHandle::destroyForcibly);
                    process.destroyForcibly();
                    process.waitFor(5, TimeUnit.SECONDS);  // its lock on the worker file ends only with it
                }
            } catch (InterruptedException e) {
                process.descendants().forEach(ProcessHandle::destroyForcibly);
                process.destroyForcibly();
                Thread.currentThread().interrupt();
            }
        }
    }

    private static final Map<String, Server> SERVERS = new java.util.concurrent.ConcurrentHashMap<>();

    // SLOT allows just one worker. Track it even during init and before serve reports READY.
    private static Process worker;
    private static boolean shuttingDown;

    static {
        Runtime.getRuntime().addShutdownHook(new Thread(FormodEngine::shutdown, "formod-release"));
    }

    private static synchronized Process startWorker(ProcessBuilder pb) throws IOException {
        if (shuttingDown) {
            throw new IOException("Protégé is shutting down");
        }
        worker = pb.start();
        return worker;
    }

    private static synchronized void shutdown() {
        shuttingDown = true;
        stopServers();
        if (worker != null && worker.isAlive()) {
            worker.descendants().forEach(ProcessHandle::destroyForcibly);
            worker.destroyForcibly();
        }
    }

    /** Ends every ForMod process that keeps a cache loaded; the next query loads its cache again. */
    public static void releaseAll() {
        SLOT.acquireUninterruptibly();  // off the EDT, after any other view's query
        try {
            stopServers();
        } finally {
            SLOT.release();
        }
    }

    private static void stopServers() {
        for (String name : new ArrayList<>(SERVERS.keySet())) {
            release(name);
        }
    }

    private static void release(String name) {
        Server s = SERVERS.remove(name);
        if (s != null) {
            s.stop();
        }
    }

    /** Caches kept in memory, e.g. "galen7_ab12 (243 MB)"; empty if none. */
    public static String loaded() {
        return SERVERS.values().stream().filter(s -> s.process.isAlive())
                .map(s -> s.name + (s.memory.isEmpty() ? "" : " (" + s.memory + " MB)")).collect(Collectors.joining(", "));
    }
    private final Settings settings;
    private final Consumer<String> log;
    private final String workerToken = java.util.UUID.randomUUID().toString();
    private static final boolean PROCESS_GROUP = Files.isExecutable(Path.of("/usr/bin/setsid"))
            && Files.isExecutable(Path.of("/bin/kill"));
    private volatile Process process;
    private volatile boolean cancelled;
    private final java.util.Set<ProcessHandle> seen = java.util.concurrent.ConcurrentHashMap.newKeySet();

    public FormodEngine(Settings settings, Consumer<String> log) {
        this.settings = settings;
        this.log = log;
    }

    /**
     * The name under which run.py keeps the cache of an ontology: the last part of {@code label}
     * (ontology IRI or file) and a hash of {@code id}, which must tell ontologies apart.
     */
    public static String cacheName(String label, String id) {
        String base = label.replaceAll("[#/]+$", "");
        base = base.substring(Math.max(base.lastIndexOf('/'), base.lastIndexOf('#')) + 1)
                .replaceAll("\\.(owl|ofn|rdf|ttl|xml|owx|omn|obo)$", "").replaceAll("[^\\w.-]", "_");
        if (base.isEmpty() || !Character.isLetterOrDigit(base.charAt(0))) {
            base = "ontology_" + base;
        }
        return (base.length() > 40 ? base.substring(0, 40) : base) + "_"
                + sha1(id.getBytes(StandardCharsets.UTF_8)).substring(0, 10);
    }

    /**
     * Runs ForMod on {@code export} for the signature; {@code name} from {@link #cacheName}.
     * Concept and role names are full IRIs.
     */
    public Result run(OntologyExport export, String name, Collection<String> concepts, Collection<String> roles)
            throws IOException, InterruptedException {
        Path home = settings.home.toAbsolutePath().normalize();
        if (!Files.isRegularFile(home.resolve("run.py"))) {
            throw new IOException("run.py not found in " + home + " (set the ForMod folder)");
        }
        if (concepts.isEmpty() && roles.isEmpty()) {
            throw new IllegalArgumentException("the signature is empty");
        }
        // The current ForMod reader counts '(' inside IRIs and even strips Annotation(...) there.
        Matcher unsafe = Pattern.compile("<[^>\\n]*+>").matcher(export.text);
        while (unsafe.find()) {
            String iri = unsafe.group();
            if (iri.indexOf('(') >= 0 && (iri.contains("Annotation(") || iri.contains("Assertion(")
                    || !export.text.startsWith("Declaration(", export.text.lastIndexOf('\n', unsafe.start()) + 1))) {
                throw new IllegalArgumentException("ForMod cannot reliably parse '(' inside an IRI: " + unsafe.group());
            }
        }
        for (String n : concat(concepts, roles)) {
            if (n.isEmpty() || n.matches(".*[\\s<>].*")) {
                throw new IllegalArgumentException("not a usable name: '" + n + "'");
            }
        }
        Path staging = home.resolve("workspace").resolve(".protege");
        Files.createDirectories(staging);
        // The export, cache record and preprocessing map all belong to this name.
        // On POSIX, closing a second descriptor can release this JVM's existing lock.
        Path path = staging.toRealPath().resolve(name + ".lock");
        String busyMessage = "Another ForMod run is using " + name + ". Try again when it finishes.";
        if (!SLOT.tryAcquire()) {
            throw new IOException("ForMod is busy in another view. Try again when it finishes.");
        }
        try (var channel = java.nio.channels.FileChannel.open(path,
                java.nio.file.StandardOpenOption.CREATE, java.nio.file.StandardOpenOption.WRITE);
                var lock = channel.tryLock()) {
            if (lock != null) {
                return runLocked(export, name, concepts, roles, home, staging);
            }
        } catch (java.nio.channels.OverlappingFileLockException busy) {
            // Another view in this JVM already owns the lock.
        } finally {
            SLOT.release();
        }
        throw new IOException(busyMessage);
    }

    private Result runLocked(OntologyExport export, String name, Collection<String> concepts, Collection<String> roles,
            Path home, Path staging) throws IOException, InterruptedException {
        Path owl = staging.resolve(name + ".owl");
        byte[] bytes = export.text.getBytes(StandardCharsets.UTF_8);
        String key = String.join("|", sha1(bytes), settings.python, home.toString(), String.valueOf(settings.elPlus),
                String.valueOf(settings.preprocess), String.valueOf(settings.timeoutS));
        Server server = SERVERS.get(name);
        if (server != null && (!settings.keepLoaded || !server.key.equals(key) || !server.process.isAlive()
                || !Files.isRegularFile(owl))) {
            release(name);  // other ontology content or settings (or it ended): it holds an outdated cache
            server = null;
        }
        if (server == null) {
            stopServers();  // even init loads the next ontology
            prepare(export, owl, bytes, staging, name);
        }
        Result result = new Result();
        String stamp = new SimpleDateFormat("yyyyMMdd-HHmmss-SSS").format(new Date());
        Path sigDir = staging.resolve("sig_" + name + "_" + stamp);
        Files.createDirectories(sigDir);
        Path sig = sigDir.resolve("signature");
        Files.write(sig, (String.join(" ", concepts) + "\n" + String.join(" ", roles) + "\n").getBytes(StandardCharsets.UTF_8));
        result.outDir = home.resolve("workspace").resolve(name).resolve("results").resolve("protege_" + stamp);
        try {
            if (server == null && !initialised(home, name, sha1(bytes))) {
                init(home, owl, name, result);
            }
            List<String> out = new ArrayList<>();
            int code = query(home, owl, name, key, sig, result.outDir, out);
            boolean disconnected = server != null && code == -1;  // e.g. only the ForMod.py child died
            if (code != 0 && !cancelled && !Files.exists(result.outDir.resolve("summary.csv"))
                    && (disconnected || out.stream().anyMatch(l -> l.contains("run init again") || l.contains("is not initialised")
                            || l.startsWith("FileNotFoundError:") && l.contains("workspace/")
                            || l.contains("JSONDecodeError:") || l.startsWith("EOFError:") || l.startsWith("_pickle.UnpicklingError:")
                            || l.startsWith("preprocessing cache ") && l.endsWith("rerun with --init")))) {
                release(name);  // the cache was replaced meanwhile (e.g. by the command line)
                prepare(export, owl, bytes, staging, name);
                if (!disconnected || !initialised(home, name, sha1(bytes))) {
                    init(home, owl, name, result);
                }
                // ForMod.py may already have populated .formod in the failed output directory.
                if (Files.exists(result.outDir)) {
                    result.outDir = result.outDir.resolveSibling("protege_" + stamp + "_retry");
                }
                code = query(home, owl, name, key, sig, result.outDir, out);
            }
            if (cancelled) {
                result.status = "cancelled";
                return result;
            }
            if (!Files.exists(result.outDir.resolve("summary.csv"))) {
                result.message = "run.py failed (exit " + code + "): " + lastLine(out);
                return result;
            }
            long r0 = System.nanoTime();
            read(home, name, result);
            log.accept(String.format("[plugin] results read: %.2f s", (System.nanoTime() - r0) / 1e9));
            if (cancelled) {
                result = new Result();
                result.status = "cancelled";
            }
            return result;
        } finally {
            deleteTree(sigDir);
        }
    }

    /** Claims the cache for this JVM and writes the export (no ForMod process of ours holds it). */
    private void prepare(OntologyExport export, Path owl, byte[] bytes, Path staging, String name) throws IOException {
        // The JVM lock disappears on a crash, but run.py may still be writing this cache.
        try (var worker = java.nio.channels.FileChannel.open(staging.resolve(name + ".owl.worker"),
                java.nio.file.StandardOpenOption.CREATE, java.nio.file.StandardOpenOption.WRITE);
                var lock = worker.tryLock(0, 1, false)) {
            if (lock == null) {
                throw new IOException("An earlier ForMod worker is still using " + name + ", or another Protégé keeps "
                        + "this ontology's cache loaded (press Release cache there). Try again later.");
            }
            // Invalidate a delayed launch from a previous JVM before changing the export.
            worker.truncate(0);
            if (worker.write(StandardCharsets.US_ASCII.encode(workerToken)) != workerToken.length()) {
                throw new IOException("Could not register the ForMod worker");
            }
        }
        if (!Files.exists(owl) || !Arrays.equals(Files.readAllBytes(owl), bytes)) {
            Files.write(owl, bytes);
        }
        if (!export.skipped.isEmpty()) {
            log.accept("[plugin] not passed to ForMod (outside EL/EL+): " + export.skipped);
        }
    }

    /** One query: through the kept ForMod process (started if needed), or a separate run.py run. */
    private int query(Path home, Path owl, String name, String key, Path sig, Path outDir, List<String> out)
            throws IOException, InterruptedException {
        if (!settings.keepLoaded) {
            return python(home, out, "run.py", owl.toString(), sig.toString(), "--name", name, "--out", outDir.toString());
        }
        Server server = SERVERS.get(name);
        if (server == null || !server.process.isAlive()) {
            server = start(home, owl, name, key, out);
            if (server == null) {
                return -1;
            }
        }
        long t0 = System.nanoTime();
        process = server.process;
        try {
            if (cancelled) {
                cancel();
                return -1;
            }
            server.in.write("{\"target\": " + json(sig.toString()) + ", \"out\": " + json(outDir.toString()) + "}\n");
            server.in.flush();
            for (String l; (l = server.out.readLine()) != null; ) {
                if (l.startsWith("\u001eFORMOD-REPLY")) {
                    log.accept(String.format("[plugin] run.py run (cache kept loaded): %.2f s", (System.nanoTime() - t0) / 1e9));
                    return Integer.parseInt(l.substring(l.lastIndexOf(' ') + 1).trim());
                }
                out.add(l);
                log.accept(l);
            }
        } catch (IOException e) {
            if (!cancelled) {
                out.add(e.toString());
            }
        } finally {
            process = null;
        }
        SERVERS.remove(name, server);  // it ended (cancelled or failed)
        server.stop();
        return -1;
    }

    /** Starts {@code run.py serve}: loads the cache once; null if cancelled or it failed (output in out). */
    private Server start(Path home, Path owl, String name, String key, List<String> out) throws IOException {
        List<String> cmd = new ArrayList<>(List.of(settings.python, "-u", "run.py", "serve", owl.toString(), "--name", name));
        log.accept("$ " + String.join(" ", cmd));
        long t0 = System.nanoTime();
        Server server = new Server(launch(home, cmd), key, name);
        process = server.process;
        try {
            for (String l; (l = server.out.readLine()) != null; ) {
                if (l.equals("\u001eFORMOD-READY")) {
                    // An external init can change the mode between our last check and serve opening the record.
                    if (!initialised(home, name, key.substring(0, key.indexOf('|')))) {
                        out.add("Cache changed during startup: run init again");
                        break;
                    }
                    SERVERS.put(name, server);
                    log.accept(String.format("[plugin] cache loaded and kept: %.2f s", (System.nanoTime() - t0) / 1e9));
                    return server;
                }
                Matcher rss = Pattern.compile("rss_MB: ([0-9.]+)").matcher(l);
                if (rss.find()) {
                    server.memory = String.valueOf(Math.round(Double.parseDouble(rss.group(1))));
                }
                out.add(l);
                log.accept(l);
            }
        } catch (IOException e) {
            if (!cancelled) {
                out.add(e.toString());
            }
        } finally {
            process = null;
        }
        server.stop();
        return null;
    }

    private static String json(String text) {
        StringBuilder b = new StringBuilder("\"");
        for (char c : text.toCharArray()) {
            b.append(c == '"' || c == '\\' ? "\\" + c : c < ' ' ? String.format("\\u%04x", (int) c) : String.valueOf(c));
        }
        return b.append('"').toString();
    }

    private void init(Path home, Path owl, String name, Result result) throws IOException, InterruptedException {
        List<String> args = new ArrayList<>(List.of("run.py", "init", owl.toString(), "--name", name));
        if (settings.elPlus) {
            args.add("--el-plus");
        }
        if (settings.preprocess) {
            args.add("--preprocess");
        }
        List<String> out = new ArrayList<>();
        log.accept("[plugin] initialising " + name + " (first use of this ontology, or it changed)");
        int code = python(home, out, args.toArray(new String[0]));
        if (code != 0 && !cancelled) {
            String raw = reason(out), reason = raw.replaceFirst("(?i)[.:]?\\s*run `python .*$", ".");
            String hint = !settings.preprocess && raw.contains("preprocess")
                    ? "\nTick 'Preprocess' (merges equivalent names, removes repeated axioms and tautologies)."
                    : settings.elPlus && reason.contains("Loop detected in role hierarchy")
                    ? "\nEL+ mode does not support such role chains; untick 'EL+' to run in EL mode." : "";
            throw new IOException("ForMod cannot initialise this ontology: " + reason + hint);
        }
        result.initialised = true;
    }

    /** True if run.py's record says this file was initialised in the requested mode. */
    boolean initialised(Path home, String name, String sha1) throws IOException {
        Path record = home.resolve("workspace").resolve(name).resolve("formod_init.json");
        String use = settings.preprocess ? name + "_pre" : name;
        Path cache = record.getParent().resolveSibling(use);
        if (!Files.isRegularFile(record) || !Files.isRegularFile(cache.resolve(use + ".owl"))
                || !Files.isRegularFile(cache.resolve("data/formod_preprocess_meta.json"))
                || settings.elPlus && !Files.isRegularFile(cache.resolve("data_el_plus/el_plus_results.pickle"))) {
            return false;
        }
        String json = Files.readString(record);
        return sha1.equals(field(json, "sha1")) && use.equals(field(json, "use"))
                && json.matches("(?s).*\"el_plus\"\\s*:\\s*" + settings.elPlus + "\\b.*");
    }

    // Possessive repetition keeps long JSON strings off the regex recursion stack.
    private static final String STRING = "\"(?:[^\"\\\\]|\\\\.)*+\"";

    private static String field(String json, String key) {
        Matcher m = Pattern.compile("\"" + key + "\"\\s*:\\s*(" + STRING + ")").matcher(json);
        return m.find() ? unquote(m.group(1)) : null;
    }

    private void read(Path home, String name, Result r) throws IOException {
        List<List<String>> rows = Csv.parse(Files.readString(r.outDir.resolve("summary.csv")));
        List<String> head = rows.get(0), row = rows.get(1);
        r.status = row.get(head.indexOf("status"));
        r.satStep = row.get(head.indexOf("sat_step"));
        r.message = row.get(head.indexOf("message"));
        r.timeS = row.get(head.indexOf("time_s"));
        Path dir = r.outDir.resolve("signature");
        Path module = dir.resolve("module.owl");
        if (Files.exists(module)) {
            List<String> lines = new ArrayList<>();
            boolean body = false;
            for (String l : Files.readAllLines(module, StandardCharsets.UTF_8)) {
                if (body && !l.equals(")")) {
                    lines.add(l);
                }
                body |= l.equals("Ontology(");
            }
            r.modules.add(new Module("ForMod module", lines));
        }
        Path minimal = dir.resolve("minimal_modules.txt");
        if (Files.exists(minimal)) {
            List<String> cur = null;
            for (String l : Files.readAllLines(minimal, StandardCharsets.UTF_8)) {
                if (l.startsWith("Module ")) {
                    cur = new ArrayList<>();
                    r.modules.add(new Module("Minimal " + l.substring(7).replaceFirst(" \\| size=\\d+$", ""), cur));
                } else if (cur != null && !l.isEmpty()) {
                    cur.add(l);
                }
            }
        }
        Path map = home.resolve("workspace").resolve(name + "_pre").resolve("preprocess_map.json");
        if (settings.preprocess && Files.exists(map)) {  // "changed_axioms": [{"axiom": "...", "from": ["...", ...]}, ...]
            String json = Files.readString(map);
            for (String key : List.of("concept_groups", "role_groups")) {  // "<kept>": ["<kept>", "<merged>", ...]
                Matcher section = Pattern.compile("\"" + key + "\"\\s*:\\s*\\{").matcher(json);
                if (!section.find()) {
                    continue;
                }
                int k = section.end(), end = json.indexOf("}", k);
                Matcher g = Pattern.compile(":\\s*\\[((?:" + STRING + "|[\\s,])*+)\\]")
                        .matcher(json.substring(k, end));
                while (g.find()) {
                    List<String> names = new ArrayList<>();
                    Matcher q = Pattern.compile(STRING).matcher(g.group(1));
                    while (q.find()) {
                        names.add(unquote(q.group()));
                    }
                    if (names.size() > 1) {
                        r.merged.add(names.get(0) + " = " + String.join(", ", names.subList(1, names.size())));
                    }
                }
            }
            int at = json.indexOf("\"changed_axioms\"");
            Matcher m = Pattern.compile("\\{\\s*\"axiom\"\\s*:\\s*(" + STRING + ")\\s*,\\s*\"from\"\\s*:\\s*\\[(.*?)\\]\\s*\\}",
                    Pattern.DOTALL).matcher(json);
            while (at >= 0 && m.find(at)) {
                List<String> from = new ArrayList<>();
                Matcher s = Pattern.compile(STRING).matcher(m.group(2));
                while (s.find()) {
                    from.add(unquote(s.group()));
                }
                r.changed.put(OntologyExport.normalize(unquote(m.group(1))), from);
                at = m.end();
            }
        }
    }

    static String unquote(String q) {
        StringBuilder sb = new StringBuilder();
        for (int i = 1; i < q.length() - 1; i++) {
            char c = q.charAt(i);
            if (c == '\\') {
                char e = q.charAt(++i);
                if (e == 'u') {
                    sb.append((char) Integer.parseInt(q.substring(i + 1, i + 5), 16));
                    i += 4;
                } else {
                    sb.append(e == 'n' ? '\n' : e == 't' ? '\t' : e == 'r' ? '\r' : e == 'b' ? '\b' : e == 'f' ? '\f' : e);
                }
            } else {
                sb.append(c);
            }
        }
        return sb.toString();
    }

    private int python(Path home, List<String> out, String... args) throws IOException, InterruptedException {
        if (cancelled) {
            return -1;
        }
        List<String> cmd = new ArrayList<>(List.of(settings.python, "-u"));
        cmd.addAll(Arrays.asList(args));
        log.accept("$ " + String.join(" ", cmd));
        long t0 = System.nanoTime();
        Process p = launch(home, cmd);
        process = p;
        p.getOutputStream().close();
        try (BufferedReader r = new BufferedReader(new InputStreamReader(p.getInputStream(), StandardCharsets.UTF_8))) {
            for (String l; (l = r.readLine()) != null; ) {
                out.add(l);
                log.accept(l);
            }
        } catch (IOException e) {
            if (!cancelled) {
                throw e;
            }
        }
        try {
            int code = p.waitFor();
            process = null;
            log.accept(String.format("[plugin] %s %s: %.2f s", args[0], args.length > 1 && args[1].equals("init") ? "init" : "run",
                    (System.nanoTime() - t0) / 1e9));
            return code;
        } catch (InterruptedException e) {
            cancel();
            throw e;
        }
    }

    /** Starts a Python step (in its own process group where possible) and tracks its children for Cancel. */
    private Process launch(Path home, List<String> command) throws IOException {
        List<String> cmd = new ArrayList<>(command);
        if (PROCESS_GROUP) {
            cmd.add(0, "/usr/bin/setsid");
        }
        ProcessBuilder pb = new ProcessBuilder(cmd).directory(home.toFile()).redirectErrorStream(true);
        pb.environment().put("FORMOD_PLUGIN_TOKEN", workerToken);
        pb.environment().put("FORMOD_TIMEOUT", String.valueOf(settings.timeoutS));
        pb.environment().put("PYTHONIOENCODING", "utf-8");
        pb.environment().put("PYTHONUTF8", "1");  // also use UTF-8 for open() without an encoding
        Process p = startWorker(pb);
        if (!PROCESS_GROUP) {
            // Remember descendants before their parent exits and leaves them holding stdout.
            Thread tracker = new Thread(() -> {
                while (p.isAlive() && !cancelled) {
                    p.descendants().forEach(seen::add);
                    java.util.concurrent.locks.LockSupport.parkNanos(TimeUnit.MILLISECONDS.toNanos(100));
                }
            }, "formod-children");
            tracker.setDaemon(true);
            tracker.start();
        }
        if (cancelled) {
            process = p;
            cancel();
        }
        return p;
    }

    public boolean isCancelled() {
        return cancelled;
    }

    /** Stops the running step and every process it started (Python starts Java). */
    public void cancel() {
        cancelled = true;
        Process p = process;
        if (p == null) {
            return;
        }
        Thread killer = new Thread(() -> {
            List<ProcessHandle> all = p.descendants().collect(Collectors.toList());
            seen.stream().filter(ProcessHandle::isAlive).forEach(all::add);
            all.add(p.toHandle());
            all.forEach(ProcessHandle::destroy);
            try {
                // A reparented child can still hold stdout open after Python exits.
                if (PROCESS_GROUP) {
                    new ProcessBuilder("/bin/kill", "-KILL", "--", "-" + p.pid()).start().waitFor();
                }
                p.waitFor(2, TimeUnit.SECONDS);
            } catch (IOException ignored) {
                // Fall back to the handles above.
            } catch (InterruptedException ignored) {
                Thread.currentThread().interrupt();
            }
            all.stream().filter(ProcessHandle::isAlive).forEach(ProcessHandle::destroyForcibly);
        }, "formod-cancel");
        killer.setDaemon(true);
        killer.start();
    }

    private static List<String> concat(Collection<String> a, Collection<String> b) {
        List<String> all = new ArrayList<>(a);
        all.addAll(b);
        return all;
    }

    /** The message of the Python error that stopped run.py, else its last line. */
    static String reason(List<String> out) {
        for (int i = out.size() - 1; i >= 0; i--) {
            Matcher m = Pattern.compile("^(?:\\w+\\.)*(\\w*Error|\\w*Exception|SystemExit): (.*)").matcher(out.get(i));
            if (m.find()) {
                String msg = m.group(2).replaceFirst("^\\S+\\.owl: ", "");
                return msg.length() > 800 ? msg.substring(0, 800) + " …" : msg;
            }
        }
        List<String> rest = new ArrayList<>(out);  // run.py's own closing line says only that a step failed
        while (!rest.isEmpty() && (rest.get(rest.size() - 1).isBlank()
                || rest.get(rest.size() - 1).matches("^(initialisation|preprocessing) failed.*"))) {
            rest.remove(rest.size() - 1);
        }
        return lastLine(rest.isEmpty() ? out : rest);
    }

    private static String lastLine(List<String> out) {
        for (int i = out.size() - 1; i >= 0; i--) {
            if (!out.get(i).isBlank()) {
                return out.get(i).trim();
            }
        }
        return "no output";
    }

    static String sha1(byte[] bytes) {
        try {
            StringBuilder sb = new StringBuilder();
            for (byte b : MessageDigest.getInstance("SHA-1").digest(bytes)) {
                sb.append(String.format("%02x", b));
            }
            return sb.toString();
        } catch (NoSuchAlgorithmException e) {
            throw new IllegalStateException(e);
        }
    }

    private static void deleteTree(Path p) {
        try (var s = Files.walk(p)) {
            s.sorted((a, b) -> b.getNameCount() - a.getNameCount()).forEach(f -> f.toFile().delete());
        } catch (IOException ignored) {
            // staging only
        }
    }

    /** Minimal CSV reader (quotes, doubled quotes, newlines inside quotes). */
    static final class Csv {
        static List<List<String>> parse(String text) {
            List<List<String>> rows = new ArrayList<>();
            List<String> row = new ArrayList<>();
            StringBuilder cell = new StringBuilder();
            boolean quoted = false;
            for (int i = 0; i < text.length(); i++) {
                char c = text.charAt(i);
                if (quoted) {
                    if (c == '"' && i + 1 < text.length() && text.charAt(i + 1) == '"') {
                        cell.append('"');
                        i++;
                    } else if (c == '"') {
                        quoted = false;
                    } else {
                        cell.append(c);
                    }
                } else if (c == '"') {
                    quoted = true;
                } else if (c == ',') {
                    row.add(cell.toString());
                    cell.setLength(0);
                } else if (c == '\n' || c == '\r') {
                    if (c == '\r' && i + 1 < text.length() && text.charAt(i + 1) == '\n') {
                        i++;
                    }
                    row.add(cell.toString());
                    cell.setLength(0);
                    rows.add(row);
                    row = new ArrayList<>();
                } else {
                    cell.append(c);
                }
            }
            if (cell.length() > 0 || !row.isEmpty()) {
                row.add(cell.toString());
                rows.add(row);
            }
            return rows;
        }
    }
}
