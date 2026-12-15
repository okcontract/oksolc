// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

//! CLI for the via-IR Zig compiler.
//!
//! Supports `--version` and `--standard-json` for Foundry integration.
//! The `compile` command enables via-IR compilation and optimization;
//! `standard-json` accepts requests through the machine interface.

const std = @import("std");
const builtin = @import("builtin");
const clap = @import("clap");
const terminal = @import("terminal.zig");
const solidity = @import("solidity");
const SolcVersion = solidity.SolcVersion;
const toml = @import("toml");
const browser_enabled = @import("cli_options").browser_enabled;
const native_tests_enabled = @import("cli_options").native_tests_enabled;
const ProjectSources = @import("project_sources.zig");
const OutputPath = @import("output_path");
const BrowserLive = @import("browser/live.zig").Status;

const Profiler = solidity.libsolutil.profiler.Profiler;
const max_input_bytes = 256 * 1024 * 1024;
const max_source_bytes = 64 * 1024 * 1024;
const max_total_loaded_source_bytes = 64 * 1024 * 1024;
const max_source_path_bytes = 16 * 1024;
const max_source_roots = 128;
const max_project_config_bytes = 16 * 1024;
const max_serve_header_bytes = 16 * 1024;
const max_default_parallel_jobs = 2;
const AdaptiveJobs = @import("adaptive_jobs.zig");
const WorkerLimit = solidity.standard_json.AdaptiveQueue.Limit;
const default_watch_poll_milliseconds = 250;
const application_directory = "oksolc";
const user_config_filename = "config.toml";
const cache_authentication_key_filename = "cache-authentication-key-v1";
const cache_authentication_key_environment = "OKSOLC_CACHE_AUTH_KEY";
const cache_projects_directory = "projects-v2";
const artifact_cache_database = "artifacts.sqlite";
const project_config_filename = "oksolc.toml";
const repository_marker = ".git";

const main_params = clap.parseParamsComptime(
    \\--solc-version <SOLC>          Target Solidity 0.8.36, 0.8.37, 0.8.38, or 0.8.39.
    \\-h, --help                       Display this help and exit.
    \\--version                        Display a solc-compatible version and exit.
    \\--standard-json                  Read Standard JSON from stdin (Foundry compatibility).
    \\--no-cache                      Do not read or write the persistent SQLite cache.
    \\--allow-paths <PATHS>            Additional allowed roots; not searched (comma-separated).
    \\--base-path <PATH>               Root for Standard JSON source lookups.
    \\--include-path <PATH>...         Additional lookup root; requires --base-path (repeatable).
    \\<COMMAND>
    \\
);

const main_parsers = .{
    .SOLC = clap.parsers.string,
    .PATHS = clap.parsers.string,
    .PATH = clap.parsers.string,
    .COMMAND = clap.parsers.string,
};

const compile_params = clap.parseParamsComptime(
    \\--solc-version <SOLC>          Target Solidity 0.8.36, 0.8.37, 0.8.38, or 0.8.39.
    \\-h, --help                      Display help for the compile command.
    \\-o, --output <FILE>             Write Standard JSON output to FILE instead of stdout.
    \\--parallel                      Enable fixed parallel compilation (default).
    \\--adaptive                      Adjust jobs to available cores, memory and load (up to 8).
    \\-j, --jobs <JOBS>               Total compiler jobs including the caller (default: up to 2).
    \\--progress                      Display compilation progress on a terminal.
    \\--profile-optimizer <FILE>      Write request-scoped phase/pass timings as JSON.
    \\--no-cache                     Do not read or write the persistent SQLite cache.
    \\<SOURCE>...
    \\
);

const compile_parsers = .{
    .SOLC = clap.parsers.string,
    .PATH = clap.parsers.string,
    .FILE = clap.parsers.string,
    .JOBS = clap.parsers.int(usize, 10),
    .SOURCE = clap.parsers.string,
    .SIZE = clap.parsers.string,
};

const standard_json_params = clap.parseParamsComptime(
    \\--solc-version <SOLC>          Target Solidity 0.8.36, 0.8.37, 0.8.38, or 0.8.39.
    \\-h, --help                      Display help for the standard-json command.
    \\-o, --output <FILE>             Write Standard JSON output to FILE instead of stdout.
    \\--parallel                      Enable fixed parallel compilation (default).
    \\--adaptive                      Adjust jobs to available cores, memory and load (up to 8).
    \\-j, --jobs <JOBS>               Total compiler jobs including the caller (default: up to 2).
    \\--progress                      Display compilation progress on a terminal.
    \\--profile-optimizer <FILE>      Write request-scoped phase/pass timings as JSON.
    \\--no-cache                     Do not read or write the persistent SQLite cache.
    \\--allow-paths <PATHS>           Additional allowed roots; not searched (comma-separated).
    \\--base-path <PATH>              Root for Standard JSON source lookups.
    \\--include-path <PATH>...        Additional lookup root; requires --base-path (repeatable).
    \\<INPUT>
    \\
);

const standard_json_parsers = .{
    .SOLC = clap.parsers.string,
    .FILE = clap.parsers.string,
    .JOBS = clap.parsers.int(usize, 10),
    .PATHS = clap.parsers.string,
    .PATH = clap.parsers.string,
    .INPUT = clap.parsers.string,
    .SIZE = clap.parsers.string,
};

const test_params = clap.parseParamsComptime(
    \\-h, --help                      Display help for the test command.
    \\--base-path <PATH>              Project root (default: detected project root).
    \\--test-dir <PATH>               Project-relative test directory (default: foundry.toml or test).
    \\--include-path <PATH>...        Additional source lookup roots.
    \\--fork <FORK>                   Ethereum runtime rules (default: BPO2).
    \\--evm-version <EVM>             Code generation target (default: target of --fork).
    \\--solc-version <SOLC>           Target Solidity 0.8.36 through 0.8.39.
    \\--optimizer-runs <COUNT>        Optimizer runs (default: 200).
    \\--bytecode-hash <HASH>           Bytecode metadata hash (ipfs, bzzr1, or none).
    \\--no-cbor-metadata               Omit the bytecode metadata trailer.
    \\--gas-limit <GAS>               Gas budget per deployment or call (default: foundry.toml gas_limit or 1073741824).
    \\--code-size-limit <COUNT>        Runtime byte limit for test deployments (initcode limit is twice this).
    \\--fuzz-runs <COUNT>              Accepted trials per parameterized test (default: 256). Zero marks selected fuzz tests unsupported (exit 1).
    \\--fuzz-max-rejects <COUNT>       Maximum rejected assumptions per test (default: 4096).
    \\--fuzz-seed <SEED>               Decimal or hexadecimal 64-bit seed (default: 0).
    \\--invariant-runs <COUNT>         Independent invariant sequences (default: 256). Zero marks selected invariants unsupported (exit 1).
    \\--invariant-depth <COUNT>        Calls per invariant sequence (default: 500). Zero marks selected invariants unsupported (exit 1).
    \\--invariant-fail-on-revert       Fail when a handler call reverts.
    \\--parallel                      Enable fixed parallel compilation (default).
    \\--adaptive                      Adjust jobs to available cores, memory and load (up to 8).
    \\-j, --jobs <JOBS>               Compiler and test worker limit (default: up to 2).
    \\--test-jobs <COUNT>             Override the test worker limit.
    \\--rerun <TEXT>                  Run the exact source:contract.signature case in the original project.
    \\--rerun-failed                  Retry all unsuccessful cases from the last completed test run.
    \\--overlap                       Start ready test suites while compiling later contracts.
    \\--allow-internal-expect-revert   Accept a revert at the depth that registered the expectation.
    \\--isolate                       Run direct test calls and deployments as separate transactions (default).
    \\--no-isolate                    Share transaction-local state between calls from the test harness.
    \\--test-env <ASSIGNMENT>...      Set NAME=VALUE for tests. *_RPC and *_RPC_URL grant access to the exact URL.
    \\--allow-fork-rpc <URL>...       Allow one exact HTTP(S) fork URL per option, for this run only.
    \\--trust-fork-rpc                Trust RPC state without proofs. Repeat on each failure replay.
    \\--show-logs                     Write Solidity console messages to stderr.
    \\--allow-read <PATH>...         Select readable project paths (default: working directory and descendants).
    \\--match-contract <TEXT>         Match text in a source:contract name.
    \\--match-test <TEXT>             Match text in a test signature.
    \\--json                          Emit per-test results and timings as JSON.
    \\-v, --verbose                   Show every case and its failure rerun command.
    \\--no-progress                   Hide live progress and phase announcements.
    \\--profile-invariants           Include phase timings for each invariant.
    \\--profile-optimizer <PATH>      Write phase timings and compiler allocation counters as JSON.
    \\--no-cache                      Do not read or write the persistent compiler cache.
    \\<SOURCE>...
    \\
);

const test_parsers = .{
    .JOBS = clap.parsers.int(usize, 10),
    .PATH = clap.parsers.string,
    .FORK = clap.parsers.string,
    .EVM = clap.parsers.string,
    .SOLC = clap.parsers.string,
    .HASH = clap.parsers.string,
    .COUNT = clap.parsers.int(u32, 10),
    .GAS = clap.parsers.int(u64, 10),
    .SEED = clap.parsers.int(u64, 0),
    .ASSIGNMENT = clap.parsers.string,
    .URL = clap.parsers.string,
    .TEXT = clap.parsers.string,
    .SOURCE = clap.parsers.string,
};

const browse_params = clap.parseParamsComptime(
    \\--solc-version <SOLC>          Target Solidity 0.8.36, 0.8.37, 0.8.38, or 0.8.39.
    \\-h, --help                      Display browser help.
    \\--request <FILE>                Compile a Standard JSON request (or - for stdin).
    \\--import-output <FILE>          Browse existing output with --request, without recompiling.
    \\--database <FILE>               Snapshot database (default: <project>/.oksolc/browser.sqlite; :memory: for ephemeral).
    \\--port <PORT>                   Localhost port (default: 8080).
    \\--parallel                      Enable fixed parallel compilation (default).
    \\--adaptive                      Adjust jobs to available cores, memory and load (up to 8).
    \\-j, --jobs <JOBS>               Total compiler jobs including the caller (default: up to 2).
    \\--profile-optimizer <FILE>      Write compiler profiling data.
    \\--no-cache                     Disable the persistent compiler cache.
    \\--base-path <PATH>              Root for compiler source lookups.
    \\--include-path <PATH>...        Additional compiler source lookup roots.
    \\--allow-paths <PATHS>           Additional allowed source roots (comma-separated).
    \\<SOURCE>...
    \\
);
const browse_parsers = .{
    .SOLC = clap.parsers.string,
    .FILE = clap.parsers.string,
    .PORT = clap.parsers.int(u16, 10),
    .JOBS = clap.parsers.int(usize, 10),
    .SIZE = clap.parsers.string,
    .PATH = clap.parsers.string,
    .PATHS = clap.parsers.string,
    .SOURCE = clap.parsers.string,
};

const serve_params = clap.parseParamsComptime(
    \\--solc-version <SOLC>          Target Solidity 0.8.36, 0.8.37, 0.8.38, or 0.8.39.
    \\-h, --help                      Display help for the serve command.
    \\--browse                        Serve the live compiler browser on localhost.
    \\--database <FILE>              Browser database (default: <project-root>/.oksolc/browser.sqlite).
    \\--port <PORT>                  Browser port (default: 8080; requires --browse).
    \\--stdio                         Serve framed Standard JSON requests instead of watching sources.
    \\--source-path <PATH>            Project source directory (default: source-path in oksolc.toml, or src).
    \\--poll-ms <MILLISECONDS>        Source polling interval (default: 250).
    \\--parallel                      Enable fixed parallel compilation (default).
    \\--adaptive                      Adjust jobs to available cores, memory and load (up to 8).
    \\-j, --jobs <JOBS>               Total compiler jobs including the caller (default: up to 2).
    \\--no-cache                     Do not read or write the persistent SQLite cache.
    \\--allow-paths <PATHS>           Additional allowed roots; not searched (comma-separated).
    \\--base-path <PATH>              Root for Standard JSON source lookups.
    \\--include-path <PATH>...        Additional lookup root; requires --base-path (repeatable).
    \\
);

const serve_parsers = .{
    .SOLC = clap.parsers.string,
    .PORT = clap.parsers.int(u16, 10),
    .JOBS = clap.parsers.int(usize, 10),
    .PATHS = clap.parsers.string,
    .PATH = clap.parsers.string,
    .SIZE = clap.parsers.string,
    .FILE = clap.parsers.string,
    .MILLISECONDS = clap.parsers.int(u64, 10),
};

const watch_params = clap.parseParamsComptime(
    \\--solc-version <SOLC>          Target Solidity 0.8.36, 0.8.37, 0.8.38, or 0.8.39.
    \\-h, --help                      Display help for the watch command.
    \\-o, --output <FILE>             Replace FILE with the latest Standard JSON output.
    \\--parallel                      Enable fixed parallel compilation (default).
    \\--adaptive                      Adjust jobs to available cores, memory and load (up to 8).
    \\-j, --jobs <JOBS>               Total compiler jobs including the caller (default: up to 2).
    \\--poll-ms <MILLISECONDS>        Poll interval (default: 250).
    \\--once                          Compile once and exit (useful for automation).
    \\--no-cache                     Do not read or write the persistent SQLite cache.
    \\--allow-paths <PATHS>           Additional allowed roots; not searched (comma-separated).
    \\--base-path <PATH>              Root for Standard JSON source lookups.
    \\--include-path <PATH>...        Additional lookup root; requires --base-path (repeatable).
    \\<INPUT>
    \\
);

const watch_parsers = .{
    .SOLC = clap.parsers.string,
    .FILE = clap.parsers.string,
    .JOBS = clap.parsers.int(usize, 10),
    .MILLISECONDS = clap.parsers.int(u64, 10),
    .PATHS = clap.parsers.string,
    .PATH = clap.parsers.string,
    .INPUT = clap.parsers.string,
    .SIZE = clap.parsers.string,
};

const cache_params = clap.parseParamsComptime(
    \\-h, --help                      Display help for cache maintenance.
    \\--max-bytes <SIZE>              Prune to SIZE bytes (supports KiB, MiB, GiB).
    \\--max-entries <ENTRIES>         Prune to at most ENTRIES artifacts.
    \\<OPERATION>
    \\
);

const cache_parsers = .{
    .SIZE = clap.parsers.string,
    .ENTRIES = clap.parsers.int(u64, 10),
    .OPERATION = clap.parsers.string,
};

const clean_params = clap.parseParamsComptime(
    \\-h, --help  Display help for the clean command.
    \\
);

pub fn main(init: std.process.Init) !void {
    var iterator = try init.minimal.args.iterateAllocator(init.gpa);
    defer iterator.deinit();
    _ = iterator.next();

    var diagnostic: clap.Diagnostic = .{};
    var result = clap.parseEx(
        clap.Help,
        &main_params,
        main_parsers,
        &iterator,
        .{
            .allocator = init.gpa,
            .diagnostic = &diagnostic,
            .terminating_positional = 0,
        },
    ) catch |err| {
        try diagnostic.reportToFile(init.io, .stderr(), err);
        return err;
    };
    defer result.deinit();

    if (result.args.help != 0) return writeMainHelp(init.io);
    const solc_version = try selectSolcVersion(init.io, result.args.@"solc-version", SolcVersion.default);
    if (result.args.version != 0) {
        if (result.args.@"standard-json" != 0 or
            result.args.@"no-cache" != 0 or
            result.args.@"allow-paths" != null or
            result.args.@"base-path" != null or
            result.args.@"include-path".len != 0 or
            result.positionals[0] != null)
        {
            try std.Io.File.stderr().writeStreamingAll(
                init.io,
                "--version cannot be combined with other arguments\n",
            );
            return error.InvalidArgument;
        }
        return writeVersion(init, true, solc_version);
    }
    if (result.args.@"standard-json" != 0) {
        if (result.positionals[0] != null) {
            try std.Io.File.stderr().writeStreamingAll(
                init.io,
                "--standard-json cannot be combined with a command\n",
            );
            return error.InvalidArgument;
        }
        return foundryStandardJsonCommand(
            init,
            result.args.@"base-path",
            result.args.@"include-path",
            result.args.@"allow-paths",
            result.args.@"no-cache" != 0,
            solc_version,
        );
    }
    if (result.args.@"allow-paths" != null or
        result.args.@"base-path" != null or
        result.args.@"include-path".len != 0)
    {
        try std.Io.File.stderr().writeStreamingAll(
            init.io,
            "path options require --standard-json\n",
        );
        return error.InvalidArgument;
    }
    const command = result.positionals[0] orelse return writeMainHelp(init.io);
    if (std.mem.eql(u8, command, "compile"))
        return compileCommand(
            init,
            &iterator,
            result.args.@"no-cache" != 0,
            solc_version,
        );
    if (std.mem.eql(u8, command, "standard-json"))
        return standardJsonCommand(
            init,
            &iterator,
            result.args.@"no-cache" != 0,
            solc_version,
        );
    if (native_tests_enabled and std.mem.eql(u8, command, "test")) {
        try terminal.configure(init);
        const passed = nativeTestCommand(init, &iterator, result.args.@"no-cache" != 0, if (result.args.@"solc-version" != null) solc_version else null) catch |err| {
            if (err != error.DiagnosticReported) try reportTestError(init.io, err);
            std.process.exit(1);
        };
        if (!passed) std.process.exit(1);
        return;
    }
    if (std.mem.eql(u8, command, "browse"))
        return browseCommand(init, &iterator, result.args.@"no-cache" != 0, solc_version);
    if (std.mem.eql(u8, command, "serve"))
        return serveCommand(
            init,
            &iterator,
            result.args.@"no-cache" != 0,
            solc_version,
        );
    if (std.mem.eql(u8, command, "watch"))
        return watchCommand(
            init,
            &iterator,
            result.args.@"no-cache" != 0,
            solc_version,
        );
    if (result.args.@"no-cache" != 0) {
        try std.Io.File.stderr().writeStreamingAll(
            init.io,
            "--no-cache requires a compilation command\n",
        );
        return error.InvalidArgument;
    }
    if (result.args.@"solc-version" != null and !std.mem.eql(u8, command, "version")) {
        try std.Io.File.stderr().writeStreamingAll(init.io, "--solc-version requires a compilation or version command\n");
        return error.InvalidArgument;
    }
    if (std.mem.eql(u8, command, "cache"))
        return cacheCommand(init, &iterator);
    if (std.mem.eql(u8, command, "clean"))
        return cleanCommand(init, &iterator);
    if (std.mem.eql(u8, command, "install"))
        return installCommand(init, &iterator);
    if (std.mem.eql(u8, command, "version"))
        return versionCommand(init, &iterator, solc_version);
    if (std.mem.eql(u8, command, "help"))
        return writeMainHelp(init.io);

    try std.Io.File.stderr().writeStreamingAll(init.io, "unknown command; see `oksolc help`\n");
    return error.UnknownCommand;
}

fn selectSolcVersion(io: std.Io, value: ?[]const u8, fallback: SolcVersion) !SolcVersion {
    const text = value orelse return fallback;
    if (SolcVersion.parse(text)) |version| return version;
    try std.Io.File.stderr().writeStreamingAll(io, "--solc-version must be 0.8.36, 0.8.37, 0.8.38, or 0.8.39\n");
    return error.InvalidSolcVersion;
}

fn foundryStandardJsonCommand(
    init: std.process.Init,
    base_path: ?[]const u8,
    include_paths: []const []const u8,
    allow_paths: ?[]const u8,
    no_cache: bool,
    solc_version: SolcVersion,
) !void {
    // Forge finishes writing stdin before it collects our exit status/stderr.
    // Consume the request before fallible startup work so a configuration or
    // cache-key error is not masked by a BrokenPipe in the parent process.
    const input = try readInputAlloc(init, "-");
    defer init.gpa.free(input);
    try validateSourcePathArguments(base_path, include_paths);
    var parallel_options = try resolveParallelOptions(
        init,
        .{ .base_path = base_path },
        .{},
        no_cache,
    );
    defer parallel_options.deinit();
    try compileAndWrite(
        init,
        input,
        solc_version,
        null,
        null,
        false,
        &parallel_options,
        .{
            .base_path = base_path orelse ".",
            .include_paths = include_paths,
            .allow_paths = allow_paths,
            // Forge lists library directories even in projects without dependencies.
            .ignore_missing_allow_paths = true,
        },
    );
}

fn compileCommand(
    init: std.process.Init,
    iterator: *std.process.Args.Iterator,
    global_no_cache: bool,
    global_solc_version: SolcVersion,
) !void {
    var diagnostic: clap.Diagnostic = .{};
    var result = clap.parseEx(
        clap.Help,
        &compile_params,
        compile_parsers,
        iterator,
        .{ .allocator = init.gpa, .diagnostic = &diagnostic },
    ) catch |err| {
        try diagnostic.reportToFile(init.io, .stderr(), err);
        return err;
    };
    defer result.deinit();

    if (result.args.help != 0) return writeCompileHelp(init.io);
    const solc_version = try selectSolcVersion(init.io, result.args.@"solc-version", global_solc_version);
    const source_paths = result.positionals[0];
    if (source_paths.len == 0) {
        try std.Io.File.stderr().writeStreamingAll(init.io, "compile requires at least one Solidity source\n");
        return error.MissingSource;
    }
    var parallel_options = try resolveParallelOptions(
        init,
        .{},
        JobOptions.from(result.args),
        global_no_cache or result.args.@"no-cache" != 0,
    );
    defer parallel_options.deinit();

    var loaded_sources = try CompileInput.loadSourcesAt(init.gpa, init.io, source_paths, parallel_options.project_root);
    defer loaded_sources.deinit();
    const remappings = try CompileInput.readRemappingsAlloc(init.gpa, init.io, parallel_options.project_root);
    defer if (remappings) |contents| init.gpa.free(contents);
    const input = try CompileInput.buildAlloc(init.gpa, loaded_sources.sources, .{ .remappings = remappings });
    defer init.gpa.free(input);
    try compileAndWrite(
        init,
        input,
        solc_version,
        result.args.output,
        result.args.@"profile-optimizer",
        result.args.progress != 0,
        &parallel_options,
        .{ .base_path = parallel_options.project_root },
    );
}

fn standardJsonCommand(
    init: std.process.Init,
    iterator: *std.process.Args.Iterator,
    global_no_cache: bool,
    global_solc_version: SolcVersion,
) !void {
    var diagnostic: clap.Diagnostic = .{};
    var result = clap.parseEx(
        clap.Help,
        &standard_json_params,
        standard_json_parsers,
        iterator,
        .{ .allocator = init.gpa, .diagnostic = &diagnostic },
    ) catch |err| {
        try diagnostic.reportToFile(init.io, .stderr(), err);
        return err;
    };
    defer result.deinit();

    if (result.args.help != 0) return writeStandardJsonHelp(init.io);
    const solc_version = try selectSolcVersion(init.io, result.args.@"solc-version", global_solc_version);
    try validateSourcePathArguments(
        result.args.@"base-path",
        result.args.@"include-path",
    );
    var parallel_options = try resolveParallelOptions(
        init,
        .{ .base_path = result.args.@"base-path" },
        JobOptions.from(result.args),
        global_no_cache or result.args.@"no-cache" != 0,
    );
    defer parallel_options.deinit();
    const input = try readInputAlloc(init, result.positionals[0]);
    defer init.gpa.free(input);
    try compileAndWrite(
        init,
        input,
        solc_version,
        result.args.output,
        result.args.@"profile-optimizer",
        result.args.progress != 0,
        &parallel_options,
        .{
            .base_path = result.args.@"base-path" orelse ".",
            .include_paths = result.args.@"include-path",
            .allow_paths = result.args.@"allow-paths",
        },
    );
}

fn reportTestError(io: std.Io, err: anyerror) !void {
    const reason: ?[]const u8 = switch (err) {
        error.InvalidProfilePath => "Give --profile-optimizer a file path to write the report.",
        error.DuplicateOutputPath => "Choose separate paths for the input, output and optimizer profile.",
        error.InvalidJobCount, error.InvalidJobs => "The worker count must be at least 1.",
        error.JobsRequireParallel => "Enable --parallel to set the compiler worker count.",
        error.NoTestHistory => "Run oksolc test once to record this project's failures.",
        error.InvalidTestId => "Use --rerun 'path/to/file.sol:Contract.testName()'.",
        error.CacheDirectoryInsideProject => "Set XDG_CACHE_HOME to a directory outside the project checkout.",
        error.InvalidProjectConfig => "Check the syntax and option values in oksolc.toml or your user config.toml.",
        error.InvalidFoundryTestConfig => "Check the syntax and test settings in foundry.toml.",
        error.FileNotFound => "A required file or directory could not be found.",
        error.InvalidTestEnvironmentAssignment => "Pass each --test-env assignment as NAME=VALUE.",
        error.InvalidForkRpcUrl => "Pass --allow-fork-rpc a complete HTTP(S) URL without user information or a fragment.",
        error.UnknownRuntimeFork => "Choose a supported Ethereum fork with --fork.",
        error.IncompatibleEvmVersion => "Choose an --evm-version supported by the runtime fork.",
        error.UnknownEvmVersion => "Choose a supported Solidity --evm-version.",
        error.InvalidGasLimit => "Set gas_limit or --gas-limit to a value between 1 and 9223372036854775807.",
        else => null,
    };
    if (reason) |description| {
        try terminal.message(io, .red, "Error", "{s} [{s}]", .{ description, @errorName(err) });
    } else {
        try terminal.message(io, .red, "Error", "{f} [{s}]", .{ terminal.words(@errorName(err)), @errorName(err) });
    }
}

fn argumentError(init: std.process.Init, diagnostic: clap.Diagnostic, err: anyerror) !noreturn {
    var message: std.Io.Writer.Allocating = .init(init.gpa);
    defer message.deinit();
    try diagnostic.report(&message.writer, err);
    return try terminal.fail(init.io, "{f}", .{terminal.text(std.mem.trimEnd(u8, message.written(), "\n"))});
}

fn commandHelp(io: std.Io, usage: []const u8, description: []const u8, params: []const clap.Param(clap.Help)) !void {
    var buffer: [4096]u8 = undefined;
    var out = std.Io.File.stdout().writerStreaming(io, &buffer);
    const term = terminal.stdout(&out.interface);
    try terminal.styled(term, .bold, "usage: oksolc {s}", .{usage});
    try term.writer.print("\n{s}\n\n", .{description});
    try terminal.styled(term, .cyan, "Options\n", .{});
    try clap.help(term.writer, clap.Help, params, .{
        .description_on_new_line = false,
        .description_indent = 2,
        .indent = 2,
        .max_width = 80,
        .spacing_between_parameters = 0,
    });
    try term.writer.flush();
}

fn nativeTestCommand(
    init: std.process.Init,
    iterator: *std.process.Args.Iterator,
    global_no_cache: bool,
    global_solc_version: ?SolcVersion,
) !bool {
    @setEvalBranchQuota(3000);
    const runner = @import("native_test.zig");
    const test_config = @import("native_test_config.zig");
    var diagnostic: clap.Diagnostic = .{};
    var parsed = clap.parseEx(clap.Help, &test_params, test_parsers, iterator, .{
        .allocator = init.gpa,
        .diagnostic = &diagnostic,
    }) catch |err| {
        return try argumentError(init, diagnostic, err);
    };
    defer parsed.deinit();
    var effective = parsed;
    const args = &effective.args;
    if (args.rerun != null and args.@"rerun-failed" != 0)
        return try terminal.fail(init.io, "Choose either --rerun ID or --rerun-failed.", .{});
    if (args.help != 0) {
        try commandHelp(init.io, "test [OPTIONS] [SOURCE...]", "Compile and run Solidity tests.", &test_params);
        return true;
    }
    const profile_path = args.@"profile-optimizer";
    try validateProfileOutput(profile_path, null);
    var project = try resolveParallelOptions(
        init,
        .{ .base_path = args.@"base-path", .additional_config = test_config.config_filename },
        JobOptions.from(args),
        global_no_cache or args.@"no-cache" != 0,
    );
    defer project.deinit();
    const compile_jobs = project.jobs orelse 1;
    const requested_tests: usize = args.@"test-jobs" orelse compile_jobs;
    const test_jobs = if (project.adaptive) |a| @min(requested_tests, a.ceiling) else requested_tests;
    if (test_jobs == 0) return error.InvalidJobCount;
    var discovery = std.heap.ArenaAllocator.init(init.gpa);
    defer discovery.deinit();
    const scratch = discovery.allocator();
    const history_path = testHistoryPath(init, scratch, project) catch |err| unavailable: {
        if (err == error.OutOfMemory or args.@"rerun-failed" != 0) return err;
        try terminal.message(init.io, .yellow, "Warning", "Test failure history is unavailable [{s}]", .{@errorName(err)});
        break :unavailable null;
    };
    const previous = if (args.@"rerun-failed" != 0)
        try runner.history.Record.load(scratch, init.io, history_path.?)
    else
        null;
    var record: runner.history.Record = previous orelse .{};
    if (record.sources.len != 0 or record.include_paths.len != 0 or effective.positionals[0].len != 0 or args.@"include-path".len != 0)
        record.cwd = try std.Io.Dir.cwd().realPathFileAlloc(init.io, ".", scratch);
    var replay_ids: ?[]const runner.history.CaseId = null;
    if (previous) |*saved| {
        if (record.cases.len != 0 and record.trust_fork_rpc and args.@"trust-fork-rpc" == 0)
            return try terminal.fail(init.io, "The previous run used --trust-fork-rpc. Repeat --trust-fork-rpc to replay without proofs or run oksolc test for a fresh run with proof verification.", .{});
        replay_ids = record.cases;
        inline for (@typeInfo(runner.history.SavedOptions).@"struct".field_names) |name| {
            const value = &@field(args.*, name);
            if (value.* == null) value.* = @field(record.options, name);
        }
        if (global_solc_version != null) args.@"solc-version" = parsed.args.@"solc-version";
        if (record.no_cbor) args.@"no-cbor-metadata" = 1;
        if (record.fail_on_revert) args.@"invariant-fail-on-revert" = 1;
        if (record.internal_reverts) args.@"allow-internal-expect-revert" = 1;
        if (effective.positionals[0].len == 0 and parsed.args.@"test-dir" == null)
            effective.positionals[0] = try saved.pathsFrom(scratch, record.cwd, saved.sources);
        if (args.@"allow-read".len == 0) args.@"allow-read" = record.read_paths;
        if (args.@"include-path".len == 0)
            args.@"include-path" = try saved.pathsFrom(scratch, record.cwd, saved.include_paths);
    } else if (args.rerun) |value| {
        replay_ids = try scratch.dupe(runner.history.CaseId, &.{try runner.history.CaseId.parse(value)});
    }
    inline for (@typeInfo(runner.history.SavedOptions).@"struct".field_names) |name| {
        @field(record.options, name) = @field(args.*, name);
    }
    if (global_solc_version) |v| record.options.@"solc-version" = args.@"solc-version" orelse v.number();
    record.no_cbor = args.@"no-cbor-metadata" != 0;
    record.fail_on_revert = args.@"invariant-fail-on-revert" != 0;
    record.internal_reverts = args.@"allow-internal-expect-revert" != 0;
    record.sources = effective.positionals[0];
    record.include_paths = args.@"include-path";
    record.read_paths = args.@"allow-read";
    const foundry_profile = init.environ_map.get("FOUNDRY_PROFILE") orelse record.profile;
    record.profile = foundry_profile;
    const foundry = try test_config.Settings.load(scratch, init.io, project.project_root, foundry_profile);
    const isolate = try test_config.isolationMode(
        args.isolate != 0,
        args.@"no-isolate" != 0,
        init.environ_map.get("FOUNDRY_ISOLATE"),
        record.isolate orelse foundry.isolate,
    );
    record.isolate = isolate;
    const runtime = try runner.Runtime.parse(args.fork orelse "BPO2", args.@"evm-version" orelse foundry.evm_version, args.@"gas-limit" orelse foundry.gas_limit);
    const solc_version = try selectSolcVersion(init.io, args.@"solc-version", global_solc_version orelse foundry.solc_version orelse SolcVersion.default);
    for (args.@"test-env") |assignment| {
        const separator = std.mem.findScalar(u8, assignment, '=') orelse return error.InvalidTestEnvironmentAssignment;
        if (separator == 0) return error.InvalidTestEnvironmentAssignment;
    }
    const public_rpc = @import("native_test_public_rpc.zig");
    const fork_env = try public_rpc.environment(scratch, args.@"test-env", init.environ_map);
    var rpc_directory = public_rpc.Directory.init(init.gpa);
    defer rpc_directory.deinit();
    const invariant_defaults: @import("native_test_invariant.zig").Options = .{};
    var run_options: runner.Options = .{
        .rpc_endpoints = foundry.rpc_endpoints,
        .fork_state_access = if (args.@"trust-fork-rpc" != 0) .trusted_rpc else .proofs,
        .runtime = runtime,
        .code_size_limit = if (args.@"code-size-limit") |limit| @as(usize, limit) else foundry.code_size_limit,
        .foundry_profile = foundry_profile,
        .isolate = isolate,
        .legacy_assertions = if (init.environ_map.get("FOUNDRY_LEGACY_ASSERTIONS")) |value|
            test_config.environmentBool(value) orelse return error.InvalidLegacyAssertionsSetting
        else
            foundry.legacy_assertions,
        .allow_internal_expect_revert = args.@"allow-internal-expect-revert" != 0 or (foundry.allow_internal_expect_revert orelse false),
        .variables = fork_env.entries,
        .rpc_access = try public_rpc.Access.init(args.@"allow-fork-rpc", fork_env.entries, if (fork_env.enabled) &rpc_directory else null),
        .show_logs = args.@"show-logs" != 0,
        .profile_invariants = args.@"profile-invariants" != 0,
        .test_jobs = test_jobs,
        .worker_limit = project.workerLimit(test_jobs, 0),
        .fuzz = .{
            .runs = args.@"fuzz-runs" orelse foundry.fuzz_runs orelse 256,
            .max_rejects = args.@"fuzz-max-rejects" orelse 4096,
            .seed = args.@"fuzz-seed" orelse 0,
        },
        .invariant = .{
            .runs = args.@"invariant-runs" orelse foundry.invariant_runs orelse invariant_defaults.runs,
            .depth = args.@"invariant-depth" orelse foundry.invariant_depth orelse invariant_defaults.depth,
            .fail_on_revert = args.@"invariant-fail-on-revert" != 0 or (foundry.invariant_fail_on_revert orelse false),
        },
        .match_contract = args.@"match-contract",
        .match_test = args.@"match-test",
        .json = args.json != 0,
        .verbose = args.verbose != 0,
        .rerun = replay_ids,
        .replay_history = if (previous) |*saved| saved else null,
        .history_path = history_path,
        .history_record = record,
        .rerun_args = if (args.json == 0) try testRerunArgs(scratch, effective, global_no_cache, global_solc_version) else &.{},
    };
    if (replay_ids) |ids| if (ids.len == 0) return runner.run(init, &.{}, run_options);
    var loader = try FileSourceLoader.init(init.gpa, init.io, .{
        .base_path = project.project_root,
        .include_paths = args.@"include-path",
    });
    defer loader.deinit();
    const read_paths = try testReadPaths(scratch, init.io, project.project_root, args.@"allow-read");
    const paths = if (effective.positionals[0].len != 0) effective.positionals[0] else paths: {
        const test_dir = args.@"test-dir" orelse foundry.test_dir orelse "test";
        try ProjectSources.validatePath(test_dir);
        const root = try std.Io.Dir.path.resolveAlloc(scratch, &.{ project.project_root, test_dir });
        var directory = loader.openCanonicalDirectory(root, true) catch |err| {
            if (err == error.FileNotFound and previous != null) break :paths &.{};
            return try terminal.fail(init.io, "Cannot open test directory {f} [{s}]", .{ terminal.text(root), @errorName(err) });
        };
        defer directory.close(init.io);
        const names = try ProjectSources.collectAlloc(scratch, init.io, directory, root);
        break :paths names.items.items;
    };
    if (paths.len == 0) {
        if (previous != null) return runner.run(init, &.{}, run_options);
        return try terminal.fail(init.io, "No Solidity test sources found", .{});
    }
    const included = try @import("native_test_skip.zig").filter(scratch, foundry.skip, project.project_root, record.cwd, paths);
    if (included.len == 0) return runner.run(init, &.{}, run_options);
    var sources = try CompileInput.loadSourcesAt(init.gpa, init.io, included, project.project_root);
    defer sources.deinit();
    var filtered_sources: std.array_hash_map.String(void) = .empty;
    defer filtered_sources.deinit(scratch);
    const test_sources = if (run_options.match_contract) |filter| selected: {
        var selected: std.ArrayList(CompileInput.Source) = .empty;
        for (sources.sources) |source| {
            if (try runner.sourceMatches(init.gpa, source.name, source.content, filter)) {
                try selected.append(scratch, source);
            } else try filtered_sources.put(scratch, source.name, {});
        }
        break :selected selected.items;
    } else sources.sources;
    if (test_sources.len == 0) return runner.run(init, &.{}, run_options);
    const remappings = try CompileInput.readRemappingsAlloc(init.gpa, init.io, project.project_root);
    defer if (remappings) |contents| init.gpa.free(contents);
    const metadata_hash = if (args.@"bytecode-hash") |hash| try test_config.parseMetadataHash(hash) else foundry.metadata_hash;
    const cbor_metadata = if (args.@"no-cbor-metadata" != 0) false else foundry.cbor_metadata;
    const input_settings: CompileInput.Options = .{
        .remappings = try loader.testRemappings(scratch, project.project_root, foundry, remappings),
        .native_tests = true,
        .evm_version = runtime.codegen.name(),
        .optimizer_runs = args.@"optimizer-runs" orelse foundry.optimizer_runs orelse 200,
        .metadata_hash = metadata_hash,
        .cbor_metadata = cbor_metadata,
    };
    const input = try CompileInput.buildAlloc(init.gpa, test_sources, input_settings);
    defer init.gpa.free(input);
    const started = std.Io.Clock.awake.now(init.io);
    var progress: runner.Progress = .{
        .io = init.io,
        .human = !run_options.json,
        .live = args.@"no-progress" == 0,
        .started = started,
        .compile_limit = compile_jobs,
    };
    defer progress.finish();
    run_options.progress = if (progress.human) &progress else null;
    var compile_options: CompileOptions = .{
        .parallel = project.enabled,
        .jobs = project.jobs,
        .project_root = project.project_root,
        .security_root = project.security_root,
        .cache = project.cache,
        .test_response_cache = true,
        .test_progress = run_options.progress,
    };
    var resources: NativeTestResources = .{
        .init = init,
        .sources = test_sources,
        .settings = input_settings,
        .solc_version = solc_version,
        .options = compile_options,
        .loader = &loader,
    };
    resources.options.test_progress = null;
    var services: TestServices.Services = .{
        .arena = .init(init.gpa),
        .io = init.io,
        .project_root = project.project_root,
        .read_paths = read_paths,
        .context = &resources,
        .compile = NativeTestResources.compile,
        .read = NativeTestResources.read,
    };
    defer services.deinit();
    run_options.services = &services;
    var overlap: runner.Overlap = .{ .init = init, .options = run_options, .arena = .init(init.gpa) };
    defer overlap.deinit();
    const budget = @max(compile_jobs, test_jobs);
    const start_limit = if (project.workerLimit(budget, 0)) |limit| limit.jobs(1) else budget;
    const artifact_sink = if (args.overlap != 0 and !run_options.show_logs and start_limit > 1) overlap.start() else null;
    if (artifact_sink != null) {
        run_options.overlap = &overlap;
        progress.compile_limit = @min(compile_jobs, budget - 1);
        if (compile_options.parallel) compile_options.jobs = progress.compile_limit;
    }
    if (artifact_sink != null or project.adaptive != null) {
        // On-demand artifact compilation runs in the requesting test's slot.
        resources.options.parallel = false;
        resources.options.jobs = null;
    }
    try progress.begin(progress.human and progress.live and
        !std.mem.eql(u8, init.environ_map.get("TERM") orelse "", "dumb") and
        try std.Io.File.stderr().isTty(init.io));
    var compiler_profiler = if (profile_path != null) Profiler.init(init.gpa, init.io) else undefined;
    const profiler = if (profile_path != null) &compiler_profiler else null;
    defer if (profiler) |value| value.deinit();
    var output = try compileOnce(init, .{
        .input = input,
        .solc_version = solc_version,
        .progress = progress.reporter(),
        .worker_limit = project.workerLimit(progress.compile_limit, @intFromBool(artifact_sink != null)),
        .native_test_selection = .{
            .match_contract = run_options.match_contract,
            .match_test = run_options.match_test,
            .invariants_enabled = run_options.invariant.runs != 0 and run_options.invariant.depth != 0,
            .artifact_sink = artifact_sink,
            .filtered_sources = filtered_sources,
            .warning_paths = .{ .project_root = project.project_root, .ignored = foundry.ignored_warnings_from },
        },
    }, compile_options, &loader, profiler);
    defer output.deinit();
    const compilation = try std.json.parseFromSliceLeaky(runner.Compilation, scratch, output.bytes, .{ .ignore_unknown_fields = true });
    // Replay retains the artifact catalog available in the original run.
    var catalog_options = run_options;
    catalog_options.rerun = null;
    const catalog = if (try runner.needsInvariantCatalog(scratch, &compilation, catalog_options))
        try runner.Catalog.init(scratch, &compilation)
    else
        null;
    run_options.catalog = catalog orelse .{};
    services.catalog = catalog;
    run_options.compile_ns = runner.elapsed(init.io, started);
    if (profile_path) |path| {
        const report = try compiler_profiler.reportJsonAlloc(init.gpa);
        defer init.gpa.free(report);
        try writeOutput(init.io, path, report);
    }
    return runner.run(init, &compilation, run_options);
}

fn testHistoryPath(init: std.process.Init, arena: std.mem.Allocator, project: ParallelOptions) ![]const u8 {
    const directory = try artifactCacheDirectoryPathAlloc(init, project.project_root);
    defer init.gpa.free(directory);
    const path = try std.Io.Dir.path.join(arena, &.{ directory, "last-test-failures-v1.json" });
    if (pathContainedBy(project.security_root, path)) return error.CacheDirectoryInsideProject;
    if (!try prepareTrustedArtifactCacheDirectory(arena, init.io, path, project.security_root))
        return error.TestHistoryUnavailable;
    return path;
}

// Rebuild replay arguments from parsed values so option-like paths and private
// test environment assignments retain their argument boundaries.
fn testRerunArgs(arena: std.mem.Allocator, parsed: anytype, global_no_cache: bool, global_version: ?SolcVersion) ![]const []const u8 {
    var args: std.ArrayList([]const u8) = .empty;
    errdefer args.deinit(arena);
    if (global_no_cache and parsed.args.@"no-cache" == 0) try args.append(arena, "--no-cache");
    if (global_version) |version| if (parsed.args.@"solc-version" == null)
        try args.appendSlice(arena, &.{ "--solc-version", version.number() });
    inline for (test_params) |param| {
        const name = comptime param.names.long orelse continue;
        if (comptime std.mem.eql(u8, name, "rerun") or std.mem.eql(u8, name, "rerun-failed") or std.mem.eql(u8, name, "fuzz-seed") or
            std.mem.eql(u8, name, "profile-optimizer") or std.mem.eql(u8, name, "test-env") or
            std.mem.eql(u8, name, "allow-fork-rpc")) continue;
        const flag = "--" ++ name;
        const value = @field(parsed.args, name);
        switch (param.takes_value) {
            .none => if (value != 0) try args.append(arena, flag),
            .one => if (value) |v| {
                const text = if (@typeInfo(@TypeOf(v)) == .int) try arena.print("{d}", .{v}) else v;
                try args.appendSlice(arena, &.{ flag, text });
            },
            .many => for (value) |v| try args.appendSlice(arena, &.{ flag, v }),
        }
    }
    if (parsed.positionals[0].len != 0) {
        try args.append(arena, "--");
        try args.appendSlice(arena, parsed.positionals[0]);
    }
    return args.items;
}

const TestServices = @import("native_test_services.zig");

fn testReadPaths(arena: std.mem.Allocator, io: std.Io, project_root: []const u8, requested: []const []const u8) ![]const []const u8 {
    if (requested.len == 0) {
        const cwd = try std.Io.Dir.cwd().realPathFileAlloc(io, ".", arena);
        // Only the intersection of the project and the invocation directory is readable.
        if (pathContainedBy(cwd, project_root)) return arena.dupe([]const u8, &.{project_root});
        if (pathContainedBy(project_root, cwd)) return arena.dupe([]const u8, &.{cwd});
        return &.{};
    }
    const paths = try arena.alloc([]const u8, requested.len);
    for (requested, paths) |path, *resolved| {
        resolved.* = try std.Io.Dir.path.resolveAlloc(arena, &.{ project_root, path });
        if (!pathContainedBy(project_root, resolved.*)) return error.TestReadOutsideProject;
    }
    return paths;
}

const NativeTestResources = struct {
    init: std.process.Init,
    sources: []const CompileInput.Source,
    settings: CompileInput.Options,
    solc_version: SolcVersion,
    options: CompileOptions,
    loader: *FileSourceLoader,

    fn compile(context: *anyopaque, allocator: std.mem.Allocator, query: TestServices.Query) ![]u8 {
        const self: *NativeTestResources = @ptrCast(@alignCast(context));
        var options = self.settings;
        options.native_tests = false;
        options.native_test_catalog = query == .catalog;
        if (query == .artifact) options.test_artifact = .{ .source = query.artifact.source, .name = query.artifact.name };
        const input = try CompileInput.buildAlloc(self.init.gpa, self.sources, options);
        defer self.init.gpa.free(input);
        self.loader.reset();
        var output = try compileOnce(self.init, .{ .input = input, .solc_version = self.solc_version }, self.options, self.loader, null);
        defer output.deinit();
        return allocator.dupe(u8, output.bytes);
    }

    fn read(context: *anyopaque, allocator: std.mem.Allocator, absolute: []const u8) ![]u8 {
        const self: *NativeTestResources = @ptrCast(@alignCast(context));
        self.loader.reset();
        return switch (try self.loader.readAuthorizedCandidateAlloc(allocator, absolute)) {
            .contents => |data| data,
            .not_found => error.TestFileNotFound,
            .denied => error.TestFileReadDenied,
            .too_large => error.TestFileTooLarge,
        };
    }
};

const browser_disabled_message = "The web browser is disabled in this build. Rebuild with zig build -Dbrowser=true.\n";

fn browserDisabled(io: std.Io) !void {
    try std.Io.File.stderr().writeStreamingAll(io, browser_disabled_message);
    return error.BrowserDisabled;
}

fn browseCommand(init: std.process.Init, iterator: *std.process.Args.Iterator, global_no_cache: bool, global_solc_version: SolcVersion) !void {
    if (!browser_enabled) return browserDisabled(init.io);
    const BrowserStore = @import("browser/store.zig").Store;
    const BrowserServer = @import("browser/server.zig");
    const Capture = @import("browser/capture.zig").Capture;
    var diagnostic: clap.Diagnostic = .{};
    var result = clap.parseEx(clap.Help, &browse_params, browse_parsers, iterator, .{ .allocator = init.gpa, .diagnostic = &diagnostic }) catch |err| {
        try diagnostic.reportToFile(init.io, .stderr(), err);
        return err;
    };
    defer result.deinit();
    if (result.args.help != 0) {
        try std.Io.File.stdout().writeStreamingAll(init.io, "usage: oksolc browse [--request FILE | SOURCE...] [--database FILE] [--port 8080]\n\nCompile sources, import output with --request and --import-output, or reopen saved snapshots.\nDefaults to .oksolc/browser.sqlite in the nearest project root (oksolc.toml or .git).\nThe server binds only to 127.0.0.1. Open the private link printed at startup.\nBrowser compilation requests source ASTs for navigation.\n\n");
        return clap.helpToFile(init.io, .stdout(), clap.Help, &browse_params, .{});
    }
    const solc_version = try selectSolcVersion(init.io, result.args.@"solc-version", global_solc_version);
    const paths = result.positionals[0];
    const has_input = result.args.request != null or paths.len != 0;
    if (result.args.request != null and paths.len != 0) return error.ConflictingBrowseInputs;
    if (result.args.@"import-output" != null and result.args.request == null) return error.ImportRequiresRequest;
    const compiling = has_input and result.args.@"import-output" == null;
    if (!compiling and result.args.@"profile-optimizer" != null) return error.ProfileRequiresCompilation;
    const port = result.args.port orelse 8080;
    if (port == 0) return error.InvalidPort;
    try validateSourcePathArguments(result.args.@"base-path", result.args.@"include-path");
    const database_path = try browserDatabasePathAlloc(init, result.args.database, result.args.@"base-path");
    defer init.gpa.free(database_path);
    var store = try BrowserStore.open(init.gpa, init.io, database_path);
    defer store.deinit();
    if (has_input) {
        var resolved: ?ParallelOptions = if (compiling) try resolveParallelOptions(
            init,
            .{ .base_path = result.args.@"base-path" },
            JobOptions.from(result.args),
            global_no_cache or result.args.@"no-cache" != 0,
        ) else null;
        defer if (resolved) |*options| options.deinit();
        const request = if (result.args.request) |path| read: {
            const original = try readInputAlloc(init, path);
            defer init.gpa.free(original);
            break :read if (result.args.@"import-output" != null) try init.gpa.dupe(u8, original) else try CompileInput.withAstAlloc(init.gpa, original);
        } else source: {
            var loaded = try CompileInput.loadSourcesAt(init.gpa, init.io, paths, resolved.?.project_root);
            defer loaded.deinit();
            const remappings = try CompileInput.readRemappingsAlloc(init.gpa, init.io, resolved.?.project_root);
            defer if (remappings) |contents| init.gpa.free(contents);
            break :source try CompileInput.buildAlloc(init.gpa, loaded.sources, .{ .ast = true, .remappings = remappings });
        };
        defer init.gpa.free(request);
        if (result.args.@"import-output") |path| {
            const output = try readDocumentAlloc(init, path, @import("browser/store.zig").max_document_bytes);
            defer init.gpa.free(output);
            _ = try store.importCompilation(init.gpa, result.args.request.?, .imported, request, output, &.{});
        } else {
            const options = &resolved.?;
            const jobs = if (options.enabled) options.jobs orelse defaultParallelJobs() else 1;
            var backend: std.Io.Threaded = undefined;
            const compiler_io: ?std.Io = if (options.enabled) io: {
                backend = .init(std.heap.smp_allocator, .{ .async_limit = .limited(jobs - 1) });
                break :io backend.io();
            } else null;
            defer if (options.enabled) backend.deinit();
            var loader = try FileSourceLoader.init(init.gpa, init.io, .{
                .base_path = if (result.args.request == null) options.project_root else result.args.@"base-path" orelse ".",
                .include_paths = result.args.@"include-path",
                .allow_paths = result.args.@"allow-paths",
            });
            defer loader.deinit();
            var capture: Capture = .{ .allocator = init.gpa, .loader = loader.interface() };
            defer capture.deinit();
            var session = try WorkflowSession.init(init, options.project_root, options.security_root, options.cache);
            defer session.deinit();
            var profiler = Profiler.init(init.gpa, init.io);
            defer profiler.deinit();
            session.setOptimizerProfiler(if (result.args.@"profile-optimizer" != null) &profiler else null);
            var output = try session.compiler().compile(init.gpa, .{
                .input = request,
                .solc_version = solc_version,
                .io = compiler_io,
                .worker_limit = options.workerLimit(jobs, 0),
                .source_loader = capture.interface(),
            });
            defer output.deinit();
            const captured = try capture.listAlloc(init.gpa);
            defer init.gpa.free(captured);
            _ = try store.importCompilation(init.gpa, result.args.request orelse paths[0], .compiled, request, output.bytes, captured);
            if (result.args.@"profile-optimizer") |path| {
                const report = try profiler.reportJsonAlloc(init.gpa);
                defer init.gpa.free(report);
                try writeOutput(init.io, path, report);
            }
        }
    }
    // Every compilation owner is destroyed before the server starts.
    try BrowserServer.run(init.gpa, init.io, &store, port, null);
}

fn browserDatabasePathAlloc(init: std.process.Init, explicit: ?[]const u8, base_path: ?[]const u8) ![]u8 {
    if (explicit) |path| return init.gpa.dupe(u8, path);
    const project_root = try projectRootAlloc(init, .{ .base_path = base_path });
    defer init.gpa.free(project_root);
    const directory_path = try std.Io.Dir.path.join(init.gpa, &.{ project_root, ".oksolc" });
    defer init.gpa.free(directory_path);
    const directory = try OutputPath.openDirectory(init.io, directory_path, secure_directory_permissions);
    defer directory.close(init.io);
    return std.Io.Dir.path.join(init.gpa, &.{ directory_path, "browser.sqlite" });
}

fn serveCommand(
    init: std.process.Init,
    iterator: *std.process.Args.Iterator,
    global_no_cache: bool,
    global_solc_version: SolcVersion,
) !void {
    var diagnostic: clap.Diagnostic = .{};
    var result = clap.parseEx(
        clap.Help,
        &serve_params,
        serve_parsers,
        iterator,
        .{ .allocator = init.gpa, .diagnostic = &diagnostic },
    ) catch |err| {
        try diagnostic.reportToFile(init.io, .stderr(), err);
        return err;
    };
    defer result.deinit();

    if (result.args.help != 0) return writeServeHelp(init.io);
    const solc_version = try selectSolcVersion(init.io, result.args.@"solc-version", global_solc_version);
    if (!browser_enabled and result.args.browse != 0) return browserDisabled(init.io);
    if (result.args.stdio != 0 and (result.args.@"source-path" != null or
        result.args.@"poll-ms" != null or result.args.browse != 0))
        return error.ConflictingServeModes;
    if (result.args.browse == 0 and (result.args.database != null or result.args.port != null)) return error.BrowserOptionsRequireBrowse;
    const port = result.args.port orelse 8080;
    if (port == 0) return error.InvalidPort;
    try validateSourcePathArguments(
        result.args.@"base-path",
        result.args.@"include-path",
    );
    var options = try resolveParallelOptions(
        init,
        .{ .base_path = result.args.@"base-path" },
        JobOptions.from(result.args),
        global_no_cache or result.args.@"no-cache" != 0,
    );
    defer options.deinit();
    const jobs = if (options.enabled)
        options.jobs orelse defaultParallelJobs()
    else
        1;

    var parallel_backend: std.Io.Threaded = undefined;
    const compiler_io: ?std.Io = if (options.enabled) io: {
        parallel_backend = .init(std.heap.smp_allocator, .{
            .async_limit = .limited(jobs - 1),
        });
        break :io parallel_backend.io();
    } else null;
    defer if (options.enabled) parallel_backend.deinit();

    const defer_session = result.args.stdio == 0 and result.args.browse != 0 and options.cache.enabled;
    var session = if (defer_session)
        WorkflowSession{ .memory = solidity.CompilerSession.init(init.gpa) }
    else
        try WorkflowSession.init(init, options.project_root, options.security_root, options.cache);
    defer session.deinit();
    if (result.args.stdio == 0) {
        const source_path = result.args.@"source-path" orelse options.source_path;
        try ProjectSources.validatePath(source_path);
        const poll_ms = result.args.@"poll-ms" orelse default_watch_poll_milliseconds;
        if (poll_ms == 0 or poll_ms > std.math.maxInt(i64)) return error.InvalidPollInterval;
        const directory_path = try std.Io.Dir.path.resolveAlloc(init.gpa, &.{ options.project_root, source_path });
        defer init.gpa.free(directory_path);
        if (!pathContainedBy(options.project_root, directory_path)) return error.InvalidSourcePath;
        const prefix = std.mem.trimStart(u8, directory_path[options.project_root.len..], "/\\");
        var loader = try FileSourceLoader.init(init.gpa, init.io, .{
            .base_path = options.project_root,
            .include_paths = result.args.@"include-path",
            .allow_paths = result.args.@"allow-paths",
        });
        defer loader.deinit();
        var store: ?@import("browser/store.zig").Store = if (browser_enabled and result.args.browse != 0) store: {
            const database_path = try browserDatabasePathAlloc(init, result.args.database, options.project_root);
            defer init.gpa.free(database_path);
            break :store try @import("browser/store.zig").Store.open(init.gpa, init.io, database_path);
        } else null;
        defer if (store) |*value| value.deinit();
        var live: BrowserLive = .{
            .io = init.io,
            .source_path = if (prefix.len == 0) "." else prefix,
            .snapshot = .{ .state = .{ .phase = .starting }, .latest = if (store) |*value| try value.latest() else null },
        };
        // Browser snapshots have a separate reuse policy. --no-cache skips both.
        const resume_key = if (store != null and !global_no_cache and result.args.@"no-cache" == 0 and solidity.incremental.CompilerFingerprint.current().isPersistentSafe())
            options.cache.authentication_key orelse loadOrCreateCacheAuthenticationKey(init, options.security_root) catch |err| switch (err) {
                error.OutOfMemory, error.InvalidCacheAuthenticationKey => return err,
                else => null,
            }
        else
            null;
        var service: SourceService = .{
            .allocator = init.gpa,
            .solc_version = solc_version,
            .io = init.io,
            .compiler_io = compiler_io,
            .worker_limit = options.workerLimit(jobs, 0),
            .compiler = session.compiler(),
            .deferred_session = if (defer_session) .{ .owner = &session, .process_init = init, .security_root = options.security_root, .cache_policy = options.cache } else null,
            .loader = &loader,
            .directory_path = directory_path,
            .project_root = options.project_root,
            .prefix = prefix,
            .poll_ms = poll_ms,
            .store = if (store) |*value| value else null,
            .live = if (store != null) &live else null,
            .resume_key = resume_key,
            .jobs = jobs,
        };
        defer service.deinit();
        if (browser_enabled) if (store) |*value| {
            var future = try init.io.concurrent(SourceService.run, .{&service});
            const browser_result = @import("browser/server.zig").run(init.gpa, init.io, value, port, &live);
            // Join the watcher before propagating either task's result.
            const watcher_result = future.cancel(init.io);
            try browser_result;
            return watcher_result catch |err| switch (err) {
                error.Canceled => {},
                else => return err,
            };
        };
        try service.update();
        return service.run();
    }
    const filesystem_roots_configured = result.args.@"base-path" != null or
        result.args.@"include-path".len != 0 or
        result.args.@"allow-paths" != null;
    var loader_state: ?FileSourceLoader = if (filesystem_roots_configured)
        try FileSourceLoader.init(init.gpa, init.io, .{
            .base_path = result.args.@"base-path",
            .include_paths = result.args.@"include-path",
            .allow_paths = result.args.@"allow-paths",
        })
    else
        null;
    defer if (loader_state) |*loader| loader.deinit();
    var read_buffer: [16 * 1024]u8 = undefined;
    var reader = std.Io.File.stdin().reader(init.io, &read_buffer);
    var write_buffer: [16 * 1024]u8 = undefined;
    var writer = std.Io.File.stdout().writer(init.io, &write_buffer);

    while (try readServeFrameAlloc(&reader.interface, init.gpa)) |input| {
        defer init.gpa.free(input);
        if (loader_state) |*loader| loader.reset();
        var output = try compileServeRequest(session.compiler(), init.gpa, .{
            .input = input,
            .solc_version = solc_version,
            .io = compiler_io,
            .worker_limit = options.workerLimit(jobs, 0),
            .source_loader = if (loader_state) |*loader|
                loader.interface()
            else
                null,
        });
        defer output.deinit();
        try writeServeFrame(&writer.interface, output.bytes);
        try writer.interface.flush();
    }
}

/// One owner retains the compiler session and the last observed read set.
/// Polling uses contents, so same-size edits and coarse timestamps are safe.
const SourceService = struct {
    const Capture = @import("browser/capture.zig").Capture;
    const Resume = @import("browser/resume.zig");
    allocator: std.mem.Allocator,
    io: std.Io,
    compiler_io: ?std.Io,
    worker_limit: ?WorkerLimit = null,
    compiler: solidity.standard_json.Compiler,
    solc_version: SolcVersion = SolcVersion.default,
    /// Created by this worker only after workspace publication and a snapshot
    /// miss. All borrowed process/configuration state outlives the worker join.
    deferred_session: ?struct {
        owner: *WorkflowSession,
        process_init: std.process.Init,
        security_root: []const u8,
        cache_policy: CachePolicy,
    } = null,
    loader: *FileSourceLoader,
    directory_path: []const u8,
    project_root: []const u8,
    prefix: []const u8,
    poll_ms: u64,
    names: ?ProjectSources.Names = null,
    capture: ?Capture = null,
    remappings: ?[]const u8 = null,
    store: ?*@import("browser/store.zig").Store = null,
    live: ?*BrowserLive = null,
    resume_key: ?Resume.Key = null,
    jobs: usize = 1,
    /// One completed compiler result awaiting publication. The request and full
    /// callback read set belong to this owner, never to an update's scratch arena.
    pending: ?struct {
        input: []u8,
        output: solidity.standard_json.Output,
        capture: Capture,
    } = null,

    fn discardPending(self: *SourceService) void {
        if (self.pending) |*pending| {
            self.allocator.free(pending.input);
            pending.output.deinit();
            pending.capture.deinit();
            self.pending = null;
        }
    }

    fn deinit(self: *SourceService) void {
        self.discardPending();
        if (self.names) |*names| names.deinit();
        if (self.capture) |*capture| capture.deinit();
        if (self.remappings) |text| self.allocator.free(text);
    }

    fn contextDigest(self: *SourceService, allocator: std.mem.Allocator) ![64]u8 {
        const Root = struct { path: []const u8, lookup: bool };
        const roots = try allocator.alloc(Root, self.loader.roots.items.len);
        defer allocator.free(roots);
        for (self.loader.roots.items, roots) |root, *entry| entry.* = .{ .path = root.canonical_path, .lookup = root.lookup };
        const fingerprint = solidity.incremental.CompilerFingerprint.current();
        const context = try std.json.Stringify.valueAlloc(allocator, .{
            .compiler = std.fmt.bytesToHex(fingerprint.bytes()[0..32].*, .lower),
            .solc_version = self.solc_version.number(),
            .project = self.project_root,
            .source_path = self.directory_path,
            .roots = roots,
            .max_source_bytes = self.loader.max_total_bytes,
            .parallel = self.compiler_io != null,
            .jobs = self.jobs,
        }, .{});
        defer allocator.free(context);
        return @import("browser/store.zig").digest(context);
    }

    fn tryResume(self: *SourceService, context: []const u8, input: []const u8, capture: *Capture) !?i64 {
        // SQL/parser copies die before a miss starts the compiler. Only replayed
        // source bytes owned by the invocation allocator can move out.
        var arena = std.heap.ArenaAllocator.init(self.allocator);
        defer arena.deinit();
        const allocator = arena.allocator();
        self.live.?.set(.{ .phase = .checking });
        const candidate = try self.store.?.resumeAlloc(allocator, context) orelse return null;
        if (!std.mem.eql(u8, input, candidate.request) or !Resume.authentic(self.resume_key.?, candidate)) return null;
        self.loader.reset();
        defer self.loader.reset();
        var replay: Capture = .{ .allocator = self.allocator, .loader = self.loader.interface() };
        defer replay.deinit();
        if (!try replay.restore(allocator, candidate.receipt.manifest) or !replay.includes(capture)) return null;
        std.mem.swap(Capture, capture, &replay);
        return candidate.id;
    }

    fn run(self: *SourceService) anyerror!void {
        return self.runLoop() catch |err| {
            if (self.live) |live| live.set(.{ .phase = .stopped, .failure = @errorName(err) });
            return err;
        };
    }

    fn runLoop(self: *SourceService) anyerror!void {
        var last_error: ?anyerror = null;
        var initial = self.names == null;
        while (true) {
            if (!initial) try std.Io.sleep(self.io, .fromMilliseconds(@intCast(self.poll_ms)), .awake);
            initial = false;
            self.update() catch |err| {
                if (err == error.Canceled) return error.Canceled;
                if (last_error) |previous| if (previous == err) continue;
                last_error = err;
                var buffer: [512]u8 = undefined;
                const message = if (self.pending) |pending|
                    try std.mem.print(&buffer, "oksolc serve: {s}; completed output retained (request {d} bytes, output {d} bytes), retrying publication.\n", .{ @errorName(err), pending.input.len, pending.output.bytes.len })
                else
                    try std.mem.print(&buffer, "oksolc serve: {s}; last output is stale, retrying.\n", .{@errorName(err)});
                try std.Io.File.stderr().writeStreamingAll(self.io, message);
                continue;
            };
            if (last_error != null) try std.Io.File.stderr().writeStreamingAll(self.io, "oksolc serve: source watching recovered.\n");
            last_error = null;
        }
    }

    fn compileAndPublish(self: *SourceService, scratch: std.mem.Allocator, input: []const u8, capture: *Capture, context: ?[64]u8) !void {
        if (self.deferred_session) |pending| {
            const replacement = try WorkflowSession.init(pending.process_init, self.project_root, pending.security_root, pending.cache_policy);
            pending.owner.deinit();
            pending.owner.* = replacement;
            self.compiler = pending.owner.compiler();
            self.deferred_session = null;
        }
        if (self.pending == null) {
            // Allocate the retained request before starting expensive work, so
            // an allocation failure cannot discard an already finished result.
            const owned_input = try self.allocator.dupe(u8, input);
            errdefer self.allocator.free(owned_input);
            // Each request has its own loader budget. Capture keeps the read set
            // consistent for publication, including source edits.
            self.loader.reset();
            const output = try self.compiler.compile(self.allocator, .{
                .input = input,
                .solc_version = self.solc_version,
                .progress = if (self.live) |live| live.reporter() else null,
                .io = self.compiler_io,
                .worker_limit = self.worker_limit,
                .source_loader = capture.interface(),
            });
            self.pending = .{
                .input = owned_input,
                .output = output,
                .capture = .{ .allocator = self.allocator, .loader = self.loader.interface() },
            };
        } else {
            std.debug.assert(std.mem.eql(u8, self.pending.?.input, input));
            // update checked the complete read set before selecting this phase.
            std.mem.swap(Capture, capture, &self.pending.?.capture);
            self.pending.?.capture.deinit();
            self.pending.?.capture = .{ .allocator = self.allocator, .loader = self.loader.interface() };
        }
        // A failed save moves the exact read set alongside the finished output.
        // The next poll retries publication, including after a rolled-back SQL
        // transaction, without invoking the compiler again for unchanged inputs.
        errdefer std.mem.swap(Capture, capture, &self.pending.?.capture);
        const output = self.pending.?.output;
        if (self.store) |store| {
            self.live.?.set(.{ .phase = .publishing });
            const captured = try capture.listAlloc(scratch);
            const manifest = if (context != null) try capture.manifestAlloc(scratch) else null;
            const tag = if (manifest) |value| Resume.seal(self.resume_key.?, &context.?, input, output.bytes, value) else null;
            const receipt: ?@import("browser/store.zig").Receipt = if (manifest) |value| .{ .context = &context.?, .manifest = value, .seal = &tag.? } else null;
            const id = try store.publish(self.allocator, if (self.prefix.len == 0) "." else self.prefix, .compiled, input, output.bytes, captured, receipt);
            self.live.?.published(id, false);
        } else {
            try writeOutput(self.io, null, output.bytes);
            if (!std.mem.endsWith(u8, output.bytes, "\n")) try std.Io.File.stdout().writeStreamingAll(self.io, "\n");
        }
        self.discardPending();
    }

    fn update(self: *SourceService) !void {
        return self.updateSources() catch |err| {
            if (self.live) |live| live.set(.{ .phase = .stale, .failure = @errorName(err) });
            return err;
        };
    }

    fn updateSources(self: *SourceService) !void {
        // Loader capabilities are pinned directory handles. A moved project or
        // include root must not keep supplying bytes from its old location.
        for (self.loader.roots.items) |root| {
            var buffer: [std.Io.Dir.max_path_bytes]u8 = undefined;
            const length = try root.directory.realPath(self.io, &buffer);
            if (!std.mem.eql(u8, root.canonical_path, buffer[0..length])) return error.SourceRootChanged;
        }
        // Settings, projected roots and request JSON share one phase lifetime.
        var arena = std.heap.ArenaAllocator.init(self.allocator);
        defer arena.deinit();
        const scratch = arena.allocator();
        var directory = try self.loader.openCanonicalDirectory(self.directory_path, true);
        defer directory.close(self.io);
        var names = try ProjectSources.collectRootsAlloc(self.allocator, self.io, &.{.{ .directory = directory, .prefix = self.prefix }});
        defer names.deinit();
        const remappings_root = for (self.loader.roots.items) |root| {
            if (std.mem.eql(u8, root.canonical_path, self.project_root)) break root.directory;
        } else return error.SourceRootChanged;
        var remappings = try CompileInput.readRemappingsAtAlloc(self.allocator, self.io, remappings_root);
        defer if (remappings) |text| self.allocator.free(text);
        self.loader.reset();
        if (self.names) |previous| {
            if (optionalTextEqual(self.remappings, remappings) and
                previous.eql(names) and !try self.capture.?.changed(self.allocator))
            {
                self.discardPending();
                if (self.live) |live| live.set(.{});
                return;
            }
        }
        // Once a new revision starts, the previous successful read set cannot
        // justify the current page after a save failure. Reverting an edit
        // must restore that page.
        if (self.names) |*previous| previous.deinit();
        self.names = null;
        if (self.live) |live| live.set(.{ .phase = .reading, .total_items = names.items.items.len });
        self.loader.reset();
        var capture: Capture = .{ .allocator = self.allocator, .loader = self.loader.interface() };
        defer capture.deinit();
        // Nothing borrowed from the request arena survives publication or the
        // compilation's join. Captured source bytes have separate ownership.
        const roots = try scratch.alloc(CompileInput.Source, names.items.items.len);
        for (names.items.items, roots, 0..) |name, *root, index| {
            const read = try capture.interface().read(scratch, "source", name);
            if (read != .contents) return error.SourceReadFailed;
            root.* = .{ .name = name, .content = read.contents };
            if (self.live) |live| live.set(.{ .phase = .reading, .completed_items = index + 1, .total_items = roots.len });
        }
        const input = try CompileInput.buildAlloc(scratch, roots, .{ .ast = true, .remappings = remappings });
        const context = if (self.store != null and self.resume_key != null) try self.contextDigest(scratch) else null;
        if (self.pending) |*pending| {
            self.loader.reset();
            if (!std.mem.eql(u8, input, pending.input) or
                !pending.capture.includes(&capture) or try pending.capture.changed(self.allocator))
                self.discardPending();
        }
        if (self.pending == null) if (self.store) |store| {
            try store.replaceWorkspace(try capture.listAlloc(scratch));
            self.live.?.workspaceChanged();
        };
        const reused = if (self.pending == null and context != null) try self.tryResume(&context.?, input, &capture) else null;
        if (reused) |id| {
            self.live.?.published(id, true);
        } else {
            try self.compileAndPublish(scratch, input, &capture, context);
        }
        if (self.live) |live| live.set(.{});
        // Publication succeeded: move ownership, retaining only the new read
        // set so dependencies removed by an edit stop triggering compilation.
        if (self.names) |*previous| previous.deinit();
        self.names = names;
        names = .{ .allocator = self.allocator };
        if (self.capture) |*previous| previous.deinit();
        self.capture = capture;
        capture = .{ .allocator = self.allocator, .loader = self.loader.interface() };
        if (self.remappings) |previous| self.allocator.free(previous);
        self.remappings = remappings;
        remappings = null;
    }
};

fn optionalTextEqual(left: ?[]const u8, right: ?[]const u8) bool {
    return if (left) |previous| if (right) |current| std.mem.eql(u8, previous, current) else false else right == null;
}

/// Resolve existing components before collapsing `..`, including paths whose
/// missing directories will be created by atomic output publication.
fn canonicalWatchPathAlloc(
    allocator: std.mem.Allocator,
    io: std.Io,
    path: []const u8,
) std.Io.Dir.RealPathFileAllocError![:0]u8 {
    return std.Io.Dir.cwd().realPathFileAlloc(io, path, allocator) catch |err| switch (err) {
        error.FileNotFound => missing: {
            const parent_path = std.Io.Dir.path.dirname(path) orelse ".";
            if (std.mem.eql(u8, parent_path, path)) return err;
            const parent = try canonicalWatchPathAlloc(allocator, io, parent_path);
            defer allocator.free(parent);
            const resolved = try std.Io.Dir.path.resolveAlloc(allocator, &.{ parent, std.Io.Dir.path.basename(path) });
            defer allocator.free(resolved);
            break :missing std.Io.Dir.cwd().realPathFileAlloc(io, resolved, allocator) catch |resolved_err| switch (resolved_err) {
                error.FileNotFound => try allocator.dupeSentinel(u8, resolved, 0),
                else => return resolved_err,
            };
        },
        else => return err,
    };
}

fn validateWatchOutput(
    allocator: std.mem.Allocator,
    io: std.Io,
    input_path: []const u8,
    output_path: ?[]const u8,
) !void {
    const destination = output_path orelse return;
    if (std.mem.eql(u8, destination, "-")) return;
    const input = try canonicalWatchPathAlloc(allocator, io, input_path);
    defer allocator.free(input);
    const output = try canonicalWatchPathAlloc(allocator, io, destination);
    defer allocator.free(output);
    // Conservatively reject symlink aliases as well. Distinct hard-link names
    // remain valid: atomic replacement replaces a directory entry, not the
    // shared inode. Comparing inode numbers would reject those safe outputs.
    if (std.mem.eql(u8, input, output)) return error.DuplicateOutputPath;
}

test "watch output validation owns canonical paths across allocation failures" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    try temporary.dir.writeFile(io, .{ .sub_path = "request.json", .data = "{}" });
    const root = try temporary.dir.realPathFileAlloc(io, ".", allocator);
    defer allocator.free(root);
    const input = try std.Io.Dir.path.join(allocator, &.{ root, "request.json" });
    defer allocator.free(input);
    const alias = try std.Io.Dir.path.join(allocator, &.{ root, "missing/../request.json" });
    defer allocator.free(alias);
    const output = try std.Io.Dir.path.join(allocator, &.{ root, "missing/output.json" });
    defer allocator.free(output);
    const Check = struct {
        fn run(failing: std.mem.Allocator, test_io: std.Io, source: []const u8, duplicate: []const u8, destination: []const u8) !void {
            var rejected = false;
            validateWatchOutput(failing, test_io, source, duplicate) catch |err| switch (err) {
                error.DuplicateOutputPath => rejected = true,
                else => return err,
            };
            try std.testing.expect(rejected);
            try validateWatchOutput(failing, test_io, source, destination);
        }
    };
    try std.testing.checkAllAllocationFailures(allocator, Check.run, .{ io, input, alias, output });
    try std.testing.expectError(error.FileNotFound, temporary.dir.statFile(io, "missing", .{}));
}

fn watchCommand(
    init: std.process.Init,
    iterator: *std.process.Args.Iterator,
    global_no_cache: bool,
    global_solc_version: SolcVersion,
) !void {
    var diagnostic: clap.Diagnostic = .{};
    var result = clap.parseEx(
        clap.Help,
        &watch_params,
        watch_parsers,
        iterator,
        .{ .allocator = init.gpa, .diagnostic = &diagnostic },
    ) catch |err| {
        try diagnostic.reportToFile(init.io, .stderr(), err);
        return err;
    };
    defer result.deinit();

    if (result.args.help != 0) return writeWatchHelp(init.io);
    const solc_version = try selectSolcVersion(init.io, result.args.@"solc-version", global_solc_version);
    try validateSourcePathArguments(
        result.args.@"base-path",
        result.args.@"include-path",
    );
    const input_path = result.positionals[0] orelse return error.MissingInput;
    try validateWatchOutput(init.gpa, init.io, input_path, result.args.output);
    const poll_milliseconds = result.args.@"poll-ms" orelse
        default_watch_poll_milliseconds;
    if (poll_milliseconds == 0 or poll_milliseconds > std.math.maxInt(i64))
        return error.InvalidPollInterval;

    var options = try resolveParallelOptions(
        init,
        .{ .base_path = result.args.@"base-path" },
        JobOptions.from(result.args),
        global_no_cache or result.args.@"no-cache" != 0,
    );
    defer options.deinit();
    const jobs = if (options.enabled)
        options.jobs orelse defaultParallelJobs()
    else
        1;
    var parallel_backend: std.Io.Threaded = undefined;
    const compiler_io: ?std.Io = if (options.enabled) io: {
        parallel_backend = .init(std.heap.smp_allocator, .{
            .async_limit = .limited(jobs - 1),
        });
        break :io parallel_backend.io();
    } else null;
    defer if (options.enabled) parallel_backend.deinit();

    var session = try WorkflowSession.init(
        init,
        options.project_root,
        options.security_root,
        options.cache,
    );
    defer session.deinit();
    var loader_state = try FileSourceLoader.init(init.gpa, init.io, .{
        .base_path = result.args.@"base-path" orelse ".",
        .include_paths = result.args.@"include-path",
        .allow_paths = result.args.@"allow-paths",
    });
    defer loader_state.deinit();
    var last_digest: ?solidity.libsolutil.fixed_hash.H256 = null;
    var last_stamp: ?WatchStamp = null;

    while (true) {
        const stamp = try watchStamp(init.io, input_path);
        if (stamp == null) {
            if (last_digest == null) return error.FileNotFound;
        } else if (last_stamp == null or !stamp.?.eql(last_stamp.?)) {
            const input = std.Io.Dir.cwd().readFileAlloc(
                init.io,
                input_path,
                init.gpa,
                .limited(max_input_bytes + 1),
            ) catch |err| switch (err) {
                error.FileNotFound => null,
                else => return err,
            };
            if (input) |bytes| {
                defer init.gpa.free(bytes);
                const digest = solidity.libsolutil.keccak256.keccak256(bytes);
                const changed = if (last_digest) |*previous|
                    !previous.eql(&digest)
                else
                    true;
                last_stamp = stamp;
                if (changed) {
                    loader_state.reset();
                    var output = try session.compiler().compile(init.gpa, .{
                        .input = bytes,
                        .solc_version = solc_version,
                        .io = compiler_io,
                        .worker_limit = options.workerLimit(jobs, 0),
                        .source_loader = loader_state.interface(),
                    });
                    defer output.deinit();
                    // Recheck because directory and symlink aliases can change
                    // during a long-running watch session.
                    try validateWatchOutput(init.gpa, init.io, input_path, result.args.output);
                    try writeOutput(init.io, result.args.output, output.bytes);
                    last_digest = digest;
                }
            } else if (last_digest == null) {
                return error.FileNotFound;
            }
        }

        if (result.args.once != 0) return;
        try std.Io.sleep(
            init.io,
            .fromMilliseconds(@intCast(poll_milliseconds)),
            .awake,
        );
    }
}

fn cacheCommand(
    init: std.process.Init,
    iterator: *std.process.Args.Iterator,
) !void {
    var diagnostic: clap.Diagnostic = .{};
    var result = clap.parseEx(
        clap.Help,
        &cache_params,
        cache_parsers,
        iterator,
        .{ .allocator = init.gpa, .diagnostic = &diagnostic },
    ) catch |err| {
        try diagnostic.reportToFile(init.io, .stderr(), err);
        return err;
    };
    defer result.deinit();
    if (result.args.help != 0) return writeCacheHelp(init.io);

    const operation = result.positionals[0] orelse return writeCacheHelp(init.io);
    const project_root = try projectRootAlloc(init, .{});
    defer init.gpa.free(project_root);
    const security_root = try securityRootAlloc(init.gpa, init.io, project_root);
    defer init.gpa.free(security_root);
    const config = try loadProjectConfig(init, project_root, security_root);
    defer config.deinit(init.gpa);
    const default_store_options: solidity.incremental.SqliteStoreOptions = .{};
    const configured_limits: solidity.incremental.CacheLimits = .{
        .max_entries = config.cache_max_entries orelse
            default_store_options.limits.max_entries,
        .max_bytes = config.cache_max_bytes orelse
            default_store_options.limits.max_bytes,
    };
    const busy_timeout_ms = config.cache_busy_timeout_ms orelse
        default_store_options.busy_timeout_ms;
    const requested_limits: solidity.incremental.CacheLimits = .{
        .max_entries = result.args.@"max-entries" orelse configured_limits.max_entries,
        .max_bytes = if (result.args.@"max-bytes") |value|
            parseByteSize(value) catch return error.InvalidByteSize
        else
            configured_limits.max_bytes,
    };
    const is_stats = std.mem.eql(u8, operation, "stats");
    const is_prune = std.mem.eql(u8, operation, "prune");
    if (!is_stats and !is_prune) return error.UnknownCacheOperation;
    if (is_stats and
        (result.args.@"max-bytes" != null or result.args.@"max-entries" != null))
    {
        return error.CacheLimitsRequirePrune;
    }

    const path = try artifactCachePathAlloc(init, project_root);
    defer init.gpa.free(path);
    if (pathContainedBy(security_root, path))
        return error.CacheDirectoryInsideProject;
    const exists = exists: {
        std.Io.Dir.cwd().access(init.io, path, .{}) catch |err| switch (err) {
            error.FileNotFound => break :exists false,
            else => return err,
        };
        break :exists true;
    };
    if (!exists) return writeJsonLine(init, .{
        .operation = operation,
        .path = path,
        .exists = false,
        .max_entries = requested_limits.max_entries,
        .max_bytes = requested_limits.max_bytes,
    });
    if (!try prepareTrustedArtifactCacheDirectory(
        init.gpa,
        init.io,
        path,
        security_root,
    ))
        return error.CacheDirectoryUnavailable;
    const authentication_key = try loadOrCreateCacheAuthenticationKey(init, security_root);

    var store = try solidity.incremental.SqliteStore.initWithOptions(
        init.gpa,
        init.io,
        path,
        authentication_key,
        .{
            .limits = .unlimited,
            .busy_timeout_ms = busy_timeout_ms,
        },
    );
    defer store.deinit();
    if (is_stats) {
        const summary = try store.summary();
        const physical = try cachePhysicalSizes(init.gpa, init.io, path);
        return writeJsonLine(init, .{
            .operation = operation,
            .path = path,
            .exists = true,
            .entries = summary.entries,
            .logical_bytes = summary.logical_bytes,
            .epoch = summary.epoch,
            .database_bytes = physical.database,
            .wal_bytes = physical.wal,
            .shared_memory_bytes = physical.shared_memory,
            .physical_bytes = physical.total(),
            .max_entries = configured_limits.max_entries,
            .max_bytes = configured_limits.max_bytes,
        });
    }

    const report = try store.prune(requested_limits);
    const physical = try cachePhysicalSizes(init.gpa, init.io, path);
    return writeJsonLine(init, .{
        .operation = operation,
        .path = path,
        .exists = true,
        .before_entries = report.before.entries,
        .before_logical_bytes = report.before.logical_bytes,
        .after_entries = report.after.entries,
        .after_logical_bytes = report.after.logical_bytes,
        .entries_removed = report.entries_removed,
        .logical_bytes_removed = report.logical_bytes_removed,
        .physical_bytes = physical.total(),
        .max_entries = requested_limits.max_entries,
        .max_bytes = requested_limits.max_bytes,
    });
}

fn cleanCommand(
    init: std.process.Init,
    iterator: *std.process.Args.Iterator,
) !void {
    var diagnostic: clap.Diagnostic = .{};
    var result = clap.parseEx(
        clap.Help,
        &clean_params,
        clap.parsers.default,
        iterator,
        .{ .allocator = init.gpa, .diagnostic = &diagnostic },
    ) catch |err| {
        try diagnostic.reportToFile(init.io, .stderr(), err);
        return err;
    };
    defer result.deinit();
    if (result.args.help != 0) return writeCleanHelp(init.io);

    const project_root = try projectRootAlloc(init, .{});
    defer init.gpa.free(project_root);
    const security_root = try securityRootAlloc(init.gpa, init.io, project_root);
    defer init.gpa.free(security_root);
    const cache_path = try artifactCacheDirectoryPathAlloc(init, project_root);
    defer init.gpa.free(cache_path);
    if (pathContainedBy(security_root, cache_path))
        return error.CacheDirectoryInsideProject;
    const removed = try deleteCacheDirectory(init, cache_path, security_root);
    return writeJsonLine(init, .{
        .operation = "clean",
        .project_root = project_root,
        .path = cache_path,
        .removed = removed,
    });
}

const CachePhysicalSizes = struct {
    database: u64,
    wal: u64,
    shared_memory: u64,

    fn total(self: CachePhysicalSizes) u64 {
        return self.database +| self.wal +| self.shared_memory;
    }
};

fn cachePhysicalSizes(
    allocator: std.mem.Allocator,
    io: std.Io,
    database_path: []const u8,
) !CachePhysicalSizes {
    return .{
        .database = try fileSizeOrZero(io, database_path),
        .wal = try suffixedFileSizeOrZero(allocator, io, database_path, "-wal"),
        .shared_memory = try suffixedFileSizeOrZero(
            allocator,
            io,
            database_path,
            "-shm",
        ),
    };
}

fn suffixedFileSizeOrZero(
    allocator: std.mem.Allocator,
    io: std.Io,
    path: []const u8,
    suffix: []const u8,
) !u64 {
    const suffixed = try allocator.print("{s}{s}", .{ path, suffix });
    defer allocator.free(suffixed);
    return fileSizeOrZero(io, suffixed);
}

fn fileSizeOrZero(io: std.Io, path: []const u8) !u64 {
    const stat = std.Io.Dir.cwd().statFile(io, path, .{}) catch |err| switch (err) {
        error.FileNotFound => return 0,
        else => return err,
    };
    if (stat.kind != .file) return error.NotAFile;
    return stat.size;
}

fn installCommand(init: std.process.Init, iterator: *std.process.Args.Iterator) !void {
    const params = comptime clap.parseParamsComptime(
        \\-h, --help           Display library installation help.
        \\--base-path <PATH>   Project directory (default: detected project root).
        \\-j, --jobs <JOBS>    Parallel Git clone jobs (default: 4).
        \\
    );
    var diagnostic: clap.Diagnostic = .{};
    var result = clap.parseEx(clap.Help, &params, .{
        .PATH = clap.parsers.string,
        .JOBS = clap.parsers.int(u16, 10),
    }, iterator, .{ .allocator = init.gpa, .diagnostic = &diagnostic }) catch |err| {
        try diagnostic.reportToFile(init.io, .stderr(), err);
        return err;
    };
    defer result.deinit();
    if (result.args.help != 0) {
        try std.Io.File.stdout().writeStreamingAll(
            init.io,
            "usage: oksolc install [--base-path PATH] [--jobs JOBS]\n\n" ++
                "Use system Git to install submodules selected by remappings.txt, including\n" ++
                "nested dependencies, at the commits recorded by the project. Without\n" ++
                "remappings.txt, install all submodules declared in .gitmodules.\n\n",
        );
        return clap.helpToFile(init.io, .stdout(), clap.Help, &params, .{});
    }
    const jobs = result.args.jobs orelse 4;
    if (jobs == 0) return error.InvalidJobs;
    if (result.args.@"base-path") |path| if (path.len == 0) return error.InvalidBasePath;
    const project_root = try projectRootAlloc(init, .{ .base_path = result.args.@"base-path" });
    defer init.gpa.free(project_root);
    return @import("install.zig").run(init.gpa, init.io, project_root, jobs);
}

fn writeJsonLine(init: std.process.Init, value: anytype) !void {
    const encoded = try std.json.Stringify.valueAlloc(init.gpa, value, .{});
    defer init.gpa.free(encoded);
    var buffer: [4096]u8 = undefined;
    var writer = std.Io.File.stdout().writer(init.io, &buffer);
    try writer.interface.writeAll(encoded);
    try writer.interface.writeByte('\n');
    try writer.interface.flush();
}

fn versionCommand(
    init: std.process.Init,
    iterator: *std.process.Args.Iterator,
    global_solc_version: SolcVersion,
) !void {
    const params = comptime clap.parseParamsComptime(
        \\--solc-version <SOLC>          Target Solidity 0.8.36, 0.8.37, 0.8.38, or 0.8.39.
        \\-h, --help  Display version-command help.
        \\--json      Display product, Solidity compatibility, and build identities as JSON.
        \\
    );
    var diagnostic: clap.Diagnostic = .{};
    var result = clap.parseEx(
        clap.Help,
        &params,
        .{ .SOLC = clap.parsers.string },
        iterator,
        .{ .allocator = init.gpa, .diagnostic = &diagnostic },
    ) catch |err| {
        try diagnostic.reportToFile(init.io, .stderr(), err);
        return err;
    };
    defer result.deinit();

    if (result.args.help != 0) {
        try std.Io.File.stdout().writeStreamingAll(init.io, "usage: oksolc version [--json]\n\n");
        return clap.helpToFile(init.io, .stdout(), clap.Help, &params, .{});
    }
    const solc_version = try selectSolcVersion(init.io, result.args.@"solc-version", global_solc_version);
    if (result.args.json != 0) {
        const version = solidity.libsolidity.@"interface/version";
        return writeJsonLine(init, .{
            .version = version.OksolcVersion,
            .solidity_version = solc_version.number(),
            .compatibility_version = version.compatibilityString(solc_version),
            .build_identity = version.BuildIdentity,
        });
    }
    try writeVersion(init, false, solc_version);
}

fn writeVersion(init: std.process.Init, solc_compatible: bool, solc_version: SolcVersion) !void {
    const version = solidity.libsolidity.@"interface/version";
    var buffer: [256]u8 = undefined;
    var writer = std.Io.File.stdout().writer(init.io, &buffer);
    if (solc_compatible)
        try writer.interface.print(
            "oksolc, a solidity compiler commandline interface\nVersion: {s}\n",
            .{version.compatibilityString(solc_version)},
        )
    else
        try writer.interface.print("oksolc {s} (Solidity {s})\n", .{ version.OksolcVersion, solc_version.number() });
    try writer.interface.flush();
}

const ProjectConfig = struct {
    /// Owned by the allocator supplied to parseProjectConfig/mergeProjectConfig.
    source_path: ?[]const u8 = null,
    parallel: ?bool = null,
    adaptive: ?bool = null,
    jobs: ?usize = null,
    cache: ?bool = null,
    cache_max_bytes: ?u64 = null,
    cache_max_entries: ?u64 = null,
    cache_busy_timeout_ms: ?u32 = null,

    fn deinit(self: ProjectConfig, allocator: std.mem.Allocator) void {
        if (self.source_path) |path| allocator.free(path);
    }
};

const CachePolicy = struct {
    enabled: bool,
    authentication_key: ?solidity.incremental.CacheAuthenticationKey,
    limits: solidity.incremental.CacheLimits,
    busy_timeout_ms: u32,
};

const JobOptions = struct {
    parallel: bool = false,
    adaptive: bool = false,
    jobs: ?usize = null,

    fn from(args: anytype) JobOptions {
        return .{ .parallel = args.parallel != 0, .adaptive = args.adaptive != 0, .jobs = args.jobs };
    }

    fn useAdaptive(self: JobOptions, config: ProjectConfig) bool {
        if (self.adaptive) return true;
        if (self.parallel or self.jobs != null or config.parallel == false) return false;
        return config.adaptive == true;
    }
};

const ParallelOptions = struct {
    allocator: std.mem.Allocator,
    project_root: []u8,
    security_root: []u8,
    enabled: bool,
    jobs: ?usize,
    cache: CachePolicy,
    source_path: []const u8,
    adaptive: ?AdaptiveJobs,

    fn workerLimit(self: *ParallelOptions, jobs: usize, reserved: usize) ?WorkerLimit {
        if (jobs <= 1) return null;
        const controller = if (self.adaptive) |*a| a else return null;
        return .{ .context = controller, .read = AdaptiveJobs.read, .ceiling = jobs, .reserved = reserved };
    }

    fn deinit(self: *ParallelOptions) void {
        self.allocator.free(self.project_root);
        self.allocator.free(self.security_root);
        self.allocator.free(self.source_path);
        self.* = undefined;
    }
};

fn resolveParallelOptions(
    init: std.process.Init,
    project: ProjectRootOptions,
    cli: JobOptions,
    cli_no_cache: bool,
) !ParallelOptions {
    const project_root = try projectRootAlloc(init, project);
    errdefer init.gpa.free(project_root);
    const security_root = try securityRootAlloc(init.gpa, init.io, project_root);
    errdefer init.gpa.free(security_root);
    const config = try loadProjectConfig(init, project_root, security_root);
    defer config.deinit(init.gpa);
    const adaptive = if (cli.useAdaptive(config)) AdaptiveJobs.init(init.io) else null;
    const jobs = if (adaptive) |a|
        @min(cli.jobs orelse config.jobs orelse a.ceiling, a.ceiling)
    else
        try resolveJobs(config, cli.parallel, cli.jobs);
    if (jobs == 0) return error.InvalidJobCount;
    const default_store_options: solidity.incremental.SqliteStoreOptions = .{};
    const cache_requested = persistentCacheEnabled(config, cli_no_cache);
    const authentication_key = if (cache_requested)
        loadOrCreateCacheAuthenticationKey(init, security_root) catch |err| switch (err) {
            error.OutOfMemory, error.InvalidCacheAuthenticationKey => return err,
            else => null,
        }
    else
        null;
    const source_path = try init.gpa.dupe(u8, config.source_path orelse "src");
    errdefer init.gpa.free(source_path);
    return .{
        .allocator = init.gpa,
        .project_root = project_root,
        .security_root = security_root,
        .enabled = jobs > 1,
        .adaptive = adaptive,
        .jobs = if (jobs > 1) jobs else null,
        .source_path = source_path,
        .cache = .{
            .enabled = cache_requested and authentication_key != null,
            .authentication_key = authentication_key,
            .limits = .{
                .max_entries = config.cache_max_entries orelse
                    default_store_options.limits.max_entries,
                .max_bytes = config.cache_max_bytes orelse
                    default_store_options.limits.max_bytes,
            },
            .busy_timeout_ms = config.cache_busy_timeout_ms orelse
                default_store_options.busy_timeout_ms,
        },
    };
}

fn loadProjectConfig(
    init: std.process.Init,
    project_root: []const u8,
    security_root: []const u8,
) !ProjectConfig {
    var config: ProjectConfig = .{};
    errdefer config.deinit(init.gpa);
    const user_config_path = try userConfigPathAlloc(init);
    defer if (user_config_path) |path| init.gpa.free(path);
    if (user_config_path) |path| {
        const loaded = loadConfigFile(init, path) catch |err| switch (err) {
            // An inaccessible user directory cannot supply cache settings or
            // a key. Compile in memory without masking configuration errors.
            error.NotDir, error.AccessDenied => unavailable: {
                config.cache = false;
                break :unavailable null;
            },
            else => return err,
        };
        if (loaded) |user_config| {
            defer user_config.deinit(init.gpa);
            const canonical_path = try std.Io.Dir.cwd().realPathFileAlloc(
                init.io,
                path,
                init.gpa,
            );
            defer init.gpa.free(canonical_path);
            const merged = try mergeProjectConfig(
                init.gpa,
                config,
                if (pathContainedBy(security_root, canonical_path))
                    restrictProjectCacheOptIn(user_config)
                else
                    user_config,
            );
            config.deinit(init.gpa);
            config = merged;
        }
    }

    const project_config_path = try std.Io.Dir.path.join(
        init.gpa,
        &.{ project_root, project_config_filename },
    );
    defer init.gpa.free(project_config_path);
    if (try loadConfigFile(init, project_config_path)) |overrides| {
        defer overrides.deinit(init.gpa);
        const merged = try mergeProjectConfig(init.gpa, config, restrictProjectCacheOptIn(overrides));
        config.deinit(init.gpa);
        config = merged;
    }
    return config;
}

/// A project may disable the default cache but cannot undo a user's opt-out.
fn restrictProjectCacheOptIn(project: ProjectConfig) ProjectConfig {
    var restricted = project;
    if (restricted.cache == true) restricted.cache = null;
    return restricted;
}

fn loadConfigFile(
    init: std.process.Init,
    path: []const u8,
) !?ProjectConfig {
    const contents = std.Io.Dir.cwd().readFileAlloc(
        init.io,
        path,
        init.gpa,
        .limited(max_project_config_bytes + 1),
    ) catch |err| switch (err) {
        error.FileNotFound => return null,
        else => return err,
    };
    defer init.gpa.free(contents);
    return @as(?ProjectConfig, try parseProjectConfig(init.gpa, contents));
}

fn mergeProjectConfig(
    allocator: std.mem.Allocator,
    defaults: ProjectConfig,
    overrides: ProjectConfig,
) !ProjectConfig {
    var result: ProjectConfig = .{
        .source_path = if (overrides.source_path orelse defaults.source_path) |path| try allocator.dupe(u8, path) else null,
        .parallel = overrides.parallel orelse defaults.parallel,
        .adaptive = overrides.adaptive orelse defaults.adaptive,
        .jobs = overrides.jobs orelse defaults.jobs,
        .cache = overrides.cache orelse defaults.cache,
        .cache_max_bytes = overrides.cache_max_bytes orelse defaults.cache_max_bytes,
        .cache_max_entries = overrides.cache_max_entries orelse defaults.cache_max_entries,
        .cache_busy_timeout_ms = overrides.cache_busy_timeout_ms orelse
            defaults.cache_busy_timeout_ms,
    };
    errdefer result.deinit(allocator);
    return result;
}

fn parseProjectConfig(
    allocator: std.mem.Allocator,
    contents: []const u8,
) !ProjectConfig {
    var parser = toml.Parser(toml.Table).init(allocator);
    defer parser.deinit();
    var parsed = parser.parseString(contents) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return error.InvalidProjectConfig,
    };
    defer parsed.deinit();

    var config: ProjectConfig = .{};
    errdefer config.deinit(allocator);
    var entries = parsed.value.iterator();
    while (entries.next()) |entry| {
        const key = entry.key_ptr.*;
        const value = entry.value_ptr;
        if (std.mem.eql(u8, key, "source-path")) {
            if (value.* != .string) return error.InvalidProjectConfig;
            try ProjectSources.validatePath(value.string);
            config.source_path = try allocator.dupe(u8, value.string);
        } else if (std.mem.eql(u8, key, "parallel")) {
            config.parallel = tomlBoolean(value) orelse
                return error.InvalidProjectConfig;
        } else if (std.mem.eql(u8, key, "adaptive")) {
            config.adaptive = tomlBoolean(value) orelse return error.InvalidProjectConfig;
        } else if (std.mem.eql(u8, key, "jobs")) {
            config.jobs = tomlUnsigned(usize, value) orelse
                return error.InvalidProjectConfig;
            if (config.jobs.? == 0) return error.InvalidJobCount;
        } else if (std.mem.eql(u8, key, "cache")) {
            config.cache = tomlBoolean(value) orelse
                return error.InvalidProjectConfig;
        } else if (std.mem.eql(u8, key, "cache-max-bytes")) {
            config.cache_max_bytes = tomlByteSize(value) catch
                return error.InvalidProjectConfig;
        } else if (std.mem.eql(u8, key, "cache-max-entries")) {
            config.cache_max_entries = tomlUnsigned(u64, value) orelse
                return error.InvalidProjectConfig;
        } else if (std.mem.eql(u8, key, "cache-busy-timeout-ms")) {
            config.cache_busy_timeout_ms = tomlUnsigned(u32, value) orelse
                return error.InvalidProjectConfig;
            if (config.cache_busy_timeout_ms.? > std.math.maxInt(i32))
                return error.InvalidProjectConfig;
        } else {
            return error.UnknownProjectConfigKey;
        }
    }
    return config;
}

fn persistentCacheEnabled(config: ProjectConfig, cli_no_cache: bool) bool {
    return !cli_no_cache and (config.cache orelse true);
}

fn tomlBoolean(value: *const toml.Value) ?bool {
    return switch (value.*) {
        .boolean => |boolean| boolean,
        else => null,
    };
}

fn tomlUnsigned(comptime T: type, value: *const toml.Value) ?T {
    return switch (value.*) {
        .integer => |integer| std.math.cast(T, integer),
        else => null,
    };
}

fn tomlByteSize(value: *const toml.Value) !u64 {
    return switch (value.*) {
        .integer => |integer| std.math.cast(u64, integer) orelse
            error.InvalidByteSize,
        .string => |string| parseByteSize(string),
        else => error.InvalidByteSize,
    };
}

fn parseByteSize(value: []const u8) !u64 {
    const suffixes = [_]struct { name: []const u8, multiplier: u64 }{
        .{ .name = "GiB", .multiplier = 1024 * 1024 * 1024 },
        .{ .name = "MiB", .multiplier = 1024 * 1024 },
        .{ .name = "KiB", .multiplier = 1024 },
        .{ .name = "B", .multiplier = 1 },
    };
    for (suffixes) |suffix| {
        if (!std.mem.endsWith(u8, value, suffix.name)) continue;
        const digits = value[0 .. value.len - suffix.name.len];
        if (digits.len == 0) return error.InvalidByteSize;
        const count = try std.fmt.parseUnsigned(u64, digits, 10);
        return try std.math.mul(u64, count, suffix.multiplier);
    }
    return std.fmt.parseUnsigned(u64, value, 10);
}

const CompileInput = @import("input.zig");

const WorkflowSession = union(enum) {
    memory: solidity.CompilerSession,
    sqlite: solidity.SqliteCompilerSession,

    fn init(
        process_init: std.process.Init,
        project_root: []const u8,
        security_root: []const u8,
        cache_policy: CachePolicy,
    ) !WorkflowSession {
        if (!cache_policy.enabled)
            return .{ .memory = solidity.CompilerSession.init(process_init.gpa) };
        const authentication_key = cache_policy.authentication_key orelse
            return error.CacheAuthenticationUnavailable;
        const compiler_fingerprint = solidity.incremental.CompilerFingerprint.current();
        if (!compiler_fingerprint.isPersistentSafe())
            return .{ .memory = solidity.CompilerSession.init(process_init.gpa) };
        const cache_path = artifactCachePathAlloc(
            process_init,
            project_root,
        ) catch |err| switch (err) {
            error.OutOfMemory => return err,
            else => return .{
                .memory = solidity.CompilerSession.init(process_init.gpa),
            },
        };
        defer process_init.gpa.free(cache_path);
        if (pathContainedBy(security_root, cache_path))
            return .{ .memory = solidity.CompilerSession.init(process_init.gpa) };
        const trusted_directory = prepareTrustedArtifactCacheDirectory(
            process_init.gpa,
            process_init.io,
            cache_path,
            security_root,
        ) catch |err| switch (err) {
            error.OutOfMemory => return err,
            else => false,
        };
        if (!trusted_directory)
            return .{ .memory = solidity.CompilerSession.init(process_init.gpa) };
        return .{ .sqlite = solidity.SqliteCompilerSession.initWithOptions(
            process_init.gpa,
            process_init.io,
            cache_path,
            compiler_fingerprint,
            authentication_key,
            .{ .store = .{
                .limits = cache_policy.limits,
                .busy_timeout_ms = cache_policy.busy_timeout_ms,
            } },
        ) };
    }

    fn deinit(self: *WorkflowSession) void {
        switch (self.*) {
            .memory => |*session| session.deinit(),
            .sqlite => |*session| session.deinit(),
        }
        self.* = undefined;
    }

    fn compiler(self: *WorkflowSession) solidity.standard_json.Compiler {
        return switch (self.*) {
            .memory => |*session| session.compiler(),
            .sqlite => |*session| session.compiler(),
        };
    }

    fn setOptimizerProfiler(self: *WorkflowSession, profiler: ?*Profiler) void {
        switch (self.*) {
            .memory => |*session| session.setOptimizerProfiler(profiler),
            .sqlite => |*session| session.setOptimizerProfiler(profiler),
        }
    }
};

const WatchStamp = struct {
    inode: std.Io.File.INode,
    size: u64,
    modified_nanoseconds: i96,
    changed_nanoseconds: i96,

    fn eql(self: WatchStamp, other: WatchStamp) bool {
        return self.inode == other.inode and
            self.size == other.size and
            self.modified_nanoseconds == other.modified_nanoseconds and
            self.changed_nanoseconds == other.changed_nanoseconds;
    }
};

fn watchStamp(io: std.Io, path: []const u8) !?WatchStamp {
    const stat = std.Io.Dir.cwd().statFile(io, path, .{}) catch |err| switch (err) {
        error.FileNotFound => return null,
        else => return err,
    };
    if (stat.kind != .file) return error.NotAFile;
    return .{
        .inode = stat.inode,
        .size = stat.size,
        .modified_nanoseconds = stat.mtime.nanoseconds,
        .changed_nanoseconds = stat.ctime.nanoseconds,
    };
}

fn readServeFrameAlloc(
    reader: *std.Io.Reader,
    allocator: std.mem.Allocator,
) !?[]u8 {
    var content_length: ?usize = null;
    var header_bytes: usize = 0;
    var saw_header = false;
    while (true) {
        const raw_line = (try reader.takeDelimiter('\n')) orelse {
            if (!saw_header) return null;
            return error.IncompleteFrameHeader;
        };
        saw_header = true;
        const encoded_line_length = std.math.add(usize, raw_line.len, 1) catch
            return error.FrameHeaderTooLarge;
        if (encoded_line_length > max_serve_header_bytes -| header_bytes)
            return error.FrameHeaderTooLarge;
        header_bytes += encoded_line_length;
        const line = std.mem.trimEnd(u8, raw_line, "\r");
        if (line.len == 0) break;

        const delimiter = std.mem.findScalar(u8, line, ':') orelse
            return error.InvalidFrameHeader;
        const name = std.mem.trim(u8, line[0..delimiter], " \t");
        const value = std.mem.trim(u8, line[delimiter + 1 ..], " \t");
        if (!std.ascii.eqlIgnoreCase(name, "Content-Length")) continue;
        if (content_length != null) return error.DuplicateContentLength;
        content_length = std.fmt.parseUnsigned(usize, value, 10) catch
            return error.InvalidContentLength;
        if (content_length.? > max_input_bytes) return error.InputTooLarge;
    }

    const length = content_length orelse return error.MissingContentLength;
    return try reader.readAllocAll(allocator, length);
}

fn compileServeRequest(
    compiler: solidity.standard_json.Compiler,
    allocator: std.mem.Allocator,
    request: solidity.standard_json.Request,
) solidity.standard_json.CompileError!solidity.standard_json.Output {
    return compiler.compile(allocator, request) catch |err| switch (err) {
        error.InternalFailure => .{
            .allocator = allocator,
            .bytes = try allocator.dupe(u8, solidity.libsolc.libsolc.responses.internal_failure),
        },
        else => return err,
    };
}

fn writeServeFrame(writer: *std.Io.Writer, bytes: []const u8) !void {
    try writer.print("Content-Length: {d}\r\n\r\n", .{bytes.len});
    try writer.writeAll(bytes);
}

fn validateProfileOutput(profile_path: ?[]const u8, output_path: ?[]const u8) !void {
    if (profile_path) |path| {
        if (std.mem.eql(u8, path, "-")) return error.InvalidProfilePath;
        if (output_path) |output|
            if (std.mem.eql(u8, path, output)) return error.DuplicateOutputPath;
    }
}

fn compileAndWrite(
    init: std.process.Init,
    input: []const u8,
    solc_version: SolcVersion,
    output_path: ?[]const u8,
    profile_path: ?[]const u8,
    show_progress: bool,
    options: *ParallelOptions,
    source_paths: SourcePathConfiguration,
) !void {
    try validateProfileOutput(profile_path, output_path);
    var progress = CliProgress.init(init.io, show_progress);
    defer progress.deinit();
    var loader_state = try FileSourceLoader.init(init.gpa, init.io, source_paths);
    defer loader_state.deinit();
    var profiler = Profiler.init(init.gpa, init.io);
    defer profiler.deinit();
    var output = try compileOnce(init, .{
        .input = input,
        .solc_version = solc_version,
        .progress = progress.reporter(),
        .worker_limit = options.workerLimit(options.jobs orelse 1, 0),
    }, .{
        .parallel = options.enabled,
        .jobs = options.jobs,
        .project_root = options.project_root,
        .security_root = options.security_root,
        .cache = options.cache,
    }, &loader_state, if (profile_path != null) &profiler else null);
    defer output.deinit();
    if (output_path == null or std.mem.eql(u8, output_path.?, "-"))
        progress.finish()
    else
        progress.report(.{
            .stage = .writing_output,
            .item_name = output_path.?,
        });
    try writeOutput(init.io, output_path, output.bytes);
    if (profile_path) |path| {
        const report = try profiler.reportJsonAlloc(init.gpa);
        defer init.gpa.free(report);
        try writeOutput(init.io, path, report);
    }
}

const CompileOptions = struct {
    parallel: bool,
    jobs: ?usize,
    project_root: []const u8,
    security_root: []const u8,
    cache: CachePolicy,
    test_response_cache: bool = false,
    test_progress: ?*@import("native_test_progress.zig").Progress = null,
};

fn compileOnce(
    init: std.process.Init,
    input: solidity.standard_json.Request,
    options: CompileOptions,
    loader: *FileSourceLoader,
    profiler: ?*Profiler,
) !solidity.standard_json.Output {
    if (!options.parallel and options.jobs != null) return error.JobsRequireParallel;
    const jobs = if (options.parallel) options.jobs orelse defaultParallelJobs() else 1;
    if (jobs == 0) return error.InvalidJobCount;

    var parallel_backend: std.Io.Threaded = undefined;
    var request = input;
    if (options.parallel) {
        parallel_backend = .init(std.heap.smp_allocator, .{ .async_limit = .limited(jobs - 1) });
        request.io = parallel_backend.io();
    }
    defer if (options.parallel) parallel_backend.deinit();
    request.source_loader = loader.interface();
    var session = try WorkflowSession.init(init, options.project_root, options.security_root, options.cache);
    defer session.deinit();
    if (session == .memory) session.memory.backend_cache.release_temporary_payloads = true;
    session.setOptimizerProfiler(profiler);
    // Source callbacks finish during the serial frontend, before worker codegen.
    if (options.test_response_cache and profiler == null and session == .sqlite) {
        if (session.sqlite.store) |database| {
            const cache = @import("native_test_cache.zig");
            const provider = request.source_loader.?;
            const backend = database.artifactStore();
            const key = cache.reference(request);
            if (options.test_progress) |progress| progress.checkingCache();
            loader.reset();
            const cached = cache.load(init.gpa, backend, key, provider) catch null;
            if (cached) |output| {
                if (options.test_progress) |progress| progress.cacheHit();
                return output;
            }
            // Validation uses the same loader and byte budget as compilation.
            // Restore its accounting before making a fresh request.
            loader.reset();
            var observed: cache.Recorder = .{ .allocator = init.gpa, .loader = provider };
            defer observed.deinit();
            request.source_loader = observed.interface();
            const output = try session.compiler().compile(init.gpa, request);
            observed.save(backend, key, output.bytes) catch return output;
            return output;
        }
    }
    return session.compiler().compile(init.gpa, request);
}

fn userConfigPathAlloc(init: std.process.Init) !?[]u8 {
    return xdgApplicationPathAlloc(
        init.gpa,
        init.environ_map.get("XDG_CONFIG_HOME"),
        init.environ_map.get("HOME"),
        ".config",
        user_config_filename,
    );
}

fn cacheAuthenticationKeyPathAlloc(init: std.process.Init) !?[]u8 {
    return xdgApplicationPathAlloc(
        init.gpa,
        init.environ_map.get("XDG_CONFIG_HOME"),
        init.environ_map.get("HOME"),
        ".config",
        cache_authentication_key_filename,
    );
}

const secure_key_permissions = if (@hasDecl(std.Io.File.Permissions, "fromMode"))
    std.Io.File.Permissions.fromMode(0o600)
else
    std.Io.File.Permissions.default_file;

fn loadOrCreateCacheAuthenticationKey(
    init: std.process.Init,
    security_root: []const u8,
) !solidity.incremental.CacheAuthenticationKey {
    if (init.environ_map.get(cache_authentication_key_environment)) |encoded|
        return parseCacheAuthenticationKey(encoded);

    const path = (try cacheAuthenticationKeyPathAlloc(init)) orelse
        return error.CacheAuthenticationUnavailable;
    defer init.gpa.free(path);
    const directory_path = std.Io.Dir.path.dirname(path) orelse
        return error.CacheAuthenticationUnavailable;
    if (!try canPrepareCacheDirectory(init.gpa, init.io, directory_path, security_root))
        return error.CacheAuthenticationUnavailable;
    var directory = try std.Io.Dir.cwd().createDirPathOpen(
        init.io,
        directory_path,
        .{
            .open_options = .{
                // Linux O_PATH descriptors cannot be used by fchmod.
                .iterate = true,
                .follow_symlinks = false,
            },
            .permissions = secure_directory_permissions,
        },
    );
    defer directory.close(init.io);
    const canonical_directory = try std.Io.Dir.cwd().realPathFileAlloc(
        init.io,
        directory_path,
        init.gpa,
    );
    defer init.gpa.free(canonical_directory);
    if (pathContainedBy(security_root, canonical_directory))
        return error.CacheAuthenticationKeyInsideProject;
    try directory.setPermissions(init.io, secure_directory_permissions);

    const filename = std.Io.Dir.path.basename(path);
    var generated: solidity.incremental.CacheAuthenticationKey = undefined;
    try std.Io.randomSecure(init.io, &generated);
    var created = directory.createFile(init.io, filename, .{
        .read = true,
        .truncate = false,
        .exclusive = true,
        .permissions = secure_key_permissions,
    }) catch |err| switch (err) {
        error.PathAlreadyExists => null,
        else => return err,
    };
    if (created) |*file| {
        defer file.close(init.io);
        try file.setPermissions(init.io, secure_key_permissions);
        try file.writeStreamingAll(init.io, &generated);
        try file.sync(init.io);
        return generated;
    }

    var existing = try directory.openFile(init.io, filename, .{
        .mode = .read_only,
        .allow_directory = false,
        .follow_symlinks = false,
    });
    defer existing.close(init.io);
    const stat = try existing.stat(init.io);
    if (stat.kind != .file) return error.InvalidCacheAuthenticationKeyFile;
    try existing.setPermissions(init.io, secure_key_permissions);
    var stored: [@sizeOf(solidity.incremental.CacheAuthenticationKey) + 1]u8 = undefined;
    const count = try existing.readPositionalAll(init.io, &stored, 0);
    if (count != @sizeOf(solidity.incremental.CacheAuthenticationKey))
        return error.InvalidCacheAuthenticationKeyFile;
    var result: solidity.incremental.CacheAuthenticationKey = undefined;
    @memcpy(&result, stored[0..result.len]);
    return result;
}

fn parseCacheAuthenticationKey(
    encoded: []const u8,
) !solidity.incremental.CacheAuthenticationKey {
    if (encoded.len != @sizeOf(solidity.incremental.CacheAuthenticationKey) * 2)
        return error.InvalidCacheAuthenticationKey;
    var result: solidity.incremental.CacheAuthenticationKey = undefined;
    _ = std.fmt.hexToBytes(&result, encoded) catch
        return error.InvalidCacheAuthenticationKey;
    return result;
}

const pathContainedBy = ProjectSources.pathContainedBy;

const ProjectRootOptions = struct {
    base_path: ?[]const u8 = null,
    additional_config: ?[]const u8 = null,
};

fn projectRootAlloc(
    init: std.process.Init,
    options: ProjectRootOptions,
) ![]u8 {
    if (options.base_path) |path| {
        if (path.len != 0) return canonicalDirectoryAlloc(init, path);
    }

    const current = try canonicalDirectoryAlloc(init, ".");
    defer init.gpa.free(current);
    return findProjectRootAlloc(init.gpa, init.io, current, options.additional_config);
}

fn findProjectRootAlloc(
    allocator: std.mem.Allocator,
    io: std.Io,
    start: []const u8,
    additional_config: ?[]const u8,
) ![]u8 {
    var candidate: []const u8 = start;
    while (true) {
        if (try childPathExists(allocator, io, candidate, project_config_filename) or
            (if (additional_config) |name| try childPathExists(allocator, io, candidate, name) else false) or
            try childPathExists(allocator, io, candidate, repository_marker))
        {
            return allocator.dupe(u8, candidate);
        }
        const parent = std.Io.Dir.path.dirname(candidate) orelse break;
        if (std.mem.eql(u8, parent, candidate)) break;
        candidate = parent;
    }
    return allocator.dupe(u8, start);
}

/// Cache trust follows the complete enclosing worktree, independently of the
/// narrower directory selected as the compilation project. Choosing an
/// explicit base path or a nested oksolc.toml must not make repository-owned
/// configuration, keys, or databases appear external.
fn securityRootAlloc(
    allocator: std.mem.Allocator,
    io: std.Io,
    project_root: []const u8,
) ![]u8 {
    var candidate: []const u8 = project_root;
    while (true) {
        if (try childPathExists(allocator, io, candidate, repository_marker))
            return allocator.dupe(u8, candidate);
        const parent = std.Io.Dir.path.dirname(candidate) orelse break;
        if (std.mem.eql(u8, parent, candidate)) break;
        candidate = parent;
    }
    return allocator.dupe(u8, project_root);
}

fn canonicalDirectoryAlloc(init: std.process.Init, path: []const u8) ![]u8 {
    const canonical = try std.Io.Dir.cwd().realPathFileAlloc(
        init.io,
        path,
        init.gpa,
    );
    defer init.gpa.free(canonical);
    const stat = try std.Io.Dir.cwd().statFile(init.io, canonical, .{});
    if (stat.kind != .directory) return error.NotDir;
    return init.gpa.dupe(u8, canonical);
}

fn childPathExists(
    allocator: std.mem.Allocator,
    io: std.Io,
    parent: []const u8,
    child: []const u8,
) !bool {
    const path = try std.Io.Dir.path.join(allocator, &.{ parent, child });
    defer allocator.free(path);
    _ = std.Io.Dir.cwd().statFile(
        io,
        path,
        .{ .follow_symlinks = false },
    ) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    return true;
}

fn deleteCacheDirectory(
    init: std.process.Init,
    cache_path: []const u8,
    security_root: []const u8,
) !bool {
    const stat = std.Io.Dir.cwd().statFile(
        init.io,
        cache_path,
        .{ .follow_symlinks = false },
    ) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    if (stat.kind != .directory) return error.CachePathNotDirectory;
    const canonical_path = try std.Io.Dir.cwd().realPathFileAlloc(
        init.io,
        cache_path,
        init.gpa,
    );
    defer init.gpa.free(canonical_path);
    if (!std.mem.eql(u8, cache_path, canonical_path))
        return error.CachePathAlias;
    if (pathContainedBy(security_root, canonical_path))
        return error.CacheDirectoryInsideProject;

    const parent_path = std.Io.Dir.path.dirname(canonical_path) orelse
        return error.CacheLocationUnavailable;
    var parent = try std.Io.Dir.cwd().openDir(init.io, parent_path, .{
        .iterate = true,
        .follow_symlinks = false,
    });
    defer parent.close(init.io);
    try parent.deleteTree(init.io, std.Io.Dir.path.basename(canonical_path));
    return true;
}

fn userCacheProjectsPathAlloc(init: std.process.Init) !?[]u8 {
    return xdgApplicationPathAlloc(
        init.gpa,
        init.environ_map.get("XDG_CACHE_HOME"),
        init.environ_map.get("HOME"),
        ".cache",
        cache_projects_directory,
    );
}

fn artifactCacheDirectoryUnderRootAlloc(
    allocator: std.mem.Allocator,
    cache_projects_root: []const u8,
    project_root: []const u8,
) ![]u8 {
    var digest: [std.crypto.hash.sha2.Sha256.digest_length]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash(project_root, &digest, .{});
    const digest_hex = std.fmt.bytesToHex(digest, .lower);
    return std.Io.Dir.path.join(
        allocator,
        &.{ cache_projects_root, &digest_hex },
    );
}

fn artifactCacheDirectoryPathAlloc(
    init: std.process.Init,
    project_root: []const u8,
) ![]u8 {
    const raw_root = (try userCacheProjectsPathAlloc(init)) orelse
        return error.CacheLocationUnavailable;
    defer init.gpa.free(raw_root);
    const cache_projects_root = try std.Io.Dir.path.resolveAlloc(init.gpa, &.{raw_root});
    defer init.gpa.free(cache_projects_root);
    return artifactCacheDirectoryUnderRootAlloc(
        init.gpa,
        cache_projects_root,
        project_root,
    );
}

fn artifactCachePathAlloc(
    init: std.process.Init,
    project_root: []const u8,
) ![]u8 {
    const directory = try artifactCacheDirectoryPathAlloc(init, project_root);
    defer init.gpa.free(directory);
    return std.Io.Dir.path.join(
        init.gpa,
        &.{ directory, artifact_cache_database },
    );
}

fn xdgApplicationPathAlloc(
    allocator: std.mem.Allocator,
    xdg_home: ?[]const u8,
    home: ?[]const u8,
    default_home_component: []const u8,
    filename: []const u8,
) !?[]u8 {
    if (xdg_home) |path| {
        if (path.len != 0 and std.Io.Dir.path.isAbsolute(path))
            return try std.Io.Dir.path.join(allocator, &.{
                path,
                application_directory,
                filename,
            });
    }
    if (home) |path| {
        if (path.len != 0 and std.Io.Dir.path.isAbsolute(path))
            return try std.Io.Dir.path.join(allocator, &.{
                path,
                default_home_component,
                application_directory,
                filename,
            });
    }
    return null;
}

const secure_directory_permissions = if (@hasDecl(std.Io.Dir.Permissions, "fromMode"))
    std.Io.Dir.Permissions.fromMode(0o700)
else
    std.Io.Dir.Permissions.default_dir;

fn prepareArtifactCacheDirectory(io: std.Io, database_path: []const u8) bool {
    const directory_path = std.Io.Dir.path.dirname(database_path) orelse return false;
    var directory = std.Io.Dir.cwd().createDirPathOpen(
        io,
        directory_path,
        .{
            .open_options = .{
                .iterate = true,
                .follow_symlinks = false,
            },
            .permissions = secure_directory_permissions,
        },
    ) catch return false;
    defer directory.close(io);
    directory.setPermissions(io, secure_directory_permissions) catch return false;
    return true;
}

/// Check the nearest existing ancestor before creating directories or changing
/// permissions. An automatic cache miss must never create files in a checkout.
fn canPrepareCacheDirectory(allocator: std.mem.Allocator, io: std.Io, directory: []const u8, security_root: []const u8) !bool {
    if (pathContainedBy(security_root, directory)) return false;
    var ancestor = directory;
    while (true) {
        const canonical = std.Io.Dir.cwd().realPathFileAlloc(io, ancestor, allocator) catch |err| switch (err) {
            error.FileNotFound => {
                const parent = std.Io.Dir.path.dirname(ancestor) orelse return false;
                if (parent.len >= ancestor.len) return false;
                ancestor = parent;
                continue;
            },
            error.OutOfMemory => return err,
            else => return false,
        };
        defer allocator.free(canonical);
        return std.mem.eql(u8, ancestor, canonical) and !pathContainedBy(security_root, canonical);
    }
}

fn prepareTrustedArtifactCacheDirectory(
    allocator: std.mem.Allocator,
    io: std.Io,
    database_path: []const u8,
    security_root: []const u8,
) !bool {
    const directory_path = std.Io.Dir.path.dirname(database_path) orelse
        return false;
    if (!try canPrepareCacheDirectory(allocator, io, directory_path, security_root)) return false;
    if (!prepareArtifactCacheDirectory(io, database_path)) return false;
    const canonical_directory = std.Io.Dir.cwd().realPathFileAlloc(
        io,
        directory_path,
        allocator,
    ) catch |err| switch (err) {
        error.OutOfMemory => return err,
        else => return false,
    };
    defer allocator.free(canonical_directory);
    return std.mem.eql(u8, directory_path, canonical_directory) and
        !pathContainedBy(security_root, canonical_directory);
}

fn resolveJobs(config: ProjectConfig, cli_parallel: bool, cli_jobs: ?usize) !usize {
    if (cli_jobs) |jobs| return if (jobs == 0) error.InvalidJobCount else jobs;
    if (!cli_parallel and config.parallel == false) return 1;
    return config.jobs orelse defaultParallelJobs();
}

fn defaultParallelJobs() usize {
    const cpu_count = std.Thread.getCpuCount() catch 1;
    return @max(@as(usize, 1), @min(cpu_count, max_default_parallel_jobs));
}

const CliProgress = struct {
    enabled: bool = false,
    root: std.Progress.Node = .none,
    active: std.Progress.Node = .none,
    active_stage: ?solidity.standard_json.ProgressStage = null,

    fn init(io: std.Io, enabled: bool) CliProgress {
        if (!enabled) return .{};
        return .{
            .enabled = true,
            .root = std.Progress.start(io, .{ .root_name = "oksolc" }),
        };
    }

    fn deinit(self: *CliProgress) void {
        self.finish();
        self.* = undefined;
    }

    fn finish(self: *CliProgress) void {
        if (!self.enabled) return;
        self.active.end();
        self.root.end();
        self.enabled = false;
        self.root = .none;
        self.active = .none;
        self.active_stage = null;
    }

    fn reporter(self: *CliProgress) ?solidity.standard_json.ProgressReporter {
        if (!self.enabled) return null;
        return .{ .context = self, .report_fn = reportOpaque };
    }

    fn reportOpaque(
        opaque_context: ?*anyopaque,
        update: solidity.standard_json.ProgressUpdate,
    ) void {
        const self: *CliProgress = @ptrCast(@alignCast(opaque_context.?));
        self.report(update);
    }

    fn report(
        self: *CliProgress,
        update: solidity.standard_json.ProgressUpdate,
    ) void {
        if (!self.enabled) return;
        const label = stageLabel(update.stage);
        if (self.active_stage != update.stage) {
            self.active.end();
            self.active = self.root.start(label, update.estimated_total_items);
            self.active_stage = update.stage;
        }

        var name_buffer: [std.Progress.Node.max_name_len]u8 = undefined;
        self.active.setName(displayName(&name_buffer, label, update.item_name));
        self.active.setEstimatedTotalItems(update.estimated_total_items);
        self.active.setCompletedItems(update.completed_items);
    }

    fn displayName(buffer: []u8, label: []const u8, item: []const u8) []const u8 {
        if (item.len == 0 or item.len > buffer.len) return label;
        return std.mem.print(buffer, "{s}: {f}", .{ label, terminal.text(item) }) catch label;
    }

    fn stageLabel(stage: solidity.standard_json.ProgressStage) []const u8 {
        return switch (stage) {
            .parsing_sources => "Parsing sources",
            .analyzing_sources => "Analyzing sources",
            .generating_contracts => "Generating contracts",
            .compiling_yul => "Compiling Yul",
            .writing_output => "Writing output",
        };
    }
};

test "progress names escape terminal controls and fall back to the stage on overflow" {
    var buffer: [std.Progress.Node.max_name_len]u8 = undefined;
    const stage = CliProgress.stageLabel(.parsing_sources);
    try std.testing.expectEqualStrings("Parsing sources: src/λ.sol", CliProgress.displayName(&buffer, stage, "src/λ.sol"));
    try std.testing.expectEqualStrings("Parsing sources: a\\x1b\\x07\\x0d\\x0a\\x00.sol", CliProgress.displayName(&buffer, stage, "a\x1b\x07\r\n\x00.sol"));
    try std.testing.expectEqualStrings(stage, CliProgress.displayName(&buffer, stage, ""));
    const controls: [40]u8 = @splat(0x1b);
    try std.testing.expectEqualStrings(stage, CliProgress.displayName(&buffer, stage, &controls));
}

const SourcePathConfiguration = struct {
    base_path: ?[]const u8,
    include_paths: []const []const u8 = &.{},
    allow_paths: ?[]const u8 = null,
    ignore_missing_allow_paths: bool = false,
    max_total_bytes: usize = max_total_loaded_source_bytes,
};

const FileSourceLoader = struct {
    const Root = struct {
        canonical_path: []u8,
        directory: std.Io.Dir,
        lookup: bool,
    };

    const ReadAttempt = union(enum) {
        contents: []u8,
        not_found,
        denied,
        too_large,
    };

    allocator: std.mem.Allocator,
    io: std.Io,
    roots: std.ArrayList(Root) = .empty,
    loaded_bytes: usize = 0,
    max_total_bytes: usize,

    fn init(
        allocator: std.mem.Allocator,
        io: std.Io,
        configuration: SourcePathConfiguration,
    ) !FileSourceLoader {
        var self: FileSourceLoader = .{
            .allocator = allocator,
            .io = io,
            .max_total_bytes = configuration.max_total_bytes,
        };
        errdefer self.deinit();
        if (configuration.base_path) |path| try self.addRoot(path, true);
        for (configuration.include_paths) |path| try self.addRoot(path, true);
        if (configuration.allow_paths) |paths| {
            var iterator = std.mem.splitScalar(u8, paths, ',');
            while (iterator.next()) |path| {
                if (path.len == 0) return error.InvalidAllowedPath;
                self.addRoot(path, false) catch |err| {
                    if (configuration.ignore_missing_allow_paths and err == error.FileNotFound) continue;
                    return err;
                };
            }
        }
        return self;
    }

    fn deinit(self: *FileSourceLoader) void {
        for (self.roots.items) |root| {
            root.directory.close(self.io);
            self.allocator.free(root.canonical_path);
        }
        self.roots.deinit(self.allocator);
        self.* = undefined;
    }

    fn reset(self: *FileSourceLoader) void {
        self.loaded_bytes = 0;
    }

    fn interface(self: *FileSourceLoader) solidity.standard_json.SourceLoader {
        return .{ .context = self, .read_fn = read, .read_with_root_fn = readWithRoot };
    }

    fn testRemappings(
        self: *FileSourceLoader,
        arena: std.mem.Allocator,
        project: []const u8,
        settings: @import("native_test_config.zig").Settings,
        file: ?[]const u8,
    ) !?[]const u8 {
        const explicit = try settings.effectiveRemappings(arena, file);
        if (!settings.auto_detect_remappings) return explicit;
        var discovery: @import("native_test_remappings.zig").Discovery = .{ .arena = arena, .io = self.io };
        for (settings.libs) |lib| {
            const absolute = try std.Io.Dir.path.resolveAlloc(arena, &.{ project, lib });
            // Library discovery uses the same roots and no-follow policy as imports.
            for (self.roots.items) |root| {
                if (pathContainedBy(root.canonical_path, absolute)) break;
            } else continue;
            var directory = self.openCanonicalDirectory(absolute, true) catch |err| switch (err) {
                error.FileNotFound, error.NotDir, error.SymLinkLoop => continue,
                else => return err,
            };
            defer directory.close(self.io);
            const path = if (pathContainedBy(project, absolute))
                std.mem.trimStart(u8, absolute[project.len..], "/\\")
            else
                absolute;
            std.mem.replaceScalar(u8, absolute, '\\', '/');
            try discovery.scan(directory, path);
        }
        return discovery.merge(explicit);
    }

    fn addRoot(self: *FileSourceLoader, path: []const u8, lookup: bool) !void {
        if (path.len == 0) return error.InvalidSourceRoot;
        const canonical = if (std.Io.Dir.path.isAbsolute(path))
            try std.Io.Dir.path.resolveAlloc(self.allocator, &.{path})
        else canonical: {
            const current_directory = try std.Io.Dir.cwd().realPathFileAlloc(
                self.io,
                ".",
                self.allocator,
            );
            defer self.allocator.free(current_directory);
            break :canonical try std.Io.Dir.path.resolveAlloc(
                self.allocator,
                &.{ current_directory, path },
            );
        };
        errdefer self.allocator.free(canonical);
        for (self.roots.items) |*root| {
            if (!std.mem.eql(u8, root.canonical_path, canonical)) continue;
            root.lookup = root.lookup or lookup;
            self.allocator.free(canonical);
            return;
        }
        if (self.roots.items.len >= max_source_roots)
            return error.TooManySourceRoots;
        var directory = try self.openCanonicalDirectory(canonical, false);
        errdefer directory.close(self.io);
        try self.roots.append(self.allocator, .{
            .canonical_path = canonical,
            .directory = directory,
            .lookup = lookup,
        });
    }

    fn read(
        opaque_context: ?*anyopaque,
        allocator: std.mem.Allocator,
        kind: []const u8,
        path: []const u8,
    ) solidity.standard_json.SourceReadError!solidity.standard_json.SourceReadResult {
        var root: ?[]const u8 = null;
        return readWithRoot(opaque_context, allocator, kind, path, &root);
    }

    fn readWithRoot(
        opaque_context: ?*anyopaque,
        allocator: std.mem.Allocator,
        kind: []const u8,
        path: []const u8,
        lookup_root: *?[]const u8,
    ) solidity.standard_json.SourceReadError!solidity.standard_json.SourceReadResult {
        const self: *FileSourceLoader = @ptrCast(@alignCast(opaque_context orelse
            return error.InternalFailure));
        if (!std.mem.eql(u8, kind, "source")) return .unsupported;
        return switch (try self.readPathWithRootAlloc(allocator, path, lookup_root)) {
            .contents => |contents| .{ .contents = contents },
            .not_found => .{ .failure = try allocator.dupe(
                u8,
                "Source file not found in configured roots.",
            ) },
            .denied => .{ .failure = try allocator.dupe(
                u8,
                "Source path is outside configured roots or is not a regular file.",
            ) },
            .too_large => .{ .failure = try allocator.dupe(
                u8,
                "Total loaded source byte limit exceeded.",
            ) },
        };
    }

    fn readPathAlloc(
        self: *FileSourceLoader,
        allocator: std.mem.Allocator,
        raw_path: []const u8,
    ) error{OutOfMemory}!ReadAttempt {
        var root: ?[]const u8 = null;
        return self.readPathWithRootAlloc(allocator, raw_path, &root);
    }

    fn readPathWithRootAlloc(
        self: *FileSourceLoader,
        allocator: std.mem.Allocator,
        raw_path: []const u8,
        selected_root: *?[]const u8,
    ) error{OutOfMemory}!ReadAttempt {
        const path = if (std.mem.startsWith(u8, raw_path, "file://"))
            raw_path["file://".len..]
        else
            raw_path;
        if (path.len == 0 or path.len > max_source_path_bytes) return .denied;

        if (std.Io.Dir.path.isAbsolute(path)) {
            selected_root.* = "";
            const candidate = try std.Io.Dir.path.resolveAlloc(allocator, &.{path});
            defer allocator.free(candidate);
            return self.readAuthorizedCandidateAlloc(allocator, candidate);
        }

        for (self.roots.items) |*lookup_root| {
            if (!lookup_root.lookup) continue;
            const candidate = try std.Io.Dir.path.resolveAlloc(
                allocator,
                &.{ lookup_root.canonical_path, path },
            );
            defer allocator.free(candidate);
            switch (try self.readAuthorizedCandidateAlloc(allocator, candidate)) {
                .not_found => continue,
                else => |attempt| {
                    selected_root.* = lookup_root.canonical_path;
                    return attempt;
                },
            }
        }
        return .not_found;
    }

    fn readAuthorizedCandidateAlloc(
        self: *FileSourceLoader,
        allocator: std.mem.Allocator,
        candidate: []const u8,
    ) error{OutOfMemory}!ReadAttempt {
        for (self.roots.items) |*root| {
            if (!pathContainedBy(root.canonical_path, candidate)) continue;
            return self.readCandidateAlloc(allocator, root, candidate);
        }
        return .denied;
    }

    fn readCandidateAlloc(
        self: *FileSourceLoader,
        allocator: std.mem.Allocator,
        root: *const Root,
        candidate: []const u8,
    ) error{OutOfMemory}!ReadAttempt {
        if (!pathContainedBy(root.canonical_path, candidate)) return .denied;
        var relative = candidate[root.canonical_path.len..];
        while (relative.len != 0 and std.Io.Dir.path.isSep(relative[0]))
            relative = relative[1..];
        if (relative.len == 0) return .denied;
        return self.readRelativeFileAlloc(allocator, root, relative);
    }

    fn readRelativeFileAlloc(
        self: *FileSourceLoader,
        allocator: std.mem.Allocator,
        root: *const Root,
        relative: []const u8,
    ) error{OutOfMemory}!ReadAttempt {
        var owned_parent: ?std.Io.Dir = null;
        defer if (owned_parent) |directory| directory.close(self.io);
        var component_start: usize = 0;
        var index: usize = 0;
        while (index <= relative.len) : (index += 1) {
            if (index != relative.len and !std.Io.Dir.path.isSep(relative[index]))
                continue;
            const component = relative[component_start..index];
            if (component.len == 0 or
                std.mem.eql(u8, component, ".") or
                std.mem.eql(u8, component, ".."))
            {
                return .denied;
            }
            const parent = owned_parent orelse root.directory;
            if (index == relative.len) {
                const path_stat = parent.statFile(self.io, component, .{
                    .follow_symlinks = false,
                }) catch |err| switch (err) {
                    error.FileNotFound => return .not_found,
                    else => return .denied,
                };
                if (path_stat.kind != .file) return .denied;
                var file = openSourceFileNonblocking(parent, self.io, component) catch |err| switch (err) {
                    error.FileNotFound => return .not_found,
                    else => return .denied,
                };
                defer file.close(self.io);
                const stat = file.stat(self.io) catch return .denied;
                if (stat.kind != .file or stat.inode != path_stat.inode)
                    return .denied;
                const size = std.math.cast(usize, stat.size) orelse
                    return .too_large;
                const remaining = self.max_total_bytes -| self.loaded_bytes;
                if (size > max_source_bytes or size > remaining)
                    return .too_large;
                var buffer: [16 * 1024]u8 = undefined;
                var reader = file.reader(self.io, &buffer);
                const contents = reader.interface.allocRemaining(
                    allocator,
                    .limited(@min(max_source_bytes, remaining)),
                ) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    error.StreamTooLong => return .too_large,
                    else => return .denied,
                };
                self.loaded_bytes = std.math.add(
                    usize,
                    self.loaded_bytes,
                    contents.len,
                ) catch {
                    allocator.free(contents);
                    return .too_large;
                };
                return .{ .contents = contents };
            }

            const next = parent.openDir(self.io, component, .{
                .iterate = false,
                .follow_symlinks = false,
            }) catch |err| switch (err) {
                error.FileNotFound => return .not_found,
                else => return .denied,
            };
            if (owned_parent) |directory| directory.close(self.io);
            owned_parent = next;
            component_start = index + 1;
        }
        unreachable;
    }

    fn openCanonicalDirectory(
        self: *FileSourceLoader,
        canonical: []const u8,
        iterate: bool,
    ) !std.Io.Dir {
        const parsed = std.Io.Dir.path.parsePath(canonical);
        if (parsed.root.len == 0) return error.SourceRootNotAbsolute;
        var current = try std.Io.Dir.cwd().openDir(self.io, parsed.root, .{
            .iterate = iterate,
            .follow_symlinks = false,
        });
        errdefer current.close(self.io);

        var component_start = parsed.root.len;
        while (component_start < canonical.len and
            std.Io.Dir.path.isSep(canonical[component_start]))
        {
            component_start += 1;
        }
        var index = component_start;
        while (index <= canonical.len) : (index += 1) {
            if (index != canonical.len and
                !std.Io.Dir.path.isSep(canonical[index]))
            {
                continue;
            }
            const component = canonical[component_start..index];
            if (component.len == 0) break;
            const next = try current.openDir(self.io, component, .{
                .iterate = iterate,
                .follow_symlinks = false,
            });
            current.close(self.io);
            current = next;
            component_start = index + 1;
        }

        var actual_buffer: [std.Io.Dir.max_path_bytes]u8 = undefined;
        const actual_length = try current.realPath(self.io, &actual_buffer);
        if (!std.mem.eql(u8, canonical, actual_buffer[0..actual_length]))
            return error.SourceRootChanged;
        return current;
    }
};

fn validateSourcePathArguments(
    base_path: ?[]const u8,
    include_paths: []const []const u8,
) !void {
    if (base_path) |path| if (path.len == 0) return error.InvalidBasePath;
    if (include_paths.len != 0 and base_path == null)
        return error.IncludePathRequiresBasePath;
    for (include_paths) |path|
        if (path.len == 0) return error.InvalidIncludePath;
}

const openSourceFileNonblocking = ProjectSources.openSourceFileNonblocking;

fn readInputAlloc(init: std.process.Init, path: ?[]const u8) ![]u8 {
    return readDocumentAlloc(init, path, max_input_bytes);
}

fn readDocumentAlloc(init: std.process.Init, path: ?[]const u8, max_bytes: usize) ![]u8 {
    if (path) |input_path| if (!std.mem.eql(u8, input_path, "-"))
        return std.Io.Dir.cwd().readFileAlloc(
            init.io,
            input_path,
            init.gpa,
            // readFileAlloc excludes its limit while allocRemaining includes it.
            .limited(max_bytes +| 1),
        );

    var buffer: [16 * 1024]u8 = undefined;
    var reader = std.Io.File.stdin().reader(init.io, &buffer);
    return reader.interface.allocRemaining(init.gpa, .limited(max_bytes));
}

fn writeOutput(io: std.Io, path: ?[]const u8, bytes: []const u8) !void {
    if (path == null or std.mem.eql(u8, path.?, "-"))
        return std.Io.File.stdout().writeStreamingAll(io, bytes);

    const destination = try OutputPath.open(io, path.?, .default_dir);
    defer destination.parent.close(io);
    var output = try destination.parent.createFileAtomic(io, destination.name, .{ .replace = true });
    defer output.deinit(io);
    try output.file.writeStreamingAll(io, bytes);
    try output.replace(io);
}

fn writeMainHelp(io: std.Io) !void {
    try std.Io.File.stdout().writeStreamingAll(io,
        \\oksolc — A Solidity compiler
        \\project: https://github.com/okcontract/oksolc
        \\
        \\usage:
        \\  oksolc --standard-json [--base-path PATH] [--include-path PATH]... [--allow-paths PATHS] [--no-cache]
        \\  oksolc browse [--request FILE | SOURCE...] [--import-output FILE] [--database FILE] [--port 8080]
        \\  oksolc compile [-o FILE] [--parallel | --adaptive] [-j JOBS] [--no-cache] [--progress] [--profile-optimizer FILE] <SOURCE>...
        \\  oksolc standard-json [-o FILE] [--base-path PATH] [--include-path PATH]... [--allow-paths PATHS] [--parallel | --adaptive] [-j JOBS] [--no-cache] [--progress] [--profile-optimizer FILE] [INPUT]
    ++ (if (native_tests_enabled) "\n  oksolc test [OPTIONS] [SOURCE...]" else "") ++ "\n" ++
        \\  oksolc serve [--browse | --stdio] [--source-path PATH] [--base-path PATH] [--include-path PATH]... [--allow-paths PATHS] [--parallel | --adaptive] [-j JOBS] [--no-cache]
        \\  oksolc watch [-o FILE] [--base-path PATH] [--include-path PATH]... [--allow-paths PATHS] [--parallel | --adaptive] [-j JOBS] [--no-cache] [--poll-ms MILLISECONDS] [--once] INPUT
        \\  oksolc cache stats
        \\  oksolc cache prune [--max-bytes SIZE] [--max-entries ENTRIES]
        \\  oksolc install [--base-path PATH] [--jobs JOBS]
        \\  oksolc clean
        \\  oksolc version [--json]
        \\
        \\`compile` always uses via-IR with optimization enabled. Use
        \\`standard-json` for explicit artifact and frontend-only requests.
        \\Source commands resolve project-relative names and remappings.txt.
        \\
    );
    if (!browser_enabled) try std.Io.File.stdout().writeStreamingAll(io, browser_disabled_message);
}

fn writeCompileHelp(io: std.Io) !void {
    try std.Io.File.stdout().writeStreamingAll(
        io,
        "usage: oksolc compile [-o FILE] [--parallel | --adaptive] [-j JOBS] [--no-cache] [--progress] [--profile-optimizer FILE] <SOURCE>...\n\n",
    );
    try clap.helpToFile(io, .stdout(), clap.Help, &compile_params, .{});
}

fn writeStandardJsonHelp(io: std.Io) !void {
    try std.Io.File.stdout().writeStreamingAll(
        io,
        "usage: oksolc standard-json [-o FILE] [--base-path PATH] [--include-path PATH]... " ++
            "[--allow-paths PATHS] [--parallel | --adaptive] [-j JOBS] [--no-cache] [--progress] " ++
            "[--profile-optimizer FILE] [INPUT]\n\n",
    );
    try clap.helpToFile(io, .stdout(), clap.Help, &standard_json_params, .{});
}

fn writeServeHelp(io: std.Io) !void {
    try std.Io.File.stdout().writeStreamingAll(
        io,
        "usage: oksolc serve [--browse | --stdio] [--source-path PATH] [--base-path PATH] [--include-path PATH]... " ++
            "[--allow-paths PATHS] [--parallel | --adaptive] [-j JOBS] [--no-cache]\n\n" ++
            "Watch source-path in oksolc.toml (default: src), compiling roots and used imports.\n" ++
            "Emit Standard JSON per line. Use --browse for a private link to live snapshots on 127.0.0.1 (default port 8080).\n" ++
            "--stdio selects Content-Length framed requests instead.\n\n",
    );
    try clap.helpToFile(io, .stdout(), clap.Help, &serve_params, .{});
    if (!browser_enabled) try std.Io.File.stdout().writeStreamingAll(io, browser_disabled_message);
}

fn writeWatchHelp(io: std.Io) !void {
    try std.Io.File.stdout().writeStreamingAll(
        io,
        "usage: oksolc watch [-o FILE] [--base-path PATH] [--include-path PATH]... " ++
            "[--allow-paths PATHS] [--parallel | --adaptive] [-j JOBS] " ++
            "[--no-cache] [--poll-ms MILLISECONDS] [--once] INPUT\n\n" ++
            "Watch a Standard JSON file. Without -o, each compact response is written to stdout.\n\n",
    );
    try clap.helpToFile(io, .stdout(), clap.Help, &watch_params, .{});
}

fn writeCacheHelp(io: std.Io) !void {
    try std.Io.File.stdout().writeStreamingAll(
        io,
        "usage: oksolc cache (stats|prune) [--max-bytes SIZE] " ++
            "[--max-entries ENTRIES]\n\n" ++
            "Inspect or prune the current project's external SQLite artifact cache. " ++
            "Prune defaults to configured limits.\n\n",
    );
    try clap.helpToFile(io, .stdout(), clap.Help, &cache_params, .{});
}

fn writeCleanHelp(io: std.Io) !void {
    try std.Io.File.stdout().writeStreamingAll(
        io,
        "usage: oksolc clean\n\n" ++
            "Remove the current project's generated external cache directory.\n\n",
    );
    try clap.helpToFile(io, .stdout(), clap.Help, &clean_params, .{});
}

test "filesystem source loader confines reads to canonical regular files" {
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    try temporary.dir.createDirPath(std.testing.io, "base/contracts");
    try temporary.dir.createDirPath(std.testing.io, "outside");
    try temporary.dir.writeFile(std.testing.io, .{
        .sub_path = "base/contracts/A.sol",
        .data = "contract A {}",
    });
    try temporary.dir.writeFile(std.testing.io, .{
        .sub_path = "outside/Secret.sol",
        .data = "secret",
    });
    const base_path = try std.testing.allocator.print(
        ".zig-cache/tmp/{s}/base",
        .{&temporary.sub_path},
    );
    defer std.testing.allocator.free(base_path);
    const outside_path = try std.testing.allocator.print(
        ".zig-cache/tmp/{s}/outside/Secret.sol",
        .{&temporary.sub_path},
    );
    defer std.testing.allocator.free(outside_path);
    const canonical_outside = try std.Io.Dir.cwd().realPathFileAlloc(
        std.testing.io,
        outside_path,
        std.testing.allocator,
    );
    defer std.testing.allocator.free(canonical_outside);

    var loader = try FileSourceLoader.init(
        std.testing.allocator,
        std.testing.io,
        .{ .base_path = base_path },
    );
    defer loader.deinit();

    const allowed = try loader.readPathAlloc(
        std.testing.allocator,
        "contracts/A.sol",
    );
    switch (allowed) {
        .contents => |contents| {
            defer std.testing.allocator.free(contents);
            try std.testing.expectEqualStrings("contract A {}", contents);
        },
        else => return error.UnexpectedSourceReadResult,
    }
    switch (try loader.readPathAlloc(std.testing.allocator, canonical_outside)) {
        .denied => {},
        else => return error.UnexpectedSourceReadResult,
    }
    switch (try loader.readPathAlloc(std.testing.allocator, "contracts")) {
        .denied => {},
        else => return error.UnexpectedSourceReadResult,
    }
}

test "filesystem source loader searches includes and only directly addresses allow roots" {
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    try temporary.dir.createDirPath(std.testing.io, "base");
    try temporary.dir.createDirPath(std.testing.io, "include");
    try temporary.dir.createDirPath(std.testing.io, "allowed");
    try temporary.dir.writeFile(std.testing.io, .{
        .sub_path = "include/Library.sol",
        .data = "library Library {}",
    });
    try temporary.dir.writeFile(std.testing.io, .{
        .sub_path = "base/Inside.sol",
        .data = "contract Inside {}",
    });
    try temporary.dir.writeFile(std.testing.io, .{
        .sub_path = "allowed/Direct.sol",
        .data = "contract Direct {}",
    });
    const base_path = try std.testing.allocator.print(
        ".zig-cache/tmp/{s}/base",
        .{&temporary.sub_path},
    );
    defer std.testing.allocator.free(base_path);
    const include_path = try std.testing.allocator.print(
        ".zig-cache/tmp/{s}/include",
        .{&temporary.sub_path},
    );
    defer std.testing.allocator.free(include_path);
    const allowed_path = try std.testing.allocator.print(
        ".zig-cache/tmp/{s}/allowed",
        .{&temporary.sub_path},
    );
    defer std.testing.allocator.free(allowed_path);
    const canonical_allowed = try std.Io.Dir.cwd().realPathFileAlloc(
        std.testing.io,
        allowed_path,
        std.testing.allocator,
    );
    defer std.testing.allocator.free(canonical_allowed);
    const direct_path = try std.testing.allocator.print(
        "{s}/Direct.sol",
        .{canonical_allowed},
    );
    defer std.testing.allocator.free(direct_path);
    var loader = try FileSourceLoader.init(
        std.testing.allocator,
        std.testing.io,
        .{
            .base_path = base_path,
            .include_paths = &.{include_path},
            .allow_paths = allowed_path,
        },
    );
    defer loader.deinit();

    const included = try loader.readPathAlloc(
        std.testing.allocator,
        "./Library.sol",
    );
    switch (included) {
        .contents => |contents| {
            defer std.testing.allocator.free(contents);
            try std.testing.expectEqualStrings("library Library {}", contents);
        },
        else => return error.UnexpectedSourceReadResult,
    }
    const direct = try loader.readPathAlloc(std.testing.allocator, direct_path);
    switch (direct) {
        .contents => |contents| {
            defer std.testing.allocator.free(contents);
            try std.testing.expectEqualStrings("contract Direct {}", contents);
        },
        else => return error.UnexpectedSourceReadResult,
    }
    const inside = try loader.readPathAlloc(
        std.testing.allocator,
        "./Inside.sol",
    );
    switch (inside) {
        .contents => |contents| {
            defer std.testing.allocator.free(contents);
            try std.testing.expectEqualStrings("contract Inside {}", contents);
        },
        else => return error.UnexpectedSourceReadResult,
    }
    const allowed_relative = try loader.readPathAlloc(
        std.testing.allocator,
        "../allowed/Direct.sol",
    );
    switch (allowed_relative) {
        .contents => |contents| {
            defer std.testing.allocator.free(contents);
            try std.testing.expectEqualStrings("contract Direct {}", contents);
        },
        else => return error.UnexpectedSourceReadResult,
    }
    switch (try loader.readPathAlloc(std.testing.allocator, "Direct.sol")) {
        .not_found => {},
        else => return error.UnexpectedSourceReadResult,
    }
}

test "filesystem source loader rejects symlink escapes" {
    if (comptime builtin.target.os.tag == .windows)
        return error.SkipZigTest;

    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    try temporary.dir.createDirPath(std.testing.io, "base");
    try temporary.dir.createDirPath(std.testing.io, "outside");
    try temporary.dir.writeFile(std.testing.io, .{
        .sub_path = "outside/Secret.sol",
        .data = "secret",
    });
    try temporary.dir.symLink(
        std.testing.io,
        "../outside/Secret.sol",
        "base/file-link.sol",
        .{},
    );
    try temporary.dir.symLink(
        std.testing.io,
        "../outside",
        "base/directory-link",
        .{ .is_directory = true },
    );
    const base_path = try std.testing.allocator.print(
        ".zig-cache/tmp/{s}/base",
        .{&temporary.sub_path},
    );
    defer std.testing.allocator.free(base_path);
    var loader = try FileSourceLoader.init(
        std.testing.allocator,
        std.testing.io,
        .{ .base_path = base_path },
    );
    defer loader.deinit();

    switch (try loader.readPathAlloc(std.testing.allocator, "file-link.sol")) {
        .denied => {},
        else => return error.UnexpectedSourceReadResult,
    }
    switch (try loader.readPathAlloc(
        std.testing.allocator,
        "directory-link/Secret.sol",
    )) {
        .denied => {},
        else => return error.UnexpectedSourceReadResult,
    }
}

test "compile entry points reject file and directory symlinks" {
    if (comptime builtin.target.os.tag == .windows) return error.SkipZigTest;
    const allocator = std.testing.allocator;
    const io = std.testing.io;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    try temporary.dir.createDirPath(io, "project/src");
    try temporary.dir.createDirPath(io, "outside");
    try temporary.dir.writeFile(io, .{ .sub_path = "outside/Secret.sol", .data = "contract Secret {}" });
    try temporary.dir.writeFile(io, .{ .sub_path = "project/src/C.sol", .data = "contract C {}" });
    try temporary.dir.symLink(io, "../../outside/Secret.sol", "project/src/link.sol", .{});
    try temporary.dir.symLink(io, "C.sol", "project/src/local.sol", .{});
    try temporary.dir.symLink(io, "../../outside", "project/src/linked", .{ .is_directory = true });
    const project = try temporary.dir.realPathFileAlloc(io, "project", allocator);
    defer allocator.free(project);
    for ([_][]const u8{ "src/link.sol", "src/local.sol", "src/linked/Secret.sol" }) |relative| {
        const path = try std.Io.Dir.path.join(allocator, &.{ project, relative });
        defer allocator.free(path);
        if (CompileInput.loadSourcesAt(allocator, io, &.{path}, project)) |result| {
            var loaded = result;
            loaded.deinit();
            return error.SymlinkSourceAccepted;
        } else |err| switch (err) {
            error.SourceNotRegularFile, error.SymLinkLoop, error.NotDir => {},
            else => return err,
        }
    }
}

test "filesystem source loader rejects symlinks in configured roots" {
    if (comptime builtin.target.os.tag == .windows)
        return error.SkipZigTest;

    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    try temporary.dir.createDirPath(std.testing.io, "target/root");
    try temporary.dir.symLink(
        std.testing.io,
        "target/root",
        "root-link",
        .{ .is_directory = true },
    );
    const linked_root = try std.testing.allocator.print(
        ".zig-cache/tmp/{s}/root-link",
        .{&temporary.sub_path},
    );
    defer std.testing.allocator.free(linked_root);

    if (FileSourceLoader.init(
        std.testing.allocator,
        std.testing.io,
        .{ .base_path = linked_root },
    )) |initialized| {
        var loader = initialized;
        loader.deinit();
        return error.UnexpectedSourceRootOpen;
    } else |_| {}
}

test "filesystem source loader rejects a swapped root ancestor" {
    if (comptime builtin.target.os.tag == .windows)
        return error.SkipZigTest;

    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    try temporary.dir.createDirPath(std.testing.io, "stable/parent/root");
    try temporary.dir.createDirPath(std.testing.io, "outside/root");
    const original_path = try std.testing.allocator.print(
        ".zig-cache/tmp/{s}/stable/parent/root",
        .{&temporary.sub_path},
    );
    defer std.testing.allocator.free(original_path);
    const canonical = try std.Io.Dir.cwd().realPathFileAlloc(
        std.testing.io,
        original_path,
        std.testing.allocator,
    );
    defer std.testing.allocator.free(canonical);

    try temporary.dir.rename(
        "stable/parent",
        temporary.dir,
        "stable/original-parent",
        std.testing.io,
    );
    try temporary.dir.symLink(
        std.testing.io,
        "../outside",
        "stable/parent",
        .{ .is_directory = true },
    );

    var loader: FileSourceLoader = .{
        .allocator = std.testing.allocator,
        .io = std.testing.io,
        .max_total_bytes = max_total_loaded_source_bytes,
    };
    defer loader.deinit();
    if (loader.openCanonicalDirectory(canonical, false)) |directory| {
        directory.close(std.testing.io);
        return error.UnexpectedSourceRootOpen;
    } else |_| {}
}

test "filesystem source loader rejects a FIFO without blocking" {
    if (comptime builtin.target.os.tag == .windows or
        builtin.target.os.tag == .wasi or
        builtin.target.os.tag == .uefi or
        !builtin.link_libc)
    {
        return error.SkipZigTest;
    }

    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    try temporary.dir.createDirPath(std.testing.io, "base");
    const base_path = try std.testing.allocator.print(
        ".zig-cache/tmp/{s}/base",
        .{&temporary.sub_path},
    );
    defer std.testing.allocator.free(base_path);
    const fifo_path = try std.testing.allocator.printSentinel(
        ".zig-cache/tmp/{s}/base/source.pipe",
        .{&temporary.sub_path},
        0,
    );
    defer std.testing.allocator.free(fifo_path);
    const fifo = struct {
        extern "c" fn mkfifo(path: [*:0]const u8, mode: std.c.mode_t) c_int;
    }.mkfifo;
    try std.testing.expectEqual(@as(c_int, 0), fifo(fifo_path.ptr, 0o600));

    var loader = try FileSourceLoader.init(
        std.testing.allocator,
        std.testing.io,
        .{ .base_path = base_path },
    );
    defer loader.deinit();
    switch (try loader.readPathAlloc(std.testing.allocator, "source.pipe")) {
        .denied => {},
        else => return error.UnexpectedSourceReadResult,
    }
}

test "filesystem source path arguments reject empty and implicit roots" {
    try std.testing.expectError(
        error.InvalidBasePath,
        validateSourcePathArguments("", &.{}),
    );
    try std.testing.expectError(
        error.IncludePathRequiresBasePath,
        validateSourcePathArguments(null, &.{"include"}),
    );
    try std.testing.expectError(
        error.InvalidIncludePath,
        validateSourcePathArguments(".", &.{""}),
    );
}

test "filesystem source loader enforces a per-request total byte limit" {
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    try temporary.dir.createDirPath(std.testing.io, "base");
    try temporary.dir.writeFile(std.testing.io, .{
        .sub_path = "base/A.sol",
        .data = "123",
    });
    try temporary.dir.writeFile(std.testing.io, .{
        .sub_path = "base/B.sol",
        .data = "45",
    });
    const base_path = try std.testing.allocator.print(
        ".zig-cache/tmp/{s}/base",
        .{&temporary.sub_path},
    );
    defer std.testing.allocator.free(base_path);
    var loader = try FileSourceLoader.init(
        std.testing.allocator,
        std.testing.io,
        .{ .base_path = base_path, .max_total_bytes = 4 },
    );
    defer loader.deinit();

    const first = try loader.readPathAlloc(std.testing.allocator, "A.sol");
    switch (first) {
        .contents => |contents| std.testing.allocator.free(contents),
        else => return error.UnexpectedSourceReadResult,
    }
    switch (try loader.readPathAlloc(std.testing.allocator, "B.sol")) {
        .too_large => {},
        else => return error.UnexpectedSourceReadResult,
    }
    loader.reset();
    const after_reset = try loader.readPathAlloc(std.testing.allocator, "B.sol");
    switch (after_reset) {
        .contents => |contents| std.testing.allocator.free(contents),
        else => return error.UnexpectedSourceReadResult,
    }
}

test "default parallel job policy is bounded and nonzero" {
    try std.testing.expect(defaultParallelJobs() >= 1);
    try std.testing.expect(defaultParallelJobs() <= max_default_parallel_jobs);
    try std.testing.expectEqual(defaultParallelJobs(), try resolveJobs(.{}, false, null));
    try std.testing.expectEqual(3, try resolveJobs(.{ .jobs = 3 }, false, null));
    const serial: ProjectConfig = .{ .parallel = false, .jobs = 4 };
    try std.testing.expectEqual(1, try resolveJobs(serial, false, null));
    try std.testing.expectEqual(4, try resolveJobs(serial, true, null));
    try std.testing.expectEqual(2, try resolveJobs(serial, false, 2));
    try std.testing.expectError(error.InvalidJobCount, resolveJobs(.{}, false, 0));
}

test "adaptive scheduling is opt-in and fixed CLI choices override configured adaptation" {
    const config: ProjectConfig = .{ .adaptive = true };
    const defaults: JobOptions = .{};
    try std.testing.expect(!defaults.useAdaptive(.{}));
    try std.testing.expect(defaults.useAdaptive(config));
    try std.testing.expect(!defaults.useAdaptive(.{ .parallel = false, .adaptive = true }));
    try std.testing.expect(!(JobOptions{ .jobs = 3 }).useAdaptive(config));
    try std.testing.expect(!(JobOptions{ .parallel = true }).useAdaptive(config));
    try std.testing.expect((JobOptions{ .adaptive = true, .jobs = 4 }).useAdaptive(.{ .parallel = false }));
    try std.testing.expectError(error.InvalidProjectConfig, parseProjectConfig(std.testing.allocator, "adaptive = 2\n"));
}

test "project config accepts parallel and cache policy" {
    const config = try parseProjectConfig(
        std.testing.allocator,
        "parallel = true\n" ++
            "adaptive = true\n" ++
            "jobs = 2\n" ++
            "cache = false\n" ++
            "cache-max-bytes = \"2GiB\"\n" ++
            "cache-max-entries = 4096\n" ++
            "cache-busy-timeout-ms = 50\n",
    );
    defer config.deinit(std.testing.allocator);
    try std.testing.expectEqual(@as(?bool, true), config.parallel);
    try std.testing.expectEqual(@as(?bool, true), config.adaptive);
    try std.testing.expectEqual(@as(?usize, 2), config.jobs);
    try std.testing.expectEqual(@as(?bool, false), config.cache);
    try std.testing.expectEqual(@as(?u64, 2 * 1024 * 1024 * 1024), config.cache_max_bytes);
    try std.testing.expectEqual(@as(?u64, 4096), config.cache_max_entries);
    try std.testing.expectEqual(@as(?u32, 50), config.cache_busy_timeout_ms);
    try std.testing.expectError(
        error.InvalidProjectConfig,
        parseProjectConfig(std.testing.allocator, "parallel = \"yes\"\n"),
    );
    try std.testing.expectError(
        error.UnknownProjectConfigKey,
        parseProjectConfig(std.testing.allocator, "unknown = true\n"),
    );
    try std.testing.expectError(
        error.InvalidProjectConfig,
        parseProjectConfig(std.testing.allocator, "jobs = -1\n"),
    );
    try std.testing.expectError(
        error.InvalidProjectConfig,
        parseProjectConfig(std.testing.allocator, "cache = \"off\"\n"),
    );
}

test "source path config owns merged strings and rejects escaping paths" {
    try std.testing.checkAllAllocationFailures(std.testing.allocator, struct {
        fn run(allocator: std.mem.Allocator) !void {
            const defaults = try parseProjectConfig(allocator, "source-path = \"src\"\n");
            defer defaults.deinit(allocator);
            const overrides = try parseProjectConfig(allocator, "source-path = \"contracts\"\n");
            defer overrides.deinit(allocator);
            const merged = try mergeProjectConfig(allocator, defaults, overrides);
            defer merged.deinit(allocator);
            try std.testing.expectEqualStrings("contracts", merged.source_path.?);
            const fallback = try mergeProjectConfig(allocator, defaults, .{});
            defer fallback.deinit(allocator);
            try std.testing.expectEqualStrings("src", fallback.source_path.?);
        }
    }.run, .{});
    try std.testing.expectError(error.InvalidSourcePath, parseProjectConfig(std.testing.allocator, "source-path = \"../lib\"\n"));
    try std.testing.expectError(error.InvalidProjectConfig, parseProjectConfig(std.testing.allocator, "source-path = false\n"));
}

test "persistent cache is on by default and either opt-out takes precedence" {
    try std.testing.expect(persistentCacheEnabled(.{}, false));
    try std.testing.expect(!persistentCacheEnabled(.{}, true));
    try std.testing.expect(!persistentCacheEnabled(.{ .cache = false }, false));
    try std.testing.expect(persistentCacheEnabled(.{ .cache = true }, false));
    try std.testing.expect(!persistentCacheEnabled(.{ .cache = true }, true));
}

test "cache authentication keys require exactly 256 bits of hexadecimal" {
    const expected: [32]u8 = @splat(0x5a);
    const encoded = std.fmt.bytesToHex(expected, .lower);
    try std.testing.expectEqual(
        expected,
        try parseCacheAuthenticationKey(&encoded),
    );
    try std.testing.expectError(
        error.InvalidCacheAuthenticationKey,
        parseCacheAuthenticationKey(encoded[0..62]),
    );
    try std.testing.expectError(
        error.InvalidCacheAuthenticationKey,
        parseCacheAuthenticationKey(&@as([64]u8, @splat('z'))),
    );
}

test "cache byte sizes accept binary suffixes and reject invalid values" {
    try std.testing.expectEqual(@as(u64, 17), try parseByteSize("17"));
    try std.testing.expectEqual(@as(u64, 17), try parseByteSize("17B"));
    try std.testing.expectEqual(@as(u64, 2 * 1024), try parseByteSize("2KiB"));
    try std.testing.expectEqual(@as(u64, 3 * 1024 * 1024), try parseByteSize("3MiB"));
    try std.testing.expectEqual(
        @as(u64, 4 * 1024 * 1024 * 1024),
        try parseByteSize("4GiB"),
    );
    try std.testing.expectError(error.InvalidCharacter, parseByteSize("1MB"));
    try std.testing.expectError(error.Overflow, parseByteSize("18446744073709551615GiB"));
}

test "XDG user config path prefers an absolute override and falls back to HOME" {
    const explicit = (try xdgApplicationPathAlloc(
        std.testing.allocator,
        "/var/config",
        "/home/example",
        ".config",
        user_config_filename,
    )).?;
    defer std.testing.allocator.free(explicit);
    try std.testing.expectEqualStrings(
        "/var/config/oksolc/config.toml",
        explicit,
    );

    const fallback = (try xdgApplicationPathAlloc(
        std.testing.allocator,
        "relative-is-invalid",
        "/home/example",
        ".config",
        user_config_filename,
    )).?;
    defer std.testing.allocator.free(fallback);
    try std.testing.expectEqualStrings(
        "/home/example/.config/oksolc/config.toml",
        fallback,
    );

    try std.testing.expectEqual(
        @as(?[]u8, null),
        try xdgApplicationPathAlloc(
            std.testing.allocator,
            null,
            null,
            ".config",
            user_config_filename,
        ),
    );
}

test "project cache paths are segregated below an external cache root" {
    const directory = try artifactCacheDirectoryUnderRootAlloc(
        std.testing.allocator,
        "/var/cache/oksolc/projects-v2",
        "/work/repository",
    );
    defer std.testing.allocator.free(directory);
    try std.testing.expect(std.mem.startsWith(
        u8,
        directory,
        "/var/cache/oksolc/projects-v2/",
    ));
    try std.testing.expectEqual(
        @as(usize, "/var/cache/oksolc/projects-v2/".len + 64),
        directory.len,
    );
    try std.testing.expect(!pathContainedBy("/work/repository", directory));
}

test "project discovery prefers the nearest config and stops at a repository" {
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    try temporary.dir.createDirPath(std.testing.io, "repo/.git");
    try temporary.dir.createDirPath(std.testing.io, "repo/contracts/nested");
    try temporary.dir.writeFile(std.testing.io, .{ .sub_path = "repo/contracts/foundry.toml", .data = "" });

    const repository_path = try std.testing.allocator.print(
        ".zig-cache/tmp/{s}/repo",
        .{&temporary.sub_path},
    );
    defer std.testing.allocator.free(repository_path);
    const repository = try std.Io.Dir.cwd().realPathFileAlloc(
        std.testing.io,
        repository_path,
        std.testing.allocator,
    );
    defer std.testing.allocator.free(repository);
    const nested_path = try std.Io.Dir.path.join(
        std.testing.allocator,
        &.{ repository, "contracts", "nested" },
    );
    defer std.testing.allocator.free(nested_path);

    const outer = try findProjectRootAlloc(
        std.testing.allocator,
        std.testing.io,
        nested_path,
        null,
    );
    defer std.testing.allocator.free(outer);
    try std.testing.expectEqualStrings(repository, outer);

    const expected_nested = try std.Io.Dir.path.join(
        std.testing.allocator,
        &.{ repository, "contracts" },
    );
    defer std.testing.allocator.free(expected_nested);
    const foundry_project = try findProjectRootAlloc(
        std.testing.allocator,
        std.testing.io,
        nested_path,
        @import("native_test_config.zig").config_filename,
    );
    defer std.testing.allocator.free(foundry_project);
    try std.testing.expectEqualStrings(expected_nested, foundry_project);
    const boundary = try securityRootAlloc(std.testing.allocator, std.testing.io, foundry_project);
    defer std.testing.allocator.free(boundary);
    try std.testing.expectEqualStrings(repository, boundary);

    try temporary.dir.writeFile(std.testing.io, .{
        .sub_path = "repo/contracts/oksolc.toml",
        .data = "parallel = false\n",
    });
    const nested_project = try findProjectRootAlloc(
        std.testing.allocator,
        std.testing.io,
        nested_path,
        null,
    );
    defer std.testing.allocator.free(nested_project);
    try std.testing.expectEqualStrings(expected_nested, nested_project);
}

test "cache security boundary covers the enclosing repository" {
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    try temporary.dir.createDirPath(std.testing.io, "repo/.git");
    try temporary.dir.createDirPath(std.testing.io, "repo/nested/project");

    const repository_path = try std.testing.allocator.print(
        ".zig-cache/tmp/{s}/repo",
        .{&temporary.sub_path},
    );
    defer std.testing.allocator.free(repository_path);
    const repository = try std.Io.Dir.cwd().realPathFileAlloc(
        std.testing.io,
        repository_path,
        std.testing.allocator,
    );
    defer std.testing.allocator.free(repository);
    const project = try std.Io.Dir.path.join(
        std.testing.allocator,
        &.{ repository, "nested", "project" },
    );
    defer std.testing.allocator.free(project);

    const boundary = try securityRootAlloc(
        std.testing.allocator,
        std.testing.io,
        project,
    );
    defer std.testing.allocator.free(boundary);
    try std.testing.expectEqualStrings(repository, boundary);
}

test "artifact cache directory is private even when it already exists" {
    if (comptime !@hasDecl(std.Io.Dir.Permissions, "toMode")) return;

    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    try temporary.dir.createDir(
        std.testing.io,
        "cache-dir",
        std.Io.Dir.Permissions.fromMode(0o755),
    );
    const database_path = try std.testing.allocator.print(
        ".zig-cache/tmp/{s}/cache-dir/artifacts.sqlite",
        .{&temporary.sub_path},
    );
    defer std.testing.allocator.free(database_path);
    try std.testing.expect(prepareArtifactCacheDirectory(
        std.testing.io,
        database_path,
    ));
    const directory_path = std.Io.Dir.path.dirname(database_path).?;
    const stat = try std.Io.Dir.cwd().statFile(std.testing.io, directory_path, .{});
    try std.testing.expectEqual(
        @as(std.posix.mode_t, 0o700),
        stat.permissions.toMode() & 0o777,
    );
}

test "artifact cache directory rejects a symlink without changing its target" {
    if (comptime @import("builtin").target.os.tag == .windows)
        return error.SkipZigTest;

    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    try temporary.dir.createDir(
        std.testing.io,
        "outside",
        std.Io.Dir.Permissions.fromMode(0o755),
    );
    try temporary.dir.symLink(
        std.testing.io,
        "outside",
        "cache-dir",
        .{ .is_directory = true },
    );
    const database_path = try std.testing.allocator.print(
        ".zig-cache/tmp/{s}/cache-dir/artifacts.sqlite",
        .{&temporary.sub_path},
    );
    defer std.testing.allocator.free(database_path);

    try std.testing.expect(!prepareArtifactCacheDirectory(
        std.testing.io,
        database_path,
    ));
    const target_stat = try temporary.dir.statFile(
        std.testing.io,
        "outside",
        .{},
    );
    try std.testing.expectEqual(
        @as(std.posix.mode_t, 0o755),
        target_stat.permissions.toMode() & 0o777,
    );
    try std.testing.expectError(
        error.FileNotFound,
        temporary.dir.access(std.testing.io, "outside/artifacts.sqlite", .{}),
    );
}

test "project config overrides user defaults but cannot force caching" {
    const merged = try mergeProjectConfig(
        std.testing.allocator,
        .{
            .parallel = true,
            .jobs = 4,
            .cache = false,
            .cache_max_bytes = 1,
            .cache_max_entries = 2,
            .cache_busy_timeout_ms = 3,
        },
        restrictProjectCacheOptIn(.{
            .jobs = 2,
            .cache = true,
            .cache_max_bytes = 4,
            .cache_busy_timeout_ms = 5,
        }),
    );
    try std.testing.expectEqual(@as(?bool, true), merged.parallel);
    try std.testing.expectEqual(@as(?usize, 2), merged.jobs);
    try std.testing.expectEqual(@as(?bool, false), merged.cache);
    try std.testing.expectEqual(@as(?u64, 4), merged.cache_max_bytes);
    try std.testing.expectEqual(@as(?u64, 2), merged.cache_max_entries);
    try std.testing.expectEqual(@as(?u32, 5), merged.cache_busy_timeout_ms);

    defer merged.deinit(std.testing.allocator);
    const trusted_opt_in = try mergeProjectConfig(
        std.testing.allocator,
        .{ .cache = true },
        restrictProjectCacheOptIn(.{ .cache = true }),
    );
    defer trusted_opt_in.deinit(std.testing.allocator);
    try std.testing.expectEqual(@as(?bool, true), trusted_opt_in.cache);

    const project_opt_out = try mergeProjectConfig(
        std.testing.allocator,
        .{ .cache = true },
        restrictProjectCacheOptIn(.{ .cache = false }),
    );
    defer project_opt_out.deinit(std.testing.allocator);
    try std.testing.expectEqual(@as(?bool, false), project_opt_out.cache);
}

test "stdio compilation contains internal failures and preserves allocation errors" {
    const FailingCompiler = struct {
        failure: ?solidity.standard_json.CompileError = error.InternalFailure,

        fn compile(context: *anyopaque, allocator: std.mem.Allocator, _: solidity.standard_json.Request) solidity.standard_json.CompileError!solidity.standard_json.Output {
            const self: *@This() = @ptrCast(@alignCast(context));
            if (self.failure) |err| {
                self.failure = null;
                return err;
            }
            return .{ .allocator = allocator, .bytes = try allocator.dupe(u8, "{}") };
        }
    };
    var state: FailingCompiler = .{};
    const compiler: solidity.standard_json.Compiler = .{ .context = &state, .compile_fn = FailingCompiler.compile };
    var failed = try compileServeRequest(compiler, std.testing.allocator, .{ .input = "{}" });
    defer failed.deinit();
    try std.testing.expectEqualStrings(solidity.libsolc.libsolc.responses.internal_failure, failed.bytes);
    var later = try compileServeRequest(compiler, std.testing.allocator, .{ .input = "{}" });
    defer later.deinit();
    try std.testing.expectEqualStrings("{}", later.bytes);
    state.failure = error.OutOfMemory;
    try std.testing.expectError(error.OutOfMemory, compileServeRequest(compiler, std.testing.allocator, .{ .input = "{}" }));
}

test "serve framing accepts CRLF and LF messages" {
    var reader: std.Io.Reader = .fixed(
        "Content-Type: application/json\r\n" ++
            "Content-Length: 2\r\n\r\n{}" ++
            "content-length: 2\n\n[]",
    );
    const first = (try readServeFrameAlloc(&reader, std.testing.allocator)).?;
    defer std.testing.allocator.free(first);
    try std.testing.expectEqualStrings("{}", first);
    const second = (try readServeFrameAlloc(&reader, std.testing.allocator)).?;
    defer std.testing.allocator.free(second);
    try std.testing.expectEqualStrings("[]", second);
    try std.testing.expectEqual(
        @as(?[]u8, null),
        try readServeFrameAlloc(&reader, std.testing.allocator),
    );

    var output_buffer: [64]u8 = undefined;
    var writer: std.Io.Writer = .fixed(&output_buffer);
    try writeServeFrame(&writer, "{}");
    try std.testing.expectEqualStrings(
        "Content-Length: 2\r\n\r\n{}",
        writer.buffered(),
    );
}

test "serve framing rejects ambiguous or oversized messages" {
    var duplicate: std.Io.Reader = .fixed(
        "Content-Length: 0\nContent-Length: 0\n\n",
    );
    try std.testing.expectError(
        error.DuplicateContentLength,
        readServeFrameAlloc(&duplicate, std.testing.allocator),
    );

    var missing: std.Io.Reader = .fixed("Content-Type: application/json\n\n");
    try std.testing.expectError(
        error.MissingContentLength,
        readServeFrameAlloc(&missing, std.testing.allocator),
    );

    var oversized: std.Io.Reader = .fixed(
        "Content-Length: 268435457\n\n",
    );
    try std.testing.expectError(
        error.InputTooLarge,
        readServeFrameAlloc(&oversized, std.testing.allocator),
    );
}

test "live workspace and progress are readable while the initial compiler is blocked" {
    const Fixture = struct {
        io: std.Io,
        entered: std.Io.Event = .unset,
        release: std.Io.Event = .unset,

        fn compile(context: *anyopaque, allocator: std.mem.Allocator, request: solidity.standard_json.Request) solidity.standard_json.CompileError!solidity.standard_json.Output {
            const self: *@This() = @ptrCast(@alignCast(context));
            request.progress.?.report(.{ .stage = .generating_contracts, .completed_items = 1, .estimated_total_items = 3, .item_name = "Initial" });
            self.entered.set(self.io);
            self.release.wait(self.io) catch return error.InternalFailure;
            return .{ .allocator = allocator, .bytes = try allocator.dupe(u8, "{}") };
        }
    };
    const allocator = std.testing.allocator;
    const io = std.testing.io;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    try temporary.dir.writeFile(io, .{ .sub_path = "Initial.sol", .data = "contract Initial {}" });
    const root = try temporary.dir.realPathFileAlloc(io, ".", allocator);
    defer allocator.free(root);
    var loader = try FileSourceLoader.init(allocator, io, .{ .base_path = root });
    defer loader.deinit();
    var store = try @import("browser/store.zig").Store.open(allocator, io, ":memory:");
    defer store.deinit();
    var live: BrowserLive = .{ .io = io, .source_path = "." };
    var fixture: Fixture = .{ .io = io };
    var service: SourceService = .{
        .allocator = allocator,
        .io = io,
        .compiler_io = null,
        .compiler = .{ .context = &fixture, .compile_fn = Fixture.compile },
        .loader = &loader,
        .directory_path = root,
        .project_root = root,
        .prefix = "",
        .poll_ms = 30,
        .store = &store,
        .live = &live,
    };
    defer service.deinit();
    var future = try io.concurrent(SourceService.update, .{&service});
    defer {
        fixture.release.set(io);
        future.cancel(io) catch {};
    }
    try fixture.entered.waitTimeout(io, .{ .duration = .{ .clock = .awake, .raw = .fromSeconds(10) } });
    try std.testing.expectEqual(@as(?i64, null), try store.latest());
    const pending = live.get();
    try std.testing.expectEqual(.compiling, pending.state.phase);
    try std.testing.expectEqual(@as(usize, 1), pending.state.completed_items);
    try std.testing.expectEqual(@as(usize, 3), pending.state.total_items);
    const file = (try store.fileAlloc(allocator, 0, "Initial.sol")).?;
    defer allocator.free(file.content.?);
    try std.testing.expectEqualStrings("contract Initial {}", file.content.?);
    fixture.release.set(io);
    try future.await(io);
    try std.testing.expectEqual(.watching, live.get().state.phase);
    try std.testing.expectEqual(@as(?i64, 1), live.get().current);
}

test "live publication retries retain output and invalidate changed request or import bytes" {
    const Fixture = struct {
        calls: usize = 0,

        fn compile(context: *anyopaque, allocator: std.mem.Allocator, request: solidity.standard_json.Request) solidity.standard_json.CompileError!solidity.standard_json.Output {
            const self: *@This() = @ptrCast(@alignCast(context));
            self.calls += 1;
            const imported = request.source_loader.?.read(allocator, "source", "lib/Used.sol") catch return error.InternalFailure;
            defer imported.deinit(allocator);
            if (imported != .contents) return error.InternalFailure;
            return .{ .allocator = allocator, .bytes = try std.json.Stringify.valueAlloc(allocator, .{
                .imported = imported.contents,
                .call = self.calls,
            }, .{}) };
        }
    };
    const allocator = std.testing.allocator;
    const io = std.testing.io;
    // Retain completed output across failed saves and validate every read before retrying.
    for (0..4) |edit| {
        var temporary = std.testing.tmpDir(.{});
        defer temporary.cleanup();
        try temporary.dir.createDir(io, "src", .default_dir);
        try temporary.dir.createDir(io, "lib", .default_dir);
        try temporary.dir.writeFile(io, .{ .sub_path = "src/Initial.sol", .data = "contract Initial {}" });
        try temporary.dir.writeFile(io, .{ .sub_path = "lib/Used.sol", .data = "library Used { /*1*/ }" });
        const root = try temporary.dir.realPathFileAlloc(io, ".", allocator);
        defer allocator.free(root);
        const source_root = try std.Io.Dir.path.join(allocator, &.{ root, "src" });
        defer allocator.free(source_root);
        var loader = try FileSourceLoader.init(allocator, io, .{ .base_path = root });
        defer loader.deinit();
        var store = try @import("browser/store.zig").Store.open(allocator, io, ":memory:");
        defer store.deinit();
        try store.db.execNoArgs("CREATE TRIGGER reject_publication BEFORE INSERT ON compilation BEGIN SELECT RAISE(ABORT,'test'); END;");
        var live: BrowserLive = .{ .io = io, .source_path = "src" };
        var fixture: Fixture = .{};
        var service: SourceService = .{
            .allocator = allocator,
            .io = io,
            .compiler_io = null,
            .compiler = .{ .context = &fixture, .compile_fn = Fixture.compile },
            .loader = &loader,
            .directory_path = source_root,
            .project_root = root,
            .prefix = "src",
            .poll_ms = 30,
            .store = &store,
            .live = &live,
        };
        defer service.deinit();
        try std.testing.expectError(error.ConstraintTrigger, service.update());
        const workspace_revision = live.get().workspace_revision;
        const initial_snapshot = try store.latest();
        for (0..3) |_| {
            try std.testing.expectError(error.ConstraintTrigger, service.update());
            try std.testing.expectEqual(@as(usize, 1), fixture.calls);
            try std.testing.expectEqual(.stale, live.get().state.phase);
            try std.testing.expectEqual(initial_snapshot, try store.latest());
            try std.testing.expectEqual(workspace_revision, live.get().workspace_revision);
        }
        switch (edit) {
            0 => try temporary.dir.writeFile(io, .{ .sub_path = "lib/Used.sol", .data = "library Used { /*2*/ }" }),
            1 => try temporary.dir.writeFile(io, .{ .sub_path = "src/Initial.sol", .data = "contract Changed {}" }),
            2 => try temporary.dir.writeFile(io, .{ .sub_path = "remappings.txt", .data = "pkg/=lib/\n" }),
            3 => try temporary.dir.writeFile(io, .{ .sub_path = "src/Added.sol", .data = "contract Added {}" }),
            else => unreachable,
        }
        try std.testing.expectError(error.ConstraintTrigger, service.update());
        try std.testing.expectEqual(@as(usize, 2), fixture.calls);
        try std.testing.expectEqual(workspace_revision + 1, live.get().workspace_revision);
        const saved = try allocator.dupe(u8, service.pending.?.output.bytes);
        defer allocator.free(saved);
        try store.db.execNoArgs("DROP TRIGGER reject_publication;");
        try service.update();
        try std.testing.expectEqual(@as(usize, 2), fixture.calls);
        try std.testing.expectEqual(.watching, live.get().state.phase);
        try std.testing.expect(service.pending == null);
        const id = live.get().current.?;
        const output = (try store.documentAlloc(allocator, id, .output)).?;
        defer allocator.free(output);
        try std.testing.expectEqualStrings(saved, output);
        try service.update();
        try std.testing.expectEqual(@as(usize, 2), fixture.calls);
        // Revert to a previously accepted revision after another failed
        // update. Its old read set must not bless the intervening page.
        try store.db.execNoArgs("CREATE TRIGGER reject_publication BEFORE INSERT ON compilation BEGIN SELECT RAISE(ABORT,'test'); END;");
        try temporary.dir.writeFile(io, .{ .sub_path = "lib/Used.sol", .data = "library Used { /*3*/ }" });
        try std.testing.expectError(error.ConstraintTrigger, service.update());
        const calls_before_revert = fixture.calls;
        const reverted = if (edit == 0) "library Used { /*2*/ }" else "library Used { /*1*/ }";
        try temporary.dir.writeFile(io, .{ .sub_path = "lib/Used.sol", .data = reverted });
        try store.db.execNoArgs("DROP TRIGGER reject_publication;");
        try service.update();
        try std.testing.expectEqual(calls_before_revert + 1, fixture.calls);
        const final = (try store.documentAlloc(allocator, live.get().current.?, .output)).?;
        defer allocator.free(final);
        try std.testing.expect(std.mem.find(u8, final, reverted) != null);
        try std.testing.expect(service.pending == null);
        try std.testing.expectEqual(.watching, live.get().state.phase);
    }
}

test {
    _ = AdaptiveJobs;
    _ = CompileInput;
    _ = @import("install.zig");
    _ = @import("native_test_cache.zig");
    _ = @import("native_test_config.zig");
    _ = @import("native_test_remappings.zig");
    _ = @import("native_test_json.zig");
    if (native_tests_enabled) _ = @import("native_test.zig");
    _ = ProjectSources;
    _ = @import("browser/capture.zig");
    if (browser_enabled) _ = @import("browser/server.zig");
    _ = @import("browser/live.zig");
    _ = @import("browser/resume.zig");
}
