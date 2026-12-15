# oksolc

`oksolc` is a Zig implementation of the Solidity compiler, originally built for
our work on [Chainwall](https://chainwall.org).

The project aims to enable faster iteration on the Solidity developer
experience and introduce new features.

The supported compilation path is the optimized, via-IR compilation through the
Standard JSON interface.

The project provides:

- `oksolc`, a small command-line interface
- a shared `libsolc`-compatible C ABI and installed `libsolc.h`
- a public Zig module named `solidity`

Note this project was built with AI assistance (using GPT 5.5 then 5.6 Sol) but
under strict human guidance and control, our team having previous experience in
building compilers and in formal verification. We intend to publish the methods
and controls that we used.

## Status and compatibility

The optimized via-IR pipeline supports Solidity `0.8.36`, `0.8.37`, `0.8.38`,
and `0.8.39` compatibility targets for Standard JSON, bytecode, and diagnostics.
The default is `0.8.39`. Use `--solc-version` to select a different release.

```sh
oksolc standard-json --solc-version 0.8.36 request.json
```

All four targets include the applicable via-IR compiler security fixes from
solc `0.8.37` through `0.8.39` (`SOL-2026-4`, `SOL-2026-6`, `SOL-2026-7`, and
`SOL-2026-8`).
[Solidity compiler bug list](https://docs.soliditylang.org/en/latest/bugs.html)

A single pass over the 17 local and bundled external workloads matched the
complete Standard JSON output of solc `0.8.37`, `0.8.38`, and `0.8.39` with
both one and six jobs. Fifteen workloads produced exact creation and deployed
bytecode, and Farcaster and Seaport returned identical compilation diagnostics.
For the `0.8.36` target, 13 of the 15 bytecode-producing workloads matched
exactly. Sablier v2 and the 2022 Uniswap v4 fixture differed in bytecode because
oksolc applies a fix that separates constant helpers for checked and unchecked
arithmetic. Four other workloads differed only in source maps. 

Intentional exceptions:

- Named custom-error arguments in `require` encode in declaration order.
- Array bounds retain hexadecimal spelling in IR.
- Empty dispatch omits unused helpers from unoptimized IR.
- Conditional tuples of equivalent calldata-array types compile, including
  assignments such as `(a, b) = chooseA ? (a, b) : (b, a)` and analogous tuple
  returns. This covers dynamic, fixed-size, and nested arrays where solc 0.8.36
  raises an internal compiler error in via-IR compilation with or without
  optimization. Conversion copies the calldata offset and, for dynamic arrays,
  length; it requires the same element type, array shape, and data location.
- Hexadecimal subassembly prefixes require a following hex digit.
- Yul `memoryguard` retains the exclusive `2^32 - 1` size limit.
- Yul rejects literal names that collide with qualified object or data paths
  in every declaration order, including orders accepted by solc 0.8.36.
- Static returndata totals above `2^32 - 1` remain exact instead
  of reproducing solc's 32-bit wrapping.
- ABI calldata heads and member offsets above `2^32 - 1` remain exact instead
  of reproducing solc's 32-bit wrapping.
- `MCOPY` gas estimates include the full memory expansion over both accessed
  ranges, correcting solc 0.8.36's underestimate. This affects reported gas
  estimates, not emitted bytecode.

The `compile` command enables the optimizer with 200 runs. Use `standard-json`
when exact control of compiler settings or output selection is required.

## Versions and releases

oksolc has an independent product version. The Solidity version identifies its
compatibility target. See the [changelog](CHANGELOG.md) for release history.

```console
$ oksolc version
oksolc 0.3.0 (Solidity 0.8.39)
$ oksolc --version
oksolc, a solidity compiler commandline interface
Version: 0.8.39+oksolc.0.3.0
```

`oksolc version --json` returns `version` (the product version),
`solidity_version` (the compatibility target), `compatibility_version` (the
Solidity SemVer with oksolc build metadata), and `build_identity` (the compiler
content identity, or `null` if unavailable). Include this output in bug reports.
The public Zig module exposes the product version as `solidity.version` and the
default Solidity target as `solidity.baseline.version`. Zig callers can select
a release from `solidity.SolcVersion` through `solidity.standard_json.Request.solc_version`.

`--version` and the C ABI's `solidity_version()` retain a Solidity-compatible
SemVer for tools such as Foundry. The CLI accepts `--solc-version` with version
reporting and `--standard-json`. The C ABI uses the default target. Contract
metadata and CBOR use the selected reference compiler identity. Use the product
version for upgrade comparisons because SemVer precedence ignores build metadata.

## Zig API migration for 0.2.0

Direct users of `solidity.incremental.SemanticRevision` must retain and destroy
the marker returned by `initializeDependencyMasks`. The marker owns its scratch
bitset and borrows the revision's mask storage and the source graph. Keep both
alive and keep graph topology and mask keys fixed until `marker.deinit()`.
Collect references through `marker.mark`, which replaces the removed
`SemanticRevision.markDependencyUsed` method:

```zig
const solidity = @import("solidity");
const incremental = solidity.incremental;

const Reference = struct {
    importer: incremental.SourceId,
    referenced: incremental.SourceId,
};

fn collectDependencies(
    revision: *incremental.SemanticRevision,
    graph: *const incremental.SourceGraph,
    references: []const Reference,
) !void {
    var marker: incremental.DependencyMaskMarker =
        try revision.initializeDependencyMasks(graph);
    defer marker.deinit();
    for (references) |reference|
        marker.mark(reference.importer, reference.referenced);
}
```

Initialization failure leaves the mask list empty and permits retrying on the
same revision. Standard JSON and C ABI callers need no migration.

## Requirements

- Zig `0.17.1`
- [okevm](https://github.com/okcontract/okevm) 0.1.0 for native tests (fetched by Zig)
- TypeScript `7.0.2` (`tsc`) and Bun `1.4.5` only for the optional web browser
- libc and a working C toolchain
- Clang with ASan/UBSan runtimes for `fuzz-json-adapter` and `fuzz` (limited to
  the yyjson adapter for now)
- Python 3 for tests and benchmark orchestration
- `solc` version `0.8.36` for optional reference audits and local benchmark
  comparisons, and `0.8.39` for external benchmark comparisons by default
- `zstd` to replay the bundled external benchmarks; Forge and Git to capture
  fresh requests, plus Node.js/npm for old Uniswap and Node.js for Pendle setup

The first Zig build downloads the dependencies declared in `build.zig.zon`.

## Build and install

Install the compiler and native Solidity test runner with Homebrew.

```sh
brew install okcontract/tap/oksolc
brew test okcontract/tap/oksolc
```

If Homebrew asks for trust, run `brew trust --formula okcontract/tap/oksolc`
and repeat the install command.

To build the CLI, shared library and C header from source, run

```sh
zig build install -Doptimize=fast
```

The default CLI includes `oksolc test`. Zig fetches the engine archive
pinned by revision and package hash in `build.zig.zon`. No Git submodule,
sibling checkout or Forge installation is required. Use `-Dokevm=false` for
a compiler-only build. Engine notices are installed under
`share/licenses/oksolc/okevm`.

The executable is at `zig-out/bin/oksolc`. The library and header are in
`zig-out/lib` and `zig-out/include`. Add `zig-out/bin` to your `PATH` or append
`--prefix "$HOME/.local"` to the build command.

For development, omit `-Doptimize` for `debug` mode, or use
`-Doptimize=safe` for an optimized build with runtime safety checks. To
build only the CLI, use `zig build build-cli`.

The yyjson adapter, yyjson, and SQLite compile as separate build jobs shared by
the CLI, library, and tests. They can run alongside C binding generation. Zig
uses the available cores by default; add `-jN` to limit concurrent build jobs.

C bindings use the pinned official `translate-c` package. Zig 0.17 can reuse
configuration while compiler inputs are hashed at build time. Source edits,
additions, and removals refresh the compiler identity. Header translation waits
for this identity; a post-build check rejects edits during translation or
compilation, and an unchanged retry recovers automatically.
`zig build test-build-cache` checks this behavior.

The web browser is disabled by default, so ordinary builds require neither Bun
nor TypeScript. To include `oksolc browse` and `oksolc serve --browse`, install
the pinned browser tools and opt in:

```sh
zig build -Doptimize=fast -Dbrowser=true
```

Release builds strip debug information from `oksolc` and `libsolc` by default.
Use `-Dstrip=false` to keep symbols for debugging. For distribution, select a
target and keep stripping enabled.

```sh
zig build -Dtarget=aarch64-macos -Doptimize=fast -Dstrip=true \
  --prefix build/macos-arm64
zig build -Dtarget=x86_64-linux-gnu -Doptimize=fast -Dstrip=true \
  --prefix build/linux-amd64
```

## Compile contracts

Compile one or more Solidity files and write the Standard JSON result to stdout:

```sh
oksolc compile Contract.sol Library.sol
```

For control over compiler settings and requested artifacts, supply a Standard
JSON request from a file or stdin. Use `-o` to save the result:

```sh
oksolc standard-json request.json
oksolc standard-json - < request.json
oksolc standard-json -o build/output.json request.json
```

For filesystem imports, `--base-path` sets the source lookup root and repeatable
`--include-path` options add library directories (include paths require an
explicit base path).

AS of now, source paths must stay within the configured roots and cannot contain
symlinks.

Independent contract backends compile in parallel by default, using up to
two jobs including the main thread. Use `--jobs 1` to run serially or set a
higher limit for large projects.

```sh
oksolc compile --jobs 4 Contract.sol Library.sol
oksolc compile --adaptive Contract.sol Library.sol
```

Use `--adaptive` on `compile`, `standard-json`, `test`, `serve`, `watch` or
`browse` to adjust concurrency as work becomes available. It starts with
up to two jobs and adds at most one every 100 ms while the current jobs
are busy. It checks available memory, peak process memory and system load
between contracts and test suites. Under pressure it lets running jobs
finish and admits fewer new ones. A single job can still exceed
available memory.

Adaptive mode uses at most eight jobs and respects the physical core count
on macOS and Linux. On Linux it also checks CPU affinity and cgroup v2 CPU
and memory limits. Missing host measurements restrict the scheduler to
at most two jobs. Use `--adaptive --jobs 4` to set a lower ceiling.

Add `--progress` for terminal progress, or `--profile-optimizer FILE` to save
compiler timings as JSON. Run `oksolc --help` or `oksolc <command> --help` for
all options.

Use real directories for `-o`, `--profile-optimizer`, and browser `--database`
paths. The CLI rejects symlinks in parent directories, including during
watch updates. To write outside the project, specify the destination
directly. Output and profile files can use new directories. For an explicit
database path, create the parent directory first.

## Use with Foundry

Point your project’s `foundry.toml` at the built executable and enable the
supported optimized via-IR pipeline:

```toml
[profile.default]
solc = "/absolute/path/to/oksolc/zig-out/bin/oksolc"
via_ir = true
optimizer = true
optimizer_runs = 200
```

Then run `forge build` as usual. Run `forge clean` first if you need to rebuild
artifacts produced by a previous compiler.

To change the default job limit for the project, add an `oksolc.toml`
alongside `foundry.toml`. Set `parallel = false` to run serially. This
example enables adaptive scheduling up to four jobs, including when Forge
invokes `oksolc --standard-json`.

```toml
adaptive = true
jobs = 4
```

Omit `adaptive` for a fixed limit. An explicit `--jobs N` or `--parallel`
selects fixed scheduling for that run unless you also pass `--adaptive`.

## Run Solidity tests

For engine development, use `-Dlocal-okevm=true` to build against a
sibling `../okevm` checkout. Both debug and release builds otherwise use
the pinned engine.
To rebuild only the CLI and run a project, use

```sh
zig build build-cli -Doptimize=fast
./zig-out/bin/oksolc test --base-path /path/to/solidity-project
```

With `oksolc` on your `PATH`, run these commands from a Solidity project.

```sh
oksolc test
oksolc test --match-contract Vault --match-test testDeposit --json
oksolc test --rerun-failed
```

`--rerun-failed` matches each saved source, contract, and test signature.
If a test was renamed, removed, or filtered out, the command exits with
code 1 and keeps its ID alongside any tests that still fail. JSON reports
list missing IDs in `unresolved`. If a replay runs only some saved tests,
the next retry uses the original sources and filters with the latest
execution settings, including the fuzz seed, for all remaining tests.
Run the full suite with `oksolc test` to replace the history after an
intentional rename or removal.

The runner discovers installed Solidity packages in `lib` and `node_modules`
by default. Set `libs = ["vendor"]` in the active Foundry profile to change
the directories, or `auto_detect_remappings = false` to disable discovery.
The runner searches within the project and configured include paths. It
uses `remappings.txt` first, then `foundry.toml`, then discovered packages.
Nested libraries can use their own installed version of a dependency.

`gas_limit` sets the budget for each deployment and call and the initial
value of `block.gaslimit`. The runner accepts integers and quoted decimal
values from 1 through 9223372036854775807. `"max"` selects that upper
bound. `--gas-limit` overrides the profile setting.

The profile's `skip` list filters test sources, including explicitly named
files, before compilation. For example, `skip = ["test/slow/**", "Legacy"]`
excludes the slow directory and files with `Legacy` in their name. A test
can still import a skipped file as a dependency.

The runner checks the global assertion flag set by `forge-std`'s `fail()`
even when the test returns normally. For older suites that only expose a
`failed()` getter, set `legacy_assertions = true` in the active profile or
use `FOUNDRY_LEGACY_ASSERTIONS=true`.

A failed `vm.expectRevert` or `vm.expectPartialRevert` check fails the test
even if Solidity catches the resulting `CheatcodeError` or discards a
low-level call or creation result. Forge 1.10.1 can report these tests as
passed.

Changes made by `vm.deal`, `vm.setNonce`, and `vm.setNonceUnsafe` survive a
caught call revert. So do transfers, storage writes, and deployments from
successful `vm.executeTransaction` calls. The enclosing call's own changes
roll back, and each test and fuzz trial starts from its prepared fixture.

`vm.readLine(path)` reads one UTF-8 line at a time from a project file or
an in-memory fixture. It strips LF or CRLF and returns an empty string at
end of file. Equivalent paths share a cursor until `vm.closeFile(path)`
resets it. Cursors survive caught reverts and snapshot restores within a
call. Each test and fuzz trial starts at the beginning. Disk reads default
to project files under the working directory. Use `--allow-read PATH` to
select readable project files or directories.

`vm.executeTransaction` checks the signed nonce and gas limits, but charges
no gas fees. The sender only needs to cover the transferred value. A rejected
transaction leaves the nonce unchanged. If execution reverts or halts,
the caller can catch `CheatcodeError(string)`. The sender's nonce increment
and accepted EIP-7702 authorizations survive the revert.

The runner finalizes a signed transaction before `vm.executeTransaction`
returns. Under Shanghai, a successful `SELFDESTRUCT` therefore removes code
and storage immediately. From Cancun onward, deletion requires creation
in that same signed transaction.

A snapshot restored during its original invocation includes pending account
changes. When a later test restores a `setUp()` snapshot, the runner has
already applied the snapshot's account deletions and cleared its transient
storage. The snapshot retains its warm account and storage accesses.

The test sender and recipient start warm. `vm.cool` can cool either account,
including a contract that calls itself in isolation. Precompiles and the
block beneficiary stay warm.

After a `setUp()` snapshot restore, contracts on the current call stack
stay loaded. For example, a test can call `vm.cool(address(this))` and then
send itself a signed transaction with `vm.executeTransaction`. Its next
`EXTCODESIZE` pays the cold access cost, as in Forge 1.10.0. Forge 1.10.1
warms the account again. For accounts loaded only during `setUp()`, the
runner clears that history as Forge 1.10.1 does.

After a caught revert the runner reapplies signed balance changes to the
caller's restored balances. If a debit would overdraw an account or a credit
would overflow its balance, the test fails before any changes are replayed.
Forge 1.10.1 clamps each balance independently in this case, which can create
or destroy value.

The runner discovers Solidity suites under the configured test directory
(default `test/`) and runs unit tests, fuzz tests and invariant campaigns.
Use `--base-path PATH` to select another project or pass a specific source
file. See `oksolc test --help` for campaign limits, seeds, filters, and worker
settings.

`oksolc test` uses the same job limit for compilation and test execution.
Use `--jobs N` to set both limits, or `--test-jobs N` to override only the
test worker count. The phases run in sequence unless you pass `--overlap`,
which reserves a worker for early tests within the larger of the two
limits. `--show-logs` runs tests serially. In `--adaptive` mode both phases
share the same scheduling policy and `--test-jobs` sets the test ceiling.
If only one job is available at startup, the phases run in sequence.

Use `/// forge-config: default.fuzz.runs = 32` on a contract or test to
override its fuzz count. The runner resolves `invariant.runs` and
`invariant.depth` the same way, independently for each key. Method
settings override contract settings within each profile. The active
profile takes precedence over `default`. Inline counts override positive
command-line and project limits.

When the selected invariants in a contract have matching limits, revert
policy and isolation settings, they share one sequence of handler calls.
Each check sees the same state and has its own result and counterexample.
The remaining checks continue after a failure. `afterInvariant()` runs
once per completed sequence. Invariants returning `int256` run separately.
Each sequence starts from the prepared fixture. Forge 1.10.0 and 1.10.1 can
resume from a snapshot of a previous sequence, so the same run count and
depth can reach different states.

Setting `--fuzz-runs`, `--invariant-runs`, or `--invariant-depth` to zero
marks the corresponding selected tests as `unsupported` and returns exit
code 1. Use `--match-contract` or `--match-test` to run a subset instead.

Fork cheatcodes have no network access by default. For RPC-backed tests,
define an endpoint alias in `foundry.toml`.

```toml
[rpc_endpoints]
mainnet = "${MAINNET_RPC_URL}"
```

A Solidity fixture can call `vm.createSelectFork("mainnet", blockNumber)`.
Pass the endpoint with `oksolc test --test-env "MAINNET_RPC_URL=$MAINNET_RPC_URL"`.
Assignments to names ending in `_RPC` or `_RPC_URL` let tests read the value
and use that exact HTTP(S) URL for forks. With repeated assignments to a
name, only the last one applies.

Use `--allow-fork-rpc` for literal URLs in Solidity or project configuration.
For example, to allow a local Anvil node, run
`oksolc test --allow-fork-rpc http://127.0.0.1:8545`. Repeat the option for
each trusted URL. The full HTTP(S) URL after alias and variable expansion
must match exactly, including port, path and query. URLs with user info or
fragments are unsupported. Project settings and `vm.setEnv` cannot grant
access. Supply the same permissions again when replaying failures.

`RUN_FORK_TESTS=true` opts into Ethereum mainnet, Optimism, Base and
Arbitrum One. The runner uses the corresponding `MAINNET_RPC_URL`,
`OPTIMISM_RPC_URL`, `BASE_RPC_URL` and `ARBITRUM_RPC_URL` settings. For
networks without a configured URL, this opts into trusting ChainList to
supply endpoints. Use explicit URLs alone to restrict which hosts the
runner can contact.

By default the runner verifies account and storage proofs against the
selected block. Use `--trust-fork-rpc` to read historical state directly from
a trusted provider. This flag changes proof verification only.
If the saved failures came from a trusted run, repeat the flag with
`oksolc test --rerun-failed --trust-fork-rpc`. Without it, the replay stops
before contacting the provider and leaves the failure history intact.
Run `oksolc test` to start a new run with proof verification.
The `oksolc test --fork` option selects EVM execution rules.

Run `zig build native-test-smoke -Doptimize=fast` to check the runner.
For the separate Anvil integration tests, use Git with SHA-256 support and
run `sh build_support/checkout-okevm.sh` to create a pinned sibling checkout.
The script refuses to overwrite an existing directory. In that checkout, run
`zig build test-forks -Doksolc-bin=/absolute/path/to/oksolc` to test both RPC modes.

## Install project libraries

For projects that manage libraries as Git submodules:

```sh
oksolc install
```

This uses Git to install the submodules needed by `remappings.txt`, including
nested dependencies, at the commits recorded by the repository. Without
`remappings.txt`, it installs all declared submodules; an empty file selects
none.

Git must be on `PATH`. Use `--base-path PATH` to select another project and
`--jobs N` to change the number of concurrent clones (default: 4). Git handles
credentials and checkout conflicts; resolve any conflict and rerun to continue.

## Watch and browse

Build with `-Dbrowser=true` to include the web browser, which updates as you edit:

```sh
oksolc serve --browse
```

Open the **private link** printed at startup. Both `serve --browse` and
`browse` listen on `127.0.0.1:8080` by default. Use `--port` to choose another
port. Each launch generates a new token. Anyone with the link and access
to that loopback port can read the workspace and stored snapshots while
the server is running. Keep the link and terminal logs private.

The page removes the token from the address bar and keeps it in the tab's
session storage for reloads. Open the newly printed link after restarting
the server. API clients must send `Authorization: Bearer <token>` on every
`/api/` request, using the value after `#token=` in the startup link.

The browser provides source navigation, search, definition links,
references, diagnostics, ABI, bytecode, and other compiler artifacts.

By default, `serve` watches Solidity files in `src/` and their imported
dependencies. It reads `remappings.txt` and recompiles when sources, used
imports, or remappings change. To watch another source directory, set it in
`oksolc.toml`:

```toml
source-path = "contracts"
```

You can also use `--source-path contracts`. Restart the server after changing
`oksolc.toml`.

For a single compilation or an existing Standard JSON request/output pair:

```sh
oksolc browse src/Vault.sol
oksolc browse --request input.json
oksolc browse --request input.json --import-output output.json
```

Compilations are saved in `.oksolc/browser.sqlite`.

Note you should add `.oksolc/` to your project `.gitignore`.

Run `oksolc browse` to reopen saved results. Select an older compilation to
inspect it, or **Follow latest** to return to live updates. Use
`--database FILE` for another location or `--database :memory:` for a temporary
session.

Without `--browse`, `oksolc serve` writes one Standard JSON result per line. You
can also watch a request file and update an output file after each change:

```sh
oksolc watch request.json -o output.json
```

For tool integrations, `oksolc serve --stdio` keeps a compiler session alive and
exchanges Standard JSON messages.

## Configuration and caching

Project settings live in `oksolc.toml`. The project root is the nearest parent
containing that file or a `.git` marker, or the current directory if neither
exists. Commands accepting `--base-path` use that path as the project root.

User defaults live in `$XDG_CONFIG_HOME/oksolc/config.toml`, normally
`~/.config/oksolc/config.toml`. Project settings override user defaults.
A project cannot re-enable caching if the user has disabled it.

Every compilation uses the incremental compiler. Long-running `serve` and
`watch` sessions reuse work in memory. Persistent caching is on by default
and allows reuse between processes. Each project’s cache is stored under
`$XDG_CACHE_HOME/oksolc/projects-v2`, normally `~/.cache/oksolc/projects-v2`,
and authenticated with a local key created in the user configuration directory.
When those locations are unavailable or inside the checkout, compilation
continues in memory. Cached test builds still execute the selected tests.

Use `--no-cache` for one invocation or set `cache = false` in the user
configuration or `oksolc.toml` to disable persistence.
Browser snapshots are saved separately, so they remain available with caching
off.

Inspect, prune, or remove the current project’s compiler cache:

```sh
oksolc cache stats
oksolc cache prune --max-bytes 8GiB --max-entries 51200
oksolc clean
```

Cache limits can also be set in `oksolc.toml`. The defaults are:

```toml
cache-max-entries = 102400
cache-max-bytes = "2GiB"
cache-busy-timeout-ms = 250
```

### Source history in compiler sessions

Compiler sessions remember removed Solidity source names so that restoring
a file can recover its internal source ID. By default, a session retains up
to 256 inactive names totaling at most 256 KiB. These limits apply to the
history only. Projects with more active sources still compile.

Before parsing, the compiler checks which known names are absent from the
Standard JSON source list. If either limit would be exceeded, it rebuilds
the frontend with dense IDs. A failed or incomplete revision leaves the
previous frontend intact. Imports discovered through callbacks count as
absent during this check, so large callback-based projects may rebuild
more often.

Zig callers can set `CompilerSession.Options.source_history_limits` with
`max_entries` and `max_bytes`. Internal source IDs and node references are
valid within one `session.statistics().frontend.source_id_epoch`. Look up
IDs again when this value changes. Standard JSON output IDs still follow
the current compilation's source order.

### Arithmetic allocation

Zig callers can set `CompilerSession.Options.arithmetic_allocator` or
`StandardJsonDispatcher.arithmetic_allocator` for derived BigInt values.
SQLite sessions accept the same setting through `Options.session`. The
allocator must be thread-safe and remain valid until session destruction,
including while retained frontend values are being released. The default
is `std.heap.smp_allocator`. A low-level caller can use
`solidity.libsolutil.big_int.ArithmeticScope.init(allocator)` and defer
`scope.deinit()` to restore its previous thread binding.

Parsing and formatting use their explicit allocators and report allocation
failure. Arithmetic operations with infallible signatures panic on allocation
failure. This also applies when embedding the compiler through the C ABI.

### Yul name lifetimes

Standard JSON compilation releases temporary Yul names after each request.
Inline assembly names live with the cached Solidity syntax tree. This applies
to the CLI, Zig compiler sessions and the C ABI.

Zig code that calls the low-level Yul parser directly can give a group of
trees its own name repository. Bind it on each thread that interns names
and keep it alive until all users of those names have finished. Without a
binding, low-level calls use the shared repository until reset.

```zig
const names = solidity.libyul.yul_string;
var repository = try names.Repository.init(allocator);
defer repository.deinit();
const binding = names.activate(&repository);
defer binding.deinit();
// Parse, use and release the Yul trees in this scope.
```

## Development

CI runs unit and ownership tests in `debug` mode alongside compiler interface
and output checks in `fast` mode. The unit tests keep runtime safety checks
and avoid optimizing every test binary.

```sh
zig build test-unit -Doptimize=debug -Dbrowser=true
zig build cli-smoke libsolc-c-smoke compatibility-check -Doptimize=fast
zig build fmt-check
zig build lint
```

The separate fuzz workflow runs in `safe` mode. `zig build test` still runs
the combined suite, including compiler smoke tests, compatibility checks, and
fuzz seeds. Use `-Doptimize=safe` for a full optimized safety-check run.

CI validates workflow definitions with actionlint. Run the same check locally
before changing the workflows:

```sh
go run github.com/rhysd/actionlint/cmd/actionlint@v1.7.12 -color
```

`zig build check` compiles the compiler, CLI, and tests without running the
unit-test executables. For browser changes, use:

```sh
zig build typecheck-browser test-browser-types
zig build browser-smoke test-cli test-browser-store -Dbrowser=true -Doptimize=safe
```

Compiler and CLI tests also work without the browser tools; omit `-Dbrowser=true`
to test the default build. Browser HTTP smoke targets (including
`diagnostic-limit-smoke`) require `-Dbrowser=true`. Explicit asset targets such
as `build-browser`, `typecheck-browser`, and `test-browser-types` always use the
browser tools.

The test suite compares against checked-in `solc 0.8.36` outputs. Unoptimized
contract IR is compared as Yul tokens, allowing whitespace and comment changes
from direct tree generation. All other output bytes must match exactly. Run that
check alone, or audit the fixtures against your installed `solc`:

```sh
zig build compatibility-check
zig build reference-check -Dbenchmark-reference-solc=solc
```

See the [compatibility corpus](test/zig/standard-json/README.md) for fixture
details. To run the parser, JSON, Standard JSON, and stateful incremental
fuzzers, plus the yyjson adapter under ASan/UBSan:

```sh
zig build fuzz --fuzz=10K -Dadapter-fuzz-runs=10000 -j2
```

The incremental target generates valid multi-source projects and treats one
fuzz input as a complete edit history. Every retained-session response is
compared byte-for-byte with a clean compilation of the same revision, including
compiler errors and later recovery:

```sh
zig build fuzz-incremental -Doptimize=safe --fuzz=250 -j2
```

The slower external campaign additionally compares each revision with a pinned
`solc 0.8.36`. It starts with histories covering reexports, imported `using`
aliases, recursive structs, inherited and library bodies, base storage packing,
modifiers, imported custom errors, and abstract/concrete `super` dispatch.
Signature failures in those histories are followed by valid revisions to
verify recovery. It then sequences the
reviewed Standard JSON fixture corpus through retained sessions before
generating further feature combinations. The corpus transitions cover
unrelated projects, languages, settings, valid outputs, and diagnostic-only
responses, returning to an earlier
project with a differently encoded request to bypass the exact-response cache.
Reference-compatible fixtures are also checked directly against `solc`, then
given one to three cumulative mutations per revision at numeric boundaries and
across signed, unsigned, fixed-byte, address, and data-location types,
visibility, mutability, array shapes, operators, optimizer on/off settings, and
EVM versions. Further histories concentrate mutations on fixed-array storage
sizes, custom storage base slots, fixed-byte casts, and invalid UTF-8 hex
literals, plus fixed-point widths and decimal precision. Deterministic
histories also cross mixed-error diagnostic state,
storage-layout overflow boundaries, conversion failures, and Homestead
classic-stack lowering before recovering. Textual IR spelling, the
unsupported legacy pipeline, and intentional corrections to upstream solc bugs
are explicit exclusions from byte-exact reference comparison; they remain in
the clean-versus-retained transition campaign. If the reference compiler
returns an `InternalCompilerError` for a generated revision, the campaign uses
a clean oksolc process as that revision's oracle and continues checking retained
state instead of treating the upstream crash as expected output.
On failure it saves both the original history and a reduced reproducer under
`build/fuzz-differential`. Direct long runs can use `--max-failures` to keep
collecting distinct failures while skipping duplicate diagnostic signatures:

```sh
zig build fuzz-reference -Doptimize=safe \
  -Dbenchmark-reference-solc=/path/to/solc-0.8.36 \
  -Dreference-fuzz-evm=/path/to/evmone \
  -Dreference-fuzz-session-mode=all \
  -Dreference-fuzz-runs=1000 -Dreference-fuzz-seed=1

python3 test/fuzz/compiler_differential.py \
  --candidate zig-out/bin/oksolc \
  --reference /path/to/solc-0.8.36 \
  --iterations 1000 --max-failures 20 --session-mode all \
  --corpus test/zig/standard-json

python3 test/fuzz/compiler_differential.py \
  --candidate zig-out/bin/oksolc \
  --reference /path/to/solc-0.8.36 \
  --replay build/fuzz-differential/failure-...-minimized.json
```

The `all` session mode covers in-memory reuse, SQLite reuse, and process restart
between revisions. When evmone is supplied, accepted generated contracts are
also executed with generated calldata and checked against results derived from
the source model.
The scheduled fuzz workflow verifies pinned SHA-256 digests for both external
binaries before running the campaign. Required compatibility CI remains offline
and continues to use the reviewed frozen corpus.

## Benchmarks

Run benchmarks on an otherwise idle machine with a native `fast` build.
Reports are written under `build/benchmarks`.

The focused optimizer-cache checks and performance probes are available with:

```sh
zig build test-optimizer-caches -Doptimize=debug
zig build benchmark-optimizer-caches -Doptimize=fast
```

The probe takes one sample per case with no warmups. It compares the cached CSE
path with a specialization that removes the complete cache path, using identical
inputs and checking every resulting item and change counter. Cases cover unique
chunks, small functions, one round, repeated chunks, and both admission limits.
Lookup clocks and counters are enabled only for tests and this probe; its timings
include that instrumentation. Whole-compiler timings should use normal builds.
The reported allocation bytes include retained container capacity but exclude
allocator metadata and bucket overhead. The default 8 MiB limit covers retained
item and verbatim payload, with a separate 2,048-entry limit.

To compile the CLI and benchmark executables together before timing, use
`zig build build-benchmarks -Doptimize=fast`. Zig schedules independent
builds across the available cores; use `-jN` to set a concurrency limit.

The local suite checks exact Standard JSON output against system `solc`, then
times three contracts:

```sh
zig build benchmark-local -Doptimize=fast \
  -Dbenchmark-reference-solc=solc -Dbenchmark-runs=3
```

For focused compiler and optimizer workloads:

```sh
zig build benchmark-zbench -Doptimize=fast
```

For incremental compilation, the synthetic edit traces check output
compatibility and record cache metrics:

```sh
zig build benchmark-incremental -Doptimize=fast
```

The external suite compares both compilers at Solidity 0.8.39 by default.
Replay the imported Standard JSON requests without project downloads or Forge:

```sh
zig build benchmark-external -Doptimize=fast \
  -Dbenchmark-reference-solc=solc -Dbenchmark-runs=3 -Dbenchmark-warmups=1 \
  -- --bundled-requests
```

To select a different release, pass `--solc-version VERSION` to the launcher
and supply that release’s solc binary via `-Dbenchmark-reference-solc`. The
launcher requires matching bytecode, so the documented 0.8.36 backport
differences cause those fixtures to fail preflight.

Select projects with repeated `--project NAME` flags. For example, to compare
only Pendle, including all its production contracts and imported dependencies:

```sh
zig build benchmark-external -Doptimize=fast \
  -- --bundled-requests --project pendle-v2-2026-09-16
```

To download the pinned projects and capture fresh requests through Forge:

```sh
test/benchmarks/external-setup.sh
zig build benchmark-external -Doptimize=fast
```

Setup also accepts `--project NAME`. Project checkouts go in the ignored
`benchmarks/` directory; override it with `BENCHMARK_DIR`. Captured requests
are retained under `build/benchmarks/external/<project>/requests/`. To repeat
the comparison using exactly those requests:

```sh
zig build benchmark-external -Doptimize=fast \
  -- --reuse-captured-requests build/benchmarks/external
```

Use a new `BENCHMARK_REPORT_DIR` for another fresh capture. It also controls
where per-project JSON reports and numeric summaries are written. The direct
launcher accepts compiler paths and the measured run count:

```sh
zig build build-cli -Doptimize=fast
test/benchmarks/external-compare.sh --bundled-requests \
  solc zig-out/bin/oksolc 3
```

## Repository layout

| Path                | Contents                                             |
| ------------------- | ---------------------------------------------------- |
| `src/cli/`          | CLI and local compiler browser                       |
| `src/libsolidity/`  | Solidity frontend and via-IR code generation         |
| `src/libyul/`       | Yul parser, analysis, code generation, and optimizer |
| `src/libevmasm/`    | EVM assembly and optimization                        |
| `src/libsolc/`      | Standard JSON dispatcher and C ABI                   |
| `src/incremental/`  | Incremental compilation and persistent caching       |
| `src/root.zig`      | Public `solidity` Zig API                            |
| `include/libsolc.h` | Public C header                                      |
| `test/zig/`         | Unit, integration, CLI, and compatibility tests      |
| `test/benchmarks/`  | Benchmark fixtures and launchers                     |
| `build.zig`         | Build, test, and benchmark steps                     |

## License

`oksolc` is licensed under the [GNU General Public License v3.0](LICENSE.txt).
See [THIRD_PARTY_LICENSES.txt](THIRD_PARTY_LICENSES.txt) for dependency notices.
