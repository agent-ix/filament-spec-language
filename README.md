# Filament Specification Language

[![Discord](https://img.shields.io/badge/Discord-Join%20us-5865F2?logo=discord&logoColor=white)](https://discord.gg/k8DVhuYBR2)

FSL (Filament Specification Language) is a formal language for rules about a
system's data and behavior. This repository contains its compiler library,
and its reference evaluator.

The compiler checks a rule against a domain model and writes a checked package.
The evaluator runs a checked rule against data and returns one of five
outcomes: holds, violated, refused, unsupported or incomplete. Proof and
code-generation backends read the same checked package.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/images/hero-dark.svg">
  <img alt="A rule written in FSL, either in a .native file or in a fenced block inside a Markdown spec, is compiled against a domain model into a checked package, then evaluated against data. The result is one of: holds, violated, refused, unsupported or incomplete." src="docs/images/hero-light.svg">
</picture>

## A first rule

This unit states three rules about the `ConfigVersion` objects of the domain
model `example/config-version`:

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/images/first-rule-dark.svg">
  <img alt="An annotated FSL unit: (1) the header names the language and edition, (2) the profile says which part of the language the rules use, (3) the model line imports a domain package by its identity, (4) invariants must hold for every object, (5) a post rule compares a value after an operation with its value before." src="docs/images/first-rule-light.svg">
</picture>

```fsl stage=parse
language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
model Config = "example/config-version";

invariant ParentOrder using v on Config::ConfigVersion at current {
  present(self.parent) implies deref(value(self.parent)).versionNumber < self.versionNumber
}

invariant NoCycle using v on Config::ConfigVersion at current {
  not reaches(self, self, parent)
}

post VersionAdvances using v on Config::ConfigVersion::attemptUpdate {
  (result implies convert<Integer>(self.versionNumber) = pre(self.versionNumber) + 1)
  and (not result implies self.versionNumber = pre(self.versionNumber))
}
```

- **`language … edition`** sets the language version of the file.
- **`profile`** selects the part of the language the rules may use.
  `filament.model.complete/v1` covers values, object graphs and model operations.
  The line binds it to the name `v`, and each rule says `using v`.
- **`model`** imports the domain model by identity.
  A rule is checked against the model with that identity.
- **`invariant … at current`** must hold for every `ConfigVersion` in the data.
  `ParentOrder`: a parent, when present, has a lower version number.
  `self.parent` is an optional reference; `present` tests it, `value` unwraps
  it and `deref` follows it. `NoCycle`: following `parent` links never returns
  to the start.
- **`post … on …::attemptUpdate`** is checked around an operation. `pre(x)` is
  the value of `x` before the operation. `VersionAdvances`: an update attempt
  that reports `true` advances the version by one; one that reports `false`
  keeps it.

### Rules in Markdown specs

A rule can also sit in an `ix:native` fenced block in a Quire Markdown spec,
under the prose it formalizes:

The containing spec supplies the profile declaration and model import.

````markdown
### ParentOrder

A version's parent, when it has one, always has a lower version number.

```ix:native stage=parse
invariant ParentOrder using v on Config::ConfigVersion at current {
  present(self.parent) implies deref(value(self.parent)).versionNumber < self.versionNumber
}
```
````

The optional `fsl-replay/filament-extraction` feature reads the block's bytes from
the Markdown file through `fsl-source`, using
[quire-rs](https://github.com/agent-ix/quire-rs), and keeps a source map to the
document. Errors are reported at their line and column in the Markdown file.

## Outcomes

Every check ends in one outcome, and the process exit code matches it:

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/images/outcomes-dark.svg">
  <img alt="Every FSL check ends in exactly one outcome with its own exit code: success 0; violation or undefined 10; indeterminate 11; refused 20; unsupported 21; incomplete or inconclusive 22; internal failure 30; a clause still pending when its trace ends exits 0. Only success and violation are answers about the rule; the others say why no answer was given." src="docs/images/outcomes-light.svg">
</picture>

| Outcome | Exit | Meaning |
| --- | --- | --- |
| success | 0 | The check completed and the rule holds. |
| violation, undefined | 10 | The check completed and the rule is broken, or the rule asked for a value that is not defined. |
| refused | 20 | The input was rejected before any rule ran: bad syntax, a wrong model identity, a malformed request. |
| unsupported | 21 | The construct is valid FSL, but the selected profile or backend cannot check it. |
| incomplete, inconclusive | 22 | Data was missing or the work budget ran out. |
| indeterminate | 11 | A finite-window clause whose window is closed and whose evidence is still missing or conflicting: neither held nor broken. |
| pending | 0 | A clause still pending when its trace ends: no violation was observed, and the report lists the pending clauses. |
| internal failure | 30 | A bug in FSL. |

Only success and violation carry a truth value. Refused and incomplete results
have no truth field in their output. Every result names the source, model and
input it was computed from.

## Language

Each unit declares its profiles. Each profile enables one family of rules. All
of the families below are in the `1-draft` edition. In the excerpts, `G`, `T`
and `P` are profiles and `M` is a model, declared at the top of the unit as in
the first example.

**Values and functions.** Bounded integers, exact rationals, records, unions
and pure functions. `Float32` and `Float64` support `exact`, `nearest-even`,
`nearest-away`, `toward-zero`, `toward-positive` and `toward-negative` rounding modes.

```fsl stage=compile
profile v = "filament.value.complete/v1";
type Digit = Int[0, 9];
record Point { x: Digit; y: Digit; }
function px using v(p: Point): Digit pure { if p.x > p.y then p.x else p.y }
```

**State.** Invariants over the current objects, `pre`/`post` rules around
operations, and sums and sizes over collections.

```fsl stage=parse
invariant Healthy using G on M::Workflow at current {
    size<M::Tally>(self.receipts) <= 5
    and sum<M::Total>(receipt in self.receipts: receipt) <= self.total
}
```

**Time.** Temporal rules over a sequence of events, with explicit clocks and
bounded windows. This one says the ratio stays allowed for the 30 events after
the origin:

```fsl stage=parse
temporal Due using T over (view: M::Workflow) clock "events" on origin {
    always[0,30] holds(Allowed(view.ratio))
}
```

**Protocols.** Choreographies between services: roles, channels with ordering
and delivery bounds, sequences, choices, parallel branches, retries, timeouts
and compensation. The profile declaration and model import come from the
containing spec:

```fsl stage=parse
protocol Orders using P over (view: M::WorkflowView) on each (started: M::StartView) when (started.ready) {
  role OrdersService on M::OrderService;
  role PaymentsService on M::PaymentService;
  channel Requests from OrdersService to PaymentsService carries M::ChargeRequest
    ordering fifo by (message: M::ChargeRequest) { message.key } delivery [0,3] capacity 4 overflow block;
  run sequence Main {
    send Sent via Requests as (sent: M::SendView) { sent.amount = requested };
    receive Received via Requests of Sent as (received: M::ReceiptView) { received.ok };
    commit Committed by OrdersService as (committed: M::CommitView) { committed.ok };
  }
  finish Closed as (closing: M::ClosureView) { closing.complete };
}
```

| Profile | Family |
| --- | --- |
| `filament.value.complete/v1` | values, records, functions, predicates |
| `filament.state.graph/v1` | invariants, `pre`/`post`, reachability over object graphs |
| `filament.temporal.event-position.false-extension/v1` | temporal rules over event positions |
| `filament.temporal.timestamped-event.finite-window/v1` | temporal rules over timestamped events in a finite window |
| `filament.temporal.fixed-sample.false-extension/v1` | temporal rules over fixed-rate samples |
| `filament.temporal.infinite-trace/v1` | temporal rules over unbounded traces (model checking) |
| `filament.protocol.finite-global/v1` | protocols between roles |

The `1-draft` edition has a closed capability catalog organized into nine
families. FSL checks requested constructs against the selected profile and
consumer; a capability's presence in the catalog does not by itself mean every
FSL route implements it.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/images/capabilities-dark.svg">
  <img alt="The 1-draft capability catalog lists requirements in nine families: source, types, expressions, temporal, protocol, runtime, backend, evidence and tooling. FSL support depends on the selected profile and consumer." src="docs/images/capabilities-light.svg">
</picture>

**Editions.** Rules use the standardized `1-draft` edition. FSL refuses any
other edition with `unknown_edition`; support for constructs within this edition
still depends on the selected profile and consumer.

## Compiler stages

FSL compiles in stages. Each stage consumes the previous stage's output type
and produces a new one. Unchecked and checked rules are different Rust types,
so unchecked input cannot reach an evaluator or backend.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/images/pipeline-dark.svg">
<img alt="FSL compiles source through a lossless syntax tree and parsed forms into a checked graph, resolving names against domain models and dependency packages, then links a checked package. Supported consumers use it for reference evaluation, native model checking, or checked-package/v2 inputs to Contract IR. Contract code generation is target-specific; the proof harness and Verus generation remain deferred to the IR phase. For supported replay routes, FSL confirms counterexamples by recompiling their source or re-admitting an admitted checked package, then running the reference evaluator." src="docs/images/pipeline-light.svg">
</picture>

| Stage | Guarantees |
| --- | --- |
| **Source** | Exact bytes with an identity: authority, id and revision. Markdown fences enter here. |
| **Syntax tree** | A byte-exact tree of the source, including comments and spacing. The formatter works from it. A file that parses is not yet checked. |
| **Parsed forms** | One unchecked form per declaration, each with its source span. |
| **Checked graph** | Every name is resolved against the imported domain model and dependency packages. Every expression is typed. Every partial operation, such as a division or a dereference, is proved defined or becomes an explicit runtime obligation. |
| **Checked package** | The checked rules and their dependencies' checked rules, with a package identity and a source map. It can be written as `filament.checked-package/v2` bytes. |
| **Reference evaluation** | Deterministic, side-effect-free execution against supplied data. Ends in one of the outcomes above. |
| **Model checking** | In-process engines for temporal and protocol rules: model checking, timed-zone search, schedulability and probabilistic analysis. |
| **Contract consumers** | [Contract IR](https://github.com/agent-ix/filament-contract-ir) reads the v2 bytes. [Contract codegen](https://github.com/agent-ix/filament-contract-codegen) produces outputs for supported targets. The proof harness and Verus generation remain deferred to the IR phase. |
| **Replay** | Supported replay routes confirm counterexamples from source or an admitted checked package by running the reference evaluator. A backend's "violated" result is accepted only if the reference evaluator returns the same outcome. |

## Usage

Install Rust at or above the `rust-version` in `Cargo.toml`. No other tools or services are needed.

```sh
git clone https://github.com/agent-ix/filament-spec-language
cd filament-spec-language
cargo build --locked --workspace
```

FSL is a set of library crates. The `fsl` command line is built from them in
[filament-driver](https://github.com/agent-ix/filament-driver). Its verbs are:

| Verb | Input | Does |
| --- | --- | --- |
| `parse` | `<authority> <identity> <source-path>` | Parses a source and reports its outcome. |
| `format` | `<authority> <identity> <source-path>` | Writes the source reformatted. |
| `check` | `<source-path>`, with `--model` for each import | Checks a source and reports its diagnostics. |
| `compile` | a `native-compile/1` request file | Builds the checked package; `--output` writes it. |
| `run` | a `native-run/1` request file | Runs a clause or function against data. |
| `export` | an export request file | Writes a TLA+ or Lean export for the retained targets; `--output` names the file. |
| `analyze` | a `native-analyze/1` request file | Decides claims with the in-process engines. |
| `monitor` | a `native-monitor/1` request file and `--input` | Monitors temporal clauses over a record stream. |
| `prove` | a `native-prove/1` request file | Runs configured proof providers when the requested backend and evidence route are supported. A Kani-produced BACK-006 replay capture is published; the remaining Verus unmapped-element check is deferred to IR-32. |
| `replay` | a `native-replay/1` request file | Replays a counterexample. |
| `generate` | a `native-generate/1` request file | Generates artifacts when a linked backend supports the selected target; unsupported items retain typed results and produce no artifact. `--output` names the directory. |
| `inspect` | `--handoff <directory>` | Verifies a checked-package handoff. |

**Release boundaries.** Current main has public routes for bounded synthesis,
timed planning, the language server and JIT execution. Timed planning first
ships in FSL `v0.4.0`; `v0.3.1` does not have it. AOT remains deferred.
Runtime-monitor artifact generation is still design-only; `generate` does not
produce that target. Package execution returns source-equivalent results for
record-valued function calls and operation-frame checks, and supports
state-machine claims from checked packages. Requests missing required package
data retain typed refusals.

Every verb takes `--format text|json`, and its exit code is one of the
[outcomes](#outcomes). `fsl <verb> --help` lists a verb's options.

The separate [`fsl-probability-check`](tools/fsl-probability-check/README.md)
executable checks exact reachability certificate documents against supplied
source and data.

**Format.** `fsl_cst::format::format` takes an admissible parsed source and
returns the formatted source; it leaves the file unchanged. Parse the bytes
with `fsl_cst::parse(&ParserContext::new(), identity, path, bytes,
SyntaxLimits::default())`. Every diagnostic carries the source identity
(authority and id).

**Run a rule against data.** The ConfigVersion example writes one directory per
case, holding the unit from [A first rule](#a-first-rule), its domain model and
a snapshot of `ConfigVersion` objects. `requests.sh` writes a `run.json`
`native-run/1` request that checks one rule for the object keyed `child`.
`fsl run` executes it:

```sh
cargo run --locked --example config_version_fixtures -- /tmp/config-version
examples/config-version/requests.sh /tmp/config-version/healthy-parent ParentOrder
fsl run /tmp/config-version/healthy-parent/run.json
```

```text
run: success (exit 0) at stage execution
item 0: tested (success) clause ParentOrder
```

The library entry behind `fsl run` is `fsl_command::command::run`. Its request
takes a negotiator, which implements
`fsl_analyze::analyze::document::Negotiate` and picks the backend for each
requirement item:

```rust
use fsl_command::command;

let path = std::path::Path::new("/tmp/config-version/healthy-parent/run.json");
let result = command::run(&command::RunRequest::new(path, &negotiator))?;
// `result.value` is the JSON result document; `result.exit_code` is the code
// of its outcome.
println!("exit {}", result.exit_code);
```

Set the request-file and dependent-file byte ceilings in `RunRequest::limits`.
A refusal is a `RunError` whose `category().exit_code()` is the code and whose
`value()` is the refusal envelope. The test
`walkthrough_requests_reproduce_the_documented_exit_codes` in
`tests/it/config_version_spine.rs` runs every case below this way:

| Case | Data | Outcome | Exit |
| --- | --- | --- | --- |
| `healthy-parent` | parent version 1, child version 2 | the rule holds | 0 |
| `violating-parent` | parent version 3, child version 2 | the rule is broken | 10 |
| `dangling-parent` | the parent is not in the snapshot | refused | 20 |
| `incomplete-population` | the snapshot's population is not complete | incomplete | 22 |

`requests.sh /tmp/config-version/cycle NoCycle` checks the other invariant; the
`cycle` case breaks it (exit 10).

**Compile a rule.** `requests.sh` also writes `compile.json`, a `native-compile/1`
request. `fsl compile` and `command::compile` accept only `1-draft` sources and
build the checked package as `filament.checked-package/v2` bytes. A source that
declares any other edition is refused with `unknown_edition`:

```sh
fsl compile /tmp/config-version/healthy-parent/compile.json --output package.json
```

```rust
let request = command::CompileRequest::new(std::path::Path::new(
    "/tmp/config-version/healthy-parent/compile.json",
));
let package: Vec<u8> = command::compile(&request)?.package_bytes().to_vec();
```

**Emit package bytes from a source file.** `compile` needs a request file with
source labels. For a downstream reader that wants the bytes of one `1-draft`
source, the `package_inputs` example takes the files directly and calls the
same producer (`fsl_replay::compile_package`), so the bytes follow the
producer. Pass each domain package document the
source's `model` declarations select with `--model`, and each imported library
as `--library <identity>=<file>`. The bytes go to stdout, or to `--out <path>`.
Every failure (usage, unreadable file, write failure, refusal) writes no
bytes, prints a diagnostic on stderr that tells them apart, and exits with the
refusal category's code 20, as the `fsl` driver does; a producer refusal whose
catalog code is in another category (for example incomplete) exits with that
category's code (22). The emitted bytes embed the source path exactly as given
(the `source:<path>` label feeds the source labels and the
package identity), so pass an identical, fixed, cwd-relative path on every
invocation to get stable bytes. The source is read under the source-size ceiling (a longer source is the
producer's size refusal, exit 22, with its `--limit` hint removed because this
tool has no such flag); a `--model`, `--library` or `--execution-points` file over the
ceiling is an explicit refusal naming the file (exit 20), never truncated.

```sh
cargo run --locked --example package_inputs -- \
  --package-name switch \
  --model examples/switch-transition/switch.semantic-ir.json \
  examples/switch-transition/switch.native > package.json
```

The package is read back with the same domain documents as evidence
(`CheckedPackageEvidence::insert_domain_package_document`).

**Accepted execution points.** `--execution-points <file>` supplies accepted
state-clause execution points (FR-104-AC-15) through the producer's
`check` (the `execution_points` member of `fsl_replay::compile_package`'s request),
so the emitted state clauses carry them. The file is a JSON object from the
exact authored clause name to an execution point: `{"kind": "initialization" |
"handler", "name": "<anchor>"}` or `{"kind": "pre" | "post", "operation":
"<anchor>"}`. For example, `{"After": {"kind": "post", "operation": "probe"}}`
accepts the point for `post After ... on X::Y::probe`. A malformed file is a
refusal naming it; a point for no authored clause, or one the clause kind does
not accept, is the checker's refusal. The points file is read under the same
file ceiling as a `--model` file (over it is an explicit refusal, never
truncated). A repeated clause name, an empty object, a member the point does
not define and an unknown `kind` are each a refusal naming the file (a
malformed anchor name is the checker's refusal instead); an
empty object is refused rather than emitting point-free bytes, since passing
the option means points are expected. In every refusal no bytes are written and
the exit is nonzero. Without the option the clauses are point-free.

**Clock selections.** `--clock-selections <file>` supplies the clock
configuration of each `temporal` clause or `compensate` template whose profile
takes one (FR-517), so the package carries its `temporal_bindings` rows. The
file is a JSON object from the exact authored clause or template name to a
clock configuration in the `TemporalBinding` `clock` wire form, for example
`{"Due": {"kind": "event_position", "sequence_authority": "events"}}`,
`{"DueSample": {"kind": "fixed_sample", "epoch": {"kind": "integer",
"decimal": "0"}, "period": {"kind": "rational", "numerator": "1",
"denominator": "10"}, "unit": "milliseconds"}}` or `{"DueTimestamp": {"kind":
"timestamped_event", "timestamp_unit": "rfc3339"}}`. It is read under the same file ceiling; an empty object, a
repeated name, an unknown `kind`, a member the configuration does not define
and a missing member are each a refusal naming the file, and a name that matches no clause or
template is refused before any bytes are emitted.

The [ConfigVersion example](examples/config-version/README.md) lists all
eighteen cases: parents, cycles, object identity, operation frames, and refused
and incomplete runs. `run` can also evaluate one pure function;
[`fsl-command/tests/it/spine_run.rs`](fsl-command/tests/it/spine_run.rs) shows that request.

The [protocol recommendation example](examples/protocol-recommendation/README.md)
uses `fsl analyze` to return advisory calls alongside model-state changes.

**Optional features.**

| Feature | Adds |
| --- | --- |
| `fsl-replay/filament-extraction` | Enables FSL's replay library to read rules from Quire Markdown spec artifacts, with locations mapped to the document. |
| `population-fixtures` | Writes the population fixtures used by the admission tests. |
| `checked-handoff` | The checked-handoff writer and its acceptance tests (`it_handoff`). |

## The Filament ecosystem

The standard defines the language. FSL compiles rules into checked packages.
Contract IR turns them into contracts for code generation, the runtime and the
analyzers. The driver runs the chain. All of them use a set of shared `no_std` libraries.


<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/images/ecosystem-dark.svg">
  <img alt="The Filament repositories. The main chain runs from the standard, filament-specification, to the compiler, filament-spec-language, then filament-contract-ir, filament-contract-codegen and filament-contract-runtime. filament-spec-language also feeds filament-protocol, and filament-contract-ir feeds filament-analyze. filament-observation feeds filament-protocol and filament-mltl. Above the chain, filament-driver runs it, filament-integration tests it and filament-verification plans verification. Below it, shared libraries used throughout: filament-eval, filament-exact, filament-semantic-value, filament-walk, filament-canonical and filament-verification-contracts." src="docs/images/ecosystem-light.svg">
</picture>

| Repository | Role | Relation to FSL |
| --- | --- | --- |
| [filament-specification](https://github.com/agent-ix/filament-specification) | The language standard: rule semantics, profiles, interchange formats and the conformance tests. | FSL implements it; `make ci` checks FSL against its test vectors. |
| [filament-exact](https://github.com/agent-ix/filament-exact) | Exact numbers and closed outcomes; `no_std`. | FSL depends on it. |
| [filament-semantic-value](https://github.com/agent-ix/filament-semantic-value) | Semantic values with their origin, built on filament-exact; `no_std`. | FSL depends on it. |
| [filament-walk](https://github.com/agent-ix/filament-walk) | Walks deep trees on a heap stack; `no_std`. | FSL depends on it. |
| [filament-eval](https://github.com/agent-ix/filament-eval) | Checked terms and the evaluation core shared by the compiler, runtime and codegen; `no_std`. | FSL depends on it. |
| [filament-core-data](https://github.com/agent-ix/filament-core-data) | The model extraction frontend and semantic IR for domain models. | `fsl-model-intake` reads its documents. |
| [filament-canonical](https://github.com/agent-ix/filament-canonical) | Canonical JSON (RFC 8785). | FSL depends on it. |
| [filament-contract-ir](https://github.com/agent-ix/filament-contract-ir) | The target-neutral contract model that backends use. | FSL depends on its model crate; IR reads FSL's checked packages. |
| [filament-contract-codegen](https://github.com/agent-ix/filament-contract-codegen) | Generates outputs for supported contract targets. | Depends on FSL to replay counterexamples; the proof harness and Verus generation remain deferred to the IR phase. |
| [filament-contract-runtime](https://github.com/agent-ix/filament-contract-runtime) | The `no_std` runtime for generated checks. | Used by codegen's output. |
| [filament-analyze](https://github.com/agent-ix/filament-analyze) | SMT-based consistency and implication checks across contracts. | Works on Contract IR. |
| [filament-verification-contracts](https://github.com/agent-ix/filament-verification-contracts) | The verification record types the tools exchange. | Used by IR, codegen and the standard. |
| [filament-observation](https://github.com/agent-ix/filament-observation) | Turns raw signals into qualified observations for rule evaluation. | Supplies data for temporal checks. |
| [filament-mltl](https://github.com/agent-ix/filament-mltl) | Connects the MLTL temporal-logic engine to filament-observation. | No direct dependency. |
| [filament-protocol](https://github.com/agent-ix/filament-protocol) | Checks running systems against compiled protocols, including compensation. | Consumes FSL's compiled protocols. |
| [filament-verification](https://github.com/agent-ix/filament-verification) | Selects verification techniques and plans for each requirement. | No direct dependency. |
| [filament-driver](https://github.com/agent-ix/filament-driver) | The `fsl` command line that runs the whole chain. | Depends on FSL. |
| [filament-integration](https://github.com/agent-ix/filament-integration) | Fixes a working set of versions and tests the chain together. | Depends on FSL. |

## Crates

The compiler is a Cargo workspace of 59 packages in dependency layers. The
[layering policy](spec/architecture/layering.toml) defines each package's layer
and the dependency edges it may have. The table below is the map of the
workspace, ordered from the bottom layer up. The
[architecture decisions](spec/decisions/) record why it is split this way.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/images/layers-dark.svg">
  <img alt="The FSL workspace in layers, bottom to top: fsl-foundation, fsl-cst, fsl-forms, the optional Markdown intake fsl-source, the fsl-semantics facade over its value, model, library and check crates, the fsl-package facade over its base, read and write crates, fsl-route, fsl-eval-kernel and fsl-eval, and the fsl-replay facade over its eight ranked crates form the qualified core. Above it sit the engines (fsl-engine-kernel, fsl-monitor, the seven fsl-engine crates and fsl-analyze) and the products fsl-hybrid-reference, fsl-jit, fsl-model-intake, fsl-inspect, fsl-export, fsl-command and fsl-qualification." src="docs/images/layers-light.svg">
</picture>

The Class column uses the certificate-checking classes: trusted base, producer,
checker and tool. The replay crates are classed file by file. `fsl-semantics`,
`fsl-package` and `fsl-replay` are facades; see below.

| Crate | Layer | Class | Contents |
| --- | --- | --- | --- |
| `fsl-foundation` | F | trusted base | Source identity, exact source text, source maps, diagnostics, exit codes and wire-format names. |
| `fsl-cst` | 1 | trusted base | Lexer, recovering parser, declarative grammar, lossless syntax tree and formatter. |
| `fsl-forms` | 2 | trusted base | Parsed, unchecked forms for each declaration family. |
| `fsl-source` | I3 | trusted base | Reads a fenced rule from Quire Markdown and keeps its document source map. |
| `fsl-semantics` | 3 | trusted base | Re-exports the four semantics crates below. |
| `fsl-semantics-value` | 3, rank 0 | trusted base | Semantic values and identity rules. |
| `fsl-semantics-model` | 3, rank 1 | trusted base | Domain model semantics. |
| `fsl-semantics-library` | 3, rank 2 | trusted base | Reusable semantic libraries. |
| `fsl-semantics-check` | 3, rank 3 | trusted base | The checker: check core, family checkers and checked source metadata. |
| `fsl-model-intake` | 3, adapter | producer | Reads filament-core-data model documents into FSL's model input. |
| `fsl-package` | 4 | producer | Re-exports the three package crates below. |
| `fsl-package-base` | 4, rank 0 | trusted base | Checked-package, emission and refusal records. |
| `fsl-package-read` | 4, rank 1 | trusted base | Readers over admitted `checked-package/v2` values. |
| `fsl-package-write` | 4, rank 2 | producer | Checked-package writers and emission. |
| `fsl-proof-ir` | proof-ir | trusted base | Semantic proof interfaces, checked operation laws, and ordered shape traversal. |
| `fsl-route` | R | trusted base | Capability-backend registry and router. |
| `fsl-eval-kernel` | 5 | producer | Source-free property evaluation kernels and canonical encoding data. |
| `fsl-eval` | 5 | trusted base | Reference evaluator over the checked package, and finite exploration. |
| `fsl-replay` | 6 | per file | Re-exports the replay crates below: compile, replay and the result envelopes. |
| `fsl-replay-base` | 6, rank 0 | per file | Replay envelopes, shared vocabulary and wire codecs. |
| `fsl-replay-spine` | 6, rank 1 | per file | Source compilation, request admission and unit lifecycle. |
| `fsl-replay-certificate-check` | 6, rank 2 | per file | The independent certificate checks and replay request admission. |
| `fsl-replay-engine` | 6, rank 3 | per file | Replay execution and protocol analysis replay. |
| `fsl-replay-clause` | 6, rank 4 | per file | Clause execution over compiled units. |
| `fsl-replay-settle` | 6, rank 4 | per file | Settles engine and checker outcomes into terminal records. |
| `fsl-replay-outcome` | 6, rank 5 | per file | Replay operation outcome documents. |
| `fsl-replay-planner` | 6, rank 6 | per file | Plan readers and settlement of premise results. |
| `fsl-engine-kernel` | A0 | producer | Shared engine machinery. |
| `fsl-monitor` | A1 | producer | Runtime monitor engine. |
| `fsl-engine-arms` | A2 | producer | Value-validity and operation-contract check arms. |
| `fsl-engine-mutation` | A2 | producer | Bounded semantic mutation screening over prepared calls. |
| `fsl-engine-explicit` | A2 | producer | Explicit-state model checking. |
| `fsl-engine-plan` | A2 | producer | Plan search, and the check of its plan certificates. |
| `fsl-engine-probabilistic` | A2 | producer | Exact probabilistic engine. |
| `fsl-engine-protocol` | A2 | producer | Protocol analysis and recording engines. |
| `fsl-engine-statistical` | A2 | producer | Statistical model-checking engine. |
| `fsl-engine-zone` | A2 | producer | Zone search and schedulability engines. |
| `fsl-analyze` | A | producer | The `analyze` operation; re-exports the engine crates above. |
| `fsl-hybrid-reference` | H | producer | The first-party reference hybrid provider. |
| `fsl-plan` | X | producer | Typed blocks, operations and call groups lowered from checked function and clause bodies. |
| `fsl-jit` | X | producer | Cranelift backend that emits from the lowering plan and runs the exact kernel through the execution seam. |
| `fsl-gpu` | X | producer | Optional CUDA driver loading and bounded dispatch for qualified kernels. |
| `fsl-gpu-plan` | X | producer | CUDA emission for admitted functions from the shared FSL lowering plan. |
| `fsl-inspect` | P | producer | Typed, bounded package and result views as JSON, text or DOT. |
| `fsl-export` | command | producer | TLA+ and Lean export. |
| `fsl-command` | command | producer | Request-file intake and command orchestration behind the `fsl` verbs. |
| `fsl-qualification` | product | producer | Qualification APIs shared with the driver, including the lifecycle matrix. |
| `filament-spec-language` | root | producer | Editor tooling over `fsl-cst` and the `population-fixtures` writer. |
| `fsl-conformance` | acceptance | producer | Conformance cases in `cases/` and the tests that run them. |
| `fsl-bench` | acceptance | tool | Benchmarks and the per-run count probe. |
| `fsl-certificate-mutation` | acceptance | tool | Single-mutation harness for certificate checker tests. |
| `fsl-definitional-reference` | acceptance | tool | Brute-force semantic reference for tiny models, used by tests. |
| `fsl-proptest-policy` | test support | tool | The shared property-test policy and generators. |
| `tests/fixtures/*-consumer` (4) | acceptance | tool | External callers that compile against the facades. |
| `xtask` | tool | tool | `cargo xtask`: conformance, qualification, facade and release checks, merge gate recipe. |
| `tools/arch-lint` | tool | tool | Architecture checks: layering, API surface, trusted base, string-edge. |
| `fsl-string-edge` | tool | tool | The string-edge scanner; see [its README](fsl-string-edge/README.md). |
| `tools/fsl-probability-check` | tool | checker | Checks exact probability certificates against supplied source and data. |
| `tools/fsl-hybrid-test-provider` | tool | producer | Scripted hybrid provider process for the process-provider tests. |
| `tools/qsl3300-drop-profile` | tool | tool | Allocation-profile test crate. |

The four fixture crates are `checked-closure-consumer`, `hyper-query-consumer`,
`facade-contract-consumer` and `smt-proof-consumer`.

### Facades, producers and checkers

`fsl-semantics`, `fsl-package` and `fsl-replay` are facades. Each re-exports its
member crates under one path, so callers write `fsl_semantics::...`,
`fsl_package::...` and `fsl_replay::...`. `fsl-analyze` re-exports the engine
crates in the same way.

[`docs/consumer-facades.json`](docs/consumer-facades.json) lists the facade
items that other repositories use:

- Contract codegen and filament-driver use `fsl_replay`.
- Contract IR, filament-protocol and filament-observation use `fsl_package`.
- The contract runtime uses `fsl_analyze::monitor_root`.

The engines in `fsl-analyze` and the `fsl-engine-*` crates produce results and
certificates. The certificate checks in `fsl-replay-certificate-check` recompute
each certificate with their own code. A checker names only its trusted base and
shares no other function with a producer; `make arch-lint-trusted-base` enforces this.

### Where new code goes

- A new engine goes in an `fsl-engine-*` crate, re-exported by `fsl-analyze`.
- A new certificate check goes in `fsl-replay-certificate-check`, never next to
  its producer.
- Settlement of an engine or checker outcome goes in `fsl-replay-settle`.
- Package reading goes in `fsl-package-read`; package writing goes in
  `fsl-package-write`.
- An integration test goes in the `tests/it` of the crate that owns the
  behavior.

### Architecture checks

- `make arch-lint-guards` runs the required static architecture checks.
- `make arch-lint` runs the API-surface, qualified-core and trusted-base checks.
- `make arch-lint-layering` lists every package's edges that break the layering
  policy, including optional, target-specific, dev and build dependencies.
- `make arch-lint-crate-split` checks a crate-split plan; `CRATE_SPLIT_PLAN`
  names it.
- `make arch-lint-direction IR_CLONE=<path> RT_CLONE=<path> CG_CLONE=<path>`
  checks dependency direction across the repositories.

Other directories:

- [`spec/`](spec/): requirements. Each requirement, acceptance criterion and
  test case is a Markdown file. Tests are tagged with the criteria they check.
- [`spec/decisions/`](spec/decisions/): architecture decisions, including the
  stage design.
- [`docs/`](docs/): reference pages, including the
  [library notes](docs/library-notes.md),
  [diagnostic codes](docs/native-error-codes.md).

## Contributing

Code in this repository is Rust. Each pull request runs the tests for what it
changes and gets one independent review.

Print the tests for a change with the
[merge gate recipe](docs/merge-gate-recipe.md):

```sh
cargo xtask merge-gate-recipe --workspace . <changed-path>...
```

Run the tests it prints, one target and filter at a time:

```sh
cargo test --locked -p <crate> --test <target> <module>::
```

Tag each new test with the acceptance criterion it checks, as
`#[trace("FR-n-AC-m")]`. Tag a function that implements a criterion with
`#[implements("FR-n-AC-m")]`, after `use ix_trace_rs::implements;`.
[Requirement traceability](docs/traceability.md) shows how to read the tags
and compute the coverage matrix.

See [CONTRIBUTING.md](CONTRIBUTING.md) and [AGENTS.md](AGENTS.md).
Contributions require the [CLA](CLA.md).

## License

FSL is licensed under [AGPL-3.0-or-later](LICENSE). Fixtures keep their
`AGPL-3.0-only` headers.
