---
id: AD-001
title: "Shared evaluation-core interface and staged evaluator replacement"
type: ArchitectureDescription
status: proposed
owner: fsl-maintainers
system: FSL shared evaluation-core leaf crate, its std reference adapter and the staged no_std evaluator
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-262
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-294
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-400
    type: references
  - target: ix://agent-ix/filament-spec-language/ADR-030
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-401
    type: references
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: references
  - target: ix://agent-ix/filament-spec-language/NFR-015
    type: references
  - target: ix://agent-ix/filament-spec-language/NFR-016
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-403
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-405
    type: references
---
# AD-001: Shared evaluation-core interface and staged evaluator replacement

## System Boundary

This description records the implementation boundary for the FSL-owned shared
evaluation core and orders its transition from the current std evaluator to a
no_std + alloc implementation. The normative behavior is FR-262; this record
maps that behavior to the current FSL source and the IR-583 / IR-584 slice plan.
The interface is shared across FSL, RT and CG. It does not make any consumer a
second semantic authority.

The shared leaf owns the checked-expression execution interface, resumable
application state, scheduler step, execution-bound enforcement, and host-body
registration/admission. It depends only on the checked-term and semantic
vocabulary it needs, `core`, `alloc`, and shared kernel crates. It has no
dependency on FSL's checker, package linker, model intake, routing, replay, or
backend selection. Every newly created crate in this path forbids unsafe code.

FSL's current std evaluator remains the reference implementation behind this
interface during the migration. IR-583 delivers the shared interface and std
reference adapter. It does not claim that the evaluator itself is no_std. The
no_std + alloc implementation is IR-590, after S1-S5. During the bounded
dual-implementation period, differential tests compare both implementations on the same checked inputs. IR-593 ends that
period by making the no_std implementation the only evaluator and deleting the
std-only path (FR-405).

## Views

The system is viewed through the current source boundary, the interface flow,
execution limits, staged ownership, and downstream consumer acceptance.

### Current source boundary

The source boundary is as follows.
`CheckedGraph` and `CheckedExpression` are checker outputs in
`fsl-semantics/src/check/mod.rs`; they are not yet an independent evaluator
input crate. `CheckedPackage` is owned by `fsl-package`. The public evaluator
trait `CheckedPackageEvaluation` and its `call` / `evaluate` implementation are
in `fsl-eval/src/value/expression/mod.rs`; the implementation constructs an
internal `Machine` over the checked graph, object environment, execution limits and
dispatch tables. `evaluate_closed_with_frame` is an additional internal-to-FSL entry
point. There is no host-function registration API in the current FSL
evaluator. These source locations explain why the new leaf cannot simply
depend on today's evaluator or checker crates.

RT AD-004 (`filament-contract-runtime`, document
`spec/assurance/AD-004-runtime-crate-layout.md`) records the earlier ported
`exact::CheckedPackage::{call,evaluate}` surface and its old Q-1 question.
Its fixed `MAX_CALL_DEPTH` / `DepthAboveMaximum` design is superseded by the
later QSL-682 / FR-262 contract and the no-depth-cap ruling in ADR-030. RT's
port is removed only when RT can consume the actual no_std implementation and
pass its own target acceptance; an interface plus std adapter alone is not
that migration.

### Interface flow

The core admits only checked evaluation input: either a checked expression
with completed parameters or a checked callable in its admitted closure with
completed arguments. The input remains tied to its checking authority,
callable identity, source locations and admitted object environment. A caller
cannot construct checked authority by registering a host function.

The interface exposes four semantic operations, whose exact Rust names and
representations are implementation details governed by FR-262:

1. Register a resumable host-body factory against one exact callable identity
   and the signature already admitted in the selected checked closure.
2. Begin one application with the checked input, admitted environment,
   caller-supplied value, search, live-frame and storage limits, finite
   operation deadline, cancellation handle, and a registry bound to that exact
   closure.
3. Advance an opaque session by one finite saved body/task transition.
4. Resume a suspended body with either its initial arguments or the matching
   child's evaluation, and return a continuation, child request, or terminal
   evaluation to the scheduler.

The registry is open only for registration and is permanently sealed by the
first successful Begin. The core checks registration in the FR-262 order:
sealed registry, admitted identity, exact signature, duplicate identity, then
acceptance. A failed Begin does not seal it; successful Begin seals before
factory invocation or application. Registrations never invoke a
factory, begin execution, replace an existing binding, or alter the
checked closure. Each accepted factory creates fresh per-call state. The same
sealed registry is reused across sessions; selecting different bodies requires
a fresh registry.

The session owns its explicit task stack, call frames, saved lexical values,
package/import context, call-site locations, losses and diagnostic-only step
observations. A generated host body returns a child request and saved
continuation to the scheduler instead of recursively calling the evaluator.
The scheduler checks applicable value, search, live-frame and storage bounds,
then pushes the admitted frame and delivers the result to the matching
continuation exactly once. Every yield commits state. A scheduling boundary
is not a semantic result. Synchronous FSL `call` and
`evaluate` drive this same session to terminal. RT and CG call the shared
interface directly; neither receives a wrapper at RT's old `exact::` path nor
depends on evaluator internals.

### Depth, limits and outcomes

The evaluator uses an explicit heap task/frame stack and does not recurse on
the native stack in proportion to expression or call depth. It has no fixed
depth constant. Recursive calls are bounded by the caller's finite
`evaluation.live_occurrences` limit; value size, search and each retained-storage
class have their own finite caller limits. Each limit is checked before the
corresponding frame, value, search state or retained data is admitted. A
denial returns the common typed stop naming its kind, setting, configured
bound, needed amount or count, and available source location and call stack.
The evaluator polls the caller's cancellation handle directly at operation
boundaries; cancellation returns a stopped outcome with its observed cause.
The finite operation deadline is checked during long-running transitions and
returns a deadline stop, never a value verdict. Terminal outcomes drop
suspended continuations without executing them. These rules apply identically
to the reference and no_std implementations.

Deep acceptance is not a fixed-cap smoke test. FR-262 requires a recursive
`count` call at depth 100,000 to complete on a 512 KiB stack when the caller
raises the live-frame bound to admit that depth and supplies enough value,
search and storage capacity within the finite operation deadline. A denied
value or search bound yields its common stop with no value; the same request
completes when that bound is raised to fit. The same no-fixed-depth rule
covers nested values and `ValueType`, and no host stack overflow is an
accepted runtime outcome. The std and no_std implementations must agree on
completed semantics and deterministic value-limit and search-limit outcomes;
diagnostic steps, deadline stops and cancellation timing are not parity data.

### Staged ordering

Readiness, state, owners and blocker edges live in Linear and are not copied
here. The ordering rationale is as follows.

- IR-583 delivers the interface in `filament-eval`, the vocabulary moves its
  signature needs, and the std reference adapter (FR-401).
- IR-585 (S1) moves `WrongSnapshotCause` into `filament-semantic-value`
  (FR-401) unless S2 has moved it there (FR-400). It follows IR-583 and
  IR-269.
- IR-586 (S2) separates checked IR from the checker, preserving checking
  authority, source locations and identities, under FR-400, in the
  repository `agent-ix/filament-eval`. It does not wait for S1: when S1 has not moved `WrongSnapshotCause`, S2 moves it to
  SV's `call` module (FR-400).
- IR-587 (S3) makes `fsl-foundation` no_std + alloc capable with `std` on by
  default. NFR-015 gives its build contract, target and gate (closure tier,
  `thumbv7em-none-eabi`, `make build-no-std`). The foundation items the leaf
  itself uses move with S0 (FR-401), not S3.
- IR-588 (S4) places the evaluator-needed semantics (FR-403): `divide`,
  `modulo` and the `Value`-family runtime causes move to `filament-eval`;
  `render_identity`, the `StateModel` catalog prefix and the supplied-value
  run move to SV; the model reads over an admitted environment stay in
  `fsl-semantics`, reached only through `filament-eval`'s environment
  contract. The `HashMap` in `model/population.rs` is read by
  key only, so its order reaches no output. It follows S2.
- IR-589 (S5) makes `fsl-package` no_std-capable and removes `serde_json` from
  the checked-IR path, verifying uncertain dependencies before choosing
  replacements. NFR-015 defines the checked-IR path (the in-memory checked
  package, not the v2 wire), puts `filament-contract-model`, the v2 emitter,
  the I2 reader and the dependency-bearing constructor behind `std`, and
  sets the crate tier. `fsl-package` stays crate tier: the evaluator path
  is `filament-eval`, `filament-checked` and the foundation items moved to SV, so
  no slice makes layers 3, 2 and 1 `no_std`.
- IR-590 (S6) implements the no_std + alloc evaluator in `filament-eval`
  behind the FR-401 interface, over `filament-checked`'s checked terms and an
  environment contract, for the `Value` family, with argument admission in
  `filament-eval` (FR-403). The checked input reaches `filament-eval` in
  process; RT and CG need no wire form of a checked graph. `fsl-eval` depends on it, stays `std`, and
  keeps the std reference evaluator on its production paths until S9. The S7
  differential suite (FR-402) compares that std path with `filament-eval`. It
  follows the interface and S1-S5. IR-269 is reached through S1, not
  directly.

S2, S3 and S5 are independent of the IR-269 MVP gate and the IR-583
interface. The suggested owner lane is the maintainer of each owning FSL
crate, coordinated by the FSL architecture lead.

After S6, S7 runs differential tests over identical inputs through both
implementations, S8 performs the unsafe/dependency audit (all newly authored
crates still use `unsafe_code = forbid`), and S9 makes the no_std implementation the
only evaluator and retires the std path (FR-405). S7-S9 remain separately gated slices, not part of
S6's claimed completion.

FR-402 defines S7's suite: the evaluator corpus (FR-262's programs, TC-069's
vectors, deterministic generated cases and CG's exported generated-closure
bundle), its case record, loader and compared record in the crate
`filament-eval-corpus` beside `filament-eval`, FSL's case admission through
`fsl_replay::compile_package`, the zero-divergence pass criterion and the
one runner build that runs both implementations. The harness joins `make ci` in IR-590,
the first slice with a second implementation, and stays until IR-593 retires
the std path; the run over CG's bundle passes in IR-593's switch.
The `no_std` implementation the suite compares lives in `filament-eval`
(`agent-ix/filament-eval`), and `fsl-eval` consumes it; the suite compares the
std path with it until S9 retires that path. CG records expected evaluations
through `filament-eval` once it carries that implementation; until then CG's
cases carry no expectation. Admission compiles each case once, and both
implementations evaluate the same admitted checked package in the runner's
process (FR-403).

NFR-016 defines the unsafe half of S8's audit: `make audit-unsafe` in
`agent-ix/filament-eval` resolves the closure that links into the `no_std`
evaluator, `filament-eval`'s normal dependencies for `thumbv7em-none-eabi`
without proc-macro crates, and scans it. It fails on unsafe code in a
first-party crate's shipped source, on a first-party crate that does not
forbid `unsafe_code`, and on a third-party crate with unsafe code (counted
by `cargo-geiger`) that the repository's `unsafe-inventory.toml` does not
name. An inventory entry names the crate, what its unsafe code does and why
the evaluator may link it, and no version or dependency path. The dependency
half of S8 (allowed sources, licences and advisories) is that repository's
existing `make deny` gate. `make ci` in that repository runs both.

### RT and CG acceptance

IR-583 can serve std consumers once the interface and FSL reference adapter
exist. Complete RT migration requires the IR-590 implementation, not merely
the interface. RT acceptance therefore requires all of the following:

- Build the shared evaluator for RT's governed `thumbv7em-none-eabi`
  `no_std + alloc` target with its `std` feature disabled and without a
  FSL-local evaluator dependency.
- Exercise checked-expression evaluation and generated host-body execution
  through the shared session, including child handoff, preserved locals,
  cancellation, value/search-limit stops, source location and loss propagation.
- Run the 100,000-deep recursive call with caller limits raised to fit on a
  512 KiB host stack; verify
  iterative value/type handling at the depth required by FR-262.
- Compare the shared implementation on the common evaluation corpus for
  completed semantics and deterministic value/search-limit outcomes: with the FSL std
  reference while it exists, and after S9 with the recorded corpus
  expectations that `evaluator-regression` checks (FR-405). RT's acceptance
  is not part of FSL's S9 switch criterion.
- Remove RT's evaluator port and do not add a compatibility re-export or
  shim at its former `exact::CheckedPackage` path. CG's generated closures
  remain a first-class lowering and consume the same shared interface rather
  than FSL or RT evaluator internals.

The target build, RT gate, memory/footprint limits and toolchain details are
owned by RT's consumer acceptance contract and must be recorded there; this
design does not claim those checks have run. Interface acceptance is not
evidence that the RT target accepts the later implementation.

### Leaf crate and vocabulary placement

FR-401 fixes the leaf and where the interface's types live. The leaf is the
crate `filament-eval`, ADR-011 layer E, in the repository `agent-ix/filament-eval`
beside FR-400's `filament-checked` (layer C). It depends on C, SV, K, W and
`thiserror` and on no FSL crate, declaring each only when it names one of
its items.

| Interface type | Owner |
| --- | --- |
| `Cancel`, `NodeKey`, `Value`, `ValueType`, `Outcome` | K `filament-exact` |
| `InputRefusal`, `Location`, losses, `EnvironmentFailure`, `ObjectClosure` | SV |
| `InternalFault`, `Category`, `CatalogCode`, `CatalogCoded`, `UndefinedCoded`, `UndefinedRecord`, `UndefinedReason` | SV `catalog`, from `fsl-foundation` (S0) |
| `CallFailure`'s supplied-value stop payloads | SV `supplied_stop`, from `fsl-semantics` (S0) |
| `Evaluation`, `CallFailure`, `FamilyOutcome`, `FamilyResult`, `EvalOutcome`, the registry, session and body contract | E `filament-eval` (S0) |
| `WrongSnapshotCause` | SV `call`, from `check::refusal` (S1, or S2 when it lands first) |
| checked closure, checked expression, object environment | types the implementation supplies through E's closure contract; E may name C's checked terms and names no FSL item |

The leaf identifies a callable by its kernel `NodeKey` and checks
registration against the admitted signature (the parameter and result
`ValueType`s) the closure contract returns; only functions callable by name
are admitted. `fsl-eval`'s std reference adapter implements that contract
over `CheckedPackage` and `ObjectEnvironment`. `ObjectEnvironment` holds
SV's `ObjectClosure` and stays in layer-3 `model` because its populations
map holds `PopulationBinding`.

S0 carries the vocabulary moves its signature needs, since the leaf can import
neither `fsl-foundation` nor an FSL layer. S1's item set is
`WrongSnapshotCause` alone. S0's and S1's item sets are disjoint and each
item moves once.

## Decisions

- The FSL-owned leaf is the one shared interface and scheduler authority for
  interpreted checked expressions and registered generated bodies.
- FSL's std evaluator is the semantic reference until the no_std implementation
  passes the shared differential suite; only then may IR-593 make it the only
  evaluator.
- Checked-term separation (IR-586) can proceed after STD-297 independently of
  IR-583. The no_std implementation (IR-590) still waits for S1-S5 and the
  shared interface (IR-583).
- The evaluator has no fixed depth constant. Caller-owned value, search,
  live-frame and storage bounds plus a finite operation deadline govern
  execution; diagnostic step observations do not affect outcomes.
- RT and CG depend on the shared interface directly. A forwarding shim at the
  RT `exact::` path is prohibited.
- The leaf is `filament-eval` (ADR-011 layer E) in `agent-ix/filament-eval`, and
  the vocabulary its interface names lives in K, SV or E as FR-401 places
  it.
- IR-593 retires the std path; it does not demote it (FR-405). The switch
  is one change that routes every evaluation, clause families included, to
  `filament-eval` and deletes the std reference evaluator, its adapter and the
  differential run's std side. No feature, fallback or test oracle keeps it;
  the reference's results stay as recorded corpus expectations. A second
  evaluator kept beside the first would be the duplicated module the shared
  core exists to remove, and keeping it reachable would be a compatibility
  layer. The switch also needs `filament-eval`'s clause entry, which its own
  requirement defines (STD-318).
- The dual-implementation period (IR-584) ends when the S9 switch change is
  on `main` and FR-405-AC-1 to FR-405-AC-10 pass. The slices before it are
  complete when their own criteria pass: FR-400, FR-401, NFR-015, FR-403,
  FR-402, NFR-016 (slice S8's unsafe audit) and the clause-entry requirement. RT's port
  deletion is RT's migration (IR-349, FR-262-AC-9), not part of that
  period.

## Risks

- FR-401 fixes the crate name, repository and layer. Public Rust item names
  and dependency versions are implementation choices that neither FR-262 nor
  FR-401 fixes.
- The checked-term boundary S6 builds on is FR-400: the checked terms live in
  `filament-checked` (ADR-011 layer C, repository `agent-ix/filament-eval`), which
  depends on SV, K and W only and carries SV `ExpressionLocation`s. Source spans,
  form-derived fields and source-region resolution stay with the checker.
  The interface must not import the checker into the leaf. It may name C's
  checked terms, and it takes the checked input as a type the implementation
  supplies (FR-401).
- `filament-checked` joins FB-05's shared-leaf class, so a backend may depend on
  it. Only the `construct` feature exposes its constructors; in FSL, T12-G
  limits their callers to `check`, plus `value::definition` for `AdmittedIntegerDivision`, and across repositories FR-059 refuses a
  backend that enables the feature. Within one workspace, feature
  unification makes the constructors visible to any crate that builds with
  `fsl-semantics`; the caller rule, not the type system, closes that gap.
- FR-400 moves the F and layer-2 values a checked term carries to SV; S0 and
  S1 move the evaluation vocabulary FR-401 places. The item sets are
  disjoint, so no item moves twice.
- The licence, CLA and content-rights checks of `agent-ix/filament-eval`
  precede making that repository public. FR-401 places the evaluation-core
  crate in that repository at layer E, above C, and the S6a result
  vocabulary (`FamilyOutcome`, `FamilyResult`, `EvalOutcome`) in it.
- RT AD-004 predates FR-262 and describes a fixed call-depth guard and a
  different Q-1 fork. RT must amend that document and its FR-273 acceptance
  before claiming that the new interface completes the old port migration.
- IR-269 precedes S1 and reaches S6 through S1. The Linear edges decide
  readiness.
- The `no_std` dependency verdicts, measured on FSL `origin/main`: `serde`
  and `thiserror` build without `std`. `filament-contract-model` does
  not (it depends on `serde_json` with `std`, `jsonschema`,
  `serde_path_to_error`, `serde_stacker` and `stacker`), so it stays behind
  `fsl-package`'s `std` feature, and with `std` off the checked package reads
  no `filament.checked-package/v2` JSON and recomputes no dependency
  `package_id`. `logos` and `serde_json` are on the evaluator closure:
  `fsl-semantics` has a normal edge to `fsl-forms` (layer 3 depends on
  layer 2), `fsl-forms` to `fsl-cst`, and `fsl-cst` needs `logos` and
  `serde_json`; `fsl-semantics` also depends on `serde_json`, `tempfile`
  and the FCD crates (`agent-ix-extraction-frontend`,
  `agent-ix-semantic-ir`). The closure tier of `fsl-package` therefore needs
  `fsl-semantics`, `fsl-forms` and `fsl-cst` each `no_std`-capable with
  those dependencies `no_std` or behind their `std` features; the layer 3 →
  2 edge stays. A `no_std` constructor of a dependency-bearing checked
  package recomputes each dependency's `package_id` by building and encoding
  its identity preimage, so it needs IR's preimage types to build without
  `std`; a `no_std` reader matters only for a dependency that arrives as
  bytes. NFR-015 provides neither.
