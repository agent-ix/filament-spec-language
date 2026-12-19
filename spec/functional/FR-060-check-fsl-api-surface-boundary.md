---
id: FR-060
title: "Check the FSL API-surface boundary reachable from backend and internal callers"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: traces_to
---
# FR-060: Check the FSL API-surface boundary reachable from backend and internal callers

## Description

ADR-011 §7.1 T-12 and ADR-013 O-04/O-05 each name a caller boundary that a
crate-level dependency check (FR-059) cannot see, because the boundary is
about which *module*, not which *crate*, is allowed to call a given
construction site:

- CG's normal dependency on FSL (the FR-059 FB-05 exception) is only sound if
  CG's own source calls into FSL exclusively through the layer-6 `replay`
  facade module, never another FSL module.
- The kernel `NodeKey` constructor (ADR-013 O-04, today at its pre-kernel
  location) is only called by the `check` stage.
- The kernel `EffectiveId` constructor (ADR-013 O-05, today at its pre-kernel
  location) is only called by the `model` stage.
- The kernel `PopulationId` constructor (ADR-013 O-13 Population row, QC-21;
  `filament-exact`'s `PopulationId` mint constructor) is only called by the `model`
  stage (ADR-011 §7.1 T-12(d)).

The `filament-exact` kernel crate is ADR-011 §6.1 layer K
([#213](https://github.com/agent-ix/filament-spec-language/issues/213) S-1). This
requirement checks each rule against its *current* call-site location, so the
rule set is live data #213 updates in place as each constructor moves into the
kernel, rather than a check that is retired and rewritten.

## Inputs

- A rule set: for each rule, the textual call pattern(s) that identify a call
  to the constructor or facade the rule protects, the module path prefix(es)
  a caller is allowed to have, the file path the rule's target currently
  requires to exist (so a rule whose target has not landed yet is
  distinguishable from a rule whose target exists and is violated), and the
  *role* whose source tree the rule scans (see below).
- The source tree the rule's role names: FSL's own tree for an FSL-role rule,
  or a caller-supplied CG checkout for a CG-role rule (#249 review, HIGH-2/
  MEDIUM-4).

## Outputs

- Per rule, one of: **live and passing** (the rule's target exists and every
  call site outside the allowed caller modules is absent), **live and
  failing** (the rule's target exists and at least one call site outside the
  allowed caller modules exists; each is reported with file and line), or
  **pending** (the rule's target -- a file the rule requires -- does not
  exist yet, so the rule reports this explicitly rather than passing
  vacuously).

## Behavior

### Rule set (data, not hard-coded per-call logic)

The check SHALL hold its rules as data (one entry per rule: id, description,
call patterns, allowed caller module prefixes, a required file path, a role
and a pending-reason string), so #213 can update the call patterns, allowed
prefixes and required path in place when `filament-exact` lands, without
changing the check's evaluation logic.

Each rule has a **role**: `Fsl` (scan FSL's own tree, the tree already
supplied for the pending-path check) or `Cg` (scan a separately supplied CG
checkout). T12-A is CG-role: its target, the layer-6 `replay` facade module,
is *consumed* by CG, and a violation of "CG calls into FSL only through
`replay`" is only visible by scanning CG's own source, never FSL's (#249
review, HIGH-2/MEDIUM-4 -- evaluating a CG-side rule against the FSL tree
made it impossible for T12-A to ever fail, since FSL's own tree contains no
CG call sites to find). T12-G is FSL-role: it protects constructors FSL itself calls.

At the time of this requirement, the rule set SHALL contain exactly these
seven rules:

| Rule | Role | Protects | Allowed callers (today) | Requires |
| --- | --- | --- | --- | --- |
| T12-A | Cg | The layer-6 `fsl-replay` facade crate (CG's other permitted FSL crate, `fsl-package`, for `ObligationIdentity` and the other types that layer owns, is outside T12-A's patterns) | CG's `replay` adapter module; a call spelled `filament_spec_language::replay::` is a violation from any module, because the root crate has no `replay` module, and so is any reference to `fsl_replay::spine`, the spine compile `command` shares with the executor, which is not part of the facade: found by parsing, as a `use` tree leaf or a path through the crate or an alias of it, a glob import of the crate, or a `fsl_replay::spine` token run inside a macro | `fsl-replay/src/lib.rs` |
| T12-B | Fsl | **RETIRED (the `NodeKey` constructors it guarded no longer exist).** | none | none |
| T12-C | Fsl | **RETIRED (the `EffectiveId` constructors it guarded no longer exist).** | none | none |
| T12-D | Fsl | **RETIRED (the `PopulationId` constructors it guarded no longer exist).** | none | none |
| T12-E | Fsl | **RETIRED (the witness minter and `verify_binding` are deleted; a package is identified by `LibraryName`).** | none | none |
| T12-F | Fsl | **RETIRED (the `NodeKey::decode_admitted` decoder it guarded no longer exists).** | none | none |
| T12-G | Fsl | The checked-term constructors: every function of the `filament_checked::construct` module (ADR-011 FB-14, [FR-400](FR-400-separate-checked-terms-from-the-checker.md)), compiled only under the `construct` feature that only `fsl-semantics-check` enables | `fsl-semantics-check`'s `check` and every descendant module; `value::definition` for the `AdmittedIntegerDivision` constructor | the `construct` module's source in the resolved `filament-checked` checkout |
| T12-H | Fsl | Any item whose defining module is `fsl_semantics_check::check` or a descendant, named by any `fsl_semantics` or `fsl_semantics_check` path, other than the two FB-14 family marker types `ValueFunctionFamily` and `ProtocolClauseFamily` and the package-admission allowlist, with the other findings listed under T12-H below (ADR-011 FB-14, [FR-400](FR-400-separate-checked-terms-from-the-checker.md)) | every module of `fsl-eval/src` that is shipped code; none other | `fsl-eval/src/lib.rs` |

A rule's call patterns SHALL include every textual spelling that references
the protected item. T12-G's pattern is any path through `filament_checked::construct`, as a `use`
tree leaf, a call or a function value; a crate alias or glob import of the
module counts as a reference.

### T12-H

`arch-lint evaluator-imports` runs T12-H. It judges each path in shipped
`fsl-eval` code by the module that defines the item it reaches, as
[FR-400](FR-400-separate-checked-terms-from-the-checker.md) states for the
import-direction check, and the `api-surface` rule T12-H also refuses the
literal `fsl_semantics::check` and `fsl_semantics_check::check` paths. T12-H SHALL report:

1. an item defined in `check` or a descendant that is neither a family marker
   nor on the allowlist;
2. an item defined in `fsl-semantics` outside `check` whose public signature
   names a `check` type other than a family marker, unless the allowlist holds
   it. A public signature is a function's parameter and return types and
   bounds, and a type's public fields, variant fields, trait items and public
   inherent methods. A crate below `fsl-semantics` cannot name `check`;
3. a non-private glob re-export of `check` written in `fsl-semantics` outside
   `check`, whether or not `fsl-eval` uses it;
4. a shipped `fsl-eval` module that names `SourceCheckedGraph` or calls or
   names `checker_record`. No allowlist entry covers this.

Each finding names the file, the line and, for a re-exported item, the
resolved `check` path.

The allowlist has two classes. Thirteen entries cover package admission: the
functions that build checked terms from a package, and their input, result and
refusal types, which stay in `check`. The QSL-4442 audit retained these entries
because their live `fsl-eval` call sites build source-side checked terms and
refusals from forms already extracted by `fsl-package-read`, using evaluator
domain context such as the type environment, population bindings and position
limits. The reader crate's APIs decode and project package data; no existing
reader API performs these source-check transformations with the same inputs
and results. The fourteenth entry, `source::hyper_clause_metadata`, has the
separate `PairedSourceMetadata` class: it produces source metadata paired with
a checker-produced hyper clause and its facts, rather than admitting a
package. No existing reader API performs this pairing. Together the 14
distinct entries cover 17 live source references. The package-admission items
are `package_clause`, `package_run_clause`,
`package_model_time_clause`, `package_hyper_clause`,
`package_probabilistic_model`, `package_state_graph_claim`,
`model_time_binding`, `PackageStateGraphForm`,
`PackageProbabilistic`, `ClauseCheck`, `PackageClauseRefusal`,
`PackageProbabilisticRefusal` and `AssemblyRefusal`. Each entry records the
item, its class, the owner QSL-4442 and the expiry 2027-03-31, and holds as
[FR-400](FR-400-separate-checked-terms-from-the-checker.md) states for an
allowance. QSL-4442 tracks these reviewed exceptions while the package split
continues; the rule allows only the enumerated defining paths and exact site
counts above.

### Pending vs. live vs. failing

If a rule's required file path does not exist in the source tree under
inspection, the check SHALL report that rule **pending**, naming the missing
path, and SHALL NOT scan for call sites under that rule.

If a rule's role names a tree that was not supplied (a CG-role rule given no
CG checkout, once its target exists), the check SHALL report that rule **not
evaluated**, naming the flag the caller must supply, and SHALL still evaluate
and report every other rule. A run with a not-evaluated rule SHALL exit as a
usage error, with the full report, rather than reporting a vacuous pass.

An FSL-role rule's tree is every FSL workspace crate that depends on
`filament-exact` and does not define the constructors: the root crate and each
extracted layer crate. The shared `no_std` leaves `filament-exact` and
`filament-semantic-value` have their own repositories and are not scanned;
`agent-ix/filament-semantic-value` FR-060-AC-5 and FR-060-AC-6 (clippy
`disallowed-methods`) replace this scan for that crate. If a rule's required file path
exists and its tree was supplied, the check
SHALL scan every `.rs` file under each such crate's `src/` for the rule's call
pattern(s) and SHALL report **failing**, naming each call site's file, line
and enclosing module, for every call site whose enclosing module path is not
exactly one of the rule's allowed prefixes or a descendant of one (matched on
a `::`-segment boundary, so `model_query` is not treated as inside `model`).

A rule with no call site outside its allowed callers SHALL report **passing**.

### Scanning method and its stated limitations

T12-G SHALL match its pattern against the source
file's tokens, not its text. A comment or doc comment is not a token and a
string literal is a single token, so a pattern named inside either never
matches. A call split across lines, a constructor passed as a function
value, a qualified-path spelling (`<NodeKey>::<mint>`) and a call
inside a macro invocation's arguments all match. The rule scans
shipped code only: items under `#[cfg(test)]` are excluded, including a file
declared out of line as `#[cfg(test)] mod name;`, and so is a pattern match
inside a comment or a doc comment. Items under `#[cfg(feature = "test-support")]` are excluded the same way as `#[cfg(test)]` items, and T12-H also leaves `fsl-eval/tests/` and dev-dependencies out of scope: production code only (arch ruling 2026-12-04). The `api-surface` rules T12-G and T12-H report per line: a permitted spelling or parsed reference on a line can hide another violation on the same line. A `cfg(any(test, ..))` item is not excluded (conservative), so it is scanned.

T12-A scans CG's source text for its literal patterns, so a match inside a
comment or string literal is reported (a possible false positive), not
excluded.

No `api-surface` rule resolves an import alias of the protected item; a call reached
only through a renamed import is a known limitation of this check, not a
silent pass. The check's own report SHALL state these limitations (#249
review, MEDIUM-5).

### The facade's compile entry

The layer-6 `fsl-replay` facade that T12-A protects SHALL carry a compile
entry beside `replay`: `fsl_replay::compile_package(source, package_name, path, bytes,
packages, dependencies, limits, replay_limits)`, with `source` a `SourceIdentity`, `package_name` the package manifest's top-level name, `path` the
display path, `bytes` the source, `packages` the domain package documents
(the same input, in the same position, as `call_site` takes), `dependencies` a
`DependencyInput` and `limits` the `StageLimits` a replay request carries and `replay_limits` the `ReplayLimits` (`replay.input_bytes`) as `replay` takes it. It returns a `CompiledPackage` whose
`bytes()` are the emitted `filament.checked-package/v3` bytes, or a `ReplayRefusal`. It
runs the one S1-to-E4 spine run that `replay`'s recompile runs, under the
stage limits `replay` reads from a request (S1 `text_input_bytes`, S3
`work_units`), and it refuses as that recompile does. A consumer that builds
checked-package bytes from source of its own, such as CG testing against real
FSL output, calls this entry and never names `fsl_replay::spine`.

### T12-A and the evaluator differential corpus

T12-A protects the `fsl-replay` facade, the FSL crate through which CG
calls into FSL; its call patterns name only `fsl_replay`. CG may also name
`fsl_package` for the types that layer owns, such as `ObligationIdentity`
(QSL-1109, CF-IR-04), which `fsl-replay` does not re-export (QSL-2166). These
are data types, not an entry into the spine, so T12-A does not confine them
to CG's `replay` module. CG names no other FSL crate, such as `fsl-eval`,
`fsl-route` or `fsl-semantics`; FR-059 refuses the edge. A crate from its own
repository is not an FSL crate for T12-A, even when FSL owns it: the
evaluation leaf `filament-eval`, the evaluator corpus crate
`filament-eval-corpus` and the checked-term leaf `filament-checked` (all in
`agent-ix/filament-eval`), and `filament-exact`, `filament-semantic-value` and
`filament-walk`. CG's edges to those crates are outside T12-A, and FR-059
governs them.

CG's evaluator corpus producer
([FR-402](FR-402-differentially-test-the-no-std-evaluator-against-the-std-reference.md))
needs no T12-A change: it writes cases with `filament-eval-corpus`, and it
takes each case's package bytes from `fsl_replay::compile_package` inside
CG's `replay` module, T12-A's existing allowed caller.

### Honest reporting of real findings

Running the check against FSL's real source tree at any commit SHALL report
whatever it finds, including any real call
site the check finds that ADR-011 §1's text does not enumerate. The check SHALL NOT
be tuned to exclude a known finding, or widened to admit an unwanted one, to
make a run pass (#249 review R1).

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-060-AC-1 | A rule whose required path does not exist reports `pending` with the missing path named, and contributes no call-site scan. | Test (TC-157) |
| FR-060-AC-2 | A rule whose required path exists and has no call site outside its allowed callers reports `passing`. | Test (TC-157) |
| FR-060-AC-3 | A rule whose required path exists and has a call site outside its allowed callers reports `failing`, naming the call site's file, line and module; a caller module that is a textual prefix but not a `::`-segment descendant (for example `model_query` under an `model` allow-list) is not treated as allowed. | Test (TC-157) |
| FR-060-AC-4 | Run against real FSL source at head with no CG checkout, rule T12-A reports not evaluated, naming `--cg` (its target `fsl-replay/src/lib.rs` exists), the run exits as a usage error, and the remaining live rules are still evaluated and reported. **RETIRED for T12-B, T12-C and T12-D (the constructors they guarded no longer exist).** | Test (TC-157) |
| FR-060-AC-5 | `fsl_replay::compile_package` compiles FR-092's recursive `List` (`record List { next: List?; }`) and `Tree` (`record Tree { kids: Sequence<Tree>[0, 3]; }`) from source through the facade alone, and for each the package bytes equal those of the spine's parse, select, check and package run over the same source. | Test (TC-908) |
| FR-060-AC-6 | `fsl_replay::compile_package` refuses as the spine does: a malformed source refuses `ReplayRefusal::Recompile` with the spine refusal's catalog code and stage; a library whose source has the unit's owner refuses `ReplayRefusal::DependencyInput`; an S1 `text_input_bytes` limit below the source's size refuses `stage_limit_exceeded`; and an S1 limit above the reader limit refuses `LimitAboveReader`. | Test (TC-908) |
| FR-060-AC-7 | `fsl_replay::compile_package` takes the domain packages a unit's `model` selection names as I1's package input: a unit selecting a package compiles, with the package supplied, to the package bytes of the spine's run over the same source and packages, and without the package refuses `missing_import` at the intake stage as the spine does. | Test (TC-908) |
| FR-060-AC-8 | Over a CG fixture tree with an FSL tree whose `fsl-replay/src/lib.rs` exists, a `fsl_replay::compile_package(..)` call in `tests/it/evaluator_corpus.rs` leaves T12-A passing; the same `fsl_replay::compile_package(..)` call moved to `src/oracle/mod.rs` fails T12-A, named with file, line and module. | Test (TC-1113) |
| FR-060-AC-9 | A shipped `fsl-eval` module naming, at the `fsl_semantics::check` path, an item other than `ValueFunctionFamily`, `ProtocolClauseFamily` or an allowlisted item fails the api-surface check, naming the file, line and module. | Test (TC-157) |
| FR-060-AC-10 | Test code (`cfg(test)` items, items gated by `#[cfg(feature = "test-support")]`, `tests/` directories), doc comments and dev-dependencies are not production: the same reference there leaves the check passing. | Test (TC-157) |
| FR-060-AC-11 | For every FSL product crate, a public item with no reference from another product crate is reported. A reference from another product crate to an item also references the public types appearing in that item's public fields and public function parameter and return types, transitively within the declaring crate. The variants of a public enum reached under that rule also count as referenced. A shipped construction in the declaring crate of a public enum with a shipped reference from another product crate also counts as a reference to the constructed variant. This local-construction rule does not credit an enum with only same-crate consumers, an unconstructed variant, or a construction appearing only in test code. Signatures of unreferenced items do not seed usage. A public item referenced only by another crate's tests remains reported unless it is gated by `feature = "test-support"`; then the test reference satisfies the check. For such a gated item, a reference from a verified Cargo fuzz target or a tool test target also counts as test use. A verified fuzz target belongs to a manifest marked `package.metadata.cargo-fuzz = true` and names a declared binary target; a tool test target is declared or automatically discovered by Cargo in a workspace tool package. These references do not count as production use or satisfy an ungated item. A gate with no qualifying foreign test or production reference leaves the item reported. A new unreferenced public item fails. Outside the explicitly named re-freeze below, the checked-in unused-item baseline may only lose rows. A re-freeze replaces the whole inventory. QSL-4462 established the initial freeze. The QSL-4755 final review-corrected replacement regenerates baseline and origin together from the same canonical unused-item set after its fixed source-attribution sample has no unexplained wrong row and each of the 27 known glob overcounts below has a factual consumer attribution; the unused total is no more than 13,480. The corrected tool preserves existing coordinator provenance comments and records test-only items without visibility, gating or consumer changes. The one-time writer is removed after this replacement. This exception permits no later re-freeze. Rows may be added after the freeze only by a coordinator ruling that names each item with its shipped consumer line, as known scanner over-counts. The list below records known conservative overcounts from unresolved glob/container identity; it neither suppresses their findings nor authorizes removing their public APIs, and it does not extend glob resolution. A registration records a named item with a real shipped consumer in another crate, either in a downstream agent-ix repository or in the workspace when the resolver misses its receiver, alias or destructuring use, by a coordinator ruling naming the ticket and consuming file and line. An item with no shipped consumer gains no registration merely for a future public interface. The sole test-interface exception is `fsl_analyze::model_check::graph_settlement::settle_state_graph_run`: it retains ordinary public visibility and a registration naming its integration-test consumer because the existing visibility macro hides its bare implementation markers from trace discovery. Its unmarked graph request, result and refusal types retain ordinary test-support visibility; the exception grants no general escape for marker-bearing items. An external-boundary registration adds named rows for public items of crate `filament-spec-language`'s `complete` module, whose consumer is an editor host outside these repositories, by a coordinator ruling that names the ticket and the integration test that drives every registered item. A `pub use` of an item whose own row replaces an earlier one, is a second path to that item and is not reported as a new item. | Test (TC-157) |
| FR-060-AC-12 | Every FSL product crate denies `unreachable_pub`; a public item not reachable through its crate root fails compilation, and the lint has no new allow. | Compile check |
| FR-060-AC-13 | A `.rs` file under `fsl-semantics/src/check/`, test code included, that names a `filament_contract_model` item other than `NativeJoinBudget`, `NativeJoinChargeKind`, `NativeJoinDeniedCharge`, `NativeJoinLocus`, `NativeJoinLocusSource` (the accounting vocabulary the checker and producer share) or `CheckedUseLocationSlot` (the provider's consuming-slot vocabulary the producer retains, FR-531) fails the checker wire-type check, naming the file and line. A crate alias or glob fails, a renamed item is judged by its original name, and elsewhere under `fsl-semantics/src/` a public re-export or type alias of a `filament_contract_model` item, under any name the file gives it, and a glob import of that crate fail the same way. | Test (TC-157) |
| FR-060-AC-14 | Over a fixture FSL tree in which `source` has a public function that takes a `check` type and a public type whose public method returns one, each shipped `fsl-eval` use of either is one T12-H finding with its file, line and that `check` type. A type that names one only in a private field, a signature that names a family marker and a `#[cfg(test)]` use give none. (A re-exported or renamed `check` item is FR-400-AC-79.) | Test |
| FR-060-AC-15 | A fixture with a non-private `use crate::check::*` in `source` is one T12-H finding, with no `fsl-eval` use; a private glob import gives none. | Test |
| FR-060-AC-16 | A fixture shipped `fsl-eval` module that calls `checker_record()`, in code or in a macro's arguments, or names it, is a T12-H finding, and so is one that names `SourceCheckedGraph`; the same call in `#[cfg(test)]` code gives none. | Test |
| FR-060-AC-17 | **RETIRED: the allowance rule, expiry included, is FR-400-AC-80.** | None |

### Known conservative glob overcounts (FR-060-AC-11)

These 27 items have factual shipped foreign consumers, or a qualifying foreign test consumer for a gated API, recorded during the QSL-4755 correction. The bounded scanner cannot verify their standard-container receiver through an in-scope glob. A report for one of these names is therefore not evidence that its actual consumers are absent. The list is descriptive; it grants no usage allowance or new reset mode.

| Package | Kind | Item |
| --- | --- | --- |
| fsl-eval | method | `temporal::observed::SampleStop::is_empty` |
| fsl-replay-base | method | `request::ObjectEnvironmentRef::identity` |
| fsl-replay-base | method | `target::ReplayTarget::as_function` |
| fsl-replay-base | method | `target::ReplayTarget::as_state_clause` |
| fsl-replay-base | method | `target::ReplayTarget::function_owner` |
| fsl-replay-base | method | `target::ReplayTarget::member` |
| fsl-replay-certificate-check | method | `probability_certificate::document::mdp::ProbabilityProofDocument::document_mut` |
| fsl-replay-certificate-check | method | `request::decoder::ReplayRequest::declared_domains` |
| fsl-semantics-check | field | `check::timed_model::GuardNodes::operation` |
| fsl-semantics-check | field | `check::timed_model::GuardNodes::parts` |
| fsl-semantics-check | field | `check::timed_model::GuardNodes::point_anchor` |
| fsl-semantics-check | field | `check::timed_model::GuardNodes::span` |
| fsl-semantics-check | field | `check::timed_model::InvariantNodes::binders` |
| fsl-semantics-check | field | `check::timed_model::InvariantNodes::bounds` |
| fsl-semantics-check | field | `check::timed_model::InvariantNodes::predicate` |
| fsl-semantics-check | field | `check::timed_model::InvariantNodes::span` |
| fsl-semantics-check | field | `check::timed_model::PartNodes::binders` |
| fsl-semantics-check | field | `check::timed_model::PartNodes::constraints` |
| fsl-semantics-check | field | `check::timed_model::PartNodes::predicate` |
| fsl-semantics-check | field | `check::timed_model::PartNodes::quantifier` |
| fsl-semantics-check | field | `check::timed_model::ResetNodes::operation` |
| fsl-semantics-check | field | `check::timed_model::ResetNodes::point_anchor` |
| fsl-semantics-check | field | `check::timed_model::ResetNodes::span` |
| fsl-semantics-check | field | `check::timed_model::ResetNodes::target` |
| fsl-semantics-check | field | `check::timed_model::ResetNodes::value` |
| fsl-semantics-model | method | `model::object_environment::StepPosition::masked` |
| fsl-semantics-model | method | `model::object_environment::StepPosition::removes` |

## Dependencies

- ADR-011 §7.1 T-12 and §6.1 layer K
  (`ix://agent-ix/filament-spec-language/ADR-011`).
- ADR-013 O-04, O-05, the O-13 Population row (QC-21) and OBS-018
  (`ix://agent-ix/filament-spec-language/ADR-013`).
- [#213](https://github.com/agent-ix/filament-spec-language/issues/213) owns the
  `filament-exact` kernel crate and updates this rule set's targets once it
  lands.
- [FR-059](FR-059-check-backend-dependency-direction.md) establishes the
  crate-level FB-05 exception this requirement's T12-A rule verifies at the
  module level.
