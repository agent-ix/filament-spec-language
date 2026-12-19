---
id: FR-050
title: "Publish authenticated temporal selections in compiled protocol v2"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/US-002, type: implements }
  - { target: ix://agent-ix/filament-spec-language/US-004, type: implements }
  - { target: ix://agent-ix/filament-spec-language/FR-042, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-043, type: references }
  - { target: ix://agent-ix/filament-spec-language/FR-044, type: references }
  - { target: ix://agent-ix/filament-spec-language/FR-045, type: references }
  - { target: ix://agent-ix/filament-specification/FR-090, type: depends_on }
  - { target: ix://agent-ix/filament-protocol/IT-001, type: references }
---
# FR-050: Publish authenticated temporal selections in compiled protocol v2

## Description

When a compiled native package contains a selected temporal declaration, the
compiler SHALL emit and admit that declaration's exact definition artifact and
clock configuration through `filament.compiled-protocol/2`.

This is the narrow temporal producer extension accepted on compiler
[#40](https://github.com/agent-ix/filament-spec-language/issues/40) after the L5
merge. It extends the reviewed
[FR-042](FR-042-publish-compiled-protocol-artifacts.md) contract without changing
the bytes, meaning or strict reader for `filament.compiled-protocol/1`.

## Inputs

The constructor-private native family admission used by FR-042; exact selected
temporal definitions and original dependency bytes; a declaration-to-definition
selection for every temporal declaration; one explicitly selected immutable
clock configuration per selection; the independent expected artifact/contract/baseline/producer/source/
dependency/model selections used by the reader; and FR-042's caller-configured
construction/admission limits.

An L5 trace, observed timestamp, runtime watermark, installed default clock,
display name or inferred unit is not a compiler clock configuration.

## Outputs

Canonical `filament.compiled-protocol/2` bytes, or FR-042's typed invalid,
unsupported or resource-incomplete disposition with no partial package. The
caller supplies an independently selected external artifact identity reference;
the compiler does not mint its authority, identity or revision. A successful
strict `/2` read returns a constructor-private
`protocol_artifact::v2::AdmittedPackage`; it does not authenticate `/1` bytes or
produce a temporal/protocol assessment result.

## Interface and wire model

The public Rust consumer entry point SHALL be
`protocol_artifact::v2::read(bytes, expected, limits) -> Report<AdmittedPackage>`.

The public Rust producer entry point SHALL be
`protocol_artifact::native::admit_v2(proofs, selected, temporal, limits) -> Report<AdmissionV2>`.

The repository commits no `/2` handoff tree and no checksum manifest, frozen
digest or file count of handoff files. The legacy directory writer
`protocol_artifact::handoff::write_v2`, its member-name constants and its
mutation-corpus format constant were retired with their carrier by QSL-840
(FR-050-AC-7 and FR-050-AC-8); the checked-package writer of FR-517 and
FR-518 writes the handoff directory of the checked package.

The producer's `temporal` input SHALL be a complete table of
`native::TemporalSelection` records keyed by exact source `ArtifactRef` and
declaration byte span, with expected definition identity/revision/artifact reference and
one typed clock configuration.

`AdmissionV2` SHALL expose immutable canonical bytes and the strict `/2`
admitted view while retaining the same constructor-private native authority as
FR-042's producer. Its enclosing `Report<AdmissionV2>` SHALL expose effective
limits and usage exactly once, following the existing FR-042 report pattern.

The strict `/2` and checked evaluation entry points
(`temporal::evaluate_artifact_v2`, `evaluate_with_progress_v2`,
`evaluate_checked_v2`, `evaluate_checked_with_progress_v2`,
`mapping_support_checked_v2`), the `/1` entry points (`temporal::evaluate`,
`evaluate_with_progress`, `mapping_support`) and `mapping_support_v2` are retired
(QSL-858 PR 1 and PR 2). Their successors authenticate the profile, clock name
and complete parameter map before any position is visited and retain the exact
selected definition identity and typed clock configuration in the report
(FR-522), retain progress under the clause and binding identity (FR-502), and
classify mapping support from the checked clause (FR-527), which takes no trace
and so claims no parameter-map authentication.

The strict reader's `v2::Expected` SHALL contain the complete inherited
FR-042 `Expected` selections plus an independently supplied complete table of
`v2::ExpectedTemporal` records. Each expected temporal record selects the exact
source artifact and `ExpectedDeclaration`, definition identity/revision/artifact
and typed clock configuration; none is obtained from offered `/2` bytes.

The `/2` package SHALL retain every `/1` member in the same order and meaning,
change only the versioned wire/media/schema selections, and append one required
`temporal_bindings` member after `declarations`.

Each `TemporalBinding` SHALL contain the declaration index, its definition index
and exactly one closed `ClockConfiguration` alternative.

The clock alternatives SHALL be exactly:

| Profile identity | Canonical configuration |
| --- | --- |
| `filament.temporal.event-position.false-extension/v1` | `{kind:"event_position",sequence_authority:Name}` |
| `filament.temporal.fixed-sample.false-extension/v1` | `{kind:"fixed_sample",epoch:Number,period:Number,unit:Name}` |
| `filament.temporal.timestamped-event.finite-window/v1` | `{kind:"timestamped_event",timestamp_unit:Name}` |

The binding's definition index SHALL equal the selected declaration's existing
`profile` index.

The selected `Definition` SHALL supply the exact identity and revision, and its
`artifact` index SHALL select one exact dependency `ArtifactRef`. The reader
validates the independently supplied dependency bytes as part of its closed
inventory and semantic admission; the reference carries no byte digest.

The fixed-sample period SHALL be a positive reduced exact number representable
by FR-038 without floating conversion, sign repair or zero substitution.

The epoch SHALL be an exact FR-038 number in the same declared unit domain as
the period.

Every authority and unit name SHALL be nonempty and within FR-042's UTF-8 byte
limit without trimming, normalization or alias resolution.

For the v2-specific L5 entry points, `Trace.clock.parameters` SHALL contain
exactly the keys selected by the admitted clock alternative: only
`sequence_authority`; exactly `epoch`, `period` and `unit`; or only
`timestamp_unit`, respectively.

The trace's `epoch` and `period` strings SHALL be the compact canonical JSON
encoding of the corresponding FR-038 `Number` object; the authority and unit
strings SHALL equal the admitted names byte-for-byte.

## Behavior

The native `/2` producer SHALL emit one binding for every and only temporal
declaration in canonical declaration-index order.

The native `/2` producer SHALL select the clock alternative from the exact
definition identity rather than from supplied configuration shape.

The native `/2` producer SHALL match each temporal selection to the exact
source/declaration locus discharged by the supplied proof report and to its
registered definition before copying the selected configuration.

If a temporal definition is unknown, missing its exact dependency bytes or
paired with a missing, surplus, duplicate or wrong-profile configuration, then
the producer SHALL return the corresponding typed unsupported or invalid
disposition before emitting bytes.

The strict `/2` reader SHALL reject a missing, surplus, duplicate, out-of-order,
foreign-owner or out-of-range temporal binding.

The strict `/2` reader SHALL match every binding and clock field against one
independently supplied `ExpectedTemporal` record before granting admission.

The strict `/2` reader SHALL reject a binding whose definition index differs
from its declaration profile or whose configuration alternative differs from
that exact registered profile.

The strict `/2` reader SHALL apply FR-042's canonical byte comparison, closed
shape validation, complete inventory checks, finite value-size bounds and
owner-specific retained-byte limits to the new records. Retained bytes are
reserved before retention and released when the corresponding record is
dropped.

The existing `protocol_artifact::read` SHALL remain a strict `/1` reader that
rejects `/2` wire/media/schema selections and the added member.

The `/2` reader SHALL reject `/1` rather than default temporal bindings or infer
them from declaration bodies, traces or the environment.

Each v2-specific trace-evaluation entry point SHALL compare a trace's profile identity,
revision, clock binding name and exact parameter map to the admitted `/2`
selection before visiting positions; a mismatch is a typed binding refusal and
no longer an unauthenticated retained premise.

Each checked-route `/2` evaluation entry point SHALL perform the exact S3
source-locus and declaration selection join before the same trace comparison.
The checked S3 formula remains the only evaluation source; the admitted `/2`
view supplies authenticated definition and clock evidence, never a reconstructed
formula or caller-authored truth.

The progress ledger identity SHALL include the declaration, definition
identity/revision and exact clock configuration (FR-502, FR-522). Progress
recorded for a different definition or a different authenticated clock
configuration SHALL NOT settle an evaluation.

Changing a selected definition artifact, sequence authority, epoch, period,
unit or timestamp unit SHALL change canonical `/2` bytes without changing the
admitted native source.

The compiler SHALL NOT interpret clock progress, settle temporal truth, map a TL
formula, create observation records or emit a protocol result through this
extension.

### Checked-package clock bindings

On the checked-package route the same selection is carried by FSpec FR-322's
top-level `temporal_bindings` member (a different member from the `/2` wire's
`temporal_bindings` table above, with the row shape stated here) ("Temporal clock bindings",
FR-322-AC-294). A **selected temporal declaration** is each `temporal` clause
and each protocol `compensate` template whose body names a clock and a `within`
window: a compensation's own timed clause
(`compensate N for E as (forward: T) by R on M::X::op using A clock "c" { within [a, b] }`,
FR-381) is a selected temporal declaration like a `temporal` clause, not a part
of its protocol's declaration. It carries its own clock name, so binding only
the package's `lock.profile_selections` `temporal_profile` row is not enough.

**Pending FSpec.** FSpec FR-322 today admits a row only for a
`temporal`/`temporal_clause` declaration, defines `clock_name` as that clause's
`filament.op.temporal.clause` clock argument and joins the profile through the
clause's own `temporal_profile` law. A row for a compensation window, its
`clock_name` as the template's `clock` text and its profile join through the
lock's `temporal_profile` selection are the FSL rules below and are not
admissible through the FSpec strict reader until STD-644 lands; the reader
refusal text below holds today for clause rows only. An `await` also reads a
clock role (FSpec FR-464, FR-466) but is outside this ruling, which covers
compensation windows only; it keeps the lock-level `temporal_profile`
selection (FR-383) until a decision names it.

- The emitter SHALL write exactly one `temporal_bindings` row
  `{declaration, clock, clock_name}` for each selected temporal declaration,
  including each compensation window, and none for any other node. A package
  with no selected temporal declaration omits the member; absence never supplies
  a default clock.
- `declaration` is the structural `NodeRef` of the declaring node: the
  `temporal`/`temporal_clause` node for a clause, and the
  `protocol`/`compensation` template node for a compensation window. Its
  producer-side identity is the pair (source authority and identity, declaration
  byte span of the whole declaration, the entire `compensate` template for a
  compensation) that this requirement already keys `native::TemporalSelection`
  by, resolved to the node's `NodeRef` by the emitter. Two compensations of one
  protocol, or a clause and a compensation, that agree in model, profile and
  clock name are two declarations with two rows.
- `clock_name` is the exact non-empty clock text of the declaration (the clause
  body's `clock` argument, or the template's `clock`), not derived from the
  profile identity and not defaulted. `clock` is the one typed
  `ClockConfiguration` that the caller explicitly selected for that declaration,
  of the kind the package's `temporal_profile` row determines
  (`event_position`, `fixed_sample` or `timestamped_event`); none is obtained
  from source text, a trace, a watermark or an installed default.
- Uniqueness: the supplied selection table has exactly one configuration per
  selected temporal declaration. A declaration with none refuses
  `missing_declaration`/`missing-selection` at the declaration and the timed
  family is not emitted; a second configuration for one declaration, a
  configuration for a node that is no selected temporal declaration, a
  `clock_name` that differs from the declaration's clock text and a
  configuration kind that is inconsistent with the selected profile each refuse
  `invalid_package`/`timed-node-reference` at the offending selection, as FSpec
  FR-322 refuses the same rows at the reader. No clock, parameter or profile is
  substituted and no partial package is produced.
- Rows are in ascending structural `NodeRef` order. FSL emission does not claim
  reader admission; FSpec FR-322 and the IR strict reader decide it.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-050-AC-1 | A package with one declaration under each registered profile and an independently selected complete temporal table emits exactly three canonical declaration-indexed bindings containing the exact definition identity and the matching event-position, fixed-sample or timestamped configuration. On the checked-package route the definition identity is the clause's `temporal_profile` law joined to the lock's `profile_selections` row (FR-513-AC-9), selected by `TemporalClockSelection::definition`; the row carries no revision or artifact reference (FSpec FR-322 "Temporal clock bindings"). | Test (TC-138, TC-150) |
| FR-050-AC-2 | Missing, surplus, duplicate, reordered, foreign-owner and out-of-range bindings refuse independently; a definition/profile mismatch and every wrong clock alternative refuse without defaulting or shape-based selection. | Test (TC-138, TC-150) |
| FR-050-AC-3 | Empty/oversized names, zero/negative/unreduced/overflowing periods, substituted epoch/unit/authority, and a substituted definition identity produce their exact typed causes without a partial package; the definition revision and artifact reference of the retired `/2` carrier have no checked-package successor (FR-513-AC-9). | Test (TC-138, TC-150) |
| FR-050-AC-4 | **RETIRED in QSL-1808; historical only.** `/1` bytes are readable only by the strict `/1` reader; `/1` rejects `/2`, `/2` rejects `/1`, and neither reader upgrades, strips or invents a temporal selection. Disposition (ADR-011, ADR-033, FR-499): the criterion describes the deleted `/1` and `/2` readers' own format. Version separation is owned by the checked-package v2 reader, which refuses a contract version other than `filament.checked-package/v2` as `unknown_wire`/`unsupported-wire` at `/contract_version` (FR-096-AC-9, FR-054-AC-3). | Test (TC-138, TC-150) |
| FR-050-AC-5 | Exact and one-short FR-042 value-size and retained-byte limits cover added binding entries, strings, numbers and canonical bytes. An exceeded value bound stops with `value-limit`; an exceeded retained-byte bound stops with `storage-limit`, each naming its setting, bound and needed size. A sufficient retry reproduces the same bytes. | Test (TC-138, TC-150) |
| FR-050-AC-6 | The v2-specific L5 evaluation entry points compare all authenticated clock fields before positions and retain them in results; checked `/2` counterparts additionally join the exact S3 source locus, declaration, profile and clock before evaluation and retain the same admitted definition/clock evidence. The existing `/1` entry points keep their signatures and historical unauthenticated scope and cannot establish native-to-temporal correspondence. | Test (TC-138, TC-150) |
| FR-050-AC-7 | **RETIRED in QSL-840; historical only.** The three member filenames and the mutation format constant, joined to a directory written by `write_v2`, resolve that handoff's offer, selection and mutation manifest, and the decoded manifest repeats the same base-member and format identities, without an environment variable or consumer-owned duplicate vocabulary. | Test (TC-138, TC-150), retired |
| FR-050-AC-8 | **RETIRED in QSL-840; historical only.** `protocol_artifact::handoff::write_v2(directory)` is FR-042-AC-15's `/2` counterpart: behind the same `handoff-writer` feature, it writes the complete authenticated handoff -- offer, `expected-v2.json` selection, sources, model source, the three clock inputs, every dependency's exact bytes, and the `mutations/` adverse corpus and manifest -- to a caller-chosen new directory, in-process, replaying every mutation to its expected refusal before writing. Two calls write byte-identical trees; an existing directory refuses without touching its contents. | Test (TC-138, TC-150), retired |
| FR-050-AC-9 | Withdrawn: the generated-not-committed rule is stated in the Description; a git-tracking test caught no functional failure. | Withdrawn |
| FR-050-AC-10 | Withdrawn: a file-name scan for checksum manifests caught no functional failure; the rule is stated in the Description. | Withdrawn |
| FR-050-AC-11 | Withdrawn: a layout check of the manifest directory caught no failure the writers' own source reads do not. | Withdrawn |
| FR-050-AC-12 | Withdrawn: the constants are deleted; an export-scan test caught no functional failure. | Withdrawn |
| FR-050-AC-13 | A timed choreography with one `temporal` clause and one `compensate ... using A clock "c" { within [1, 5] }` template, both under the `event-position` profile and each with its own selected configuration, emits two `temporal_bindings` rows: one keyed by the clause node's `NodeRef` and one by the `protocol`/`compensation` node's `NodeRef`, each with its own `clock_name` and typed `clock`, in ascending `NodeRef` order. A second compensation with the same model, profile and clock name emits a third row with a distinct `declaration`. A package whose only timed construct is the compensation window still emits its row, and a package with none omits the member. | Test (TC-134) |
| FR-050-AC-14 | For that package, omitting the compensation's configuration refuses `missing_declaration`/`missing-selection` at the compensation; supplying two for it, supplying one for a node that is no selected temporal declaration, a `clock_name` other than `"c"`, and a `fixed_sample` configuration under the `event-position` profile each refuse `invalid_package`/`timed-node-reference` at the offending selection. Each refusal produces no package and substitutes no clock. | Test (TC-134) |

## Dependencies

[FR-042](FR-042-publish-compiled-protocol-artifacts.md) owns the unchanged `/1`
schema, canonical encoding, selection model, limits and producer authority. This
requirement owns only the parallel strict `/2` package/view and its temporal
binding table. [FR-043](FR-043-evaluate-bounded-native-temporal.md),
[FR-044](FR-044-activate-temporal-obligations.md) and
[FR-045](FR-045-classify-temporal-mapping-support.md) remain the L5 evaluator,
activation and mapping interfaces. Standard FR-090 owns temporal profile and
clock meaning. E owns settlement; F owns concrete observations and progress;
B owns protocol conformance/results.
