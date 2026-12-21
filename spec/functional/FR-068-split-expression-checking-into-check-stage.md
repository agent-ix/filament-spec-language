---
id: FR-068
title: "Split value::expression: checking moves to layer-3 check, evaluation stays at layer 5"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-009
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-041
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-067
    type: traces_to
---
# FR-068: Split value::expression: checking moves to layer-3 check, evaluation stays at layer 5

## Description

ADR-011 §7.3 M-5 requires FSL to split `value::expression`: the checking half
moves to a new top-level layer-3 `check` module (S3), and the evaluation half
stays in layer-5 `value::expression` (S6a). ADR-011 §6.2's module table names
the move exactly: `value::expression::check`, `facts`, `termination` and `ir`
move to `check` (`ir` is the checked expression output); the "check causes"
content of `value::expression::refusal` moves to `check`, except the
expression location (`Location`, `Origin`), which with `InputRefusal` is
defined in the layer-SV leaf `filament-semantic-value` and shared with a
backend; and
`value::expression::evaluate` and `CheckedPackage::call` stay at layer 5,
unchanged in stage. The split is the whole point of this requirement: both
halves SHALL NOT end up in both places, and the requirement's own acceptance
criteria are written to fail on a copy that leaves the original in place, not
only on the original's absence.

**Order (owner ruling on QSL-139, 2026-09-20): X-1 → M-3a → M-5 (this
requirement) → M-2.** M-5 comes before M-2, not after; the ADR row's
"after M-2 and M-3" is withdrawn by the ruling and is corrected in ADR-011 by
PR #271, which this requirement does not duplicate or race. Both prerequisites
— X-1 (the `filament-exact` extraction) and M-3a (the S2 `forms` core)
— have landed: the `forms` core exists (the `fsl-forms` crate) and `LoweredSourceGraph` is absent from
`src/` repo-wide. This requirement does not depend on `semantic_value`, M-2's
own module, in the *outbound* direction: verified at import level, file by
file, over `refusal.rs`, `ir.rs`, `termination.rs` and `facts.rs` — every
`use` resolves to a K-designated sibling, an F module, `filament_exact`, `std`,
or intra-`expression`. `check.rs` additionally imports nine further
K-designated `value::` siblings (`collection`, `comparison`, `composite`,
`decimal`, `equality`, `ieee`, `node`, `numeric`, `rational`) that X-1 has not
yet physically relocated into `filament-exact`, and `check.rs:15,20`
(`super::super::enumeration::{EnumDeclaration, EnumValue}` and
`super::super::quantity::{check_comparable, result_unit, UnitOperation}`) is
the sole non-K exception; none of these is a blocker (see Behavior,
"`check`'s import rule: modules by layer").

**Amendment (PR #282 review, finding F4): `family.rs` is part of this
requirement's move surface.** The verification above covered `check.rs`,
`facts.rs`, `ir.rs` and `termination.rs` only. `check.rs`'s own
`Typer::call`, however, already called `family.rs`'s
`mint_call_identity`/`DEFAULT_PACKAGE_IDENTITY` directly before this
requirement. Leaving `family.rs` unnamed would strand it in
`value::expression`, reopening the `check` → `value::expression` reverse
edge FR-068-AC-3 forbids. This amendment adds `family.rs`'s
identity-minting half (`mint_call_identity`, `mint_declaration_identity`,
`Preimage` and its `encode_*` functions, `OccurrenceMap`, and
`ValueFunctionFamily`'s `FamilyContract::check` half) to Outputs' move
surface, alongside the four files already named.

**Amendment (layer-rule ruling, 2026-09-22): `check`'s imports are bounded
by module and layer, not by item.** FR-068-AC-6 formerly carried a tier (b)
closed item list — exactly seven items across `value::enumeration`,
`value::quantity` and `value::text` that `check` could import — and FR-087
added a tier (c) list of exactly two `library` items. Both item lists are
retired. `check` is bounded by a module-level layer rule instead (Behavior,
"`check`'s import rule: modules by layer"; FR-068-AC-6). The reasons:

1. **The item list capped edges ADR-011 §6.1 already permits.** Layer 3 is
   ordered `semantic_value < model < library < check core`, and layer 3
   depends on 2, F and K. Beyond that layer rule, the list caught only
   `check` using one more item from a module it was already allowed to
   use, which is not a design violation.
2. **It went red on legitimate refactors.** #339, #343 and #344 each had to
   widen the list or route around it. A control that fails in normal
   development is miscalibrated.
3. **It made code worse.** #343 added a constructor only to keep an import
   out of the gate's sight.
4. **It was M-5's ratchet, and M-5 is done.** The property that
   still matters is that `check` imports nothing from a later layer. The
   layer rule keeps that property.

The PR #282 review ruling that kept `check` from importing
`value::text::TextType` is superseded. `check` imports `TextType` from
`filament_exact`, and the rule does not bound which kernel items `check`
imports.

The layer rule is a source-scan gate. Since the `fsl-semantics` extraction
(ADR-011 §6.1 crate map, §7.3 X-6), Cargo's dependency graph enforces the
direction between crates: `check` cannot import a later layer's module, since
every such module is in a crate that depends on `fsl-semantics`. The scan stays
for the order inside `fsl-semantics`, which Cargo does not see.

**The *inbound* direction was not checked by the QSL-139 ruling, and it matters
just as much: `model` imports symbols this requirement relocates.** The
ruling verified only what the moved code imports, not who imports the moved
code. `model::checked_dispatch.rs` and `model::conformance.rs` today reach
`DispatchCandidate`, `DispatchOperation`, `DispatchTable`, `PackageDeclarations`
(`checked_dispatch.rs:109-112`) and `established_field_fact`, `Connective`,
`Established`, `Location`, `Node`, `NodeKind`, `OrderedKind`, `Origin`,
`ProvedInterval` (`conformance.rs:89-92`) — every one of these thirteen names
is relocated to `check` by this requirement. Before the move this dependency
sat inside `value::expression`, a module not yet cleanly assigned to one
layer; after the move it becomes a legible, checkable `model` → `check`
reverse edge, forbidden by §6.1's intra-layer-3 order (`semantic_value <
model < library < check core`) and exactly the edge M-2 exists to
close by moving `model::checked_dispatch` and
`model::conformance::check_field_refinement_obligation` into `check` itself.
Until M-2 lands, this requirement declares the edge explicitly rather than
letting the move create it silently (see Behavior, "The interim `model` →
`check` edge").

**This requirement does not amend ADR-011.** PR #271 is already amending the
same rows; this requirement cites the ADR and the ruling as written.
Separately, §4's own text is inconsistent with where this requirement places
`CheckedPackage`/`CheckedExpression` (see Behavior, "`CheckedPackage`,
`CheckedExpression` and `CheckedFunction` move with their checking methods");
that inconsistency is recorded, not resolved, here.

## Inputs

- `value::expression`'s current eight submodules (`check`, `evaluate`,
  `facts`, `family`, `ir`, `mod` itself, `refusal`, `termination`), as they
  exist after M-3a: `syntax` has already moved to `forms`, and the eight
  remaining submodules are this requirement's entire input surface.
  **Amendment (PR #282 review, F4): `family.rs` was omitted from this list in
  the original text (seven submodules, `family.rs` unnamed) despite
  `check.rs`'s pre-existing dependency on it; see Description's amendment
  paragraph above.**
- ADR-011 §4's stated *mechanism* for an S3/S4 output type: "The constructors
  of S3 and S4 output types are private to their stage modules, so no other
  module can build a checked value," worked out for the S4 type in `package`:
  `package` keeps its fields and constructor private and exposes read-only
  accessors; `value::expression` names the type through one `pub use` and
  implements `call` over those accessors, so
  `value::expression::CheckedPackage::call` is the contract, not a second
  type. (§4 as amended: once `CheckedPackage` is in `fsl-package`, the
  `pub use` is a root-crate re-export of a moved item, so it is deleted and
  callers name `fsl_package::CheckedPackage`.) §4 decides this mechanism only, not which layer owns `CheckedPackage`:
  §4's own text names `package` (layer 4) as the S4 type's owner, while this
  requirement places `CheckedPackage`/`CheckedExpression`/`CheckedFunction` in
  `check` (layer 3) instead. This requirement applies §4's mechanism (private
  constructor, public accessors, one `pub use`) to these three types without
  treating §4 as having already decided their owning layer — see Behavior,
  "`CheckedPackage`, `CheckedExpression` and `CheckedFunction` move with their
  checking methods," for why layer 3 is this requirement's placement and why
  that makes §4's own text inconsistent with §6.1.
- Every current consumer of a type this requirement relocates:
  `value::mod.rs`'s aggregate `pub use expression::{...}` list (including its
  separate `pub(crate) use expression::{established_field_fact, Connective,
  Established, Node, NodeKind, OrderedKind, ...}` block at `value/mod.rs:131-132`);
  `value::outcome.rs`'s `use super::expression::WrongSnapshotCause;` (see
  Behavior, "The K-designated `outcome.rs` edge"); and, found only on
  independent re-verification of the ruling's outbound-only check,
  `model::checked_dispatch.rs`'s and `model::conformance.rs`'s direct imports
  of thirteen relocated names between them (see Behavior, "The interim
  `model` → `check` edge").

## Outputs

- A top-level `check` module of the layer-3 crate `fsl-semantics`
  (`fsl-semantics/src/check/`, declared in `fsl-semantics/src/lib.rs` beside
  `family`, `library`, `model` and `value`) at the layer-3 position ADR-011
  §6.1 assigns it, holding: `check.rs`, `facts.rs`, `ir.rs`, `termination.rs`
  (each moved as a whole module, unchanged in file boundary); `family.rs`'s
  checking-only half (**amendment, PR #282 review F4**: `mint_call_identity`,
  `mint_declaration_identity`, `Preimage` and its `encode_*` functions,
  `DEFAULT_PACKAGE_IDENTITY`, `SCALAR_LIMITS_UNLIMITED`, `OccurrenceMap`, and
  `ValueFunctionFamily`'s `crate::family::FamilyContract` implementation) —
  `family.rs` splits along the same checking/evaluation boundary as
  `value::expression` itself, since `check.rs`'s `Typer::call` already
  depended on this content and `value::expression::family` keeps
  `QualifiedName`, S4 linking, the v2 emit/decode codec, and
  `ValueFunctionFamily`'s `ReferenceEvaluation` implementation (the trait
  itself is layer 5's, `value::expression::s6a`, since X-6)
  (the evaluation half) at layer 5; the check-cause
  content of `refusal.rs` (`CheckCause`, `SemanticCheckRefusal`, `Obligation`,
  `MeasureObligation`, `CheckingStage`, `CheckingLimitKind`,
  `DispatchFunctionRole`, `InvalidDispatchDeclaration`, `ProvedInterval`,
  `WrongSnapshotCause`), and the checking behavior and
  checked-output types currently in `value::expression::mod.rs`:
  `PackageDeclarations::check`, `CheckedPackage::check_expression`,
  `CheckedPackage::check_postcondition_expression`,
  `CheckedPackage::check_clause_expression`, the `CheckedPackage`,
  `CheckedExpression` and `CheckedFunction` type definitions themselves, with
  their constructors private to `check` (ADR-011 §4). The expression
  location (`Location`, `Origin`) and `CheckMode`, the parameter type of the
  three `check_*_expression` methods, are defined in the layer-SV leaf
  `filament-semantic-value` (`location` and `checking`), which `check` imports;
  none of them is defined in `value::expression`.
- `value::expression` (layer 5) retaining exactly: `evaluate.rs`;
  `input_refusal_code`, which maps `filament-semantic-value`'s `InputRefusal` to
  the catalog `Code` beside `CheckedPackage::call`'s admission code;
  `CheckedPackage::call`, `CheckedPackage::evaluate` and the argument-admission
  logic (today's `CheckedPackage::validate`), rewritten to operate over
  `check`'s public accessors for `CheckedPackage`/`CheckedExpression` rather
  than over private fields; and exactly one closed-list re-export —
  `pub use crate::check::{CheckedPackage, CheckedExpression};` (no third
  name, and never a glob `pub use crate::check::*;`) — per ADR-011 §4's
  stated mechanism, so
  `value::expression::CheckedPackage::call` remains the S6a entry the M-5 row
  names, with `CheckedPackage` itself defined exactly once, in `check`, and
  the crate's own import paths still show which two layers own what (see
  Acceptance Criteria, FR-068-AC-10). That criterion is retired:
  `value::expression` re-exports no `check` item (ADR-011 §7.2), and
  `CheckedPackage`'s re-export is FR-087-AC-9's.
- Zero definitions of any moved item remaining under `value::expression`
  after the move: no duplicate, no stub, no re-export whose target is a
  second definition rather than the one in `check`.
- `value::mod.rs`'s aggregate re-export continuing to resolve
  `crate::value::{CheckCause, SemanticCheckRefusal, Obligation, ...}` by naming
  `crate::check` instead of `crate::expression`'s (now-removed) `refusal`/
  `check` submodules — the same "value's own aggregation path continues, only
  its source module changes" pattern FR-067's `forms` move already
  followed, not a second definition and not a compatibility shim (see
  Constraints, FR-068-CON-4). This continuation covers `value::mod.rs`'s own
  re-export surface only. It does NOT cover `model::checked_dispatch.rs` or
  `model::conformance.rs`: those two files SHALL import their thirteen
  relocated names directly from `crate::check`, not through `crate::value`'s
  aggregator, so the interim `model` → `check` edge stays visible in a
  textual scan of `model`'s own `use` lines rather than hiding behind
  `value`'s indirection (see Behavior, "The interim `model` → `check` edge,"
  and Constraints, FR-068-CON-5).

## Behavior

### Checking moves to `check`; evaluation stays in `value::expression`

After this requirement's implementation, `check.rs`, `facts.rs`, `ir.rs` and
`termination.rs` SHALL each be defined exactly once, under the new top-level
`check` module, and SHALL NOT remain defined, in whole or in part, under
`value::expression`. `evaluate.rs` SHALL remain defined exactly once, under
`value::expression`, unchanged in stage. Every checking-only method currently
on `PackageDeclarations` and `CheckedPackage` in `value::expression::mod.rs`
(`PackageDeclarations::check`, `CheckedPackage::check_expression`,
`CheckedPackage::check_postcondition_expression`,
`CheckedPackage::check_clause_expression`) SHALL be defined exactly once,
under `check`, and SHALL NOT remain defined under `value::expression`.

### `check` is a new module, distinct from the existing `checking` module

`src/lib.rs` already declares `pub mod checking;`: the SEAM-1/SEAM-2 native
and composed checking module ADR-011 §6.2's seam table retires per lane under
M-6, untouched by this requirement. `check` (no `-ing`) is a different,
newly-created module this requirement adds. This requirement SHALL NOT alter,
merge into, or relocate any content into or out of the existing `checking`
module; the two names are easy to conflate, and an implementation that
writes the S3 checking content into `checking` instead of a newly-declared
`check`, or that merges the two, does not satisfy this requirement.

### `CheckedPackage`, `CheckedExpression` and `CheckedFunction` move with their checking methods — and this contradicts §4's text

ADR-011 §4 decides a *mechanism* for an S3 or S4 output type: its
constructor is private to its stage module, and a consuming layer reaches it
only through public accessors, naming the type through one `pub use`. §4's
own worked example, though, names layer-4 `package` as the *owner* of the S4
type, with `value::expression::CheckedPackage::call` merely naming it
through a `pub use` — i.e. §4's text places `CheckedPackage` in `package`,
not in `check`. This requirement places `CheckedPackage`, `CheckedExpression`
and the crate-internal `CheckedFunction` in `check` (layer 3) instead, and
that is a real disagreement with §4's text, not this requirement's
paraphrase of something §4 already settled.

The placement in `check` is deliberate: `PackageDeclarations::check` (in
`check`) returns `CheckedPackage`, so if the type lived in layer-5
`value::expression` instead, `check`'s own checking entry point would import
its return type from a higher layer — a `check` → `value::expression`
reverse edge forbidden by §6.1. If the type lived in layer-4 `package` as
§4's text names, `check` → `package` would be exactly the same class of
reverse edge (§6.1 orders `package` above `check`). Layer 3 `check` is the
only placement of the three that creates neither reverse edge, which is why
this requirement places it there. **§4's text is accordingly inconsistent
with §6.1 for this specific type, and this requirement resolves the
inconsistency by following §6.1's layer ordering over §4's worked example,
recording the contradiction rather than silently picking a side.** This
requirement does not amend ADR-011 §4 to say so (see Description); the
contradiction is stated here so a later reader does not get two different
owning layers from §4 and from this requirement with no note that anyone
noticed the conflict. **This is one of two recorded
ADR-011 defects (§4 versus §6.1 on `CheckedPackage`'s owning layer is the
second); this requirement does not open a new one or re-decide the
question here.**

`CheckedPackage`, `CheckedExpression` and the crate-internal `CheckedFunction`
SHALL be defined in `check`, with their constructors private to `check`.
`value::expression` SHALL construct no value of any of these three types
directly; it SHALL reach `CheckedPackage`'s and `CheckedExpression`'s fields
only through public accessors `check` exposes, and SHALL implement
`CheckedPackage::call`, `CheckedPackage::evaluate` and the argument-admission
logic over those accessors. This requirement does not itemize the accessor
surface `check` exposes beyond what evaluation actually calls (name, body,
slots, parameters, scope, dispatch tables): ADR-011 §4 leaves `package`'s own
accessor list equally unitemized, and this requirement follows the same
precedent rather than inventing a stricter one.

### The refusal split: check causes in `check`; the shared vocabulary in `filament-semantic-value`

The nine check-cause types (`CheckCause`, `SemanticCheckRefusal`, `Obligation`,
`MeasureObligation`, `CheckingStage`, `CheckingLimitKind`,
`DispatchFunctionRole`, `InvalidDispatchDeclaration`, `ProvedInterval`) SHALL
be defined in `check`. `WrongSnapshotCause`, the runtime snapshot cause that
`CheckCause` and the evaluator both name, SHALL be defined in
`filament-semantic-value`'s `call` module (FR-401 S1). The expression location
(`Location`, `Origin`) locates a check cause, an evaluation outcome and a
loss record alike, so it SHALL be defined in the layer-SV leaf
`filament-semantic-value` (ADR-011 §6.1), in its `location` module.
`InputRefusal`, the refusal argument admission makes before S6a, SHALL be
defined in `filament-semantic-value`'s `call` module, naming its catalog code as
a string and its closed cause tag. `value::expression` SHALL map it to the
catalog `Code` enum (`input_refusal_code`) beside `CheckedPackage::call`'s and
`CheckedPackage::evaluate`'s admission step. `check` SHALL NOT define
`InputRefusal`, `Location` or `Origin`; `value::expression` SHALL NOT define
any check-cause type, `InputRefusal`, `Location` or `Origin`.

### `check`'s import rule: modules by layer

`check`'s shipped imports SHALL resolve only into the modules this section
permits. The rule names modules, never items: any item of a permitted
module may be imported. The permitted list is closed, so an import into a
module not on it fails even when the module is not on the forbidden list.

`check` MAY import:

- K: `filament_exact`.
- SV: `filament_semantic_value` (the shared leaf ADR-011 §6.1 places between
  K and layer 3: `semantic_node`'s refusal vocabulary, `stop`, `quantity`,
  `unit`'s and `enumeration`'s runtime halves, `declaration` (the
  declared-type registry, `TypeEnvironment` and `ObjectTypeDeclaration`)
  and `containment`).
- F: `fsl_foundation`.
- Layer 2: `fsl_forms`, the `fsl-forms` crate (ADR-011 §6.1's layer-2 row;
  ADR-041's crate graph places it below `fsl-semantics-value`).
- Layer 3 before `check` core, per ADR-011 §6.1's order `semantic_value <
  model < library < check core`:
  - the `value` submodules ADR-011 §6.2 maps to 3 `semantic_value`:
    `value::definition`, `value::enumeration` and `value::unit` (their
    compile-side halves), `value::semantic_node`,
    `value::environment_stage` (the type environment's stage-limit
    mapping), `value::member` (ADR-013 O-06's structured member
    identity, which FR-093's lowered operation members name), and the
    rank-0 identity and limit vocabulary
    [ADR-041](../decisions/ADR-041-split-fsl-semantics-into-ranked-crates.md)
    moved down from `check` into `fsl-semantics-value`: `value::identity`
    (the node identity types), `value::node_path` (the one definition of
    each form's node path) and `value::limits` (the unlimited scalar-limit
    constant);
  - `value::layer` (FR-110's header-selectable layers) and
    `value::nominal_payload` (FR-322's nominal declaration payloads), which
    are in `fsl-semantics-value`, ADR-041's rank 0 (`value` without
    `model_query`);
  - `model` (including `model::object_environment`, formerly
    `value::reference`, X-6a, and `model::operation`, the FR-103
    operation table, and `model::model_query`, formerly `value::model_query`,
    which ADR-041 moves to rank-1 `fsl-semantics-model`);
  - `library`.
- Layer 3 `check` core itself: `check` and its descendants, `family`
  (`FamilyContract` and `FamilyOutcome`, the family checker trait and
  outcome type ADR-011 §6.1 lists in `check` core; ADR-012 §2 defines the
  contract), and `source` (`source.rs`, the checked source identities and
  region metadata, which ADR-041 places with `check` and `family` in rank-3
  `fsl-semantics-check`).
- The crate-private `fault` module (`fsl-semantics/src/fault.rs`), a leaf below
  `check` and `model`: it builds fault identities and generic stage failures
  from foundation and SV types only
  ([FR-059](FR-059-check-backend-dependency-direction.md)-AC-17). The scan
  reads `fault.rs` together with `check/`, so `fault`'s own imports are held to
  this same list.
- There is no `value` K-copy module: every §6.2 kernel-row type and
  operation `check` needs is reached through `filament_exact`.

`check` MUST NOT import any later layer:

- layer 4: `package` (the crate `fsl-package`);
- layer 5: `value::expression`;
- R: `route`;
- layer 6: `replay`;
- `lowering`.

A `value` submodule this section does not name is unlisted, and an import into it fails. Adding it needs a layer placement below
`model` (ADR-011 §6.1's `semantic_value`, or ADR-041's rank 0) and an edit to this
list.

**Scope: shipped code.** The rule covers every `use` line and every
`crate::`-rooted path outside `#[cfg(test)]` items under `fsl-semantics/src/check/`. A
fully-qualified inline path is covered as well as a `use` line, because an
inline path into a later layer is the same edge. This includes a `use`
inside a function body, a path written inside a macro invocation's
arguments, and a later path through a module a `use` binds (`use
crate::value;` followed by `value::Presence`). A `use` that binds a module
by name (`use crate::library;`) is classified on that module. A
`super::` or `self::` path is resolved relative to its file before it is
classified. The rule
classifies this crate's own modules and the workspace crates `filament_exact`,
`filament_semantic_value`, `fsl_foundation` and `fsl_forms`; `std` and third-party crates (`serde_json`,
`ix_trace_rs`) are governed by the Cargo manifest, not by this rule. Test code is excluded
because the Cargo dependency graph that replaces this gate governs shipped
code only; the S3-to-S4 handoff is tested in `fsl-package`, which links a
`CheckedPackage` from a checked graph. FR-068-AC-3's `value::expression` prohibition
is separate and still covers test code.

**Every `value` import names its submodule.** `check` SHALL write each
`value` import as `crate::value::<submodule>::Name`, never through `value`'s
flat aggregate `crate::value::Name`. This requirement is kept because it
still guards something. `value/mod.rs` is not one module in one layer: it
re-exports `semantic_value` items, `check` items and layer-5
`value::expression` items alike. A flat import names no layer, so the rule
cannot be applied to it without resolving the aggregate. The qualified form
makes each import's module readable from its own line.

### Out of scope: M-2's items stay in `model`, unmoved (RETIRED — closed by FR-074)

**Retired by FR-074 (ADR-011 §7.3 M-2, 2026-09-21).** This section
described *this requirement's own* scope boundary while M-2 was still future
work: `model::checked_dispatch` and
`model::conformance::check_field_refinement_obligation` are ADR-011 §6.2's
M-2 items, and this requirement (FR-068/M-5) SHALL NOT move, copy, or
duplicate either one into `check` ahead of M-2. That boundary held for the
duration of this requirement's own implementation and is not amended
retroactively — FR-068 itself did not move either item. FR-074 is the
requirement that moves them, in the corrected order (M-5 before M-2) this
section already described; after FR-074's implementation, both items are
defined in `check`, not `model`, and `model` itself sits below `check` in
ADR-011 §6.1's layer order. This section's assertion that both "SHALL remain
defined in `model`, unchanged" is therefore false by design from FR-074
onward and is retired, not silently left standing: see FR-074 for the
requirement that supersedes it, and FR-068-AC-7 (retired the same way,
immediately below) for the corresponding acceptance criterion.

### The interim `model` → `check` edge (`checked_dispatch.rs`, `conformance.rs`)

The owner ruling on QSL-139 verified only the *outbound* direction — what
the moved code imports — and confirmed no dependency on `semantic_value`.
It did not check the *inbound* direction: who imports the code this
requirement moves. Two files in `model` do, today, through `crate::value`:

- `model/checked_dispatch.rs:109-112` imports `DispatchCandidate`,
  `DispatchOperation`, `DispatchTable` and `PackageDeclarations` — all four
  relocated to `check` by this requirement.
- `model/conformance.rs:89-92` imports `established_field_fact`,
  `Connective`, `Established`, `Location`, `Node`, `NodeKind`,
  `OrderedKind`, `Origin` and `ProvedInterval` — all nine relocated to
  `check` by this requirement.

Before this move, this dependency existed inside `value::expression`, a
module not yet cleanly assigned to one §6.1 layer, so it was not a legible,
checkable layer violation. After this move, with `check` cleanly at layer 3,
the identical dependency becomes a `model` → `check` edge, and §6.1's
intra-layer-3 order (`semantic_value < model < library < check core`) makes
it a reverse edge: later-depends-on-earlier runs the wrong way here, unlike
the `check` → `enumeration`/`quantity` edge. This requirement's own
move is what makes the edge concrete and testable, even though the
underlying symbol reliance predates it. M-2 closes it: once
`model::checked_dispatch` and
`model::conformance::check_field_refinement_obligation` move into `check`
itself, the dependency becomes intra-`check`, not a cross-layer edge at all.

Until M-2 lands, this requirement declares the edge explicitly rather than
letting the move create it unnoticed: `model/checked_dispatch.rs` and
`model/conformance.rs` SHALL import exactly the thirteen names above,
directly from `crate::check` (not through `crate::value`'s aggregate
re-export — see Outputs and FR-068-CON-5, since routing them through
`value`'s continued aggregation, the pattern FR-068-CON-4 otherwise permits,
would make this specific edge invisible to a textual scan of `model`'s own
`use` lines while it stayed real at resolution). No other symbol either
file imports is affected: `checked_dispatch.rs`'s `BinaryOperator`,
`DeclaredClauseKind`, `Expression`, `FieldInitializer`, `FunctionDeclaration`,
`NodeKey` and `ValueType`, and `conformance.rs`'s `OrderingOperator`,
`Value` and `ValueType`, are untouched by this move and SHALL remain
imported exactly as they are today. No third file under `model` SHALL gain a
new `check` import as part of this requirement: the resolved import graph
(not a textual scan alone, since `crate::value`'s continued aggregation
could otherwise mask a new edge the same way it would have masked this one)
SHALL show `model` → `check` bounded to exactly these two files and these
exact thirteen names.

### The K-designated `outcome.rs` edge: path update only, not a fix

**`src/value/outcome.rs` no longer exists (it has been deleted); this
section describes a since-completed step, not a live edge.** At the time
this requirement was implemented, `src/value/outcome.rs` — a `value` kernel
submodule the module table assigned to K (`filament-exact`) — imported
`WrongSnapshotCause` from `super::expression`. ADR-011 §6.1 named this exact
edge (`value/outcome.rs:10,13`) among those "X-1 must cut" so that K stays a
leaf; X-1 was reported landed while this one edge remained present on disk
(see Open Questions). This requirement relocated `WrongSnapshotCause`'s
defining module from `value::expression` to `check`; `value::outcome.rs`'s
import was updated to name the new module (`crate::check::WrongSnapshotCause`)
so the crate kept compiling, and this requirement made no other change to
`value::outcome.rs`, per its original SHALL NOT. The K→3 direction of the edge was later cut
outright, by deleting `value::outcome.rs` and repointing every caller onto `filament_exact::{Outcome, Refusal, Undefined}`
directly — the removal FR-068 itself was scoped not to attempt (see
FR-068-AC-8, retired).

## Constraints

| ID | Constraint | Type | Validation |
| --- | --- | --- | --- |
| FR-068-CON-1 | This requirement's implementation moves `check.rs`, `facts.rs`, `ir.rs`, `termination.rs`, `refusal.rs`'s check-cause content, and `value::expression::mod.rs`'s checking methods and checked-output types into a new `check` module in the same change that removes them from `value::expression`; no change under this requirement leaves a moved item defined in both modules at once, and no change leaves `value::expression` still declaring `mod check;`, `mod facts;`, `mod ir;` or `mod termination;`. | Process | Test (TC-170) |
| FR-068-CON-2 | This requirement's scope is exactly ADR-011 §7.3 M-5: the checking/evaluation split of `value::expression`. It does not implement M-2 (moving `model::checked_dispatch` or `model::conformance::check_field_refinement_obligation` into `check`, or relabeling `enumeration`/`quantity`/`text`/siblings as `semantic_value`), M-4 (the S4 v2 emitter in `package`), or M-2c (relocating the `value` K copies and `semantic_value` modules `check` imports from). A change under this requirement that performs any of these adjacent moves exceeds this requirement's scope even where the ADR eventually requires them. **Scoping note (FR-074, ADR-011 §7.3 M-2, 2026-09-21): this constraint bound FR-068's *own* implementation only, not the ecosystem's ability to do M-2 later under its own requirement.** FR-074 has since implemented M-2 (moving both named items into `check`); this constraint's "does not implement M-2" clause remains an accurate historical statement about FR-068's own change, and was never a prohibition on a later, separately-specified requirement doing that work. | Design | Inspection |
| FR-068-CON-3 | Each moved item is defined exactly once. `check` defines `CheckCause`, `SemanticCheckRefusal`, `Obligation`, `MeasureObligation`, `CheckingStage`, `CheckingLimitKind`, `DispatchFunctionRole`, `InvalidDispatchDeclaration`, `ProvedInterval`, `CheckedGraph`, `CheckedExpression`, `CheckedFunction`, `PackageDeclarations`, `DispatchOperation` and `EnumBinding`. The layer-SV leaf `filament-semantic-value`, in its own repository `agent-ix/filament-semantic-value` so that FSL defines none of these, defines `Location` and `Origin` (`location`), `WrongSnapshotCause` (`call`), and `CheckingLimits`, `DEFAULT_CHECKING_NODES`, `DEFAULT_CHECKING_INPUT_BYTES`, `DEFAULT_CHECKING_WORK_BUDGET` and `CheckMode` (`checking`). No variant or field of any of them differs from its pre-move definition. The only visibility changes are a constructor private to `check` where this requirement's Behavior section requires one, and `Location::child`, which is public so `check` calls it across the crate boundary. | Design | Test (TC-170) |
| FR-068-CON-4 | `value::mod.rs` (and any other re-exporter **other than `model/checked_dispatch.rs` and `model/conformance.rs`, which FR-068-CON-5 governs instead**) may resolve `crate::value::{CheckCause, SemanticCheckRefusal, ...}` by re-exporting from `crate::check` (for the check-cause types) or from `crate::value::expression` (for `Evaluation`, `CallFailure` and `input_refusal_code`). `InputRefusal`, `LocatedLoss` and `ValueLoss` are re-exported by neither: callers name them at `filament_semantic_value::call` and `filament_semantic_value::loss`. This is `value`'s own aggregation path, the same pattern FR-067's `forms` move follows, and is not a compatibility shim: no old defining location (`value::expression::refusal`, `value::expression::check`) remains reachable. | Design | Test (TC-173) |
| FR-068-CON-5 | **RETIRED by FR-074 (ADR-011 §7.3 M-2, 2026-09-21).** `model/checked_dispatch.rs` and `model/conformance.rs` import their thirteen relocated names (see Behavior, "The interim `model` → `check` edge") directly from `crate::check`, never through `crate::value`'s aggregate re-export, so the interim `model` → `check` edge stays visible to a textual scan of `model`'s own `use` lines. This is the one place FR-068-CON-4's aggregation-continues allowance does NOT apply, precisely because applying it here would hide a genuinely forbidden-until-M-2 reverse edge behind `value`'s indirection. This constraint described the interim edge's own shape while it existed; FR-074 closed the edge by moving both files' relocated code into `check` itself, so there is no longer a `model/checked_dispatch.rs` or a `model/conformance.rs` importing from `crate::check` at all (FR-074-AC-3: the edge is bounded to zero files and zero names, not thirteen). This constraint is false by design from FR-074 onward and is retired, not amended: see FR-074-AC-3 and TC-262, its closer. | Design | Test (TC-176), superseded by TC-262 |

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-068-AC-1 | After this requirement's implementation, `check.rs`, `facts.rs`, `ir.rs` and `termination.rs` are defined exactly once, under `check`, and `value::expression` no longer declares `mod check;`, `mod facts;`, `mod ir;` or `mod termination;`. A module-tree scan of the compiled crate confirms both halves: presence under `check`, and absence of the four module declarations under `value::expression`. This criterion fails on a copy that adds the four modules under `check` while leaving `value::expression`'s original `mod` declarations in place, not only on their outright absence from the tree. | Test (TC-170) |
| FR-068-AC-2 | `CheckedPackage`, `CheckedExpression` and `CheckedFunction` are defined exactly once, in `check`, and at their `check`-module definition site none of their fields, and neither struct's constructor, carries any visibility qualifier — not `pub`, not `pub(crate)`, not `pub(super)` or `pub(in path)`; the only `pub` surface these three types expose is `check`'s own named accessor methods. This criterion is verified by Inspection, not by a compiled negative test: `compile_fail` is a doctest-only attribute in this crate (every existing `compile_fail` site — `src/package.rs:188`, `fsl-package-read/src/checked_views/mapping.rs:125` and the rest — is a doctest), there is no `trybuild`/`compiletest` dependency to run a compile_fail check from inside the crate instead, and a doctest links the crate externally — the same external vantage `tests/` has, from which these three types' fields are already unconstructible today (module-private, not even `pub(crate)`, at `value/expression/mod.rs:58-79` on the pre-move baseline) for a reason unrelated to this move; a doctest-based before/after comparison would therefore pass identically pre- and post-move and could not demonstrate the flip a Rust-internal (descendant-to-sibling) visibility change produces. A direct visibility scan of the three types' declarations, together with confirming `value::expression`'s `CheckedPackage::call`, `CheckedPackage::evaluate` and the argument-admission logic reach these types' state only through `check`'s named accessor methods — never through a re-exported field or a module-path trick — is this criterion's actual verification method. **Amended by FR-087 (owner ruling on QSL-158, 2026-09-21): `CheckedPackage` is relocated out of `check` into layer-4 `package`** (ADR-013 T-1; FR-087-AC-1 restates this criterion's privacy claim for `CheckedPackage` at its new site). This criterion continues to hold, and is not superseded, for `CheckedExpression` and `CheckedFunction`, which stay in `check` unchanged; it no longer applies to `CheckedPackage`, which this requirement's own text placed here as a real disagreement with ADR-011 §4 that the ruling resolved in §4/T-1's favor once `CheckedGraph` (`check`'s own S3 output, absent when this requirement was implemented) existed for `check` to return instead (see FR-087 Description, item 2). | Inspection (TC-171); superseded in part by FR-087-AC-1 for `CheckedPackage` |
| FR-068-AC-3 | The compiled crate's real `use` lines — not a table in the ADR or a prose claim — show that no module under `check` imports anything at all from `value::expression`, and that `check` and the pre-existing `checking` module (`src/checking.rs` and `src/checking/`) remain two distinct modules with no content moved between them. A source scan of every `use` statement in every file under `fsl-semantics/src/check/`, resolved at the post-macro-expansion level, fails this criterion if any import resolves into any part of `value::expression` — `Machine`, `Callable`, `Evaluation`, `InputRefusal`, `LocatedLoss` and `ValueLoss` are illustrative examples of such an import, not an exhaustive deny-list to match textually against — or if `src/checking.rs` or any file under `src/checking/` gained, lost, or changed content as part of this change. `CheckMode` is not one of these examples: it is defined in the layer-SV leaf `filament-semantic-value` (`checking`, see Outputs and FR-068-CON-3), and `check` imports it from there. **Amended (X-7).** `value::expression` and `checking` are modules of the root crate `filament-spec-language`, which depends on `fsl-semantics`, where `check` is. Cargo refuses a normal or build dependency from `fsl-semantics` back to the root crate as a cycle, and the policy-backed `layering::semantics_cannot_depend_on_the_root_crate_even_for_tests` regression in `tools/arch-lint/tests/it/layering.rs` refuses a dev-dependency, which Cargo would accept. Together they enforce this criterion's import half: no file under `fsl-semantics/src/check/` can import either module, so the source scan described above could never fire and is deleted. The `src/checking/` unchanged-content half was a one-time check on the M-5 diff and is historical. | Test (TC-172, TC-390) |
| FR-068-AC-4 | `check` defines the nine check-cause types (`CheckCause`, `SemanticCheckRefusal`, `Obligation`, `MeasureObligation`, `CheckingStage`, `CheckingLimitKind`, `DispatchFunctionRole`, `InvalidDispatchDeclaration`, `ProvedInterval`). The layer-SV leaf `filament-semantic-value` defines the expression location `Location` and `Origin` (`location`), the runtime snapshot cause `WrongSnapshotCause` (`call`), the call-admission refusal `InputRefusal` with its catalog code string and cause tag (`call`), and the loss records `ValueLoss` and `LocatedLoss` (`loss`). `value::expression` maps `InputRefusal` to the catalog `Code` (`input_refusal_code`) beside `CheckedPackage::call`'s and `CheckedPackage::evaluate`'s admission code. A type-definition scan over every scanned source tree confirms each name is defined exactly once, in its owning module. It fails if a check-cause type is left in `value::expression`, if any `filament-semantic-value` name is defined anywhere else, or if any name is defined twice. | Test (TC-173) |
| FR-068-AC-5 | Given a domain package with at least one pair of functions that differ from each other in parameter count, slot count and dispatch-table membership, whose functions and dispatch tables `PackageDeclarations::check` (now in `check`) admits without refusal, calling each function's `CheckedPackage::call` (still in `value::expression`) with valid arguments through an unchanged object environment and caller bounds produces the same `Evaluation` result — including the correct function's own `slots` count reflected in the result — the pre-move code produced for the identical inputs; given a package `PackageDeclarations::check` refuses, the same `SemanticCheckRefusal` set is produced before and after the move. The discriminating fixture (two functions differing in shape, not one) is required because this criterion's own named wrong implementation — an accessor returning a different function's `slots` — is unobservable with only one function or with functions of identical shape; a before/after regression test run against such a fixture, comparing results field for field, fails on a split whose module-shape criteria (AC-1 through AC-4) pass but whose accessor plumbing silently swapped which function's `slots`, `body`, or dispatch table feeds `call`, `evaluate` or argument validation. | Test (TC-174) |
| FR-068-AC-6 | Every shipped (non-`#[cfg(test)]`) import under `fsl-semantics/src/check/` and in the crate-private `fsl-semantics/src/fault.rs` into this crate's own modules or the workspace crates `filament_exact`, `filament_semantic_value`, `fsl_foundation` and `fsl_forms`, whether a `use` line or a `crate::`-rooted inline path, resolves into a module `check` MAY import (Behavior, "`check`'s import rule: modules by layer"): `filament_exact`; `filament_semantic_value`; `fsl_foundation`; `fsl_forms`; `check`, `family`, `source` and `fault`; `model` (with `model::model_query`, formerly `value::model_query`); `library`; the §6.2 `semantic_value` modules `value::definition`, `value::enumeration`, `value::unit`, `value::semantic_node`, `value::environment_stage` and `value::member`, and ADR-041's rank-0 `value::identity`, `value::node_path`, `value::limits`, `value::layer` and `value::nominal_payload`. There is no `value` K-copy module; `check` reaches every kernel item through `filament_exact`. The bound is per module: any item of a permitted module may be imported. Every `value` import names its submodule (`crate::value::<submodule>::Name`), never `value`'s flat aggregate. No shipped import resolves into layer-4 `package` (the crate `fsl-package`), the root crate's SEAM-1 `package`, `value::expression`, `route`, `replay` or `lowering`: each is in a crate that depends on `fsl-semantics` (ADR-011 §7.3 X-6, X-7), so Cargo's dependency graph refuses the import. A scan of `fsl-semantics/src/check/` and `fsl-semantics/src/fault.rs` checks the order inside `fsl-semantics`, which Cargo does not see: it fails, naming file, line and resolved module, if a shipped import resolves into a module of `fsl-semantics` outside the permitted list or through `value`'s flat aggregate. It classifies a path rooted at `fsl_semantics` the same as a `crate::` path. **Amended by the layer-rule ruling (2026-09-22)**; the reasons are in Description, "Amendment (layer-rule ruling, 2026-09-22)". | Test (TC-175) |
| FR-068-AC-7 | **RETIRED by FR-074 (ADR-011 §7.3 M-2, 2026-09-21).** After this requirement's implementation, `model::checked_dispatch` and `model::conformance::check_field_refinement_obligation` remain defined in `model`, unchanged, and are absent from `check`. A type/function-definition scan over `check` confirms neither symbol appears there; this criterion fails on an implementation that moves either one into `check` ahead of M-2, even if every other criterion in this requirement passes. This criterion asserted FR-068's own scope boundary (M-5 before M-2). FR-074 is M-2: both symbols are now defined in `check` and absent from `model`, the exact inverse of what this criterion required. This criterion is false by design from FR-074 onward and is retired, not amended: see FR-074-AC-1/FR-074-AC-2 and TC-261, its closer. | Test (TC-175), superseded by TC-261 |
| FR-068-AC-8 | **RETIRED (2026-09-23): `value/outcome.rs` is deleted.** `value::outcome.rs`'s import of `WrongSnapshotCause` resolves to `crate::check::WrongSnapshotCause` after this requirement's implementation, and the crate compiles with this one import path updated and no other change to `value::outcome.rs`. This criterion was satisfied by the path update alone; it did not require, and a correct implementation did not attempt, removing the K→3 direction of this edge (ADR-011 §6.1's X-1 obligation). `value/outcome.rs` no longer exists: the module is deleted and every caller repointed onto `filament_exact::{Outcome, Refusal, Undefined}` directly (TC-390), so the file and the one import path this criterion named are both gone, not relocated. The criterion's claim was true when made and is now permanently unfalsifiable rather than false; it is retired, not amended, since there is no successor file or edge for it to describe. | Test (TC-173), retired |
| FR-068-AC-9 | **RETIRED by FR-074 (ADR-011 §7.3 M-2, 2026-09-21).** The resolved import graph shows `model` → `check` bounded to exactly two files and exactly thirteen names: `model/checked_dispatch.rs` importing `DispatchCandidate`, `DispatchOperation`, `DispatchTable`, `PackageDeclarations` directly from `crate::check`, and `model/conformance.rs` importing `established_field_fact`, `Connective`, `Established`, `Location`, `Node`, `NodeKind`, `OrderedKind`, `Origin`, `ProvedInterval` directly from `crate::check` — neither file routed through `crate::value`'s aggregate re-export for these thirteen names. This criterion fails if a third `model` file gains a `check` import, if either named file's import list grows beyond its own name count (`checked_dispatch.rs`: four; `conformance.rs`: nine), or if either file reaches these names indirectly through `crate::value` instead of directly, since the indirect form would satisfy a textual `use`-line scan of `model` while hiding the edge from it — this criterion requires the resolved-level check to also hold, not only the textual one. FR-074 closed the edge this criterion bounded: `model/checked_dispatch.rs` and `model/conformance.rs` no longer exist as import sites for `crate::check` at all (the code that needed the import moved to `check` itself), so the resolved `model` → `check` edge is now bounded to zero files and zero names, not two and thirteen. This criterion is false by design from FR-074 onward and is retired, not amended: see FR-074-AC-3 and TC-262, its closer. | Test (TC-176), superseded by TC-262 |
| FR-068-AC-10 | **RETIRED (ADR-011 §7.2, lead ruling R3 2026-09-23): the change removes `value::expression`'s `pub use crate::check::CheckedExpression;`.** `value::expression`'s own re-export of the relocated checked-output types is exactly `pub use crate::check::{CheckedPackage, CheckedExpression};` — a closed, two-name list naming `check` by its crate-absolute path (since `check` is a top-level sibling of `value`, not a name in scope by a bare `check::` path from inside `value::expression`), never a glob (`pub use crate::check::*;`) and never a third name. A source scan of `value::expression`'s `pub use crate::check::{...}` line fails this criterion if it names anything other than exactly `CheckedPackage` and `CheckedExpression`, if it is a glob import, or if it does not use the `crate::check` path. **Amended by FR-087 (owner ruling on QSL-158, 2026-09-21): the two-name re-export splits into two single-name re-exports from two different crate-absolute paths, because `CheckedPackage` no longer lives in `check`.** After FR-087, `value::expression` names `CheckedExpression` through `pub use crate::check::{CheckedExpression};` (this criterion, narrowed to one name) and `CheckedPackage` through `pub use crate::checked_package::CheckedPackage;` (layer-4 `package`'s interim module until X-7, ADR-011 §6.2; a new re-export, FR-087-AC-9's own closed-list assertion, not a third name added to this criterion's `crate::check` line). This criterion no longer governs `CheckedPackage`'s re-export path. `check` is in the `fsl-semantics` crate, and ADR-011 §7.2 ("The root crate re-exports no moved item") and the X-6 extraction's own acceptance criteria forbid the root crate re-exporting it; they are the later and more specific rules. `value::expression` now imports `CheckedExpression` from `crate::check` without re-exporting it, and every caller names it at `check::CheckedExpression`, its one public path. This criterion existed so callers could name the type; the direct path still does that. It is retired, not amended, because the re-export line it describes no longer exists. FR-087-AC-9's `CheckedPackage` re-export was not affected; it was later removed for the same reason. | Test (TC-172), retired |

## Dependencies

- [ADR-011](../decisions/ADR-011-stage-dag-and-dependency-architecture.md)
  §4 (the private-constructor/public-accessor mechanism this requirement
  applies to `CheckedPackage`/`CheckedExpression`/`CheckedFunction`; §4's own
  text names a different owning layer for this pattern than this requirement
  does — see Behavior — and that contradiction is recorded, not amended,
  here), §6.1 (the layer-3/layer-5 allow-list and the intra-layer-3 order
  `semantic_value < model < library < check core < family checkers` that
  makes `check` → `semantic_value`/`model`/`library` edges legal and the
  interim `model` → `check` edge a reverse edge), §6.2 (the module-table
  rows for `value::expression::check`, `facts`, `ir`, `termination`,
  `refusal`, `evaluate`, and the `outcome.rs` K-edge X-1 must cut), §7.3 M-5
  (this requirement's ADR row).
- [FR-067](FR-067-add-s2-forms-and-retire-seam-5.md) is this requirement's
  direct predecessor in the corrected order (X-1 → M-3a → M-5 → M-2) and the
  precedent this requirement follows for "a re-export naming a new source
  module is not a second definition" (applied here in
  FR-068-CON-4).
- [US-009](../usecase/US-009-trust-a-single-check-authority-unreachable-from-evaluation.md).
- Linear QSL-139, owner ruling 2026-09-20 (order correction, import-level
  verification of no `semantic_value` dependency, the M-2c interim-edge
  disposition, and "do not amend ADR-011 from this ticket" — PR #271 owns
  that amendment).

## Open Questions

- **Resolved (2026-09-23): `value::outcome.rs` is deleted, so
  the edge this question asked about no longer exists to be open or closed.**
  The module was removed entirely and every caller repointed onto
  `filament_exact::{Outcome, Refusal, Undefined}` directly, which cuts the
  edge's direction, not only its path — the question below, preserved for
  its reasoning, is answered: the X-1 successor's scope did cover this line.
- **The `value::outcome.rs` → `WrongSnapshotCause` edge is still live on
  disk, despite X-1 being reported landed.** ADR-011 §6.1 lists this exact
  edge (`value/outcome.rs:10,13`) among those X-1 "must cut" so K stays a
  leaf, and frames its removal as "`WrongSnapshotCause` leaves `Refusal`."
  The ruling on QSL-139 reports X-1 as one of M-5's two landed prerequisites,
  but the edge itself — the K-designated module importing a non-kernel,
  layer-3/5 type — is unchanged in the baseline this requirement starts
  from. This requirement's own Behavior section ("The K-designated
  `outcome.rs` edge") resolves the narrow question the move forces (update
  the import path so the crate compiles) without resolving the wider one:
  whether removing the edge's *direction* is still open work X-1 left
  behind, or whether the ADR's "X-1 must cut" language is already stale here
  in a way ADR-011 itself does not record. **The X-1 successor is this edge's
  direction-removal owner** (ADR-011 §7.3's X-1 row names a
  successor to "the rest" of X-1's deferred cuts); this requirement does not
  decide whether that successor's scope already covers this specific line or needs
  amending to. A change that also cuts this edge's direction, rather than
  only its path, would go beyond what FR-068-AC-8 requires and should be
  confirmed against that successor's actual scope first, not folded into this
  requirement silently.
