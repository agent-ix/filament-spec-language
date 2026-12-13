# Semantic-family migration recipe

FR-066 (QSL#214). This document is the checked-in procedure a later ticket
follows to migrate one more semantic family (`StateModel`, `SumCase`,
`TemporalTrace`, `ProtocolClause`, `Relation`, or one of `Value`'s remaining
forms) onto the checked-family contract that
[FR-062](../spec/functional/FR-062-implement-checked-family-contract.md)
defines. It names no new runtime type, trait or module of its own: the
contract those steps apply is FR-062's, and the deletion timing they follow
is [ADR-011](../spec/decisions/ADR-011-stage-dag-and-dependency-architecture.md)
§7.3's. It cites
[FR-065](../spec/functional/FR-065-migrate-function-application-to-checked-family.md)
(function declaration and application) as its worked example, because that
is the one family this ticket (#214) itself migrated.

## Required tests

[ADR-012](../spec/decisions/ADR-012-semantic-family-extension-contracts.md)
§3's "Tests" row names five categories every family migration needs. A
review checklist that omits any one of these does not satisfy FR-066-AC-1.

1. **Clause-level unit tests.** One test per clause or form the family
   parses, checking that clause in isolation against its own typing and
   validation rules -- not only as part of a larger fixture that happens to
   exercise it.
2. **Builder-ordering tests**, where the family's construct has
   independently meaningful clauses (ADR-012 §4.1): a test that submits the
   construct's clauses out of order and asserts the builder's typed
   clause-order refusal, and a test that submits them in order and asserts
   admission.
3. **The family's seam-probe coverage** (FR-063, ADR-012 §5.1): the
   family's own closed enums and `match` sites that ADR-012 §5.1 lists for
   S1-S4 carry a probe variant behind the `seam_probe` cfg, and the
   checked-in seam-function list (`xtask/src/seam_probe.rs`) names every one
   of them.
4. **Wire-totality tests** for the family's checked-node and `Cause` enums:
   a test that every real variant of the checked-node enum has an arm in
   the v2 emitter, and that every real variant of the family's `Cause` enum
   has a catalog code in `catalog_code()`, with no `_` arm making either
   `match` vacuously exhaustive.
5. **One backend-absence corpus case per capability kind** the family's
   claim forms request (ADR-012 §7.3): a fixture that requests a capability
   kind with no backend registered for it, asserting the typed
   backend-absence outcome rather than a panic or a silent no-op.

## Required conversions

FR-066-AC-2's three categories, per family:

1. **The v2 emitter**: the family's checked-node variant's conversion into
   `filament.checked-package/v2` bytes (ADR-013 O-17).
2. **The evaluator.** A family whose declarations S6a calls or selects
   implements the `evaluate` hook (`ReferenceEvaluation`). The hook converts
   a checked node plus its typing-context `Env` into the family's `Observed`
   outcome, or into the family's `Refused` reason. In the same change, reach
   it from S6a:
   - add the family's `S6aFamilyKind` variant to the `s6a_family_kinds!`
     list in `fsl-eval/src/value/expression/s6a/mod.rs`, which also puts it
     in `S6aFamilyKind::ALL`;
   - add its `S6aFamilyKind::family` arm;
   - add its `evaluate_declaration` arm in
     `fsl-eval/src/value/expression/mod.rs`;
   - add its arm in TC-385's `s6a_family_name` match.

   Two families have no evaluator hook. `Relation` has none because S6a's
   input type has no `Relation` variant (ADR-012 §2, FR-090-AC-4). `SumCase`
   has none because its `case` and construction nodes evaluate inside the
   enclosing declaration's evaluation. Its evaluator conversion is one
   `Machine::apply` arm per checked-node variant, each making one call into
   `value::expression::sum_case` (ADR-012 §16.6).
3. **Requirement derivation**: the family's pure `requirements()` function
   from a checked node to one `Self::Claim` per claim site it carries, and
   none for a form with no FR-057 kind (FR-062-AC-4);
   see this document's own note below.

For a family whose forms cross into IR, RT or CG (`StateModel`, `SumCase`,
`TemporalTrace`, `ProtocolClause`, `Relation` all do, per ADR-012 §8's stage
table), the wire and IR-side conversions belong to those repositories' own
tickets, not to the FSL migration ticket: ADR-012 §14.1 names
`agent-ix/filament-contract-ir#141` (IR tag/form enums at v2 intake) and
`agent-ix/filament-contract-codegen#86` (CG enum matches) as the owners of
that side, and an RT ticket the RT owner opens separately.

**A note on `requirements()`.** A function declaration carries no clause
of its own, but each scalar operation application in its body is a
`value-validity` claim (FR-057's claim-form table, FR-062 "Requirement
records of a value function"). `ValueFunctionFamily::requirements()`
returns one `ValueClaim` per such application, whose extent `check`
classified with each domain keyed by binder; S3 keys each claim by the
occurrence at its site and names each binder's parameter node
(`fsl-semantics-check/src/check/claims.rs`). A family whose forms carry no
FR-057 kind returns no claim.

## Removal condition

[ADR-011](../spec/decisions/ADR-011-stage-dag-and-dependency-architecture.md)
§7.3's M-6e, in its own terms: **the family's old composed-checker path
(SEAM-2, `src/checking/composed/`) is deleted in the same pull request that
lands that family's S3 family checker and S4 emission.** Each migrated form
has exactly one S3 checker, the family's own check code (FR-065-CON-2 states
this for function declaration and application; every later migration
follows the same rule).

The rule is verified by behaviour, never by a symbol-absence, file-location
or code-shape test (testing-policy ruling, Peter, 2026-09-22): a migrated
form's own family check gives the same verdict from every entry point that
reaches it, nested forms are checked under that entry point's clause kind
(FR-065's Behavior section), and the family's tests assert what that verdict
admits and refuses.
FR-065-AC-4 and FR-065-AC-5 are the worked example. A dispatch arm that
calls the family's check holds no logic of its own (ADR-012 §4.3); that is
a design constraint verified by inspection (FR-065-CON-3).

Per [ADR-012](../spec/decisions/ADR-012-semantic-family-extension-contracts.md)
§14.1, at least one implementing ticket for each remaining family:

| Family | Implementing ticket(s) |
| --- | --- |
| `StateModel` | #120, #121, #164 (via #220) |
| `SumCase` | #187 (via #221) |
| `TemporalTrace` | #188, #189 (via #222), including the FR-300 mapping |
| `ProtocolClause` | #218 (via #223) |
| `Relation` | #191, #192, #198 (via #223) |
| Remaining `Value` forms (literals, operators, `let`, `if`, records, collections) | #120, #164, #170, #175; the last family ticket overall deletes the remainder of the composed checker (ADR-011 §7.3 M-6e) |

## Worked example: function declaration and application (#214/FR-065)

This ticket's own migration is the concrete instance of every category
above.

**Required tests, as delivered:**
- Clause-level unit: `fsl-eval/src/value/expression/family.rs`'s
  `family_contract_tests::value_function_family_checks_through_the_contract`,
  and `fsl-semantics-check/src/check/family.rs`'s
  `checking_tests::two_contexts_from_the_same_declarations_check_identically`.
- Builder-ordering: not applicable to this family -- a function declaration
  has no independently meaningful clause sequence (ADR-012 §4.1's test);
  this is recorded rather than silently skipped.
- Seam-probe: `xtask/src/seam_probe.rs`'s checked-in `checked_in_locations()`
  names `FamilyKind::catalog_code_prefix` (`fsl-semantics-check/src/family/mod.rs`)
  as this migration's surviving S1 seam, demonstrated by a real failing
  build under `RUSTFLAGS=--cfg seam_probe` (FR-063). This migration's first
  implementation pass added a second S1 location, a `stage_hooks`
  stage-participation table in the same file; review found it had no real
  (non-test) reader -- its only callers were three `assert_eq!` sites
  passing a literal, compile-time-known pair into the same hand-written
  `match` and asserting the result equalled the value that arm already
  returns -- and it was deleted along with those callers (PR #262 review,
  finding F7; FR-063's own "Correction to merged spec" note), not kept
  checked-in to pad this list.
- Wire-totality: `fsl-package/src/emit/tests.rs`'s
  `a_function_identity_survives_emission_and_the_i2_read` asserts the real
  `fsl_package::emit`/I2 round trip recovers the minted identity, and
  `fsl-semantics-check/src/family/mod.rs`'s own `FamilyKind` `match`es (the
  seam-probe target above) have no `_` arm.
- Backend-absence corpus: not applicable -- function declaration and
  application requests no FR-057 capability kind (see this document's
  `requirements()` note above), so there is no backend-absence case to
  construct for this family; a family that does request a kind adds this
  test category for real.

**Required conversions, as delivered:**
- v2 emitter: `fsl_package::emit`, over the S4-linked
  `CheckedPackage` (`fsl-package-write/src/emit.rs`). `FamilyContract::package`
  (and `ValueFunctionFamily`'s implementation of it) is deleted (PR #262
  review, findings F1/F2 -- see the entry below): the family's own
  now-deleted `emit_function_package_v2` originally called it into a scratch
  buffer nothing read, then built its real returned bytes independently, so
  the hook had no consumer.
- Evaluator: `impl ReferenceEvaluation for ValueFunctionFamily` in
  `fsl-eval/src/value/expression/family.rs` (`evaluate`); the trait is layer 5's, in
  `fsl-eval/src/value/expression/s6a.rs` beside `S6aFamilyKind`, so the impl sits in
  the trait's crate (the orphan rule) while `ValueFunctionFamily` stays in
  layer-3 `check`. It is reached through the S6a
  seam `evaluate_declaration` in `fsl-eval/src/value/expression/mod.rs`, which
  `CheckedPackage::call` calls.
- Requirement derivation: `FamilyContract::requirements` for
  `ValueFunctionFamily` in `fsl-semantics-check/src/check/family.rs`, per this
  document's own note above.

**Real deleted symbols from this migration** (FR-066-AC-4). **Correction
(PR #262 review, finding F13):** an earlier revision of this section cited
`src/family/requirements.rs`, `PackageRefusal`,
`EvaluateRefusal::Incomplete`, `DeclarationCause` and `Stage::Requirements`
as this ticket's "real deleted symbols." Those five were deleted from an
uncommitted working draft before this ticket's first commit
ever landed -- from a reader's point of view, indistinguishable
from a symbol that was never proposed at all, which is precisely the
"hypothetical placeholder" AC-4 forbids citing. `Requirements`,
its capability kind and the claim extent are implemented, as ADR-012 §2 and
ADR-014 §4 state and this document's `requirements()` note above describes,
and `Stage::Requirements` has no counterpart because no stage table exists
(ADR-012 §2 "Contract parts with no construction"); none of them is cited
as deleted. `PackageRefusal`, `EvaluateRefusal::Incomplete` and
`DeclarationCause` are dropped from this list entirely: `package` was
narrowed to take no `Result` (so it never needed a `PackageRefusal`) rather
than have one deleted, and `EvaluateRefusal`/function-declaration's `Cause`
were never given those variants in any committed revision to delete from.
The following, in contrast, existed in that first commit and were removed by a later, also-pushed
commit on this branch, in the PR #262 review round -- real deletions
someone can find:
- `FamilyContract::package` and `ValueFunctionFamily`'s implementation of it
  (`fsl-semantics-check/src/family/contract.rs`, `src/value/expression/family.rs`) -- deleted
  because `emit_function_package_v2` never read its output (F1/F2 above).
- `stage_hooks`, `Stage` and `HookStatus` (`fsl-semantics-check/src/family/mod.rs`) -- deleted
  because their only non-test callers were three `assert_eq!` sites
  asserting a hand-written `match`'s own literal result against itself, and
  removing those fabricated callers left the table with no real reader
  (PR #262 review, finding F7; see `fsl-semantics-check/src/family/mod.rs`'s own module doc and
  FR-063's "Correction to merged spec" note on the seam-probe's checked-in
  list).
- `FamilyKind::all()` and `assert_distinct_catalog_code_prefixes`
  (`fsl-semantics-check/src/family/mod.rs`) -- deleted for the same reason as `stage_hooks`
  (F7); the compile-time distinctness check `const _` in the same file
  replaces the property it asserted with one enforced on every build, not
  only under `cargo test`.
- `StageFailure::Fault` and this crate's own `InternalFault`
  (`fsl-semantics-check/src/family/outcome.rs`) -- deleted (F7): their one construction site
  compared `mint_declaration_identity`'s output against itself, which
  cannot fail by construction, not by anything the runtime checked.
  `src/diagnostic.rs`'s own `InternalFault` (landed later, from `#213` S-5)
  is that type's real eventual home.
- The "defensive Fault path" self-comparison in
  `ValueFunctionFamily::check` (`src/value/expression/family.rs`) -- deleted
  along with `StageFailure::Fault` above, for the same reason.

**Real test file added:** `fsl-eval/src/value/expression/family.rs`'s
`family_contract_tests` module (added by this migration); `xtask/src/
seam_probe.rs` (new file, this migration's seam-probe implementation).

## What this recipe does not cover

FR-064 (`#[string_edge]`/`xtask string-edge`) is a cross-cutting gate, part of
`make ci`: a family's migration marks a genuine intake edge `#[string_edge]`
or converts the string to a closed enum or typed identity, and never adds a
branch-gating allow-list entry. The attribute comes from `ix-trace-rs`
(`use ix_trace_rs::string_edge;`), which the family crate declares as a
dependency; FSL defines no marker of its own.
