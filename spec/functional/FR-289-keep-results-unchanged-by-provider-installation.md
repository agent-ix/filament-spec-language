---
id: FR-289
title: "Keep results unchanged by installing, removing or reordering providers"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-030
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/ADR-029
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-075
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-080
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-278
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-288
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: references
  - target: "ix://agent-ix/filament-specification/FR-339"
    type: depends_on
  - target: "ix://agent-ix/filament-specification/FR-331"
    type: depends_on
  - target: "ix://agent-ix/filament-specification/FR-492"
    type: references
---
# FR-289: Keep results unchanged by installing, removing or reordering providers

## Description

Installing, removing or reordering providers SHALL change results only
through each item's candidate set, and only for items whose capability kind
the change touches or, for `probabilistic-satisfaction`, whose evidence kind
the change touches (ADR-029 PV-2):

1. **Front end.** `parse`, `select`, `check` and `package` (FR-278) take no
   registry, so their output is independent of it. One source compiled with
   an empty registry and with a populated one gives byte-equal v2 bytes and
   the same check outcome (FSpec FR-339-AC-3).
2. **Order.** Two registries built from the same manifests in any order are
   equal and give identical candidate sets (FR-080).
3. **Locality.** An item's terminal record is a function of the item, its
   candidate set and the routed provider's run. Adding a provider that does
   not advertise an item's kind leaves that item's candidate set and record
   unchanged. For a probabilistic item, adding or removing an evidence kind
   changes candidacy only for items naming that exact evidence kind.
4. **Meaning.** A `refuted` record comes from the owning settlement arm's
   established evidence for its checked claim and subject. A process
   provider's counterexample requires the independently reproducing S6a
   replay. Native value and contract refutations, checked closed-form misses,
   structural protocol refutations and planner declaration mismatches retain
   their own specified evidence. A `proved` record names the `BackendId` of
   the provider that produced it.

## Inputs

Registries built from sets of FR-331 manifests (FR-288); claim items.

## Outputs

Candidate sets (FR-075) and FR-331 terminal records.

## Behavior

- No front-end operation shall take a registry or read one.
- Layer R shall give equal candidate sets for an item from registries built
  from the same manifests in any order.
- When a provider that does not advertise an item's matching capability
  requirement is added to or removed from a registry, layer R shall give that
  item the same candidate set. For a probabilistic item, the matching
  requirement includes its exact evidence kind.
- FSL's authoritative terminal record shall hold the value `refuted` only
  after the owning settlement arm establishes its specified evidence against
  the original checked claim, subject and selected instance. Raw verdicts,
  candidate documents, decoded result observations and the mere presence of
  a counterexample shall not grant native settlement authority.
- A process provider's counterexample requires the S6a replay result that
  reproduced it. This does not require every native refutation to carry an
  S6a replay result: the native value and operation-contract checks retain
  their reproduced violations; the closed-form checker retains its checked
  miss and claim occurrence; protocol structural checks retain their bound
  native evidence; and a planner's declared interface mismatch is checked
  from the declaration under FSpec FR-492. Reuse of a refuted component
  requires that component's established result and original selected slot.
- Public observations and consuming projections shall not permit another
  verdict, claim or source to be substituted into an authoritative record.
  A decoded result remains observational or supplied-origin even when it
  declares a first-party backend. Its byte-read certification cap is
  irreversible and does not establish native refutation authority.
- FSL's terminal record shall hold the value `proved` only together with the
  producing provider's `BackendId`.
- A native recording publication hook may supply output or stop publication,
  but shall not supply terminal standing or omit the issuer's mandatory
  absence, deciding-key, candidate-replay debit and parity checks. The issuer
  performs each required check once under the original resources, retaining
  its first error even if a later hook fails. A skipped check runs before
  native retention and sealing; its publication-continuation Boolean is not
  evidence. The genuine publication path keeps its existing funded raw-output,
  check, wire/metadata and retention order.
- A native stream captures its bound completion at the admitted step before
  committing that step. Its prefix may retain an established refutation or a
  nonproof, never a proof without native coverage. A later cancelled summary
  borrows the already held terminal without another assessment, charge or
  promotion. Generic session observations grant no such completion.
- A process provider's counterexample is canonical assignments (ADR-029
  PL-7, "Counterexamples"). Its item settles `refuted`, naming the provider's
  `BackendId`, only when the S6a replay of those assignments reproduces the
  violation; a replay that does not reproduce it settles `inconclusive` with
  cause `replay-parity`, and a replay refusal settles as the
  `From<&ReplayRefusal>` conversion to `TerminalValue` does. A replay that reproduced
  something other than a violation, and a witness-arm replay result, settle
  `failed`.
- A process provider's `proved` result with a basis admitted for that item's
  kind settles `proved` with the certification `trusted`, the provider's
  `BackendId` and the basis the provider reports
  (ADR-029 PL-7, "Trusted proofs": `exhaustive`, `bounded-complete`, `inductive`, `reduced`, `bounded-solver` and `inductive-solver`, each `trusted` whatever a first-party engine's label is), except the bases whose certificate or
  evidence only the core establishes (ADR-018 §1, ADR-026, ADR-028; FSpec
  FR-331 "Certification"): the Kani check count (`bounded-proof`), a
  core-recomputed closed form (`closed-form`), a replayed witness
  (`witnessed`), `exact-value`, `value-bounds` and `zone-certified`. FSL has no
  `ProofBasis` variant for the last three today, so the code refuses the
  first three, and a variant added later must be refused too.
- For a hybrid claim, a `bounded-solver` proof is admitted only through
  FR-290's hybrid proof settlement, which checks its coverage against the
  claim under FR-250; insufficient coverage settles `inconclusive`,
  `InsufficientHorizon`, never `proved`.
- The causes `replay-parity`, `replay-refused` and `kani_vacuous_proof` (the
  plugin wire's spellings; FSpec FR-331 keeps the AD-016 underscore spelling
  for the last, whereas FSL's outcome document writes `kani-vacuous-proof`) are
  settled by FSL's own replay and Kani mapping (ADR-029 PL-7). A provider result that names one is refused, and
  its item settles `failed`. The `failed` record carries no diagnostic: the
  driver carries the refusal in the outcome document
  (`OutcomeDiagnostic::new`).

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-289-AC-1 | Compiling `tests/fixtures/spine-compile.native` in a test that also builds an empty registry, and in one that builds a registry from three manifests, gives byte-equal `package` output and equal `check` outcomes. | Test (TC-773) |
| FR-289-AC-2 | For a property-generated set of manifests and items, adding a manifest that advertises none of an item's matching requirements leaves that item's candidate set equal, and adding one that advertises the required capability adds exactly that backend to it; for a probabilistic item, the manifest must also advertise its exact evidence kind. | Test (TC-773) |
| FR-289-AC-3 | FSL's public API cannot construct or mutate an authoritative terminal record to `refuted` from a raw verdict, candidate or decoded observation without its owning arm's established evidence bound to the original checked claim and subject; consuming parts, changing a result's label, or re-pairing an observation cannot grant that authority. Each exposed construction or promotion path has a `compile_fail` control and a genuine compiling control. Genuine independently replayed process counterexamples retain their reproducing replay result; native value, operation-contract, checked closed-form, structural protocol and declaration-mismatch refutations retain their specified evidence without a universal replay-result-field requirement. A checked closed-form result for a foreign claim cannot be sealed for the current claim. A `proved` record without its producing `BackendId` cannot be constructed. | Test (TC-773) |
| FR-289-AC-4 | A process provider's counterexample whose replay as canonical assignments reproduces the violation settles `refuted` with the provider's `BackendId` and that replay result. | Test (TC-773) |
| FR-289-AC-5 | A process provider's counterexample whose replay settles `inconclusive` settles `inconclusive` with cause `replay-parity` and keeps no replay result. | Test (TC-773) |
| FR-289-AC-6 | A replay refusal of a process provider's counterexample settles as the `From<&ReplayRefusal>` conversion to `TerminalValue` does, a fault `failed`. | Test (TC-773) |
| FR-289-AC-7 | A witness-arm replay result for a process provider's counterexample settles `failed`. | Test (TC-773) |
| FR-289-AC-8 | An input-arm replay that reproduced something other than a violation settles `failed` with no replay result. | Test (TC-773) |
| FR-289-AC-9 | A process provider's `proved` result with a basis admitted for its item settles `proved` with certification `trusted`, the provider's `BackendId` and the reported basis. For a hybrid claim, a `bounded-solver` proof settles through FR-290's coverage check: sufficient coverage settles `proved`, `trusted`; insufficient coverage settles `inconclusive`, `InsufficientHorizon`, never `proved`. A `bounded-solver` basis on a non-hybrid item is refused under FR-290. | Test (TC-773) |
| FR-289-AC-10 | A process provider's `proved` result reporting any of the six bases only the core establishes (`bounded-proof`, `closed-form`, `witnessed`, `exact-value`, `value-bounds`, `zone-certified`) is refused; for the three with a `ProofBasis` variant today the test checks each. | Test (TC-773) |
| FR-289-AC-11 | A provider result naming the cause kind `replay-parity`, `replay-refused` or `kani_vacuous_proof` (FSpec FR-331 spellings) is refused by the cause-kind reader, and its item settles `failed`. | Test (TC-773) |
| FR-289-AC-12 | A provider `inconclusive` result carrying the typed cause `ReplayParity` or `ReplayRefused` is refused, and its item settles `failed`. | Test (TC-773) |
| FR-289-AC-13 | Every other `InconclusiveCause` kind, and the hyphenated `kani-vacuous-proof` that FR-331 lists for no plugin, is not refused by the cause-kind reader. | Test (TC-773) |
| FR-289-AC-14 | A refused plugin result yields the diagnostic `invalid_result`/`unknown-cause` (member `cause` or `basis`, with the item index and the received spelling) or, for a `refuted` whose `counterexamples` entry has no `counterexample`, `invalid_result`/`missing-member` (member `counterexample`); FR-290 gives the cause of every other refused counterexample. | Test (TC-773) |

## Dependencies

- ADR-029 PV-2: the four invariants.
- ADR-011 FB-07: replay through S6a.
- [FR-075](FR-075-compute-candidates-from-registered-backends.md): candidate sets.
- [FR-080](FR-080-registry-evidence-and-gates.md): order invariance, backed by TC-194.
- [FR-278](FR-278-parse-select-check-and-package-as-library-operations.md): the front end.
- [FR-288](FR-288-build-the-registry-from-provider-manifests.md): the registry.
- [FR-098](FR-098-execute-a-replay-request.md): replay.
- FSpec FR-339-AC-3: installing a backend never changes syntax; FSpec
  FR-331: terminal records.

## References

- QSL-393 (V1-A06): provider negotiation that leaves results unchanged.
- FSpec FR-305 (STD-141): the FSpec half.
