---
id: FR-1076
org: agent-ix
title: "Preserve per-trace semantics in batch replay"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-327, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-331, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-522, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-526, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-217, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-941, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-966, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-991, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-1084, type: depends_on }
---
# FR-1076: Preserve per-trace semantics in batch replay

## Description

When a qualified batch evaluates recorded traces, the replay owner SHALL
return the same per-trace outcome and evidence as the reference route.

## Behavior

Submit authenticated, immutable trace revisions with stable corpus ordinals.
Group by semantic profile, checked clause, clock configuration and compatible
trace contract. Before kernel work validate bounded offsets, lengths and
result cardinality. Preserve exact temporal order, ties, inclusivity, typed
unknown atoms, explicit completeness and scope closures. Apply the existing
clock admission, correction and late-data policy before evaluation. Preserve
the trusted host's cutoff, position omission and late-list evidence.
A corrected trace uses its own admitted revision and predecessor relation.
The ledger must establish the authoritative direct predecessor before
admitting a successor. Parallel execution across independent chains does not
alter the original same-chain dependency or refusal rules.
Represent any clock uncertainty exactly or declare that target ineligible.

The accelerator can evaluate independent traces concurrently. The existing
owners evaluate captures, protocol step admissibility and obligation
activation, and settle typed results and diagnostic evidence. Read the
whole finite protocol document before replaying its first step. A malformed
document or invalid step follows FR-941's positional declined item settlement.
A supplied legal bare prefix settles only the replay of that prefix. A finite result
may rely on a known fact or a valid closure under its profile. Preserve
inconclusive, undefined, incomplete and refusal outcomes where the
reference distinguishes them. Keep a failed device result out of evidence
settlement. The report retains corpus order and identifies each result by
its own trace revision. One trace's completion or stop does not establish
another's completeness. This experiment covers offline replay of fixed trace
revisions. Incremental monitoring remains outside qualification.

An explicit temporal proof probe may compare the native definite result of a
closed, exact timestamped finite window with a device reduction. The admitted
fragment is an established `on origin` bounded unary `eventually` of `holds`,
with an authoritative origin and at most 32 observed positions. Derive one
word of true position bits from the native scan after classification. Open,
uncertain, incomplete and corrected revisions are outside this comparison.
Use a separately bounded and cancellable word dispatch. The grouping rule
applies to trace evaluation. Once native settlement has authenticated each
row independently, this comparison may share a launch across clauses and
clock bindings because every word uses the same Boolean reduction. A
comparison publishes only after every reply agrees with its native result.
Native evidence and ledger publication remain under the replay owner.

For an offline non-proof CPU batch, prepare one temporal plan for rows with
the same checked revision, monitor, temporal profile, clock configuration,
and discrete trace extent. The immutable plan may be shared by those rows;
each row has its own execution stream, state, progress, native result slot,
and settlement. A different extent or any unequal group-key member starts a
different group. The group key never grants evidence or proof authority.
Correction-chain edges remain dependencies between individual rows and are
settled only from the direct predecessor's authoritative ledger. Bound the
number of workers and retain each result at its input ordinal. Include source
reading, validation, sorting, progression, evidence, and serialization in
the complete-result cost. If a row cannot enter the prepared route, preserve
its existing native fallback result and account for that work in the same
candidate measurement.

## Dependencies

[FR-522](./FR-522-bind-a-temporal-trace-to-the-checked-clause-s-profile-and-clock-and-report-the-authenticated-clock.md)
and
[FR-526](./FR-526-chain-a-temporal-evidence-result-to-its-direct-predecessor-and-refuse-a-relation-that-changes-nothing.md)
own clock authentication and correction lineage.
[FR-941](./FR-941-decide-a-finite-replay-item-over-a-supplied-protocol-trace.md)
owns supplied finite protocol replay settlement.
[FR-1084](./FR-1084-admit-and-dispatch-bounded-gpu-work.md) owns bounded device
admission, cancellation and whole-result dispatch for the comparison.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1076-AC-1 | A mixed corpus contains an inclusive endpoint, two equal-timestamp events whose canonical order matters, an unknown valuation, and an open trace followed by its admitted closure. Batch permutation and different lane widths preserve reference results and evidence after ordering by corpus ordinal. | Test |
| FR-1076-AC-2 | An admitted late-data correction and its predecessor have separately replayable results. Scheduling a successor before its predecessor cannot establish it until the authoritative predecessor exists, and reproduces the original predecessor refusal when that authority is absent. Late data excluded by the cutoff retains the same omitted positions and late-list evidence. A mismatched clock parameter produces the same typed admission refusal as reference evaluation. | Test |
| FR-1076-AC-3 | A protocol trace with a stale first step and a malformed later step declines the item with the later shape diagnostic before replay. A shape-valid trace with the stale first step declines at its original position. A legal bare nonterminal trace settles replay success for that supplied prefix. An interrupted replay or truncated device result retains the existing incomplete or operational failure disposition without a witness. | Test |
| FR-1076-AC-4 | Compatible non-proof temporal rows share one immutable prepared plan only when checked revision, monitor, profile, clock configuration, and trace extent agree and the selected corpus/worker width meets the throughput qualification. Different extents or key members use separate plans or the native fallback. Every row retains its own state, progress, evidence settlement, correction authority and ordinal result slot; changing input order or worker width preserves exact native outputs, first witnesses, resource stops and proof strength. | Test |
| FR-1076-AC-5 | A prepared-plan batch rejects malformed, duplicated, missing or disagreeing row results before publication. The 32-position probe keeps its existing eligibility and capture rules; ambiguous, missing, open, uncertain, corrected or otherwise ineligible rows do not enter it. Probe rows remain in original corpus order and a failed device comparison cannot alter native settlement. | Test |
