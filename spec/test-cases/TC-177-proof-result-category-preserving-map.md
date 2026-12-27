---
id: TC-177
title: "The proof-result envelope maps every FR-331 outcome to its exact O-16 category"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-069
    type: verifies
---
# TC-177: The proof-result envelope maps every FR-331 outcome to its exact O-16 category

## Description

Verify that the typed proof-result envelope's reader maps each of the seven
ADR-013 O-16 outcome categories the proof column produces from its FR-331
terminal record, with no collapsing; that a positive-check Kani `Proved`
with satisfied cover, `bounded-proof` basis and `Uncertified` certification
maps to success; that zero-check and vacuous Kani outcomes, plus a
positive-check Kani result with unsatisfied cover, map to
`Inconclusive(KaniVacuousProof)` without proof basis or certification; that a
value-validity `Inconclusive` whose premises admit no assignment carries the
same cause; and that a `tested` backend result maps to category
`success` (the same category as `proved`) while remaining a distinct,
recorded value that is never promoted to `proved`. `undefined` is not
exercised here: ADR-013's O-16 category table marks it "not produced" for
the proof column, so no FR-331 terminal record can construct it — an
attempted record naming `undefined` would not be a valid FR-331 input, not
an omission from this test. The schema-derived coverage check also requires
the current `measured` wire value, with its `accepted`, `rejected` and
`undecided` decisions, to keep the FR-192 statistical axis mapped to
`success`, `violation` and `inconclusive` without treating it as proof
evidence. A wrong implementation this test would catch:
mapping `declined` and `unsupported` to the same category (collapsing
  refusal into unsupported), mapping a `kani_vacuous_proof` terminal record
  to success, or mapping `tested` into the `proved` value instead
of keeping it distinct within the `success` category. Scope: FR-069-AC-1.

## Test Procedure

1. Construct minimal FR-331 terminal records for each of the nine wire
   values FR-331's `results` vocabulary admits: `proved` (with at least one
   SUCCESS check and satisfied cover), `inconclusive` with cause
   `kani_vacuous_proof` for zero-check Kani, a separate `inconclusive` with
   that cause for positive-check Kani with unsatisfied cover, another such
   record for vacuous Kani, `tested`,
   `refuted`, `declined` (with a typed refusal cause and an FSL catalog code),
   `declined` (with a typed refusal cause and a STD-001 registry code, one
   unregistered), `unsupported` (with a
   typed unavailability cause), `incomplete` (timeout cause), `incomplete`
   (cancellation cause), `inconclusive` with cause `replay_parity` (carrying
   a `DisagreementCause`), `inconclusive` with cause `replay_refused`
   (carrying a catalog code), `inconclusive` with cause
   `kani_vacuous_proof` (from a ValueValidity domain admitting no assignment),
   `inconclusive` with cause `scalar_agrees`, `failed`; and `measured` with
   each of `accepted`, `rejected` and `undecided` decisions. (Nineteen
   records total: two distinct `incomplete` causes and two distinct
   success-category values, `proved` and `tested`, plus three measured
   decisions, are represented. The distinct wire-value names represented by
   these records SHALL equal the current FR-331 `ResultValue` schema enum.
   Each record is built with its own typed `request_index`.)
2. Read each record into the proof-result envelope; each envelope's record
   keeps the `request_index` it was built with.
3. Compare the resulting category against the ADR-013 O-16 category table
   row for that FR-331 value, and separately record the resulting value
   (`proved`, `tested`, `refuted`, and so on) alongside its category.
4. Compare the Kani `inconclusive` records with cause `kani_vacuous_proof`
   against the positive-check Kani `proved` record from step 1, confirming
   zero-check, positive-check unsatisfied-cover and vacuous outcomes have no
   proof basis or certification while the satisfied-cover proof remains
   `bounded-proof`/`uncertified`.

## Expected Results

- Each of the nine FR-331 wire values maps to its ADR-013 O-16 category
  exactly as the category table states, with no two distinct FR-331 values
  mapping to the same category incorrectly.
- `measured` with `accepted`, `rejected` or `undecided` maps to `success`,
  `violation` or `inconclusive` respectively, and is never promoted to proof
  evidence.
- The positive-check Kani `proved` record with satisfied cover maps to
  category `success`, with
  `bounded-proof` basis and `uncertified` certification; it remains distinct
  from `tested`, which is never rewritten to `proved`.
- Zero-check and vacuous Kani results, and positive-check Kani with
  unsatisfied cover, map to
  `Inconclusive(KaniVacuousProof)` with no proof basis or certification, and
  category `inconclusive`. The value-validity no-assignment record carries
  the same cause and category.
- A timeout and a cancellation both map to `incomplete` but keep their
  distinct causes, never collapsing into one undifferentiated `incomplete`
  value.
- An `Inconclusive` record maps to `inconclusive` and its envelope carries
  that record's own cause: `replay_parity` with its `DisagreementCause`,
  `replay_refused` with its code, or `kani_vacuous_proof` for Kani or
  ValueValidity vacuity. Neither Kani vacuity nor ValueValidity vacuity has
  a proof basis or certification.
- A `declined` record with an FSL catalog code and one with a STD-001 registry
  code (including an unregistered one) both map to `refusal`, keep their own
  code, and compare unequal: no code is remapped across registries.
