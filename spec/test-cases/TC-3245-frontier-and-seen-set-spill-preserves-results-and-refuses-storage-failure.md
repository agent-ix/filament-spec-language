---
id: TC-3245
title: "Frontier and seen-set spill preserves results and refuses storage failure"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-126
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-625
    type: verifies
  - target: ix://agent-ix/filament-spec-language/NFR-139
    type: verifies
---
# TC-3245: Frontier and seen-set spill preserves results and refuses storage failure

## Description

Verify that an explicit resident-memory ceiling spills EN-1's frontier and
seen set without changing a successful result, and that spill storage failures
return a typed refusal without a model verdict. It verifies FR-126-AC-34,
FR-126-AC-35, FR-127-AC-19, FR-255-AC-71, FR-625-AC-6 and NFR-139-AC-3.

## Test Procedure

Use a finite `Counter` graph large enough to force both frontier and seen-set
spill under a positive caller-selected memory ceiling. Run one exact-mode
refutation and one exact-mode fully explored proof with and without the
ceiling. Repeat the pair in fingerprint mode using the same width and seed.
Inject each supported scratch-store failure at create, read, write, flush,
verify, close and remove; run with a ceiling that cannot be met even after
spilling; and submit a zero ceiling. Inspect the in-memory/spilled outcomes,
scratch-directory lifecycle, incomplete terminal record and refusal fields.

Run the `Counter` temporal claim `Bounded` through `analyze` with
`model_check.spill_memory_ceiling_bytes` set to 1 and 37. At one byte,
repeat with the `Small` value-validity item before `Bounded`. Also at one
byte, run `Bounded` followed by two model deadlock-freedom searches over
both source and package inputs, then run `Small` alone on both routes.
Compare each request with its control
without a ceiling.

## Expected Results

For every successful exact run, the spilled and in-memory runs have equal
discovery order, statistics, verdict, counterexample or certificate bytes.
Fingerprint runs have the same parity for the same width and seed. With no
ceiling, no scratch directory is created. A storage error returns
`ModelCheckRefusal::SpillStorage` naming the store, operation, stable error
category and segment when available; it returns no model verdict or
certificate. The analyze adapter writes one FR-331 `failed` terminal record
with the provider-defined spill-storage cause and no proof basis or
certificate. A positive ceiling that prevents further progress settles
`incomplete` with `spill_memory_bytes`, setting
`model_check.spill_memory_ceiling_bytes` and the configured byte value. Zero is
refused before exploration. Scratch is removed before a successful return; a
cleanup failure returns the typed refusal and identifies the affected segment
without leaking a caller input or output path.

Both small ceilings stop `Bounded` alone as `incomplete`, exit 22, with
`spill_memory_bytes`, the caller's setting and exact value. With `Small`
first, its `proved` result is unchanged and `Bounded` stops at one byte,
exit 22. Without a ceiling the three-item request proves `Bounded` and
refutes both deadlock-freedom claims. With the ceiling, all three searches
stop at one byte on both routes. The `Small` item alone proves without a
ceiling. With a ceiling, both routes refuse that request before negotiation,
exit 20, with no item results. The `invalid-request` message names
`model_check.spill_memory_ceiling_bytes`.
