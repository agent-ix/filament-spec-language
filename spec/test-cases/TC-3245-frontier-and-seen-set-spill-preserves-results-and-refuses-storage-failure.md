---
id: TC-3245
title: "Frontier and seen-set spill preserves results and refuses storage failure"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-126
    type: verifies
  - target: ix://agent-ix/filament-spec-language/NFR-139
    type: verifies
---
# TC-3245: Frontier and seen-set spill preserves results and refuses storage failure

## Description

Verify that in-memory and spill-backed EN-1 frontiers and seen sets preserve
semantic results, and that spill storage failures return a typed refusal
without a model verdict. It verifies FR-126-AC-34, FR-126-AC-38, and
NFR-139-AC-3.

## Test Procedure

Use a finite `Counter` graph in low-level state-store controls. Run one
exact-mode refutation and one exact-mode fully explored proof through the
in-memory and explicit spill-backed store implementations. Repeat the pair in fingerprint mode using the same
width and seed. Inject each supported scratch-store failure at create, read,
write, flush, verify, close and remove. Inspect semantic outcomes,
scratch-directory lifecycle and typed refusal fields.

## Expected Results

For every successful exact run, the spilled and in-memory runs have equal
discovery order, statistics, verdict, counterexample or certificate bytes.
Fingerprint runs have the same parity for the same width and seed. The
in-memory backend creates no scratch directory. A storage error returns
`ModelCheckRefusal::SpillStorage` naming the store, operation, stable error
category and segment when available; it returns no model verdict or
certificate. The analyze adapter writes one FR-331 `failed` terminal record
with the provider-defined spill-storage cause and no proof basis or
certificate. Scratch is removed before a successful return; a
cleanup failure returns the typed refusal and identifies the affected segment
without leaking a caller input or output path.
