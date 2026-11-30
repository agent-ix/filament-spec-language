---
id: TC-3244
title: "Fingerprint model-check mode is inexact and replays found violations"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-126
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-625
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-128
    type: verifies
---
# TC-3244: Fingerprint model-check mode is inexact and replays found violations

## Description

Verify that the EN-1 model-check request carries an explicit fingerprint width
and seed, remains deterministic for that pair, exact-replays a found violation,
and never reports a clean fingerprint run as a proof. It verifies
FR-126-AC-33 and FR-625-AC-6.

## Test Procedure

Build a finite `Counter` model with one temporal invariant that holds on every
reachable state and one that is false at the first state with value 3. Run
both items with 64-bit and 128-bit fingerprints, each with a fixed valid seed;
repeat each request with the same seed. Then submit a request with one
fingerprint member missing and another with an invalid width or seed. Inspect
the typed EN-1 outcome, the provider request options, the settlement and the
replay result for the false invariant.

## Expected Results

Each valid request preserves its exact width and seed through FR-331 item
options, and repeating it produces the same candidate order, `fingerprint_key_inputs`
count and counterexample. The false invariant returns its ordinary concrete
counterexample only after FR-128 replay reproduces it. The clean run has no
certificate and no `Holds` outcome; its inexact terminal carries the selected
width, exact seed echo and `fingerprint_key_inputs` `N`, with collision bound
`min(1, N(N - 1) / 2^(b + 1) + Adv^prf_HMAC-SHA-256(q,t))`, where `q <= N`
is the number of distinct adaptive key queries and `t` is the run's work bound.
It never settles `proved` or `Certified`. A missing seed or invalid width/seed is
refused before exploration and before a provider request is sent.
