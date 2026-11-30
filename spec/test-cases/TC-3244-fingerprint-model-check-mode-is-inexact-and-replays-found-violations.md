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
FR-126-AC-33, FR-127-AC-20 and FR-625-AC-6.

## Test Procedure

Inspect the EN-1 dispatch paths in `fsl-analyze/src/analyze/clause_item.rs`,
`derived_item.rs`, `invariant_item.rs` and `items.rs`: temporal clauses,
derived deadlock-freedom and state-clause invariants use
`ModelCheckRequest`/`check_model`; operation-contract invariants use the same
`ModelCheckItem::Invariant` route. Exercise a clean and a violating finite
`Counter` item through each of those four routes. For each route, run with
64-bit and 128-bit fingerprints using a fixed valid seed, then repeat the same
request. Also submit malformed width and seed requests to the shared
`ModelCheckRequest` route. Do not treat `ProtocolCheckRequest`/`check_protocol`,
state-graph, hyperproperty or refinement entry points as this criterion's
coverage: source inspection shows those use separate request/engine paths.
Inspect the typed EN-1 outcome, provider request options, settlement and replay
result for each violating case.

## Expected Results

Each valid request route preserves its exact width and seed through FR-331 item
options, and repeating it produces the same candidate order and
`fingerprint_key_inputs` count. Each violating case returns its ordinary
concrete counterexample only after FR-128 replay reproduces it. Each clean run
has no certificate or `Holds` outcome; FR-127 settles it `inconclusive` with
FSpec FR-331 cause `fingerprint-collision-bound`, preserving the selected
width, exact seed and `fingerprint_key_inputs` `N`, with collision bound
`min(1, N(N - 1) / 2^(b + 1) + Adv^prf_HMAC-SHA-256(q,t))`, where `q <= N`
is the number of distinct adaptive key queries and `t` is the run's work bound.
It never settles `proved` or `Certified`. A missing seed or invalid width/seed
is refused before exploration and before a provider request is sent.
