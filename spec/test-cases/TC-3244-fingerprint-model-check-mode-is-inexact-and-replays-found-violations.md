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

Verify that every EN-1 exact state-key search route forwards the same optional
fingerprint and spill options, remains deterministic for a width/seed pair,
replays candidate evidence through its owning route, and never reports a clean
inexact completion as a proof. It verifies FR-126-AC-33, FR-127-AC-20 and
FR-625-AC-6.

## Test Procedure

Inspect the request builders and search entry points in
`fsl-analyze/src/analyze/{clause_item,derived_item,invariant_item,items,protocol_item,state_graph_item,hyper_route,refinement_item}.rs`
and `fsl-analyze/src/model_check/{check,state_graph,hyper,hyper/single,refine}.rs`.
Exercise each row in this route matrix with both `fingerprint` and a positive
`spill_memory_ceiling_bytes` in its accepted request, using a graph large
enough to spill the frontier and seen set. For each route, include a clean
completion and candidate evidence, run with 64-bit and 128-bit fingerprints
under a fixed valid seed, and repeat the same request. Also submit malformed
width and seed requests through the model and each route adapter.

| Route fixture | Request and option-forwarding path | Clean completion settlement | Candidate evidence replay and settlement |
| --- | --- | --- | --- |
| Temporal clause, derived deadlock freedom, state-clause invariant and operation-contract invariant (FR-126) | `ModelCheckRequest` through `check_model`; verify each route retains both options | FR-127 | FR-128, then FR-127 |
| Protocol item (FR-215) | `ProtocolCheckRequest` through `check_protocol` into the protocol transition search | `settle_protocol_check` with FR-127's terminal semantics | FR-217, then `settle_protocol_check` |
| State-graph items and shared graph search (FR-167/FR-169) | `StateGraphRequest` into the shared subject exploration | FR-169 | FR-170, then FR-169 |
| HP-2, HP-3, HP-6, and step-relation HP-1 items (FR-176/177/178/179) | `ModelCheckRequest` through each alias pre-check into the hyper-product, witness-set, projected-product or relation search | FR-182 through FR-127's map | FR-183, then FR-182 |
| HP-5 single-existential item (FR-181) | `SingleExistentialRequest` into every instance's possible-family product search | FR-169 | FR-170, then FR-169 |
| Refinement safety/liveness item (FR-142/143/144) | `RefinementCheckRequest` into the concrete-state and refinement-product searches | FR-144 through FR-127's map | FR-145, then FR-144 |

Use the existing paired fixtures from FR-126-AC-2, FR-167/169-AC-1/2,
FR-176-AC-1, FR-177-AC-1/2, FR-178-AC-1/2, FR-179-AC-1/2,
FR-181-AC-1/2 and FR-142/144-AC-1/2. For the protocol row, use a checked
protocol subject with one clean clause and one clause with a concrete
counterexample, and verify the request fields survive `ProtocolCheckRequest`
and `check_protocol`. Inspect each route's final request, raw completion,
terminal record and replay result; verify that no adapter falls back to exact
in-memory search or drops either option.

## Expected Results

Every request route forwards its exact width, seed and spill ceiling to all
state/product searches it owns, and a repeated request produces the same
candidate order and `fingerprint_key_inputs` count. Each candidate is settled
only through the route-specific replay owner in the matrix. A clean inexact
completion never becomes `Holds`, `Proved`, a refutation, a trap, or a
certificate-backed result; the route's settlement owner returns
`inconclusive` with FSpec FR-331 cause `fingerprint-collision-bound`,
preserving the selected width, exact seed and `fingerprint_key_inputs` `N`,
with collision bound
`min(1, N(N - 1) / 2^(b + 1) + Adv^prf_HMAC-SHA-256(q,t))`, where `q <= N`
is the number of distinct adaptive key queries and `t` is the run's work bound.
It never settles `proved` or `Certified`. A missing seed or invalid width/seed
is refused before exploration and before a provider request is sent.
