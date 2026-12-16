---
id: TC-773
title: "Installing, removing or reordering providers changes nothing outside the touched candidate sets"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-289
    type: verifies
---
# TC-773: Installing, removing or reordering providers changes nothing outside the touched candidate sets

## Description

Verify FR-289's front-end, locality and meaning invariants. Order invariance is TC-194's.

Scope: FR-289-AC-1 to FR-289-AC-14.

## Test Procedure

1. Compile `tests/fixtures/spine-compile.native` in one test that builds an empty registry and in one that builds a registry from three manifests.
2. Property-test: for generated manifests and items, add a manifest advertising none of an item's capability kinds, then one advertising its kind, and compute the item's candidate set each time. Include probabilistic items with `statistical` and `exact` evidence and manifests that add only the other evidence kind.
3. Compile the public construction, mutation and decoded-observation promotion `compile_fail` contracts, and the `proved`-without-`BackendId` contract, beside genuine compiling controls. Separately run the original-request process control `terminal_record_facade::native_refuted_record_requires_the_original_request_and_backend_evidence` and read back its independently reproducing input-arm replay. Exercise native value, operation-contract, checked closed-form, structural protocol and declaration-mismatch evidence under their owning arms; these have no universal replay-result-field requirement. Include `genuine_initial_replay_refutes_only_the_aggregate_and_never_a_per_query_row`, `source_mismatch_terminal_retains_its_actual_selection_and_first_denial`, the incompatible/supplied controls `public_step_boundary_rejects_empty_rows_after_actual_request_certification` and `both_strict_reader_decisions_remain_observational_after_extraction`, and the genuine/foreign closed-form control `closed_form_terminal_keeps_native_miss_and_binds_the_original_claim`.
4. Settle a process provider's counterexample from an input-arm replay that reproduces the violation, one that does not, one that reproduced a non-violation, a witness-arm result, a refusal and a fault; settle a plugin `proved` with an exhaustive basis and with each of the check-count, closed-form and witness bases (the three core-only bases with a `ProofBasis` variant; `exact-value`, `value-bounds` and `zone-certified` have none yet); read each FSL-only cause kind in its FSpec FR-331 plugin-wire spelling (`replay-parity`, `replay-refused`, `kani_vacuous_proof`) and the hyphenated `kani-vacuous-proof`, build an `inconclusive` result with each FSL-only typed cause, and read every other cause kind.
5. Build the diagnostic of a refused FSL-only cause, of a refused core-only basis and of a `refuted` with nothing to replay. Settle non-hybrid plugin proof bases through `TerminalRecord::from_plugin_proof`; for a hybrid claim, settle a `bounded-solver` basis with sufficient and insufficient coverage through `hybrid_plugin_proof_record`, and confirm `from_plugin_proof` refuses that basis. Settle `inductive-solver` through the hybrid entry for a hybrid claim it covers.

Tag the tests `#[trace("TC-773", "<AC id>")]`.

## Expected Results

- Step 1: the `package` bytes and `check` outcomes are equal.
- Step 2: the first addition leaves the candidate set equal; the second adds exactly that backend. For probabilistic items, adding a manifest that advertises only the other evidence kind leaves the set equal; only a manifest advertising the item's exact evidence kind adds that backend.
- Step 3: arbitrary native construction, mutation and observation promotion fail to compile; genuine controls compile. The original-request process counterexample reads back `refuted` with its backend and independently reproducing input-arm replay. Genuine native refutations retain their owning arm's specified evidence bound to the original checked claim and subject, without requiring a replay-result field for every native arm. Incompatible or supplied observations cannot acquire native standing by extraction or re-pairing. A checked closed-form miss seals for its own claim; a foreign claim is refused while retaining the original checked settlement and without a new retention charge.
- Step 4: `refuted` naming the plugin and keeping the replay result; `replay-parity` with no replay result; `failed` with no replay result for the reproduced non-violation and for the witness arm; the refusal's own settlement and `failed` for the fault; `proved` with `trusted` and the plugin's identity for the exhaustive basis; the check-count, closed-form and witness bases refused (ADR-029 PL-7); each FSL-only kind refused with a `failed` record; each FSL-only typed cause refused; every other kind, the hyphenated `kani-vacuous-proof` included, not refused.
- Step 5: `invalid_result`/`unknown-cause` naming member `cause`, then `basis`; `invalid_result`/`missing-member` naming `counterexample`; non-hybrid bases settle as `proved` with `trusted` and the plugin's identity; sufficient bounded-solver coverage settles `proved`, `trusted`, insufficient coverage settles `inconclusive`, `InsufficientHorizon`, and the generic entry refuses bounded-solver; an eligible `inductive-solver` settles `proved`, `trusted` through the hybrid entry.
