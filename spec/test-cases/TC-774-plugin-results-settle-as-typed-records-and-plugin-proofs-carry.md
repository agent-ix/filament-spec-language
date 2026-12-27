---
id: TC-774
title: "Plugin results settle as typed records, and plugin proofs carry the trusted label"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-290
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-281
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-289
    type: verifies
---
# TC-774: Plugin results settle as typed records, and plugin proofs carry the trusted label

## Description

Verify how a process provider's FR-331 result becomes an FSL terminal record.

Scope: FR-290-AC-1 to FR-290-AC-20 and FR-281-AC-24.

## Test Procedure

1. Settle a process-provider FR-331 result of `proved` for a routed item; settle FR-281-AC-1's `analyze` record; settle FR-281-AC-4's record from EN-1 under partial-order reduction, which no core certificate checker covers; build a positive-check Kani `proved` record with satisfied cover, a zero-check Kani outcome, a positive-check Kani outcome with unsatisfied cover, and a vacuous Kani outcome as CG's C-09 map settles them.
2. Settle a process-provider counterexample replay reproduces, one whose assignment replay evaluates `true`, and one naming a parameter the function lacks.
3. Settle a process-provider result body that fails the FR-331 reader.
4. Render step 1's plugin record, its `uncertified` record and its Kani record as text, and serialize the plugin record as JSON.
5. Read each accepted and each refused `basis`, `certification` and inconclusive `cause` vector of FR-290-AC-5 to FR-290-AC-9, including AC-7's entry with a refused `certification` and a core-only basis read in the driver's order. Settle non-hybrid proof bases through `TerminalRecord::from_plugin_proof`; settle bounded-solver bases for hybrid claims through `hybrid_plugin_proof_record`.
6. Read each `counterexamples` entry vector of FR-290-AC-10.
7. Build the outcome diagnostic and the terminal record of one refusal of each kind from steps 5 and 6.
8. Compile FR-290-AC-12's unit through `parse`, `select`, `check` and `package` and build a `PluginReplayContext` from its units and limits. Build the request for `p`'s function-contract item with `x = 0` and with `x = 5`, replay each and settle it; build the request for `q`'s `x + 1` application item with `x = 9`, replay it and settle it.
9. Build FR-290-AC-13's two `process-provider` identity tuples and compare them.
10. Build a context with `s1.tokens` 200000, `library.definitions` 9000 and sufficient evaluation bounds; read the request's `stage_limits` and `evaluation_bounds`; call `request` with each refused input of FR-290-AC-14 and settle each refusal.
11. Add FR-290-AC-15's `r` to step 8's unit; build, replay and settle the requests for `r`'s `10 mod x` application item with `x = 0`, `x = 3` and `x = 12`, and for `p`'s `x > 3` application item with `x = 0`. Compile FR-290-AC-15's operation-`body` unit and call `request` for its `+` item.
12. Settle FR-314-AC-1's certified SMT `proved` result and the same result with no certificate, each with Z3 verdict `Proved`, then `Refuted`, then `Inconclusive`, then with no cross-check and a `cross-check-absent{tool}` warning; settle a reproduced counterexample with Z3 verdict `Proved`, then `Refuted`; settle a cvc5 `inconclusive` (`SolverInconclusive`) with Z3 `Proved`, `Refuted`, then `Inconclusive`; settle a cvc5 temporal SMT result stopped at the configured memory ceiling (`StoppedAtMemoryLimit`) with Z3 `Proved`, `Refuted`, then `Inconclusive`; settle a cvc5 `incomplete`, `failed`, `unsupported` and `declined` result, and a `replay-parity` `inconclusive`, each with Z3 `Proved`, `Refuted`, then `Inconclusive`; serialize each record (FR-286) and read it back.
13. Settle FR-314-AC-1's accepted certificate, the same proof with no certificate, with one step's rule replaced by `hole`, and FR-314-AC-2's depth-2 query certificate.

14. Read the `bounded-solver`, `inductive-solver` and `insufficient-horizon` vectors of FR-290-AC-18; settle a bounded-solver basis with sufficient coverage and one with insufficient coverage through `hybrid_plugin_proof_record`, and confirm the generic `from_plugin_proof` entry refuses a bounded-solver basis.
15. For a `value-validity` claim with a process provider, exercise each FR-290-AC-20 unusable-counterexample reason in isolation: an assignment id outside the claim parameters, an omitted claim parameter, an id absent from the package graph, an unreadable package graph, and a value whose kind differs from the claim parameter. Then exercise competing defects pairwise: unreadable graph plus unresolved id; unresolved id plus a separate assignment to a known non-parameter; assignment to a known non-parameter plus a missing claim parameter; and a missing claim parameter plus a wrong-kind value for another parameter. For pairs represented by separate assignment entries, run both assignment orders; where one defect is a missing parameter, also move the competing supplied assignment before and after an unrelated valid assignment. Assert the driver emits exactly the higher-priority typed reason in every case, regardless of assignment order, with no partial assignments or provider text; each serialized item has one item-level diagnostic and an inconclusive record with no counterexample/replay. Also settle mapped assignments that replay to a violation and confirm the existing `refuted` path.

Tag the tests `#[trace("TC-774", "<AC id>")]`.

## Expected Results

- Step 1: the plugin record is `proved` with the provider's `BackendId` and certification `trusted`; the `analyze` record's certification is `certified`, naming the EN-5 checker; EN-1's record under partial-order reduction is `proved` with certification `uncertified`, naming EN-1; the positive-check Kani record with satisfied cover is `proved` with basis `bounded-proof`, certification `uncertified` and the Kani backend named. The zero-check and vacuous Kani outcomes, and the positive-check Kani outcome with unsatisfied cover, are `inconclusive` with cause `kani_vacuous_proof`, and carry no proof basis or certification.
- Step 2: `refuted`; `inconclusive` with cause `replay_parity`; `inconclusive` with cause `replay_refused`.
- Step 3: no record is built from the body, and the items settle as FR-291 states.
- Step 4: the plugin text shows `proved` with `trusted` beside it and the JSON holds certification `trusted`; the `uncertified` text shows `proved` with `uncertified` beside it; the positive-check Kani text shows `proved` with `uncertified` beside it.
- Step 5: each accepted vector reads as the value FR-290-AC-5, AC-7 or AC-8 names and settles as stated; bounded-solver is not settled through `from_plugin_proof`; each refused vector returns the refusal and pointer FR-290-AC-6, AC-7 or AC-9 names.
- Step 6: the assignments and refusals of FR-290-AC-10.
- Step 7: each diagnostic carries the code and cause of FR-290's diagnostics table, the item index and the received spelling, every `invalid_result` diagnostic its refusal's pointer as `document_pointer`, and `CertificationNotTrusted`'s `expected` `trusted` and `actual` the received value; each record is `failed` naming the plugin.
- Step 8: the request's members are those FR-290-AC-12 names; `x = 0` settles `refuted` naming the plugin, `x = 5` settles `inconclusive` with `replay-parity`, and the `q` request selects `q` at the item's occurrence, its replay settles `inconclusive` with cause `Verdicts` (`violation`/`success`) and evaluated value `true`, and the item settles `inconclusive` with `replay-parity`.
- Step 9: the tuples and the equality results FR-290-AC-13 gives; the step 8 request carries its item's identity.
- Step 10: `s1.tokens` 200000 and `library.definitions` 9000 with sufficient copied evaluation bounds; the refusals of FR-290-AC-14 in its order, `NotReplayable` settling `inconclusive` and each other `failed` naming the plugin.
- Step 11: `x = 0` settles `refuted` naming the plugin, its request carrying the item's occurrence key and `process-provider` identity; `x = 3` and `p`'s application item settle `inconclusive` with `replay-parity`; `x = 12` settles `inconclusive` with `replay-refused` and `invalid_runtime_input`. The operation-`body` item is refused `NotReplayable` and settles `inconclusive` with `replay-refused` and `unknown_required_feature`.
- Step 12: certified: `proved`, `certified` with `cross_check` verdict `Proved`, then `Refuted`, then `Inconclusive`; uncertified: `proved`, `uncertified` with verdict `Proved`, then `inconclusive` `CrossCheckDisagreement { primary: Proved, cross_check: Refuted }`; with the warning, cvc5's settlement with no `cross_check` and the warning kept; the counterexample: `inconclusive` `CrossCheckDisagreement { primary: Refuted, cross_check: Proved }`, then `refuted` with no `cross_check`; the cvc5 `inconclusive`: `CrossCheckDisagreement { primary: Inconclusive, cross_check }` twice, then `SolverInconclusive` with no `cross_check`; `StoppedAtMemoryLimit` gives the same `CrossCheckDisagreement` for Z3 `Proved` and `Refuted`, and keeps `SolverInconclusive` without `cross_check` for Z3 `Inconclusive`; the `incomplete`, `failed`, `unsupported`, `declined` and `replay-parity` results each keep their own settlement with no `cross_check` and no refusal for every Z3 verdict; each record reads back equal.
- Step 13: `proved`, `certified`; `proved`, `uncertified` twice; `inconclusive`, `CertificateRejected { QueryMismatch, Unrolling }`; each `proved` record has one certification and the SMT `BackendId`.
- Step 14: sufficient bounded-solver coverage settles `proved`, `trusted`; insufficient coverage settles `inconclusive`, `InsufficientHorizon`; `inductive-solver` settles `proved`, `trusted`; the generic `from_plugin_proof` entry refuses bounded-solver.
- Step 15: isolated defects produce their matching closed reason. The competing pairs yield, respectively, `package-graph-unreadable`, `node-id-unresolved`, `assignment-not-claim-parameter`, and `claim-parameter-unassigned`, exactly, despite the lower-priority defect in each pair; both assignment orders yield the same higher-priority reason where assignments are reordered. Each unusable mapping produces exactly one item-level `invalid_result`/`invalid-value` diagnostic with the selected reason; the record is `inconclusive`/`replay-parity`, and neither `counterexample` nor `replay` appears. No root-level diagnostic, terminal-record diagnostic, partial assignment or provider text is added. Mapped assignments that replay to a violation remain `refuted`.
