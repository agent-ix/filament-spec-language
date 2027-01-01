---
id: TC-3322
title: "Switch liveness, refinement, and timed product progression to TL"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-126
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-143
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-430
    type: verifies
---
# TC-3322: Switch liveness, refinement, and timed product progression to TL

## Description

Qualify the three temporal product routes after they consume the prepared TL
program. The switch replaces each route's FSL property-automaton progression;
it does not replace model expansion, refinement mapping, fairness analysis,
graph/SCC/lasso logic, or timed clock and zone operations. Compare semantic
results and ordered witnesses, and prove that a disconnected TL route refuses
without falling back to the replaced FSL producer.

## Test Procedure

1. **Ordinary liveness (FR-126 TP-4).** Replace the calls from
   `fsl-engine-explicit/src/model_check/liveness.rs::Run::explore` to
   `fsl-eval::automaton::{translate, translate_counted}` and the resulting
   `PropertyAutomaton` progression with the prepared TL program. Use the model
   and counted-protocol liveness product entry points. Cover a fair accepting cycle, an unfair cycle,
   terminal stutter, and a zero-successor property branch whose raw model
   enabledness still contributes to fairness. Use the controls in
   `fsl-analyze/tests/it/liveness.rs` and
   `fsl-analyze/tests/it/analyze_liveness_cli.rs`, including
   `a_behaviour_that_ends_is_the_lasso_whose_loop_is_the_terminal_stutter_step`,
   `a_run_with_no_fair_accepting_component_holds_with_a_component_certificate`,
   and `weak_each_refutes_where_strong_each_proves`.
2. **Refinement liveness (FR-143 TP-5).** Exercise the liveness half only after
   the safety half holds. Replace only the FSL `PropertyAutomaton` progression
   that the refinement route uses in EN-1's second phase. Keep mapped abstract
   history and concrete/abstract fairness owned by the refinement route. Use
   `fsl-analyze/tests/it/refinement_liveness.rs` and TC-548 controls for a
   divergence lasso, hidden history, strong abstract fairness, and a case with
   no `ensure` row. Confirm that the safety result remains independently
   reported beside the liveness result.
3. **Timed liveness and refinement (FR-430).** Exercise the digital-clock
   product in `fsl-engine-explicit/src/model_check/digital.rs::Product`, and the
   timed-zone products in `fsl-engine-zone/src/zone_check/{liveness,refine}.rs`.
   Replace their FSL `PositionAutomaton`/`ClockedEdge` property progression with
   the prepared TL program. TL owns only the discrete temporal property
   progression; time stamps, delay choice,
   time-divergence, clock resets, invariants, zones, and abstract mapping stay
   with the timed producer. Use TC-1170 and
   `fsl-analyze/tests/it/timed_refinement_liveness.rs` controls for a positive
   delay loop that violates, a zero-delay loop that does not, and a strong
   fairness case over time. Preserve the original delay-bearing lasso.
4. For each route, run the public source and checked-package request with the
   same clause, subject, bindings, and semantic limits. Confirm that the
   selected ordinary route consumes its prepared TL program. Then disconnect
   TL execution after the route is selected. Require the original request to
   return its typed TL failure without settling a verdict, retrying, or
   substituting the old FSL automaton.
5. Compare semantic values, typed errors, findings, canonical branch and edge
   order, first witness/lasso, and proof strength. Do not compare serialized
   evidence bytes or internal evidence layout. Run independent checking or
   evidence production only in its explicit opt-in mode.
6. After each route is switched and its last client is moved, remove that
   route's FSL property-automaton construction and transition/progression
   calls. Keep shared FSL automaton code until its final production consumer is
   moved. Keep the independent checker and replay path, C4 observation/atom
   reader, model and refinement expansion, fairness/SCC/witness algorithms,
   and timed clock/zone machinery.

## Expected Results

All three routes consume TL on the selected ordinary execution path. With TL
connected, each route preserves its semantic result, typed errors/findings,
canonical branch and edge order, first witness/lasso, and proof strength under
its original model, fairness, mapping, and time semantics. With TL disconnected,
each selected route returns the typed failure and produces no verdict; no route
falls back to FSL. The replaced FSL property-progression calls disappear only
after their last client moves. Independent checking and evidence remain
available as explicit opt-ins, and timed clock/zone behavior remains unchanged.
