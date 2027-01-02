---
id: TC-3322
title: "Switch temporal liveness routes to TL and preserve refinement graph clients"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-126
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-143
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-430
    type: verifies
---
# TC-3322: Switch temporal liveness routes to TL and preserve refinement graph clients

## Description

Qualify the ordinary and timed temporal routes after they consume the prepared
TL program. Replace only FSL property-automaton progression in routes that
actually use it. FR-143 refinement liveness and timed refinement are mapped
fairness checks over retained graphs, not property-automaton producers; use
them as preservation controls. Do not claim that those graph producers consume
or replace an FSL automaton. Compare published semantic results and canonical
witnesses, and prove that a disconnected TL route refuses without falling back
to the replaced FSL producer.

## Test Procedure

1. **Ordinary liveness (FR-126 TP-4).** Replace the calls from
   `fsl-engine-explicit/src/model_check/liveness.rs::Run::explore` to
   `fsl-eval::automaton::{translate, translate_counted}` and the resulting
   `PropertyAutomaton` progression with the prepared TL program. Use the model
   and counted-protocol liveness product entry points. Cover a fair accepting
   cycle, an unfair cycle, terminal stutter, and a zero-successor property
   branch whose raw model enabledness still contributes to fairness. Use the controls in
   `fsl-analyze/tests/it/liveness.rs` and
   `fsl-analyze/tests/it/analyze_liveness_cli.rs`, including
   `a_behaviour_that_ends_is_the_lasso_whose_loop_is_the_terminal_stutter_step`,
   `a_run_with_no_fair_accepting_component_holds_with_a_component_certificate`,
   and `weak_each_refutes_where_strong_each_proves`. Run
   `en1_source_and_package_refuse_a_disconnected_position_reader_after_selection`
   for the connected and disconnected ordinary route in both input forms.
2. **Refinement liveness (FR-143 TP-5).** Use `check_refinement` and the
   `refinement_liveness.rs`/TC-548 controls for a divergence lasso, hidden
   history, strong abstract fairness, and a case with no `ensure` row. Verify
   the mapped-history fairness result and safety-half result remain unchanged
   while EN-1's TL route is switched. FR-143 does not use a property
   automaton, so do not require TL consumption or disconnect refusal from this
   route; it is a retained-graph boundary control.
3. **Timed temporal claims (FR-430/FR-632).** Replace FSL
   `PositionAutomaton`/`ClockedEdge` progression in the explicit digital-clock
   route (`fsl-engine-explicit/src/model_check/digital.rs::Product`) and the
   zone temporal route (`fsl-engine-zone/src/zone_check/search.rs` and
   `zone_check/liveness.rs`) with the prepared TL program. Keep time stamps,
   delay choice, time divergence, clock resets, invariants, and zones in the
   timed producer. Run an admitted `options.method: digital-clocks` clause and
   an admitted `options.method: zones` clause separately, each in source and checked-package
   form. Use the exact timed liveness cases in TC-1170 and
   `fsl-analyze/tests/it/analyze_timed_cli.rs`, including
   `digital_clocks_settle_mitl_claims_as_zones_do`, for positive-delay
   violation, zero-delay non-violation, and strong fairness over time.
4. **Timed refinement boundary (FR-430).** Use
   `fsl-engine-zone/src/zone_check/refine.rs::check_timed_refinement` and
   TC-1170's positive-delay, zero-delay, and strong-fairness cases to verify
   mapped timed refinement remains on its retained-graph route. It has no
   property-automaton producer to replace or disconnect; do not claim TL
   consumption for it.
5. For each actual TL route (ordinary liveness, digital-clock, and zone
   temporal claims), run connected source and checked-package requests with the
   same clause, subject, and bindings. Confirm each selected route consumes
   its prepared TL program. Disconnect TL execution after route selection in
   each of the six route/input combinations. Require typed TL failure without
   settling a verdict, retrying, or substituting the old FSL automaton.
6. Compare published semantic values, typed errors/findings, canonical branch
   and edge order, first witness/lasso, and public verdict/basis proof
   strength. Permit different internal search orders and graph traversals.
   Do not compare serialized evidence bytes or internal evidence layout. Run
   independent checking or evidence production only in its explicit opt-in
   mode.
7. After the last client of each switched route moves, remove that route's
   FSL property-automaton construction and transition/progression calls. Keep
   shared FSL automaton code until its final production consumer moves. Keep
   the independent checker and replay path, C4 observation/atom reader, model
   and refinement expansion, fairness/SCC/witness algorithms, and timed
   refinement graph and clock/zone machinery.

## Expected Results

Ordinary liveness and the selected digital-clock and zone temporal routes
consume TL. Each preserves the published semantic result, typed
errors/findings, canonical ordering, first witness/lasso, and public verdict
and basis. With TL disconnected, each of those routes returns the typed failure
and produces no verdict; none falls back to FSL. Refinement liveness and timed
refinement retain their mapped-graph behavior and do not claim TL consumption.
Replaced FSL property-progression calls disappear only after their last client
moves. Independent checking and evidence remain explicit opt-ins, and timed
clock/zone behavior remains with the timed producer.
