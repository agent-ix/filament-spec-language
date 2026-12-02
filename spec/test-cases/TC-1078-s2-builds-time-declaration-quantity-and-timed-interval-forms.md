---
id: TC-1078
title: "S1 and S2 parse and build time declarations, quantity literals and timed intervals"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-393
    type: verifies
---
# TC-1078: S1 and S2 parse and build time declarations, quantity literals and timed intervals

## Description

Verify that S1 parses and S2 builds the `time-decl`, `time-invariant`, `urgent-decl`, `Clock` type, `quantity-literal` and `timed-interval` forms, dispatches each leading token to its one production, keeps the contextual words usable as identifiers, rejects mixed interval bounds, builds the same forms under every facet selection, and defers every meaning check to S3.

Scope: FR-393-AC-1 to FR-393-AC-10.

## Test Procedure

Fixtures: the declarations of FR-393-AC-1; a unit with a field named `time` and a parameter named `period`; a unit with two `time` declarations; the claims of FR-393-AC-3 to FR-393-AC-5; the `Rpc` unit with no facet selected and with the complete facets selected; units with `x: Clock`, `x: M::Clock` and an unqualified type declaration named `Clock`.

1. Build the AC-1 unit and read back each form, its order and its whole-form span.
2. Dispatch units beginning `time invariant`, `time` and `urgent`; build the unit with the `time` field and `period` parameter.
3. Parse the three claims of FR-393-AC-3 and `eventually[0,3] holds(p)`; read each operator's interval.
4. Build `eventually[0 s, 0.003 s] holds(p)`, `eventually(2 ms, 2 ms] holds(p)`, `eventually[3 ms, 2 ms] holds(p)` and the two-`time` unit; parse `eventually[0 ms, x] holds(p)`.
5. Parse `eventually[0, 3 ms] holds(p)` and `eventually[0 ms, 3] holds(p)`; build `always [2 s, *] holds(p)`.
6. Build the `Rpc` unit under both facet selections and compare the forms.
7. Build the three `Clock` units.
8. Build the same declarations under no facet and under the complete facets, including a tuple with a `Clock` element and a union case with a `Clock` payload. Observe the S1/S2 forms, then submit the tuple and union declarations separately through checked-package intake under the complete facets.
9. Build `time invariant All when { true } { forall(e in self.ts: e.x <= 9 ms) and self.x < 12 ms }` and the corresponding form with `exists`; inspect the invariant bound variants, source order, binder, collection, clock, comparison, quantity and spans.

10. Build the dense and tick forms of `time M::Pair`, the bare selected
    alias and source-object forms, a reserved model-owned member spelling,
    and `time M::Pair::extra dense unit ms;`; compare both facet selections
    and every model/owner/whole-form source span.

Tag the tests `#[trace("TC-1078", "FR-393-AC-n")]`.

## Expected Results

- Step 10: the model and optional owner fields, spans and source forms of
  FR-393-AC-10. The third segment refuses at S1; valid forms receive no
  model-resolution or facet diagnostic from S1/S2.

- Step 1: the forms of FR-393-AC-1, `TypeForm::Clock` for `x`, each form with its source span; `Tick{Call::send, 1/2 ms}` for the tick declaration.
- Step 2: exactly one call each, to `time_invariant`, `time_decl` and `urgent_decl`; the `time` and `period` names build as identifiers.
- Step 3: `Some(Timed)` with flags `(true, false)` and `(false, true)`, `None`, and `Some(Steps{0, Finite(3)})`.
- Step 4: upper magnitude `3/1000`; the next three build; `eventually[0 ms, x]` fails at S1 at `x`'s span with no form.
- Step 5: a parse diagnostic at `3 ms` and `3` respectively, no form; the open-ended interval builds as a timed interval with lower quantity `2 s` and open upper end.
- Step 6: equal forms and no facet diagnostic.
- Step 7: `TypeForm::Clock`; a named type form with no `TypeForm::Clock`; a parse diagnostic at the declared name.
- Step 8: S1/S2 build `TypeForm::Clock` at the tuple and union positions with the span of the `Clock` word, under both facet selections, without an S1/S2 diagnostic (FR-393-AC-8). At checked-package intake, the tuple position refuses `invalid_model_binding`/`malformed-declaration` at its `typeRef` under FSpec FR-322; the union payload refuses `unsupported_construct`/`declaration-form` at node `ix://<package identity>/variant/Tier-Gold`, path `Variant.payloadType`, under FSpec FR-154-AC-25 and FR-208-AC-15. Neither package is admitted.
- Step 9: the ordinary bound precedes the quantified `ForAll` item as written; the quantified item carries its binder, collection, clock, non-strict comparison, quantity and whole source span. The parallel `Exists` input builds the same typed quantified form with its quantifier kind retained and no S1/S2 diagnostic; S3 owns its invariant-shape refusal (FR-393-AC-9).
