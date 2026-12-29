---
id: TC-1161
title: "Every engine and typed-operation limit has a schema-conformant name and setting"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: verifies
---
# TC-1161: Every engine and typed-operation limit has a schema-conformant name and setting

## Description

Verify FR-255's engine table and typed inspection operation: each limits
type maps every member to one limit name and one dotted setting name matching
the backend-provider `LimitName` and `SettingName` patterns; a stopped engine
item names that pair; a typed-view limit is reported by the lifecycle
operation; and `model_check.max_states` and `explore.states` raise different
limits.

Scope: FR-255-AC-12, FR-255-AC-13, FR-255-AC-83.

## Test Procedure

1. For each limits type of FR-255's engine table (`ModelCheckLimits`,
   `ModelCheckRequest`'s method bounds, `ExpansionLimits`, `ExactProbLimits`, `StatisticalLimits`,
   `TimedSampling`, `ZoneCheckLimits`, `CertificateCheckLimits`,
   `ScheduleLimits`, FR-1070's `NativeExecutionLimitsV1`, the monitor run's
   window limit, `hybrid.limits` and
   `InspectLimits`),
   read its mapping from each limit member (not `TimedSampling`'s `q`; for
   `ExactProbLimits`, only the three product-bound `model` members) to its
   names and match each name against the two patterns; verify
   `InspectLimits.max_view_entries` maps to (`max_view_entries`,
   `inspect.max_view_entries`) and that the settings operation sets its
   default to 10000000 and accepts a positive configured value; for the three
   method bounds, check that their V-6 stops name the member and its value
   (FR-209, FR-225) and that the settings operation raises each by its row's
   setting; collect every setting name of the settings and engine tables.
2. For each engine limit enum, map every variant that names a member of
   the engine's limits types through its limit-name and setting-name
   functions; skip the variants outside those types (`Time`, `ClauseMeter`,
   cancellation). Give the settings operation
   `model_check.max_states=0` and `model_check.witness_samples=0`. Map each
   `NativeExecutionCapacityV1` variant to its field and exact
   `model_check.native_execution_*` setting name from FR-1070.
3. Run FR-126-AC-8's `max_states` 2 model check; raise it with the
   settings operation operand `model_check.max_states=3`.
4. Run FR-101-AC-15's exploration with `max_states` 2; run the model check
   of step 3 with the operand `explore.states=3` only.
5. Run FR-126-AC-6's `max_automaton_states` 50 check and FR-254-AC-3's
   `max_sample_steps` 1 run.
6. For each of FR-1070's six `model_check.native_execution_*` rows, give the
   settings operation a valid value and verify that only the matching
   `NativeExecutionLimitsV1` field changes. Also pass each setting through an
   admitted native `analyze` request and a routed `monitor` request, verifying
   that each selected native EN-1 route receives only its matching field. Then
   run fixtures through both routes whose measured requirement equals the
   configured count/byte value, and repeat through both at one below the
   measured need. Read each returned stop through
   FR-286 and compare setting, cause, unit, bound, needed amount, and canonical
   logical position. Run the identical fixture at equal capacities with
   bounded output that fills, drains, and resumes; it must complete without a
   capacity stop or repeated logical charge. For each setting, pass it through
   the replay CLI `--limit` surface and require operation-unavailable refusal
   naming the setting before work. Separately put it in a raw
   `native-replay/1` `stage_limits` object and require decode-time
   `invalid_runtime_input`/`unknown-member` naming that member before replay
   work.

Tag the tests `#[trace("TC-1161", "<criterion>")]`.

## Expected Results

- Step 1: every name matches its pattern; the mapping equals the table
  rows, `ExactProbLimits.model`'s members giving the `exact_prob.*` product
  rows and `InspectLimits.max_view_entries` giving
  `inspect.max_view_entries`; no setting name repeats across the three tables.
- Step 2: each mapped variant's pair is its member's row; `max_states=0`
  is a usage refusal naming the operand, `witness_samples=0` returns
  `witness_samples` 0.
- Step 3: `incomplete`, `LimitReached{limit: max_states, value: 2,
  setting: model_check.max_states}`; the raised run passes the limit.
- Step 4: `Outcome::Bounded` at `Limit::States`, value 2, setting
  `explore.states`; the model check given only `explore.states=3` runs
  with `max_states` at its default 10000000.
- Step 5: `model_check.max_automaton_states` and
  `statistical.max_sample_steps` are named.
- FR-255-AC-83: all six `NativeExecutionLimitsV1` fields have distinct
  `model_check.native_execution_*` setting names. Each exact-need run
  completes; one below need stops with the matching FR-286 cause/unit and
  strict read-back preserves setting, bound, needed amount and position.
  Both admitted native `analyze` and routed `monitor` paths change only the
  matching field. The replay CLI gives operation-unavailable; raw
  `native-replay/1` `stage_limits` gives decode-time
  `invalid_runtime_input`/`unknown-member`. A fill/drain/resume case under
  sufficient limits completes without a stop or repeated logical charge.
