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

Scope: FR-255-AC-12, FR-255-AC-13 and FR-255-AC-83.

## Test Procedure

1. For each limits type of FR-255's engine table (`ModelCheckLimits`,
   `ModelCheckRequest`'s method bounds, `ExpansionLimits`, `ExactProbLimits`, `StatisticalLimits`,
   `TimedSampling`, `ZoneCheckLimits`, `CertificateCheckLimits`,
   `ScheduleLimits`, FR-1070's `NativeExecutionLimitsV1`, the monitor run's
   window limit, `hybrid.limits` and `InspectLimits`),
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
   cancellation). Map each `NativeExecutionLimitsV1` field to its FR-255 row
   and exact `model_check.native_execution_*` name. Give the settings operation
   `model_check.max_states=0` and `model_check.witness_samples=0`.
3. Run FR-126-AC-8's `max_states` 2 model check; raise it with the
   settings operation operand `model_check.max_states=3`.
4. Run FR-101-AC-15's exploration with `max_states` 2; run the model check
   of step 3 with the operand `explore.states=3` only.
5. Run FR-126-AC-6's `max_automaton_states` 50 check and FR-254-AC-3's
   `max_sample_steps` 1 run.
6. Omit all six resident-execution overrides from an admitted native
   `analyze` request and a routed `monitor` request. At each owning request
   boundary, observe the effective limits and verify they are respectively
   4096 rows, 268435456 candidate bytes, 1024 staged slots, 268435456 staged
   bytes, 67108864 merge-workspace bytes, and 512 parent/task descriptors, as
   published in FR-255. Then, for each resident-execution setting, give the
   settings operation a valid value and verify that only the matching
   `NativeExecutionLimitsV1` field changes. Pass the setting through an
   admitted native `analyze` request and a routed `monitor` request; verify
   each route receives only that field. Verify that reference `analyze` and
   `monitor` without routed analysis refuse the setting as
   operation-unavailable before work. For each resource, run an exact-need
   case and a one-below case through both routes and read the stop through
   FR-286, comparing the `StopRecord` setting, cause, unit, bound, needed
   amount and nullable position. Compare the coordinator receipt's full
   canonical boundary separately. Also fill, drain, and resume bounded output under the
   same capacities and verify completion without a stop or repeated logical
   charge. For every setting, require the replay CLI to refuse `--limit` as
   operation-unavailable before work, and require a raw `native-replay/1`
   `stage_limits` entry to fail decode as `invalid_runtime_input`/
   `unknown-member` before replay work.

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
- Step 6: omitted overrides resolve to the six FR-255 values at both owning
  request boundaries; each `NativeExecutionLimitsV1` field has one distinct
  `model_check.native_execution_*` name and changes only its corresponding
  field on admitted native analyze and routed monitor paths. Exact-need runs
  complete; one-below runs return the matching typed stop, preserving the
  `StopRecord` members on read-back and the full canonical boundary on the
  coordinator receipt. The replay CLI and raw replay input reject the six
  settings before work. Fill/drain/resume produces no stop or repeated logical
  charge.
