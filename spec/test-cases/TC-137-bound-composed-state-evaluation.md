---
id: TC-137
title: "Bound checked-term evaluation values and retained storage"
type: TC
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-049, type: verifies }
  - { target: ix://agent-ix/filament-spec-language/NFR-009, type: verifies }
---
# TC-137: Bound checked-term evaluation values and retained storage

## Description

Scope: FR-049-AC-7 to FR-049-AC-8 and NFR-009-AC-1 to NFR-009-AC-4.

Verify finite value-size and owner-specific storage limits, live-frame stops,
typed diagnostics, no partial completed value, and repeatability on immutable
inputs. Sequential protocol slots use the same execution context as TC-1073
specifies.

## Test Procedure

Use public checked-term and family entry points over admitted checked packages
and immutable inputs. Select fixtures for checked integer and decimal values,
text values, unit paths, nested predicate calls, and collection results. For
each applicable value-size bound, test an exact-fit value and a value one unit
over the bound while holding unrelated limits sufficient. For each storage
owner exercised, test an exact reservation, a reservation one byte over its
bound, release on drop, and unchanged retained state after denial. Record the
setting, bound, needed amount, result location and semantic value independently
of the evaluator's stop record.

Exercise a zero bound where the operation needs a positive amount and verify
that no incomplete result is exposed as a completed value. Retry each stopped
call with limits sufficient for the same immutable package and inputs, then
compare its semantic result with a separately run sufficient case.

On a 512 KiB stack, evaluate a 100,000-record-deep input, a 10,000-call nested
predicate chain admitted by its live-frame bound, and a 10,000-object graph
chain under its graph limits.

For NFR-009-AC-3, use distinct controls for an unrepresentable needed amount
and a physical allocation failure. Both must remain distinguishable from a
configured value or storage limit stop and return no completed value.

## Expected Results

Exact-fit values and reservations complete. A value or storage request beyond
its bound returns a typed stop naming its setting, bound, needed amount and
location, without mutation or a partial completed result. A live-frame denial
occurs before pushing the frame. Retries with sufficient limits complete with
the same semantic value and leave checked packages and runtime inputs
unchanged. Deep-body and graph cases complete without native-stack overflow.
An unrepresentable needed amount, physical allocation failure and configured
limit stop remain distinct typed outcomes. TC-1073 verifies that sequential
protocol slots share the caller's execution context.
