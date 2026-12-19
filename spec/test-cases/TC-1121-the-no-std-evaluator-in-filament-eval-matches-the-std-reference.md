---
id: TC-1121
title: "The no_std evaluator in filament-eval matches the std reference"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-403
    type: verifies
---
# TC-1121: The no_std evaluator in filament-eval matches the std reference

## Description

Verify FR-403 and FR-279-AC-6. The `no_std` evaluator lives in `filament-eval` with FR-401's
dependency set and reads checked terms without building them. It admits
arguments itself and reads the environment only through its contract. Its
expression entry is exposed through FSL's prepared execution seam. It returns
the std reference's completed semantics, refusal records and deterministic
value/search-limit outcomes,
including FR-262-AC-1 to AC-8, AC-10 and AC-11. Each moved item has one definition. Scope:
FR-403-AC-1 to FR-403-AC-14 and FR-279-AC-6.

## Test Procedure

1. In `agent-ix/filament-eval`, read `filament-eval/Cargo.toml` and run
   `cargo tree -p filament-eval -e features -i filament-checked`.
2. In FSL, compile one fixture crate for each of these paths:
   `fsl_semantics::value::divide`, `fsl_semantics::value::modulo`,
   `fsl_semantics::model::refusal::render_identity` and
   `fsl_semantics::value::supplied::SuppliedRun`. Name each item at its
   new path. Over a package that declares an integer division law,
   evaluate `-7 div 2` and `-7 mod 2` through both evaluators. Call
   `filament_exact::divide` and `filament_exact::modulo` directly with that
   law's profile and identical value bounds.
3. Build FR-401-AC-5's fixture package. Create one registry with the
   `no_std` evaluator from the package's checked graph and one with the
   reference adapter. Make FR-401-AC-5's five registrations, each in a
   fresh registry.
4. Run each FR-403-AC-4 vector through `fsl-eval`'s `filament-eval` entry and
   through `CheckedPackageEvaluation`. Compare completed semantics, refusal
   records (with the same region resolver), and deterministic value/search
   stop details.
5. Build an `ObjectEnvironment` with one recorded population of three
   members. Call a function whose body is
   `allInstances` over its `Population` parameter through both evaluators.
6. Over `filament-eval`'s closure-only environment, call a function with a
   `Population` parameter, passing an unrecorded `PopulationId`. Make the
   same call on the reference over `ObjectEnvironment::new` of the same
   closure.
7. Run FR-262-AC-1 to FR-262-AC-8, AC-10 and AC-11 (including AC-11's
   unresolved, mismatched-maximum and resolved `Population` child requests) through `fsl-eval`'s `filament-eval` entry,
   with AC-1 and AC-2 on a thread with a 512 KiB stack.
8. Admit a population document ten times in each of two member orders. It
   has three members, two of which violate a subsetting edge.
9. Read `fsl-eval/Cargo.toml`, `fsl-eval`'s public exports and source, and
   `filament-eval/src`.
10. Ten times each, through both evaluators: run step 5 over a population
    recorded with its members in descending reference-key order, and run
    FR-262-AC-8's kernel-loss case.
11. Through each evaluator, run a `lookup<T>(p, r) absent undefined` whose
    `r` is absent from the population. Read the undefined result's catalog
    code and fields, and read `FamilyKind::StateModel.catalog_code_prefix()`.
12. Through each evaluator: evaluate the checked expression `x + 1`
    (`x: Int[0, 9]`) with `10` and with `3`; run a chain of three calls under
    an explicit search bound that permits the full chain and one below its
    needed count.
13. Build `pre(allInstances<T>(p))` with `p: Population<T>[3]` through
    `check_postcondition_expression` and begin it on the `no_std`
    evaluator. Build `allInstances<T>(p)` through `check_expression` and
    again through `check_postcondition_expression`. Evaluate each through
    both evaluators over an `ObjectEnvironment` that records `p`'s
    population with three members.
14. Call `function refers(): Boolean pure { protocol Fill }` (the unit
    declares `Fill`) through both evaluators.

## Expected Results

1. The normal dependencies are only `filament-checked`, `filament-semantic-value`,
   `filament-exact`, `filament-walk` and `thiserror`, each with default features
   off. No `construct` feature appears, and no feature gates the evaluator.
2. Each fixture crate fails to compile, and each new path resolves. Both
   evaluators return the same values as the direct
   `filament_exact` calls.
3. Both registries give `Accepted`, `SignatureMismatch`, `Accepted`,
   `CallableNotAdmitted`, `CallableNotAdmitted`.
4. Every compared item is equal:
   - `count(3)` completes with `3`.
   - `d(0)` is located at the `div` node.
   - `f(10)` and the two-argument call of `f` are `CallFailure::Input`,
     the second one `Arity`.
   - `f(3)` over a cancelled execution context returns a stopped result
     preserving the cancellation cause.
   - `f(3)` with a supplied-value run whose handle is already cancelled is
     `CallFailure::Cancelled` from argument admission.
   - A search bound below the needed count yields the same named search-limit
     stop on both evaluators.
5. Both evaluators return the members in the same order.
6. Both return `CallFailure::Input(InputRefusal::WrongValueKind)` naming
   parameter `0`.
7. Each criterion passes with its own specified result. Cross-evaluator parity is asserted only for completed semantics and deterministic value/search-limit outcomes. AC-11's unresolved `Population` child request and its request resolving to declared maximum `4` each end with `CallFailure::Fault` (`filament-eval`, `child-request-not-admitted`), and the resolved one is applied. No depth
   refusal and no stack overflow occur.
8. Every run refuses, naming the violating member with the lowest reference
   key.
9. `fsl-eval` declares no `std` feature and defines no argument admission,
   `call` and `evaluate` use the reference evaluator, and no `filament-eval`
   item is re-exported. `filament-eval/src` holds no name resolution, FR-098
   conversion, model admission, simulation, frame check, clause-set
   combination, separation-check orchestration or value-invariant
   collection, and no entry besides the `Value`-family entry and FR-406's
   clause entry.
10. On every run the members come back ascending. Completed outcomes and losses
    are equal across evaluators; cancellation and other excluded stop details
    are not compared.
11. Both results carry the prefix `state-model` and the `binding` and `key`
    fields that `render_identity` gives. The prefix is SV's constant, and
    `fsl-eval`'s source defines none of the moved cause types.
12. `10` is `CallFailure::Input`; `3` completes with `4`. A search bound
    sufficient for a three-call chain completes; one below the needed count
    yields the same named search-limit result on both evaluators.
13. The `pre(allInstances<T>(p))` postcondition returns
    `CallFailure::Fault` with stage `filament-eval` and invariant
    `outside-value-family` and no body invocation. Each of the
    other two expressions gives equal results from both evaluators over the
    recorded three-member environment.
14. Both return `FamilyResult::Refused` with
    `unknown_required_feature`/`unsupported-feature`, `construct` =
    `protocol`, located at the reference, with equal semantic results.
15. `ExecuteSelection::Expression` prepares an `EntrySelection::Expression`
    for the checked root when present and reaches
    `PreparedEntries::evaluate_expression`. The interpreter result equals
    `CheckedPackageEvaluation::evaluate_with_session_limits`; a supplied
    backend handles the expression through that prepared-entry method, and an
    unsupported selected expression returns its typed unsupported result
    without evaluation.
