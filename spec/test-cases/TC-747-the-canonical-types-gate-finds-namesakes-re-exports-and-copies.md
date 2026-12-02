---
id: TC-747
title: "The canonical-types gate finds namesakes, re-exports and same-shaped copies"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-272
    type: verifies
---
# TC-747: The canonical-types gate finds namesakes, re-exports and same-shaped copies

## Description

Verify FR-272's identifier, re-export and copy rules, its exclusions, a
backend-workspace run and its reporting, over fixture workspaces and the FSL
workspace.

Scope: FR-272-AC-1 to FR-272-AC-9.

## Test Procedure

1. Fixture workspace: crate K tags `pub enum Value`; crate W holds, one per
   run, a private `struct Value`; a `pub(crate) enum Value` in a nested
   module; `impl<'de> Visitor<'de> for V { type Value = T; … }`; a `struct
   Value` in `#[cfg(test)] mod tests`; `pub use v::Value;` where crate V
   holds `pub use k::Value;`; `pub use k::Value as Datum;`; `pub use
   k::Value;`; `pub use v::*;`; `mod m; pub use m::Value;` with `m`
   defining `pub struct Value`. Then K itself holds `pub use self::value::Value;`. Then K
   tags `pub struct Outcome` and a workspace member whose only target is
   `[[bin]] path = "main.rs"` outside `src/` holds `struct Outcome`.
2. Fixture `cargo metadata` with K a workspace member tagging `pub enum
   ComparisonOperator` and E an ecosystem package holding, one per run, an
   enum with K's variant names in order; the same with docs, derives,
   visibility and member type paths changed; with `LessEqual` for
   `LessOrEqual`; with two variants swapped; a `struct` with those field
   names. Then the same copy in a package outside the ecosystem.
3. A fixture backend workspace depending on K as an ecosystem package and
   defining `pub enum Value` with K's variants and holding
   `pub use fsl_replay::Value as Kernel;`, where the FSL facade
   `fsl-replay` holds `pub use filament_exact::Value;`. Then run the gate over
   the FSL workspace and read the `filament-contract-model` findings.
4. Plant two namesakes in W in one run; run over a fixture with none.
5. Fixture `cargo metadata` in which `filament-eval` and `filament-checked`
   resolve from a git source outside `graph::classify`'s ecosystem
   repositories: `filament-eval` tags `pub struct Evaluation`; a workspace
   member holds `struct Evaluation`; another ecosystem package holds a
   `struct Evaluation` with the tagged one's field names; `filament-eval` holds a
   second `Evaluation`; `filament-checked` holds a struct matching a canonical
   type the workspace tags. Then the same fixture with neither crate
   resolved.

6. A fixture whose label owner file holds `native-run/1`: a member holds the
   literal as an expression, as a `match` pattern, as an `if let` pattern and
   in a `json!` object; then a substring, `native-run/9`, `as_str()`, a
   `macro_rules!` body, a `#[cfg(test)]` module.
7. A member holds `json!` objects with `"type": "transition"`, one in an
   array, `"key"` alone, one nested; then `"kind": "transition"`,
   `"type": "transitions"` and `{"key", "type"}`.
8. A member holds strict `Deserialize` structs whose members equal a tagged
   derived type's and a tagged `MEMBERS` type's, reordered and renamed; then
   a one-member, a lenient, an extended and a `flatten` struct; the same through `cfg_attr`.
9. Owners that resolve to no file of a scanned crate and to two files, and an owner in an unscanned crate;
   then the FSL workspace's own owners and findings.

Tag the tests `#[trace("TC-747", "FR-272-AC-n")]`.

## Expected Results

- Step 1: `identifier` findings for the first two plants naming both
  locations; none for the associated type or the test-module struct; a
  `re-export` finding for W's re-export of V's re-export, for its `as`
  rename and for its glob of V; none for W's `pub use k::Value` or for K's;
  only the `identifier` finding for `m`'s `Value`; an `identifier`
  finding for the `[[bin]]` member's `Outcome`.
- Step 2: `copy` findings for the first two; none for the other three; none
  outside the ecosystem.
- Step 3: one `copy` finding in the backend run and none for the facade
  re-export; `ValueType` is in the canonical set and IR's `ValueType` gives
  no `copy` finding.
- Step 4: two findings, each with both locations and its rule, and a
  non-zero exit; then exit 0.
- Step 5: `Evaluation` is in the canonical set; an `identifier` finding for
  the workspace member's `Evaluation` naming both locations; a `copy`
  finding for the other ecosystem package's; none for `filament-eval`'s second
  `Evaluation`; a `copy` finding for `filament-checked`'s struct. Without the
  two crates resolved, no finding names either.
- Step 6: `wire-label` findings at the four plants, each naming the owner
  file; none for the rest.
- Step 7: `wire-transition` findings for the plain and the nested object;
  `wire-state` findings for the sole-`key` objects; none for the rest.
- Step 8: `wire-mirror` findings naming each canonical type; none for the
  lenient, extended and `flatten` structs.
- Step 9: an error naming the owner for a scanned crate's unresolved owner; none for the unscanned crate; for the FSL
  workspace, owners read from the types and no wire finding.
