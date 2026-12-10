---
id: FR-272
title: "Fail on a second definition or copy of a canonical type"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-028
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-032
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-271
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-059
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-401
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-037
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-027
    type: depends_on
---
# FR-272: Fail on a second definition or copy of a canonical type

## Description

FSL SHALL provide `cargo xtask canonical-types`, a gate that reads the
canonical set from FR-271's tags and fails when a canonical type has a
namesake inside the workspace, a re-export from a crate other than its
owner, or a same-shaped copy in an ecosystem dependency, as ADR-032 DT-2 to
DT-6 decide. It extends `xtask::definition_scan`. It runs on demand until M-6d
lands, and joins `make ci` in the change after M-6d lands, once it reports
nothing over the FSL workspace (ADR-032 R-1, FR-273-AC-1). No merge gate
waits on IR.

## Inputs

- `cargo metadata` for the workspace the gate runs in: the source root of
  every target of every workspace member (for example `tools/arch-lint`'s
  `[[bin]] path = "main.rs"`), and every resolved package that FR-059's shared
  `graph::classify` assigns to an ecosystem repository, read from its manifest
  directory, and the shared leaf crates `filament-exact`,
  `filament-semantic-value`, `filament-checked` and `filament-eval`, each as its own
  ecosystem repository wherever it is sourced from.
- The shipped source of those directories (test code excluded, as
  `definition_scan` excludes it).

## Outputs

- One finding per violation, naming the canonical type, its definition's
  file and line, the second item's file and line, and the rule
  (`identifier`, `re-export`, `copy`, `wire-label`, `wire-transition`,
  `wire-state`, `wire-mirror`, `checked-type` or FR-271's `tag`). A wire finding names the
  literal, object or struct it flags, its file and line, and the file that
  owns the wire type.
- Exit status 0 when there is no finding, non-zero otherwise.

## Behavior

- If a module-level `struct`, `enum`, `union`, `trait` or `type` alias in a
  workspace member's shipped code has a canonical type's identifier and is
  not that type's tagged definition, then the gate SHALL report an
  `identifier` finding, whatever the item's visibility or shape.
- The gate SHALL apply the `identifier` rule to module-level items only; an
  associated type inside an `impl` or `trait` block is not a module-level
  item.
- If a workspace member other than a canonical type's owner crate has a
  `pub use` of that type whose path is not a path through the owner crate's
  public API (a re-export of a re-export through another crate), or that
  renames it with `as`, then the gate SHALL report a `re-export` finding.
  A glob `pub use v::*` from another workspace crate that defines or
  re-exports the identifier is such a re-export.
- The gate SHALL take a `pub use` path as rooted at a crate only when its
  first segment names a scanned package; a path rooted anywhere else
  (`crate`, `self`, `super` or a child module) re-exports the crate's own
  item, which the `identifier` rule reports.
- The gate SHALL apply the `re-export` rule only to canonical types a
  workspace member owns; a backend's re-export of an FSL type through the
  FSL facade is not a finding (ADR-032 DT-2, DT-5).
- If an item in an ecosystem dependency's shipped code has a canonical
  type's identifier, the same item kind and the same member names in the
  same order (field names of a struct, variant names of an enum, method
  names of a trait), then the gate SHALL report a `copy` finding. The
  comparison ignores documentation, attributes, visibility and the paths of
  member types.
- The gate SHALL scan the shared leaves `filament-exact`,
  `filament-semantic-value`, `filament-checked` and `filament-eval` (the last two from
  the repository `agent-ix/filament-eval`, FR-400 and FR-401), which live in
  their own repositories, as ecosystem dependencies in every run, FSL's
  included, whenever the running workspace's `cargo metadata` resolves them,
  so their tags enter the canonical set, the `copy` rule holds them against
  the running workspace's code, and the `identifier` and `re-export` rules
  never apply inside them; their own one-definition checks belong to their
  repositories. A shared leaf the workspace does not resolve is not scanned
  and is no finding.
- A canonical type tagged in a shared leaf is canonical in every run that
  scans that leaf: `filament_eval::Evaluation`'s tag makes an `Evaluation`
  namesake in an FSL workspace member an `identifier` finding.
- The gate SHALL take the scanned directories from `cargo metadata` and
  FR-059's `graph::classify`, so the same subcommand run in a backend's
  workspace takes FSL's tagged crates as ecosystem dependencies and applies
  the `copy` rule to the backend's own code.
- If a string literal in a workspace member's shipped code equals a label of
  `WireFormat` (ADR-037, FR-027's shared native format catalog), whether it
  is an expression, a `match` or `if let` pattern, or a literal in the
  tokens of any macro invocation (`json!`, `matches!`, `vec!`, `assert_eq!`,
  `format!` and others), and the file is not the one that defines
  `WireFormat`, then the gate SHALL report a `wire-label` finding. A literal
  that only contains a label, a label with another version, a `macro_rules!`
  body, and an item marked `#[cfg(test)]` (any item kind, including an
  associated function or constant, under a `cfg` expression that names `test`
  without `not` or `any`) or `#[test]` are not findings.
- If a `json!` object, at any depth, including a `json!` inside another
  macro's tokens, holds `"type": "transition"` in a file
  other than the one that defines `TransitionIdentity`, then the gate SHALL
  report a `wire-transition` finding; if a `json!` object's only member is
  `"key"` in a file other than the one that defines `StateLocus`, it SHALL
  report a `wire-state` finding.
- If a struct in a workspace member's shipped code derives `Deserialize`,
  carries `#[serde(deny_unknown_fields)]` and no `#[serde(flatten)]` (each
  taken from a plain attribute or from `cfg_attr` as when its condition
  holds), is not tagged canonical, has at least two members, and its serde
  member names (after `rename`, `rename_all`
  and `skip`) equal those of a canonical type that derives `Deserialize` or
  carries a `MEMBERS` const and has at least two members, then the gate SHALL
  report a `wire-mirror` finding, whatever the identifier and the order of
  the members. A one-member set, such as State's `{key}`, is not compared;
  tagging a struct canonical gives it an owner of its own.
- The gate SHALL derive each wire owner from the type: the labels from
  `WireFormat::ALL`, and the file of `WireFormat`, `TransitionIdentity` and
  `StateLocus` from the module path of the type itself.
- If an owner's path does not resolve to exactly one scanned file of a crate
  the run scans, then the gate SHALL fail with an error, and no rule is
  skipped.
- If the run does not scan an owner's crate at all (a backend workspace that
  does not depend on it), then the rule that owner holds has nothing to hold
  there, and the gate reports no error for it.
- Every plain `pub` module-level type item of the shared leaf
  `filament-checked` is a checked type, with no tag
  ([FR-400](FR-400-separate-checked-terms-from-the-checker.md)). If shipped
  code of the root crate or an `fsl-*` member declares (also through a macro)
  a non-private `struct`, `enum`, `union`, `trait` or `type` alias with a
  checked type's name, exports that name with a non-private `use`, gives that
  name to another item with `use ... as`, globs `filament_checked` in a
  non-private `use`, or brings back a retired name of a moved type, then the
  gate SHALL report a `checked-type` finding. An allowed same-named item is an
  entry naming its file, name and reason, with an optional expiry; an expired
  entry, or one that matches nothing, SHALL fail the gate.
- The gate SHALL report every finding it meets before it exits.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-272-AC-1 | Over a fixture workspace whose crate K tags `pub enum Value`: a private `struct Value` in crate W and a `pub(crate) enum Value` in a nested module of W each give an `identifier` finding naming K's definition and theirs; a serde visitor's `type Value = T;` inside an `impl` in W, and a `struct Value` inside W's `#[cfg(test)]` module, give none. In crate W, `pub use v::Value`, where crate V has `pub use k::Value`, `pub use k::Value as Datum` and `pub use v::*` each give a `re-export` finding; `mod m; pub use m::Value;` in W gives only the `identifier` finding for `m`'s `Value`; `pub use k::Value` in W, a path through K's public API where K defines `Value` in a private module and re-exports it at its root, gives none. A `struct Outcome` in a workspace member whose only target is `[[bin]] path = "main.rs"` outside `src/` gives an `identifier` finding when K tags `Outcome`. | Test (TC-747) |
| FR-272-AC-2 | Over a fixture `cargo metadata` whose ecosystem package E sits beside K: an `enum ComparisonOperator` in E whose variants match K's tagged one in name and order gives a `copy` finding, and still does with E's docs, derives, visibility and member type paths changed; with one variant renamed (`LessEqual` for `LessOrEqual`), with two variants swapped, or as a `struct` with those field names, it gives none. A package outside the ecosystem holding the same copy gives none. | Test (TC-747) |
| FR-272-AC-3 | Backend run: a fixture backend workspace that depends on K as an ecosystem package and defines its own `pub enum Value` with K's variant names gives a `copy` finding in the backend's run, and its `pub use fsl_replay::Value as Kernel` through FSL's facade gives none. Over the FSL workspace, `filament-contract-model`'s `ValueType` gives no `copy` finding, because its members differ from the tagged kernel `ValueType`. | Test (TC-747) |
| FR-272-AC-4 | Two planted namesakes give two findings in one run, each naming both locations and its rule, and the gate exits non-zero; a fixture with no namesake, re-export or copy exits 0. | Test (TC-747) |
| FR-272-AC-5 | Over a fixture `cargo metadata` in which `filament-eval` and `filament-checked` resolve from a git source outside the ecosystem repositories FR-059's `graph::classify` names: `filament-eval` tagging `pub struct Evaluation` puts `Evaluation` in the canonical set, a `struct Evaluation` in a workspace member gives an `identifier` finding naming both locations, a `struct Evaluation` with the same field names in another ecosystem package gives a `copy` finding, and a second `Evaluation` inside `filament-eval` itself gives none; a struct in `filament-checked` matching a canonical type tagged in the workspace by name and member names gives a `copy` finding; with neither crate resolved, the run scans neither and reports no finding for them. | Test (TC-747) |
| FR-272-AC-6 | Over a fixture whose owner file holds the label `native-run/1`: the literal `"native-run/1"` as an expression, as a `match` pattern, as an `if let` pattern, as a value in a `json!` object and inside `matches!`, `vec!` and `assert_eq!` each give a `wire-label` finding naming the owner file and the literal's line; the owner file, `"see native-run/1 here"`, `"native-run/9"`, `WireFormat::RunRequest.as_str()`, a `macro_rules!` body, a `#[cfg(test)]` module, constant or associated function, `#[cfg(all(test, ..))]` and a `#[test]` function give none. Over the FSL workspace the rule gives no finding. | Test (TC-747) |
| FR-272-AC-7 | A `json!` object, also one inside `vec!`, holding `"type": "transition"`, including one nested in an array or object, gives a `wire-transition` finding; a `json!` object whose only member is `"key"`, including a nested one, gives a `wire-state` finding; `"kind": "transition"`, `"type": "transitions"`, `{"key": k, "type": "x"}` and the owners' own files give none. | Test (TC-747) |
| FR-272-AC-8 | A strict `Deserialize` struct, also one that derives it through `cfg_attr`, whose serde member names equal a canonical type's of two or more members, whatever its identifier, member order or `rename`, gives a `wire-mirror` finding naming the canonical type, for a canonical type that derives `Deserialize` and for one that carries a `MEMBERS` const; a one-member struct (even with State's member `key`), a lenient struct, a struct with a further member and a struct with `flatten` give none. | Test (TC-747) |
| FR-272-AC-9 | The owners are read from the types: the labels equal `WireFormat::ALL`'s, and the three owner files are those of `WireFormat`, `TransitionIdentity` and `StateLocus`. An owner whose module resolves to no file of a scanned crate, or to two files (`m.rs` and `m/mod.rs`), fails the gate with an error and no rule is skipped; an owner whose crate the run does not scan gives no error and no finding for its rule. The FSL workspace scans all three owner crates. | Test (TC-747) |
| FR-272-AC-10 | Over a fixture whose `filament-checked` declares `pub struct CheckedBody`, a second `CheckedBody` in an FSL crate with different members and no tag anywhere gives a `checked-type` finding naming its file, and so do a re-export of the name and a rename onto it; a private item of that name gives none. Over the FSL workspace the rule gives no finding. | Test (TC-747) |

## Dependencies

- [ADR-032](../decisions/ADR-032-checked-input-and-duplicate-canonical-type-gates.md)
  DT-2 to DT-6 and ruling R-1.
- [FR-271](FR-271-tag-canonical-types-at-their-definition.md) (the tag and
  the canonical set), [FR-273](FR-273-resolve-each-canonical-type-namesake.md)
  (the namesakes the gate reports on main),
  [FR-059](FR-059-check-backend-dependency-direction.md) (ecosystem
  classification, `graph::classify`),
  [FR-400](FR-400-separate-checked-terms-from-the-checker.md) and
  [FR-401](FR-401-host-the-evaluation-interface-in-the-filament-eval-leaf.md)
  (the `filament-checked` and `filament-eval` shared leaves),
  [ADR-037](../decisions/ADR-037-one-declared-type-per-wire-format.md) (one
  declared type per wire format, the owner table the wire rules enforce) and
  [FR-027](FR-027-export-compiled-native-package.md) (the shared native format
  catalog).

## References

- Owning ticket: Linear QSL-391. Implementation: Linear QSL-13.
- The backend lint gates that run the subcommand:
  agent-ix/filament-contract-runtime#56 and agent-ix/filament-contract-codegen#89.
