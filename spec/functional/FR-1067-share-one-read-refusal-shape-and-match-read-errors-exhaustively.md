---
id: FR-1067
title: "Share one read-refusal shape and match read errors exhaustively"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1066
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-059
    type: references
---
# FR-1067: Share one read-refusal shape and match read errors exhaustively

## Description

A read refusal in `fsl-replay` that carries only where in the document and why
SHALL use the shared `LocatedReason`, not a type of its own. A `match` over a
read error SHALL name every variant: a read error that gains a variant SHALL
fail to compile at each such `match` and SHALL NOT be mapped to a default. The
`arch-lint read-errors` check SHALL read the field shapes and the arm patterns
from the syntax tree, not a text pattern.

## Inputs

- The workspace's `cargo metadata` and the sources of its packages.
- `spec/architecture/layering.toml`, which gives every workspace package its
  layer.
- `tools/arch-lint/located-reason.baseline`, the sites of the first rule that
  are still outside the shared type: an `origin` section pinned by a
  fingerprint in the check, and a `baseline` section that may only lose rows.

## Outputs

- One finding per site of the first rule outside the baseline, naming its file,
  line and type, one per baseline entry that no site matches, one per baseline
  entry the origin section does not hold, and one when the origin section
  differs from its pin.
- One finding per catch-all arm of the second rule, naming its file, line and
  the read-error type the `match` names.
- Exit 0 with no finding, exit 1 with findings, and a failing exit above 1 when
  the scan cannot be completed.

## Behavior

Production code is as FR-1066 defines it. The check reads the module tree of
each production package from its target roots with the shared module reader.

Rule 1 judges the packages `fsl-replay` names. A struct, or an enum variant,
with named fields is a site when it has exactly two fields: one named `member`,
`path`, `pointer` or `at`, and one named `reason` or `message`, both of type
`String`, `&str` or `Box<str>`. The shared type is not a site.

Rule 2 judges every production package. A `match` has an arm whose pattern
names a read error of the check's list: any path of the pattern, nested
patterns included, whose first segment is the type or a `use` rename of it, or
whose later segment is the type; `Self` inside an `impl` of a listed type; or a
bare variant name in a file that imports the type's variants with `use Type::*`. Such a `match` has no arm without a guard
that is `_`, a lowercase binding, `Err(_)`, `Err(binding)`, or an or-pattern
with one of those. A binding arm that only hands its binding on, as `other =>
other` or `error => Wrapper::Variant(error)`, is accepted.

The check does not read inside macro bodies, does not infer a scrutinee's
type, does not follow a type alias of a listed type, and reads a `use` rename
for the whole file, not by scope. Rule 1 does not report a tuple struct of two
strings or a field of type `Cow<str>` or `Rc<str>`. A foreign enum of the same
name as a listed type is not listed.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1067-AC-1 | Run over this workspace, the check reads the production packages the layering policy names and reports no finding against the committed baseline. | Test (TC-3306) |
| FR-1067-AC-2 | Rule 1 reports a struct and an enum variant that are a location and a reason, however the fields are ordered, and accepts a tuple variant holding the shared type, a variant with a third field, a field that is not a string, the shared type itself, test-only items and packages outside the rule. | Test (TC-3306) |
| FR-1067-AC-3 | A rule 1 site outside the baseline fails, a baseline entry that no site matches fails, a baseline entry the origin section does not hold fails, and a changed origin section fails against its pin. | Test (TC-3306) |
| FR-1067-AC-4 | Rule 2 reports a `_` arm, a binding arm, an `Err(_)` arm and an or-pattern arm in a `match` over a listed read error, including through a renamed import, a nested pattern, `Self` in the `impl` of the read error and a glob-imported variant. It accepts an exhaustive `match`, a forwarding binding arm, a guarded arm, a catch-all under `#[test]` or `cfg(test)`, a `match` over a foreign `ReadError` and a `match` over a `*WireError`. | Test (TC-3306) |
| FR-1067-AC-5 | An unreadable or unparsable source, an unresolved `mod` file or `#[path]` target, a scan that reads no production file, a workspace package without a policy row, and a listed read error its file no longer defines each fail the check; none gives a clean result. | Test (TC-3306) |
| FR-1067-AC-6 | A read refusal folded into the shared type renders the text it rendered before: `{at}: {reason}` for the ledger and request forms, `cannot write the progress ledger: {at}: {reason}`, `outcome schema violation at {at}: {reason}` and `FR-410 schema violation at {at}: {reason}`. | Test (TC-3306) |

## Dependencies

- [FR-1066](./FR-1066-return-typed-errors-from-production-code.md) defines
  production code and shares the module reader.
- [FR-059](./FR-059-check-backend-dependency-direction.md) owns the layering
  policy the check reads.
