---
id: FR-1066
title: "Return typed errors from production code"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-059
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-064
    type: references
---
# FR-1066: Return typed errors from production code

## Description

A failure in production code SHALL be a named type that a caller can match.
Production code SHALL NOT use a string as an error type. The
`arch-lint string-errors` check SHALL read the error type argument itself, not
a text pattern, and report each string-typed error.

## Inputs

- The workspace's `cargo metadata` and the sources of its packages.
- `spec/architecture/layering.toml`, which gives every workspace package its
  layer.

## Outputs

- One finding per string-typed error, naming its file, line and type.
- Exit 0 with no finding, exit 1 with findings, and a failing exit above 1 when
  the scan cannot be completed.

## Behavior

Production code is the library and binary targets of every workspace package
whose layer is not `repository-tool`, `acceptance-support` or `test-support`.
Items whose `cfg` requires `test` or `feature = "test-support"`, `#[test]`
items, and test, bench and example targets are outside it.

The error type is the second type argument of `Result`, or the one a `Result`
alias puts there once the use's arguments are substituted into the alias, and
the value of an `Error` or `Err` associated type in an `impl`. A string type is
`String` or `str`, directly or inside a reference, tuple, array, slice,
`Option`, `Vec`, `Box`, `Rc`, `Arc` or `Cow`. `use` renames and `type` aliases
of the same crate are resolved.

The check does not read inside macro bodies, does not resolve an alias declared
in another crate, does not judge a named type that wraps a string, and does not
follow a module path given by `#[cfg_attr(…, path = …)]`.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1066-AC-1 | Run over this workspace, the check scans the production packages the layering policy names and reports no string-typed error. | Test (TC-3305) |
| FR-1066-AC-2 | The check reports `String`, `&str`, `Box<str>`, `Cow<str>`, a tuple or `Option` holding a string, a renamed or aliased string, a `Result` alias that fixes a string or puts the error first, an `Error` or `Err` associated type, a `dyn Fn` return type, a turbofish and code under `cfg(not(test))`. It accepts a string success value, a named error holding strings, a generic alias whose error is a named wrapper, `fmt::Result`, text in comments and literals, test-only and `test-support` items, and the targets and packages outside production. | Test (TC-3305) |
| FR-1066-AC-3 | An unreadable or unparsable source, an unresolved `mod` file or `#[path]` target, a scan that reads no production file, a workspace package without a policy row, a layer the check does not know and a type that takes more than 64 alias substitutions each fail the check; none gives a clean result. | Test (TC-3305) |

## Dependencies

- [FR-059](./FR-059-check-backend-dependency-direction.md) owns the layering
  policy the check reads.
