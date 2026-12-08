---
id: NFR-144
org: agent-ix
title: "Keep test support out of shipped builds and define each shared fixture once"
type: NFR
quality_attribute: maintainability
relationships: []
---
# NFR-144: Keep test support out of shipped builds and define each shared fixture once

## Statement

The repository SHALL compile, with `test-support` off, the library and binaries
of every workspace crate that declares that feature, keep the feature out of
every shipped build, and hold one definition of each layer's shared
checked-package fixture.

## Scope

`make check-test-support-off`, which `make ci` runs, holds one
`cargo check --locked -p <crate> --lib --bins` command for each workspace
member whose manifest declares `test-support`. Such a command leaves
dev-dependencies out of the build, so the feature stays off. It is a compile
check: it does not report code that only `test-support` reaches, which shows as
a warning.

A shipped build is one reached through a default feature, a normal or build
dependency, or a feature other than `test-support`.

The shared fixtures are the `World` of `fsl-eval`'s integration tests, the
`World` of the `fsl-analyze` test files and the other test crates that include
them, and the producer and consumer pair of the composition tests. A test may
keep further data next to a shared fixture. A different shape is listed with
the property that makes it different.

## Rationale

A workspace test build unifies features, so it cannot show that a crate
compiles with `test-support` off. A copied fixture has to be edited by hand
whenever a compile entry point changes, and copies drift apart.

## Measurement and Evaluation

| Metric | Target | Threshold | Method |
| --- | --- | --- | --- |
| Declaring crates without an isolated feature-off command | 0 | 0 | unit-testing |
| Shipped dependency or feature edges that enable `test-support` | 0 | 0 | unit-testing |
| Unlisted shared-fixture definitions or copied compile and snapshot code | 0 | 0 | unit-testing |

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| NFR-144-AC-1 | The crates named by the commands of `make check-test-support-off` are exactly the workspace members that declare a `test-support` feature, each command checks one crate's library and binaries with no feature selected, and `make ci` includes the target. | unit-testing |
| NFR-144-AC-2 | No workspace member enables `test-support` through a default feature, a normal or build dependency, or a feature other than `test-support`. | unit-testing |
| NFR-144-AC-3 | Every `struct World` in the workspace is listed with the property that gives it its shape; a `World` type alias outside a shared fixture names a shared fixture; and the files that use the `fsl-analyze` fixture hold no state-snapshot format literal and no call that builds parsed forms from a parsed unit. | unit-testing |

## Verification

Unit tests read `cargo metadata` and the root `Makefile` for the first two
criteria, and walk the workspace sources for the third. Each has a negative
case.
