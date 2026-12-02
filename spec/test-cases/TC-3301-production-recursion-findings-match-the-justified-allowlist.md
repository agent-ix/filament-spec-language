---
id: TC-3301
title: "Production recursion findings match the justified allowlist"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-356
    type: verifies
---
# TC-3301: Production recursion findings match the justified allowlist

## Description

Verify that the Rust `arch-lint` recursion scan detects the production source
patterns in FR-356-AC-12, fails closed on unclassified or stale findings and
invalid inputs, and produces stable results.

Scope: FR-356-AC-12.

## Test Procedure

1. Run the scan against a fixture tree containing a directly recursive free
   function using a bare call, a directly recursive method using `self`, and
   a directly recursive associated function using `Self::`. Include a
   non-recursive free `fn shadowed() {}` and a same-named method whose bare
   `shadowed()` call resolves to that free function; it is not a method
   recursion candidate. Include a method calling through a receiver field,
   a trait shim delegating to a same-named inherent method, trait
   implementations forwarding to visibly different input forms, and serde
   remote serialize/deserialize shims that call their generated helpers; none
   is a recursion candidate. Include bare calls shadowed by a function parameter,
   closure parameter, local closure binding, nested `fn` item, local `use`
   item, `for` binding, match-arm binding, `if let` and `while let` binding.
   Add identical `fn walk() { walk(); }` definitions in
   `src/first.rs` and `src/second.rs` under the same fixture crate root.
2. Add a recursive struct and enum whose owning recursive field paths pass
   through one or more of `Box<T>`, `Vec<T>`, `Option<T>` and `Arc<T>`. Add a
   recursive aggregate with an explicit `Drop` implementation that drains
   its recursive fields iteratively, a non-owning reference cycle, and
   non-recursive aggregates with the same derived traits. Give the explicit-
   `Drop` aggregate an allowlist entry with reason code
   `tail_or_iterative_equivalent` and evidence `iterative:<drop-helper>` that
   names its iterative drop implementation. Add a second recursive type with
   `pub mod links { pub type Target = crate::Node; pub type Link = Box<Target>; }`,
   `use links::Link as ChildLink`, and a `Node` field of type
   `Vec<Option<Arc<ChildLink>>>`; keep it unallowlisted to prove the alias
   chain is found. Add
   a `self::` recursive type, a recursive type reached by module-relative
   paths, an out-of-line `mod links;` alias chain, and a nested `super::super::`
   path. Add a local recursive `Error` beside fields of type `std::io::Error`
   and `syn::Error`; only the local recursive type is a finding.
3. Put recursive functions and aggregates under `tests/`, an inline
   `#[cfg(test)]` module, a fuzz target, a generated path and a vendor path.
   Add Rust files under `fsl-bench/`, `fsl-proptest-policy/`,
   `fsl-certificate-mutation/`, `fsl-definitional-reference/`,
   `tools/fsl-hybrid-test-provider/`, `tools/qsl3300-drop-profile/` and
   each root `tests/fixtures/` workspace member (`checked-closure-consumer/`,
   `hyper-query-consumer/`, `facade-contract-consumer/` and
   `smt-proof-consumer/`).
4. Run the scan twice against the unchanged fixture input. Add one unlisted
   production finding and rerun. Add an allowlist entry with an allowed reason
   code and matching typed evidence, then rerun. Remove a listed finding but
   keep its entry and rerun. Add duplicate entries, an invalid reason code,
   prose evidence, mismatched evidence tags, an unknown field and empty
   evidence, then rerun. Duplicate a candidate with the same kind, item path
   and source path but a different source line; the scan must diagnose the
   identity collision rather than merge the candidates.
5. Give the scanner a malformed Rust source file and rerun.

The fixture scan uses the same source selection, Rust parsing, finding
identity and allowlist validation as `arch-lint recursion-scan --fsl .` on the
workspace. Findings have a stable identity `(kind, item_path, workspace-relative
source path)`; the fully qualified item path is scoped to its production
source file, and the one-based source line is a reported location, not part
of the identity.
An item path includes enclosing function items and, for trait implementations,
the complete trait input type so distinct implementations have distinct
identities. Method-call resolution excludes calls through receiver fields,
inherent method delegates and visibly different trait input forms. Serde
remote `serialize` and `deserialize` shims that call their generated remote
helpers are not recursive candidates.
Function candidates include direct calls to the containing function and statically resolved mutual call cycles, within or across modules. Add a two-function free-call cycle, a two-method self-call cycle, an acyclic caller of a cycle and a qualified cross-file cycle; only the cycle members are reported. Type candidates are named
structs or enums with a recursive field path through `Box<T>`, `Vec<T>`,
`Option<T>` or `Arc<T>`. The scan resolves local `crate::`, `self::`,
`super::` and module-relative type paths, non-generic named type aliases and
explicit in-crate `use path::Item as Alias` renames through alias chains.
Qualified external paths are not reduced to their last segment. It does not
resolve generic aliases, glob imports, cfg-dependent paths or
macro-generated aliases. An explicit `Drop` implementation does not suppress
a finding: Rust drops the fields after `Drop::drop` returns. Reference and
raw-pointer fields do not create an owning path. Test-only, generated and
vendor source, fuzz targets and those test-only workspace members, including
the four root fixture workspace members, are outside the scan. `xtask`,
`tools/arch-lint`, `tools/fsl-probability-check` and
`fsl-hybrid-reference` are in scope. Macro expansion, dynamic
function calls, recursive calls implemented in another crate, and recursive
wrapper behavior defined outside the four recognized containers are outside
this scan's detection claim.

## Expected Results

- Step 1 reports all three direct function candidates with stable identities
  and source locations, excludes the same-named method's bare call to its
  sibling free function and all calls shadowed by lexical bindings, and
  reports two `fixture::walk` candidates with distinct source paths.
- Step 2 reports the recursive struct, enum and explicit-`Drop` aggregate;
  the last remains a finding even though its typed allowlist entry names the
  iterative field-drain helper. It also reports the unallowlisted `Node`
  aggregate whose cycle is reached through `Target`, `Link` and renamed
  `ChildLink`.
  It does not report the reference-only cycle or non-recursive aggregates.
- Step 3 reports none of the test-only, fuzz-target, generated, vendor or
  listed test-only workspace member candidates.
- Step 4 produces byte-for-byte equivalent findings in both unchanged runs;
  the new unlisted finding fails; a correctly tagged reason/evidence entry
  admits it; the stale entry, duplicate entry, invalid reason code, mismatched
  evidence tag, prose evidence, unknown field and empty evidence each fail
  with a diagnostic naming the entry or finding. Two findings with the same kind
  and item path in separate source files remain distinct candidates and each
  requires its own allowlist entry.
- Step 5 fails with a diagnostic naming the malformed source path; it does
  not skip the file or pass using a partial scan.
