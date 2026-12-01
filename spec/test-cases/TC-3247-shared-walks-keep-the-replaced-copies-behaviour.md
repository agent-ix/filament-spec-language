---
id: TC-3247
title: "Shared walks keep the replaced copies' behaviour"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-356
    type: verifies
---
# TC-3247: Shared walks keep the replaced copies' behaviour

## Description

Verify the behaviour FR-356-AC-10 requires of the shared walks beyond depth:
path order, symbolic links, unreadable paths, the meta-list split and
`#[path]` cycles.

Scope: FR-356-AC-10.

## Test Procedure

1. `rs_files` over a tree holding `a/x.rs`, `a-b/x.rs`, `a.rs` and a
   non-Rust file, then over a missing root.
2. `rs_files` over a tree holding `real/x.rs`, a link `linked` to `real` and
   a link `link.rs` to `real/x.rs`; arch-lint's spine file list over the same
   tree.
3. `meta_members` and syn's `parse_terminated` over: a turbofish value
   `a = f::<A, B>`, a nested list, a trailing comma, an empty list and an
   empty member.
4. xtask's `ModuleWalk` and arch-lint's module index over two files that
   name each other by `#[path]`.

## Expected Results

- Step 1: `[a/x.rs, a-b/x.rs, a.rs]`, in that order; the missing root is
  named in a not-found error.
- Step 2: `rs_files` lists `link.rs` and `real/x.rs` and does not enter
  `linked`; the spine list holds only `real/x.rs`.
- Step 3: for each input both give the same members, or both fail.
- Step 4: each walk fails naming the file whose declaration closes the
  cycle and the file it declares.
