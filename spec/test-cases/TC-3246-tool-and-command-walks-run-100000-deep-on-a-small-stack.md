---
id: TC-3246
title: "Tool and command walks run 100,000 deep on a small stack"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-356
    type: verifies
---
# TC-3246: Tool and command walks run 100,000 deep on a small stack

## Description

Verify that the walks of `fsl-command`, `fsl-string-edge`, `tools/arch-lint`
and `xtask` over input-sized data run on `filament-walk`, so a deep input
returns its expected value on a small native stack.

Scope: FR-356-AC-10.

## Test Procedure

Run each step on a thread spawned with a 512 KiB stack, or, for the
directory steps, 42 bytes per directory level rounded up to 16 KiB and at
most 64 KiB. Syntax trees built directly are leaked rather than dropped,
because syn's own `Drop` recursion is out of scope.

1. `arch_lint::walk::use_leaves` on `a::a::…::{b, c as d, *}` with a
   100,000-segment prefix.
2. `token_levels` through arch-lint's `flatten_tokens` and xtask's
   `collect_references` on 100,000 nested `( … )` groups around
   `include!("x.rs")`, lexed by `TokenStream::from_str`.
3. xtask's `WireVisit` on 100,000 nested groups around
   `json!({"type": "transition"})`.
4. `rs_files` on the deepest directory chain `a/…/a/leaf.rs` whose path
   stays 64 bytes under the host's `PATH_MAX` (1,024 bytes on macOS, iOS and
   the BSDs, 4,096 elsewhere) below the temporary directory, its level count
   derived from that limit and the directory's measured length; the step
   fails, naming the directory, when that leaves fewer than 300 levels; the
   `fsl-string-edge` source walk on the same chain plus one symbolic link.
5. `module_items` on 100,000 nested inline modules with `fn t()` innermost.
6. `walk_modules` on 100,000 nested inline modules; then xtask's
   `ModuleWalk` on 2,000 nested inline modules whose innermost declares a
   `#[path]` file that starts a chain of files in one directory, each
   declaring the next by `#[path]`, 2,000 files in all, then the same chain
   with its last file declaring a missing module file.
7. arch-lint's trusted-base type check on a 100,000-deep
   `Box<dyn Tr<Box<dyn Tr<… dyn Fn()>>>>`, and its serde attribute scan on
   100,000 nested `cfg_attr(a, …)` around `serde(with = "m")`.
8. arch-lint's `Index::lookup` on a 100,000-long chain of `pub use`
   re-exports across modules.
9. 100,000-long acyclic chains for `namesake_in`, `mutable_type` (ending in
   `Cell`), `representations`, `value_paths` and `resolve_internal_path`
   (100,000 nested parent resolutions), and a two-segment public path whose
   re-export `resolve_public_path` follows through that same chain.
10. `fsl-command`: 100,000-deep JSON holding one `each`; a 100,000-deep
    checked term; 100,000 one-choice dimensions with limit 1; a
    100,000-link `Dependency` refusal chain; a 100,000-deep `Not` chain
    through the TL entry.
11. A 100,000-deep `Pat::Or` and `Expr::Paren` through `fsl-string-edge`'s
    detector and xtask's `ModelArms::pattern`.

## Expected Results

- Step 1: exactly 3 leaves, each with a prefix of 100,000 segments, kinds
  Name `b`, Rename `c` to `d`, and Glob, in that order.
- Step 2: `includes == ["x.rs"]`; `flatten_tokens` yields 200,000 bracket
  tokens around the inner tokens, in source order.
- Step 3: exactly one `WireTransition` hit.
- Step 4: `[root/a/…/a/leaf.rs]`; the string-edge walk gives
  `["a/…/leaf.rs"]`.
- Step 5: one item with 100,000 ancestor modules.
- Step 6: the 100,000 inline modules close innermost first, the root last;
  `ModuleWalk` records 2,000 files, children before parents and the root
  file last; with the missing module, the walk fails naming the module file
  the last file declares.
- Step 7: exactly one `closure` hit at the given location; the scan records
  exactly `m::serialize` and `m::deserialize`.
- Step 8: the last name resolves to the defining `Resolved::Type`.
- Step 9: each walk returns the chain's named terminal; the public path
  resolves to it too.
- Step 10: `each_count == 1` and `contains_each == true`, and `replace_id`
  rewrites the single leaf id; the checked term's target id; one tuple of
  length 100,000; the innermost clock refusal; the formula text is `!`
  repeated 100,000 times followed by `p0`.
- Step 11: the string operand is found; the innermost expression is
  returned.
- No step overflows the stack.
