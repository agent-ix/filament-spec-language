---
id: TC-901
title: "The Filament fences of spec artifacts are checked against the objects they declare"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-355
    type: verifies
---
# TC-901: The Filament fences of spec artifacts are checked against the objects they declare

## Description

Verify that `check_fences` checks every `filament` fence of an artifact
inventory as a state invariant of the object its artifact declares, reports
each refusal at the artifact's path, line and column, keeps checking after a
refusal, ignores fences of other languages, and is deterministic and
cancellable.

Scope: FR-355-AC-1 to FR-355-AC-9.

## Test Procedure

Fixture: an `entity` artifact `account.md`, id `account`, typed by the
entity module's manifest, whose Properties table declares
`account_id: Integer 1..1` (identity), `verified: Boolean 1..1`,
`suspended: Boolean 1..1`, and `first_order: Integer 1..1` and
`suspended_at: Integer 1..1`, each with presence `optional`, with the two
clauses of FR-355-AC-1 under its Invariants section. Every field type is
one FR-056 admits, so the inventory passes intake. Every check uses the
alias `Accounts`.

1. Check the fixture inventory.
2. Add the clauses `present(self.verified)`, `self.account_id`,
   `self.nickname` and `self.suspended and`, each under its own clause
   heading, and check.
3. Add to step 1's inventory an `enumeration` artifact `tier.md`, id
   `tier`, typed by the enumeration module's manifest, with the values
   `Standard` and `Gold`, and to `account` the clause
   `self.verified implies Accounts::tier::Gold = Accounts::tier::Gold`,
   `let tiers: Sequence<Accounts::tier>[1, 1] = sequence[Accounts::tier::Gold]
   in size(filter(x in tiers: true)) = 1`, and `deref(self).verified`; check.
4. Write the `present(self.verified)` fence of step 2 with an indented
   first line holding only `true and` and the expression on its second
   line; check it with CRLF line endings, then with LF line endings.
5. Check an artifact whose only fence is labelled `text`; then an artifact
   with a `filament` fence whose frontmatter names the object type `gadget`,
   which no supplied manifest declares.
6. Check step 2's inventory twice; then check it with a cancelled `Cancel`.
7. Separately check an inventory refused by FR-056, an inventory whose fence
   extraction is unavailable, and an inventory whose configured check limit
   is reached after an earlier fence could otherwise have been checked.
8. Record the verification and offset-translation calls for every extracted
   `filament` fence body; assert each body's `SourceMap::verify` runs before the
   first offset translation, and a failed verification leaves its offsets
   untranslated.
9. Inspect `check_fences` and its callees for reads of filesystem paths,
   process environment, clocks, and search locations outside the operation's
   explicit inputs.

Tag the tests `#[trace("TC-901", "FR-355-AC-n")]`.

## Expected Results

- Step 1: two `FenceResult`s, each with no diagnostic.
- Step 2: six `FenceResult`s in document order. The first two are empty.
  `present(self.verified)` has `ill_typed`/`type-mismatch`;
  `self.account_id` has `ill_typed`/`non-boolean-root`;
  `self.nickname` has `ill_typed`/`type-mismatch` for an absent direct field
  under Value Complete (FR-361-AC-13, FR-110); `self.suspended and` has
  `invalid_syntax`/`unexpected-token` at the generated invariant boundary.
  Each refusal names `account.md` and
  the line inside its fence.
- Step 3: intake admits `tier`; the new clause's `FenceResult` has
  no diagnostic; the typed enum-backed sequence query also succeeds; the
  dereference clause has `unsupported_construct`/`expression-form` because
  Value Complete omits dereference (FR-361 item 17, FR-361-AC-13; FR-110).
  The first two `FenceResult`s are empty.
- Step 4: in both encodings, the refusal names the artifact line of the
  fence's second body line and the column of `present`.
- Step 5: no `FenceResult` for the `text` fence; one `FenceResult` with
  `missing_declaration`/`missing-name` naming the second artifact's id.
- Step 6: equal reports; then `StageFailure::Cancelled` and no report.
- Step 7: each input returns its corresponding typed whole-inventory
  `StageFailure`; none returns a `FenceReport` or partial `FenceResult`s.
- Step 8: each body's source-map verification precedes translation; a failed
  verification leaves that body's offsets untranslated.
- Step 9: the operation and its callees make no such reads beyond explicit
  inputs.
