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
inventory in the scope and role of its admitted model declaration, reports
each refusal at the artifact's path, line and column, keeps checking after a
refusal, ignores fences of other languages, and is deterministic and
cancellable.

Scope: FR-355-AC-1 to FR-355-AC-12.

## Test Procedure

Fixture: an `entity` artifact `account.md`, id `account`, typed by the
entity module's manifest, whose Properties table declares
`account_id: Integer 1..1` (identity), `verified: Boolean 1..1`,
`suspended: Boolean 1..1`, and `first_order: Integer 1..1` and
`suspended_at: Integer 1..1`, each with presence `optional`, with the two
clauses of FR-355-AC-1 under its Invariants section. Every field type is
one FR-056 admits, so the inventory passes intake. Supply `Shop` as the
inventory's model alias unless specified.

1. Check the fixture inventory.
2. Add the clauses `present(self.verified)`, `self.account_id`,
   `self.nickname` and `self.suspended and`, each under its own clause
   heading, and check.
3. Add to step 1's inventory an `enumeration` artifact `tier.md`, id
   `tier`, typed by the enumeration module's manifest, with the values
   `Standard` and `Gold`, and a namespace with artifact id `Accounts`
   listing `account`. Add to `account` the clause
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
10. Check obsolete or invalid labels from FR-355-AC-10 alone and beside a
    valid Filament fence.
11. Add authored invariants on a record value type and state machine, a
    transition guard, and an operation postcondition. Include the owners
    in `Accounts`. Check under `Shop` and `External`. In separate fences
    substitute either import alias, the namespace display title, or the id
    of a namespace that lists another owner. Include a qualified type
    annotation, reference literal, and quantity literal in the cases that
    refuse at the first qualifier. Check a carried invariant with a fold
    whose type argument names an owner-package alias under each selecting
    model alias, including the alias that coincides with the owner namespace.
12. Run the argv adapter and the command library call over the same
    explicit files and aliases. Call the library once with no artifacts and
    once with no module roots. Check aliases with trivia, a qualified name,
    more than one token, and a reserved model keyword.

Tag the tests `#[trace("TC-901", "FR-355-AC-n")]`.

## Expected Results

- Step 1: two `FenceResult`s, each with no diagnostic.
- Step 2: six `FenceResult`s in document order. The first two are empty.
  `present(self.verified)` has `ill_typed`/`type-mismatch`;
  `self.account_id` has `ill_typed`/`non-boolean-root`;
  `self.nickname` has `ill_typed`/`type-mismatch` for an absent direct field.
  `self.suspended and` has `invalid_syntax`/`unexpected-token` at the end of
  the expression.
  Each refusal names `account.md` and
  the line inside its fence.
- Step 3: intake admits `tier`; the new clause's `FenceResult` has
  no diagnostic; the typed enum-backed sequence query also succeeds; the
  dereference clause also checks with the object owner bound as `self`.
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
- Step 10: an invalid label under Invariants refuses the complete inventory.
- Step 11: both import aliases produce equal results and original
  diagnostic loci. The qualified names through `Accounts` and each owner
  and role check. The unauthorized qualifiers refuse at their authored
  tokens. The fold retains the same canonical type alias under every
  selecting model alias.
- Step 12: the two entries return equal outcomes. Each empty selection
  returns a command refusal, and an invalid model alias prevents a fence report.
