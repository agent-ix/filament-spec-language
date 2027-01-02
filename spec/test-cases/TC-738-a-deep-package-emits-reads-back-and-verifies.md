---
id: TC-738
title: "A deep package emits, reads back and verifies, in the stratified grammar"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-264
    type: verifies
---
# TC-738: A deep package emits, reads back and verifies, in the stratified grammar

## Description

Verify emission and I2 read-back at 100,000 deep, and the stratified body
grammar of every emitted package.

Scope: FR-264-AC-1, FR-264-AC-2, FR-264-AC-6, FR-264-AC-7, FR-264-AC-8, FR-264-AC-9.

## Test Procedure

Run every step on a thread spawned with a 512 KiB stack unless the step says otherwise.

1. Compile a package holding a 100,000-term sum under limits raised to fit
   it, emit it, and read it back through FSL's I2 read with the `i2.*`
   settings raised to fit. Clone the `V2Read`, compare, format for debug and
   drop both.
2. Walk the emitted JSON of every package of the TC-415 corpus (each nested
   expression form at 2 and at 1,000 levels) and of step 1, classifying each body position as Leaf, Group, Member or Body.

3. Emit a checked package once to measure its canonical byte length `N`, then
   emit it at `emit.output_bytes` `N`, `N - 1` and `0` (FR-264-AC-6).
4. Offer the already emitted package to an emit entry at `N - 1`, `0` and `N`,
   and run the compile lifecycle's E4 entry at `N - 1` and `N` (FR-264-AC-7).
5. Emit FR-264-AC-8's sum of 100,000 additions (100,001 terms) under finite
   explicit caller ceilings derived before emission from the checked input
   and fixed schema/body-walk coefficients, as FR-531-AC-41 specifies. Record
   complete canonical bytes, relative body-location entries, and charged native
   strict-read and lending-cursor work against those bounds. With the same
   checked input and other stage ceilings unchanged, set only `emit.output_bytes`
   to an explicit 16777216-byte caller limit and emit again (FR-264-AC-8).
6. Emit a package whose source map or later typed rows are large, at bound `N / 10`
   and at `N - 1`, counting allocations of each emit (FR-264-AC-9).

Tag the tests `#[trace("TC-738", "FR-264-AC-6")]`, `#[trace("TC-738", "FR-264-AC-7")]`, `#[trace("TC-738", "FR-264-AC-1")]`, `#[trace("TC-738", "FR-264-AC-2")]`, `#[trace("TC-738", "FR-264-AC-8")]` and `#[trace("TC-738", "FR-264-AC-9")]`.

## Expected Results

- Step 1: the read verifies at the emitted `package_id`; the clone compares
  equal; formatting and drops complete.
- Step 2: every body is in FR-322's stratified grammar.
- Step 3: bound `N` emits bytes equal to the larger-bound emission; bounds `N - 1`
  and `0` each refuse with `OutputLimit` naming `emit.output_bytes`, the bound and
  minimum needed byte count `N` and `1` respectively, and return no partial package.
- Step 4: the remembered emission is refused at each `B < N` with configured
  bound `B` and minimum needed byte count `B + 1` (including actual 1 at bound 0),
  and returned unchanged at `N`; the
  lifecycle returns `CompileRefusal::Limit` at `N - 1` and emits at `N`.
- Step 5: the sum emits a complete package under its predeclared explicit
  ceilings, with at most 200,000 relative location entries and recorded bytes
  and native work within the declared bounds. With `emit.output_bytes`
  explicitly set to 16777216, it refuses `OutputLimit` naming the setting,
  configured bound 16777216 and minimum needed byte count 16777217, with no
  partial package.
- Step 6: the emit at `N / 10` allocates under two thirds of the emit at
  `N - 1` and returns the same `OutputLimit` refusal.
