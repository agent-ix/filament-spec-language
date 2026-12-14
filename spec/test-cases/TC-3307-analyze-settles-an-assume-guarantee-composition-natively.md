---
id: TC-3307
title: "Analyze settles an assume-guarantee composition natively"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1044
    type: verifies
---
# TC-3307: Analyze settles an assume-guarantee composition natively

## Description

Verify that `fsl analyze` settles an `assume-guarantee` composition with the
native composition backend after its premise items, by FSpec FR-176 rule AG-1,
while the other three rules keep the routed provider path (FR-1044-AC-2,
AC-5, AC-8, AC-9, AC-11, AC-12, AC-14, AC-17 to AC-20).

## Test Procedure

Use FR-1044's fixture units `test/system`, `test/system-scope`,
`test/part-a`, `test/part-b`, `test/part-c`, `test/part-w`, `test/part-g`
and `test/counter`, the declarations the fixture names, and the
recording provider fixture. Run each request through `fsl analyze`, machine
mode:

1. Select `SysPR`, `SysRT` and `SysAG`, one per request (AC-2).
2. Select `SysRely`, then `SysAGRely` (AC-5).
3. Select `Sys` twice and then `SysAGRely` in one request (AC-8).
4. Replace `test/part-b`'s `Capped` by `always holds(c.value <= 2)` and select
   `Sys`, then `SysAG` (AC-9).
5. Register the provider fixture and select `Sys`, `SysRely`, `SysAG` and
   `SysAGRely`; record every request the fixture receives (AC-11).
6. With the provider fixture answering `proved` for `Sys`, run with both
   premises proved and with step 4's refuted `Capped`; exercise the guard seam
   cases AC-12 names (AC-12).
7. Run AC-14's provider cases over `SysAbsentIf`; then select `SysAbsent`
   with and without the provider fixture (AC-14).
8. Over `test/system-scope`, select `SysAGSubj`, then `SysAGWindow` (AC-17).
9. Read `SysAGRely`'s item from step 2; compute the SHA-256 digest of the
   request's canonical RFC 8785 bytes and of `start`'s bytes independently
   (the default subject's universe is `start` itself); then rerun with the certified-proof
   requirement (AC-18).
10. Over `test/system-scope` select `SysAGLive`. For `SysAG`, `SysAGRely`,
    `SysAbsent`, step 4's `SysAG` and `SysAGLive`, build the
    FSpec FR-492 request holding the same premise records, `documents` and
    declaration, and settle it through FR-530's planner (AC-19).
11. Select `SysCycleAGP` with and without the provider fixture (AC-20).

## Expected Results

1. `SysPR` and `SysRT` `unsupported` naming `composition`, exit 21; `SysAG`
   `proved` by `fsl-composition`, `uncertified`, stage `S6c`, with
   `discharge`, exit 0.
2. `SysRely` `unsupported`, exit 21; `SysAGRely` `proved` with slot 1
   `assumptions` `[0]`, `assumptions_used` `[]` and the `rely` slot's `by.slot`
   0, exit 0.
3. Compositions at 0 to 2, `Bounded` and `Capped` at 3 and 4 only;
   `SysAGRely` `proved`.
4. `Sys` `unsupported`, exit 21; `SysAG` `refuted` with `Capped`'s
   counterexample, `replay` reproduced, stage `S8`, no `mismatch`, exit 10.
5. The fixture receives `Sys` and `SysRely` only; `SysAG` and `SysAGRely`
   settle natively as in 1 and 2.
6. `proved` with the provider's origin certification; then
   `provider-answer-unconfirmed` with `premise` 1; the seam cases as AC-12
   states.
7. AC-14's provider outcomes over `SysAbsentIf`; `SysAbsent` `refuted` with the
   `absent` witness, stage `S7`, the fixture receiving no request for it.
8. `unsupported`, form `assume-guarantee`, `reason` `subject` naming the edge
   `PC::Capped` to `PA::Bounded`, then `reason` `item-kind` naming
   `PW::Window`; no premise item; exit 21.
9. `discharge` with every member AC-18 lists, `documents` exactly one entry
   for `start`, digests equal to the independently computed ones, no
   `conditional_on`, no discharge record inside `record`; under
   the requirement `inconclusive`, `proof-not-certified`.
10. `SysAGLive` `refuted` with `Grows`'s counterexample, `replay` naming
    `Grows`, with `discharge`, exit 10. For every listed item, equal
    label, cause, certification, mismatch or counterexample, and discharge
    record other than `run`, `by.guarantee` and each component entry's
    `certificate`; for a certified premise the native `certificate` is the
    digest of the premise item's certificate and the planner's is `null`.
11. `unsupported`, form `fixed-point`, both guarantees in edge order; no
    premise item and no provider request.
