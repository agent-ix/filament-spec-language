---
id: TC-3158
title: "Replay an every-scheduler expected total"
type: TC
relationships:
  - target: "ix://agent-ix/filament-spec-language/FR-202"
    type: verifies
---
# TC-3158: Replay an every-scheduler expected total

## Description

Verify both cases in FR-202-AC-33: the degenerate initial-target case has an
empty scheduler, while the non-empty witness case carries the selected
deterministic memoryless scheduler and a checked upper certificate.

## Test Procedure

Run the initial-target case under every scheduler with claim
`expected total >= 1` and exact expected total 0. Confirm that its replayed
counterexample has an empty scheduler and an `upper` certificate below 1.

Then run the no-random-line `Service` model starting down, where each `call`
earns 1 and `call(ok=true)` moves the service up, with claim
`expected total >= 2`. Its minimum expected total is 1. Replay the returned
counterexample against the same checked package and claim. Repeat with the
down-state scheduler choice removed and with that choice changed to
`call(ok=false)`.

## Expected Results

The initial-target case settles `refuted` with an empty scheduler; its
certificate does not require an operation choice.

For the non-empty case, the matching scheduler contains `call(ok=true)` at the
down state. The `upper` certificate is checked on its induced chain, its
initial bound is 1, and the item settles `refuted` because 1 is below 2.
Removing that scheduler entry or changing it to `call(ok=false)` yields no
reproduced evidence and does not settle `refuted`.
