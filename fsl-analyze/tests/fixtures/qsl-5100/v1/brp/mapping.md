---
type: reference
---

# Bounded retransmission, 16 chunks and two retries

[Analyze](analyze.json) asks whether the sender's probability of reporting
failure or uncertainty is at most `1/1000`. Its exact value is
`1 - (1 - (149/5000)^3)^16`, approximately 0.0004233334438.

This is the sender non-success query in the [PRISM bounded retransmission study](https://www.prismmodelchecker.org/casestudies/brp.php),
`P=? [ F s=5 ]` for one file with `N=16` and `MAX=2`.
The [Storm input](reference.prism) and [property](reference.props) use the
same sender projection as the [native unit](model.native).

- `at` counts acknowledged chunks. Values 0 through 15 still have work,
  16 means success and 17 means the sender exhausted its last attempt.
  `retry` counts retransmissions of the current chunk.
- An attempt succeeds when both the data and the acknowledgement arrive.
  Their independent success probabilities multiply to `(98/100)(99/100) =
  4851/5000`. A lost message and a lost acknowledgement both cause a
  timeout with the same remaining retry budget. The receiver's duplicate
  handling leaves the next acknowledgement probability unchanged.
- The sender can fail at any one of 16 chunks. Each chunk fails only after
  three consecutive timeouts. Whether the final receiver report is
  uncertain or negative does not change the sender's non-success event.

The projection preserves this event only. Receiver reports and elapsed
protocol steps need the full protocol. The resulting DTMC has 48 active
states, two absorbing states and 98 transitions including two terminal loops.
