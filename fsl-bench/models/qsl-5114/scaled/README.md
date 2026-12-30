# Scaled finite instances

The small public examples in `../RESULTS.md` are admission and semantic
controls. This directory adds larger finite bounds for work that should leave
JVM/tool startup visible in the measurement. `fsl-bench-scale-corpus` writes
the matching `native-analyze/1` requests, model-unit sources, rule programs and
snapshot documents into one output directory per case:

```sh
cargo run --locked -j 4 -p fsl-bench --bin fsl-bench-scale-corpus -- \
  target/qsl-5114-scaled/requests
```

The generated requests are data inputs to the supplied Driver/FSL executable;
the generator does not select or implement an execution route. All initial
states in each TLA+ instance are represented in the corresponding request.

| Case | Public TLA+ source | Parameters | Property | Initial roots |
| --- | --- | --- | --- | ---: |
| Hanoi N=8, 10, 12 | `../qsl-1907/Hanoi.tla` | disk count 8 / 10 / 12 | `HanoiInvariant` | 1 each |
| Die Hard 11/17 | `DieHardScaled.tla` | small 11, large 17, target 6 | `TypeOK` | 1 |
| Die Hard 89/144 | `DieHardScaled.tla` | small 89, large 144, target 4 | `TypeOK` | 1 |
| Coffee Can max=64, 128 | `../CoffeeCan.tla` | max beans 64 / 128 | `TypeInvariant` | 2,144 / 8,384 |
| EWD426 Token Ring | `../TokenRing.tla` | N=6, M=5 | `TypeOK` | 15,625 |
| Blocking Queue | `../BlockingQueue.tla` | 6 producers, 6 consumers, capacity 2 | `TypeInv`, `Invariant` | 1 |

The finite state counts of Hanoi and Token Ring are fixed by their initial
domains: `3^N` for Hanoi and `M^N` for Token Ring. Coffee Can has
`MaxBeanCount * (MaxBeanCount + 3) / 2` initial states. Die Hard and Blocking
Queue counts are taken from TLC's completed closure runs, not inferred from
the parameter ranges. The queue input encodes every FIFO sequence of producer
identities up to capacity 2 as one bounded scalar; its input generator also
preserves the original `NotifyOther` choice and wait-set update.

TLC config files in this directory pair with the existing MIT-licensed public
sources listed in `../SOURCES.md`. For Hanoi, run TLC from
`fsl-bench/models/qsl-1907` and pass the selected `../qsl-5114/scaled/Hanoi-*.cfg`.
For the other models, run TLC from `fsl-bench/models/qsl-5114`, pass
`scaled/<case>.cfg`, and use the corresponding source module from that
directory. The parameterized Die Hard model is a bounded-instance adaptation
of the public `DieHard.tla` transition relation; fill, empty and pour behavior
are unchanged.
