# QSL-5114 results

TLC evidence is independent of the FSL route observations. All TLC runs used
the official TLA Tools 1.8.0 `tla2tools.jar` (SHA-256
`660e7b331afbf57249801377f8352d12d953c838bf94e1dedd6b4c42bc6766c8`) in
`eclipse-temurin:21-jre-noble` (Eclipse Adoptium 21.0.13.1), one worker,
`-fp 0 -deadlock -cleanup -noGenerateSpecTE`, with a 4 GiB heap. The executable
was run in Docker because the host has no Java or TLC executable. Generated
and distinct totals below are copied from TLC output. A count is a closure
reference only for a completed search.

| Family | FSL input | TLA module / config | Selected property | TLC result | TLC exit | Generated | Distinct closure states | FSL public route |
| --- | --- | --- | --- | --- | ---: | ---: | ---: | --- |
| Hanoi, N=3 | `Hanoi.native` | `../qsl-1907/Hanoi.tla` / `Hanoi.cfg` | `HanoiInvariant` | holds; completed | 0 | 79 | 27 | unavailable: standalone finite model state exploration is not a public `fsl` command |
| Die Hard, 5/3 gallon | `DieHard.native` | `DieHard.tla` / `DieHard.cfg` | `NotSolved` | violated (goal reached); early run | 12 | 73 (partial) | 16, from separate closure run | unavailable: standalone finite model state exploration is not a public `fsl` command |
| Coffee Can, max 4 beans | `CoffeeCan.native` | `CoffeeCan.tla` / `CoffeeCan.cfg` | `TypeInvariant` | holds; completed | 0 | 34 | 14 | unavailable: standalone finite model state exploration is not a public `fsl` command |
| Dining Philosophers, N=3 | `DiningPhilosophers.native` | `DiningPhilosophers.tla` / `DiningPhilosophers.cfg` | `TypeOK`, `NoDeadlock` | hold; completed | 0 | 23 | 12 | unavailable: standalone finite model state exploration is not a public `fsl` command |
| Dijkstra mutual exclusion, 2 processes | `DijkstraMutex.native` | `DijkstraMutex.tla` / `DijkstraMutex.cfg` | `MutualExclusion` | holds; completed | 0 | 1,322 | 660 | unavailable: standalone finite model state exploration is not a public `fsl` command |
| EWD426 token stabilization, N=3, M=3 | `TokenRing.native` | `TokenRing.tla` / `TokenRing.cfg` | `TypeOK` (safety subset) | holds; completed | 0 | 72 | 27 | unavailable: standalone finite model state exploration is not a public `fsl` command |
| PaxosCommit, 1 RM, 1 acceptor, 2 ballots | `PaxosCommit.native` | `PaxosCommit.tla` / `PaxosCommit.cfg` | `PCTypeOK` | holds; completed | 0 | 167 | 45 | unavailable: standalone finite model state exploration is not a public `fsl` command |
| Resource Allocator, 2 clients, 1 resource | `SimpleAllocator.native` | `SimpleAllocator.tla` / `SimpleAllocator.cfg` | `TypeInvariant`, `ResourceMutex` | hold; completed | 0 | 15 | 8 | unavailable: standalone finite model state exploration is not a public `fsl` command |
| German cache, 2 nodes, 2 data values | `MCGermanData.native` | `MCGermanData.tla` / `MCGermanData.cfg` | `TypeOK` (safety subset) | holds; completed | 0 | 9,914 | 3,390 | unavailable: standalone finite model state exploration is not a public `fsl` command |
| Blocking Queue, 2 producers, 2 consumers, capacity 1 | `BlockingQueue.native` | `BlockingQueue.tla` / `BlockingQueue.cfg` | `Invariant`, `TypeInv` (safety subset) | hold; completed | 0 | 97 | 36 | unavailable: standalone finite model state exploration is not a public `fsl` command |
| Paxos, finite one-acceptor safety instance | `MCPaxos.native` | `MCPaxos.tla` / `MCPaxos.cfg` | `Inv1` (`TypeOK`) | holds; completed | 0 | 82 | 25 | unavailable: standalone finite model state exploration is not a public `fsl` command |
| Raft, 1 server, empty value set, term/message bounded | `raft.native` | `raft.tla` / `raft.cfg` | `ServerStateTypeOK` | holds; completed | 0 | 57 | 16 | unavailable: standalone finite model state exploration is not a public `fsl` command |

The TLC invocation for each row was:

```sh
docker run --rm -v "$PWD:/work" \
  -w /work/fsl-bench/models/qsl-5114 eclipse-temurin:21-jre-noble \
  java -Xms64m -Xmx4g -XX:ActiveProcessorCount=1 \
  -cp /work/target/tla2tools.jar tlc2.TLC \
  -workers 1 -fp 0 -deadlock \
  -metadir /work/target/tlc/qsl-5114/<family> -cleanup -noGenerateSpecTE \
  -config <module>.cfg <module>.tla
```

For Hanoi, the working directory was `fsl-bench/models/qsl-1907` and the
configuration path was `/work/fsl-bench/models/qsl-5114/Hanoi.cfg`. The
Die Hard property run used `DieHard.cfg`; its closure run used
`DieHard-closure.cfg`. Raw output was retained under the ignored
`target/tlc-*.log` files in the assigned worktree. The final PaxosCommit run
used the reduced one-RM/one-acceptor config; its raw output is
`target/tlc-PaxosCommit-small.log`.

For Die Hard, TLC found the intended 4-gallon solution while checking
`NotSolved`. The property run stopped at 14 distinct states. `DieHard-closure.cfg`
keeps the same `Spec` and model with only `NotSolved` omitted and completed at
16 distinct states (97 generated).

Raft uses an explicit finite safety subset in `raft.cfg`: one server, no client
values, term numbers at most 2, empty logs and zero commit indexes, at most one
message key and at most one copy per message. The one-server bound disables
self `AppendEntries`; the empty value set disables client requests. Vote RPCs,
timeouts, restart, network drop and election remain in the transition system.
The final Raft run output is `target/tlc-raft-small.log`.
