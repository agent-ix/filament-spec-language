# QSL-5114 results

TLC evidence is independent of the FSL route observations. All TLC runs used
the official TLA+ Tools 2.0 build dated 2026-12-27 (revision
`52a6ba2d8259ab43c365cc525d4f36e4da2986c9`), `tla2tools.jar` (SHA-256
`660e7b331afbf57249801377f8352d12d953c838bf94e1dedd6b4c42bc6766c8`) in
`eclipse-temurin:21-jre-noble` (Eclipse Adoptium 21.0.13.1), one worker,
`-fp 0 -deadlock -cleanup -noGenerateSpecTE`, with a 4 GiB heap. The executable
was run in Docker because the host has no Java or TLC executable. Generated
and distinct totals below are copied from TLC output. A count is a closure
reference only for a completed search.

| Family | FSL input | TLA module / config | Selected property | TLC result | TLC exit | Generated | Distinct closure states | FSL public route |
| --- | --- | --- | --- | --- | ---: | ---: | ---: | --- |
| Hanoi, N=3 | `requests/hanoi/{model.fsl,program.fsl,analyze.json}` | `../qsl-1907/Hanoi.tla` / `Hanoi.cfg` | `HanoiInvariant` | holds; completed | 0 | 79 | 27 | `en-1` exploration proved `HanoiInvariant`; 27 states, 78 transitions |
| Die Hard, 5/3 gallon | `requests/die-hard/{model.fsl,program.fsl,analyze.json}` | `DieHard.tla` / `DieHard.cfg` | `TypeOK`, `NotSolved` | TypeOK holds; NotSolved violated (goal reached); early run | 12 | 73 (partial) | 16, from separate closure run | `en-1` exploration proved TypeOK at 16 states; NotSolved was refuted with a concrete four-gallon witness (13 states, 65 transitions) |
| Coffee Can, max 4 beans | `requests/coffee-can/{model.fsl,program.fsl,analyze.json}` | `CoffeeCan.tla` / `CoffeeCan.cfg` | `TypeInvariant` | holds; completed | 0 | 34 | 14 | `en-1` exploration proved `TypeInvariant`; 14 states, 20 transitions |
| Dining Philosophers, N=3 | `DiningPhilosophers.native` + initial doc | `DiningPhilosophers.tla` / `DiningPhilosophers.cfg` | `TypeOK`, `NoDeadlock` | hold; completed | 0 | 23 | 12 | not run: no native-analyze/1 request in the accepted model-source form |
| Dijkstra mutual exclusion, 2 processes | `DijkstraMutex.native` + initial docs | `DijkstraMutex.tla` / `DijkstraMutex.cfg` | `MutualExclusion` | holds; completed | 0 | 1,322 | 660 | not run: no native-analyze/1 request in the accepted model-source form |
| EWD426 token stabilization, N=3, M=3 | `TokenRing.native` + initial docs | `TokenRing.tla` / `TokenRing.cfg` | `TypeOK` (safety subset) | holds; completed | 0 | 72 | 27 | not run: no native-analyze/1 request in the accepted model-source form |
| PaxosCommit, 1 RM, 1 acceptor, 2 ballots | `PaxosCommit.native` + initial doc | `PaxosCommit.tla` / `PaxosCommit.cfg` | `PCTypeOK` | holds; completed | 0 | 167 | 45 | not run: no native-analyze/1 request in the accepted model-source form |
| Resource Allocator, 2 clients, 1 resource | `SimpleAllocator.native` + initial doc | `SimpleAllocator.tla` / `SimpleAllocator.cfg` | `TypeInvariant`, `ResourceMutex` | hold; completed | 0 | 15 | 8 | not run: no native-analyze/1 request in the accepted model-source form |
| German cache, 2 nodes, 2 data values | `MCGermanData.native` + initial docs | `MCGermanData.tla` / `MCGermanData.cfg` | `TypeOK` (safety subset) | holds; completed | 0 | 9,914 | 3,390 | not run: no native-analyze/1 request in the accepted model-source form |
| Blocking Queue, 2 producers, 2 consumers, capacity 1 | `BlockingQueue.native` + initial doc | `BlockingQueue.tla` / `BlockingQueue.cfg` | `Invariant`, `TypeInv` (safety subset) | hold; completed | 0 | 97 | 36 | not run: no native-analyze/1 request in the accepted model-source form |
| Paxos, finite one-acceptor safety instance | `MCPaxos.native` + initial doc | `MCPaxos.tla` / `MCPaxos.cfg` | `Inv1` (`TypeOK`) | holds; completed | 0 | 82 | 25 | not run: no native-analyze/1 request in the accepted model-source form |
| Raft, 1 server, empty value set, term/message bounded | `raft.native` + initial doc | `raft.tla` / `raft.cfg` | `ServerStateTypeOK` | holds; completed | 0 | 57 | 16 | not run: no native-analyze/1 request in the accepted model-source form |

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

`native-analyze/1` accepts model sources encoded as `semantic-ir/2.0.0` or
`native-model-unit/1`. The native model-unit route uses a domain source with a
`domain` declaration immediately after the language declaration, a separate
rule-program source that imports that domain, and initial snapshot documents.
Hanoi, Die Hard and Coffee Can have requests in that shape, with the existing
initial snapshots selected as documents. The public `fsl` CLI was built from
the filament-driver checkout and each request was run separately through
`ix-build`. Hanoi (`r49537`), Die Hard (`r49557`) and Coffee Can (`r49561`)
were refused at I1 with `invalid_model_binding/malformed-declaration`. FCD
reports schema violations at `/ir/package/identity`, two construct kind
`module` values, the population kind `module` and the type kind `module`; each
message says a package identity must be `<owner>/<name>`. Each public
diagnostic has `details: null` and `locus: null`; the FCD pointers and owners
are in its message. For Hanoi, the population and type diagnostic owners are
`ix://example/qsl-5114/hanoi/towers` and
`ix://example/qsl-5114/hanoi/Hanoi`. The Driver binary used for these
observations resolved `agent-ix-semantic-ir` from `filament-core-data` rev
`6a87bfe5bfe3f1f3a483ec8f05bb6f137b4dd7a6`, which restricted `packageIdentity`
to exactly two segments. This historical run claims no FSL admission, execution
result or state count. After #7074 added hierarchical identity support, the
exact public requests were rerun on the supplied `fsl-8f52b0a1` binary (version
0.4.3; FSL revision `8c9f0d78c956afcf7caf7c90709cfb56a129f3a4`). The Die Hard
and Coffee Can source declarations use finite integer ranges matching their
TLA instances. Both execute through `en-1` and return the expected state-count
results; Die Hard also returns the concrete four-gallon counterexample. The
other nine families remain as combined `.native`
domain and rule sources with snapshot sidecars and have no prepared request in
the accepted model-source form. The public CLI is available, but those
requests have not been prepared or run.

For Hanoi, the working directory was `fsl-bench/models/qsl-1907` and the
configuration path was `/work/fsl-bench/models/qsl-5114/Hanoi.cfg`. The
Die Hard property run used `DieHard.cfg`; its closure run used
`DieHard-closure.cfg`. Raw output was retained under the ignored
`target/tlc-*.log` files in the assigned worktree. The final PaxosCommit run
used the reduced one-RM/one-acceptor config; its raw output is
`target/tlc-PaxosCommit-small.log`.

For Die Hard, the property run checked `TypeOK` and `NotSolved`; `TypeOK`
held and TLC found the intended 4-gallon solution, violating `NotSolved`. The
run stopped at 14 distinct states. `DieHard-closure.cfg` keeps the same `Spec`
and model with only `NotSolved` omitted and completed at 16 distinct states
(97 generated).

Raft uses an explicit finite safety subset in `raft.cfg`: one server, no client
values, term numbers at most 2, empty logs and zero commit indexes, at most one
message key and at most one copy per message. The one-server bound disables
self `AppendEntries`; the empty value set disables client requests. Vote RPCs,
timeouts, restart, network drop and election remain in the transition system.
The final Raft run output is `target/tlc-raft-small.log`.
