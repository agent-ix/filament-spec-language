# fsl-analyze

`fsl-analyze` is the `analyze` operation and the facade over the engine
crates. It routes each item of a checked package to the engine that advertises
it, adapts the item, and settles the engine's result into a terminal record.

Use it to run analysis in process: `fsl-command` calls the `analyze` module,
and the runtime reads monitor plans through `monitor_root`. The
[crate map](../README.md#crates) lists every workspace crate and its role.

## Engines

Each engine family is its own crate. This crate re-exports their public modules
at these paths:

| Path | Engine crate | Engine |
| --- | --- | --- |
| `model_check` | `fsl-engine-explicit` | Explicit-state model checking |
| `zone_check`, `schedulability`, `task_admission` | `fsl-engine-zone` | Zone search, schedulability and task admission |
| `statistical` | `fsl-engine-statistical` | Statistical model checking |
| `exact_probabilistic` | `fsl-engine-probabilistic` | Exact probabilistic product |
| `protocol_analysis` | `fsl-engine-protocol` | Protocol realization, replay and recording |
| `plan_search` | `fsl-engine-plan` | Plan search |
| `contract_check`, `value_check` | `fsl-engine-arms` | Operation-contract and value-validity arms |
| `monitor` | `fsl-monitor` | Runtime monitor |

`fsl-engine-kernel` holds the machinery the engines share, such as the
strongly connected component kernel and claim families. The independent checks
of every engine certificate are in `fsl-replay-certificate-check`.

## Testing

Most integration tests for this crate and the engine crates are in this crate's
`tests/it`; fsl-engine-zone keeps its DBM agreement test in its own `tests/it`. The model-check, state-graph, timed, zone, protocol, probabilistic,
statistical, hyper and refinement binaries need a 16 MiB stack:

```sh
cargo test --locked -p fsl-analyze --test it
RUST_MIN_STACK=16777216 cargo test --locked -p fsl-analyze --test it_model_check
```

`make ci-default-features` runs every binary.
