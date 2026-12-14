# fsl-replay

`fsl-replay` is the replay facade: the one FSL crate that Contract code
generation depends on. It re-exports the compile entry, the replay executor and
the replay envelopes from the replay member crates, and holds no
implementation of its own.

Use it to compile a native package, replay a request against it, and read or
write proof results, witnesses, replay requests and replay results. The
[crate map](../README.md#crates) lists every workspace crate and its role.

## Entry points

| Item | What it does |
| --- | --- |
| `compile_package` | Compiles native source through parse, check and package |
| `replay` | Recompiles a request's source and calls the selected function |
| `call_site`, `acquire_checked_closure` | Selects a function or operation site for generated code |
| `TerminalRecord`, `ReplayRequest`, `ReplayResult` | The settled verdict and the replay envelopes |

The crate documentation lists the full public surface and its compile-time
contracts.

## Member crates

The implementation is split by rank. A lower rank never depends on a higher
one.

| Rank | Crate | Contents |
| --- | --- | --- |
| 0 | `fsl-replay-base` | Envelopes, shared vocabulary, limits and wire codecs |
| 1 | `fsl-replay-spine` | Source compilation, request admission and unit lifecycle |
| 2 | `fsl-replay-certificate-check` | Independent certificate checks and request decoding |
| 3 | `fsl-replay-engine` | Replay execution and protocol analysis replay |
| 4 | `fsl-replay-clause` | Clause execution over compiled units |
| 4 | `fsl-replay-settle` | Settlement of engine and checker outcomes |
| 5 | `fsl-replay-outcome` | Replay operation outcome documents |
| 6 | `fsl-replay-planner` | Verification-planner settlement and plan readers |

A consumer names `fsl-replay`, never a member crate.

## Testing

The integration tests for the whole replay family are in this crate's
`tests/it`:

```sh
cargo test --locked -p fsl-replay --test it
```

Each member crate's unit tests run with its own package name, for example
`cargo test --locked -p fsl-replay-settle --lib`.
