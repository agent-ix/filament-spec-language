# fsl-command

`fsl-command` is the request-file intake and command layer that the `fsl`
command line calls. It reads request files and sources from disk within their
limits, prepares typed inputs, and runs each operation through the core crates.

Use it to run an FSL operation from files: check, compile, run, replay,
analyze, prove, generate or monitor. The command line itself is in the
`filament-driver` repository; it parses arguments and calls this crate. The
[crate map](../README.md#crates) lists every workspace crate and its role.

## Entry points

The `command` module holds the operations:

| Function | Operation |
| --- | --- |
| `check_outcome` | Checks a source and returns its outcome document |
| `compile` | Compiles a source to a native package |
| `run`, `replay_with_limits` | Runs a clause or function, and replays a request |
| `analyze`, `prove` | Analyzes or proves the items of a package |
| `generate` | Generates artifacts for selected claims |
| `monitor` | Runs a monitor session over events |

Several operations also have forms that take limits or providers, such as
`analyze_with_limits` and `prove_with_providers`.

## Testing

```sh
cargo test --locked -p fsl-command --lib
cargo test --locked -p fsl-command --test it
cargo test --locked -p fsl-command --test it_run --test it_export
```

`it` holds the command API tests, `it_run` the run, replay and size-limit
routes, and `it_export` the compile and emit routes.
