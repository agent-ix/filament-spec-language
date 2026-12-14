# fsl-replay-certificate-check

`fsl-replay-certificate-check` is the independent certificate checker. It
recomputes the evidence every engine returns, with its own code, before a
result is settled as proved or refuted.

Use it to accept or reject an engine certificate without trusting the engine
that wrote it. It also decodes replay requests and defines the hybrid provider
interface. Consumers reach it through the `fsl-replay` facade. The
[crate map](../README.md#crates) lists every workspace crate and its role.

## Modules

| Module | Checks |
| --- | --- |
| `certificate` | Zone, state-graph, closure, plan and closed-form certificates |
| `probability_certificate` | Exact probability documents and their graphs |
| `refinement` | Refinement mappings and steps between two models |
| `model_check` | Replay of counterexamples, witnesses and hyperproperty evidence |
| `contract_check` | Operation-contract cases |
| `request` | Replay request decoding |
| `hybrid` | The hybrid provider interface |

## The independence rule

A checker file names only its trusted base. It names no item of a producer
crate, such as an `fsl-engine-*` crate or `fsl-analyze`, and takes no value a
producer built. `tools/arch-lint/trusted_base/data.rs` lists the trusted
crates, the checker files and each allowed exception.

`make arch-lint-trusted-base` checks the rule. A new check goes in this crate,
never beside the engine that produces the certificate.

## Testing

The integration tests are in the `fsl-replay` facade's `tests/it`. This crate's
unit tests run on their own:

```sh
cargo test --locked -p fsl-replay-certificate-check --lib
cargo test --locked -p fsl-replay --test it
```
