# Original cohort C evidence for QSL-4728

These are byte-preserved original inputs and stdout captures from QSL-4331
comment b698495c. This archive does not recapture, build, change a pin, or publish
a corpus vector.

Producer:

- Driver: b7f168da0d4033b3c90c143819b8f9eecca69375
- Codegen/runner: be9aeb1511fef5c72fdf905adcdddec6fcf9d549
- FSL: 5e04406c27aefdfc097c138bf22664d4cd7e2044
- Contract model/IR: d5da7359dd0a1ba37658c351474f144eddc7cfde
- Standard/schema: 45b47fdca9d82dbd99530faaa734cca63ddb6e21
- Original executable SHA256: f8f1c9db536bd3a8f12145d0dfc26effb83ccc8cfe642a433b7cabef64cceec9

All four original commands were `fsl run <request> --format json`, from
`/tmp/qsl4331-evidence`. Exit codes below are the original recorded results,
not new executions.

| Request under inputs/ | Original stdout under stdout/ | Exit |
|---|---|---|
| temp019.json | qsl4331-temp019.out | 0 |
| temp019-unsupported.json | qsl4331-temp019-unsupported.out | 21 |
| run021.json | qsl4331-run021.out | 0 |
| run021-refusal.json | qsl4331-run021-refusal.out | 20 |

## Complete input closure

The two TEMP-019 requests refer to `temp019.native`. The two RUN-021 requests
refer to `run021.native`, `run021-start.json`, and the external model below.
MissingPolicy is an intentionally undeclared temporal clause in the refusal
case, not a missing external file.

The RUN-021 requests retain their original absolute model path unchanged:

`/Users/peter/dev/worktrees/QSL-4331/proposals/conformance-corpus-v1/fixtures/inputs/plan-counter.semantic-ir.json`

The exact referenced model bytes are included at
`external/plan-counter.semantic-ir.json`. The requests have not been rewritten
to make them portable. Use this explicit file map when examining the original
closure or authoring adapter fixtures; do not treat a path-rebased request as
the originally captured bytes.

The model SHA256 is
`923b63f3ba850fd0e03b3d019ba7c557ca0b7b628aaf7d860f7776f8f0aa8420`.
It matches the model blob at original FSpec worktree base
`d96cde57f693f00b694921c238ca973cb23c58b3` and the retained file at archive time.
The native sources, requests, initial snapshot and stdout are copied directly
from their retained original paths. SHA256SUMS records all archived evidence.
