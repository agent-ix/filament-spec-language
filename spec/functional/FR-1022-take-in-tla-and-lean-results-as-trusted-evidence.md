---
id: FR-1022
title: "Take in TLA+ and Lean results over an export as trusted evidence"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: implements
  - target: ix://agent-ix/filament-specification/FR-815
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-814
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-1015
    type: depends_on
---
# FR-1022: Take in TLA+ and Lean results over an export as trusted evidence

## Description

FSL SHALL read a `native-run/1` request's `export_evidence` member, re-run
the named target tool as a child process on the export package's own target
text, and settle each named obligation as FSpec FR-815 states: a proof or a
complete model check of a `preserved` or `conditional` record as `trusted`
evidence, never `certified`; a counterexample only after native replay. The
driver's `export --evidence <request>` verb runs the same intake.

## Behavior

### Evidence checking contract

The following rules define settlement after evidence is bound; binding alone
does not establish a proof, replay or package-binding claim.

- The `export_evidence` member SHALL carry `package` (the `package` member
  of an assembled export's outcome, FSpec FR-817, which with that export's
  records is its FSpec FR-299 package key), `obligation`, `tool` (`tlc`,
  `apalache`, `tlaps` or `lean`) and `artifact`: for `lean` and `tlaps` the
  proof file, for `tlc` and `apalache` the model-checker configuration, and
  for a counterexample the tool's trace file.
- FSL SHALL NOT read a pasted log as a result: it runs the tool on the
  package's `target_text` and the artifact and reads the tool's own output.
  An absent tool settles `unsupported`, `unsupported_projection`/
  `tool-unavailable`, naming it, exit `21`.
- A proof the tool accepts, or a complete run with no violation, SHALL
  settle `proved` with certification `trusted`, basis `decisive-witness`,
  and a trust base naming the mapper and its version and the tool's
  runtime-reported version; a run under a state constraint or depth bound
  SHALL carry extent `bounded` with the bound. A `conditional` record's
  result lists its conditions as assumptions. An `unrepresented` or
  `refused` record refuses `invalid_runtime_input`/`invalid-value` at
  `/export_evidence/obligation`.
- A tool trace SHALL be read back through the package's name map (FSpec
  FR-814) into FSL states and replayed natively; it settles `refuted` with a
  replayable counterexample only when replay reproduces the violation, and
  otherwise is recorded as a non-reproducing observation and settles
  nothing.
- A `package` key that is not the key of the export the obligation belongs
  to (a changed model, version, profile or mapper) refuses
  `invalid_runtime_input`/`invalid-value` at `/export_evidence/package`.


### Binding by re-derivation

FSL SHALL NOT take target text, records or names from the caller. The
`package` member is a staleness assertion, never a credential: FSL
re-derives the export from the request's own program and compares.

- Members. `export_evidence` also admits two optional members, `trace` (a
  non-empty string, a TLC trace file path, `tlc` and `apalache` only) and
  `export` (an object, the original `export` request). The shape stays
  closed: any other member refuses `invalid_runtime_input`/`unknown-member`.
  The trace is read only after binding, support and tool checks succeed.
- Profile. The tool fixes the output-mapping profile: `lean` takes
  `filament.output.lean4/v1`; `tlc`, `apalache` and `tlaps` take
  `filament.output.tla2/v1`. The re-derivation request is the nested
  `export` member when given, else `{profile, obligations: [obligation],
  minimum_fidelity: "any"}` with the default limits, a default export of the
  one named obligation. The floor of the re-derivation is `any`, whatever a
  nested `export` states, so `below-fidelity-floor` cannot occur.
- Nested `export`. The nested object is read by the export request reader of
  FR-1015, so the two cannot differ. Evidence additionally refuses, each
  `invalid_runtime_input`/`invalid-value` at `/export_evidence/export/<member>`:
  `output` (it would write a file), `observer` (it would run a tool), and an
  `obligations` list that does not contain `obligation`. The nested `export`
  is not the request's top-level `export` member: a request selects one
  operation, so `export_evidence` stays exclusive with `export`. A nested
  `export` whose profile differs from the tool's profile is refused at
  `/export_evidence/export/profile`. A defect the export request reader
  itself finds in the nested object (an unknown profile, a malformed limit)
  is reported at the nested member's own pointer, `/export_evidence/export/<pointer>`,
  and never at `/request/export`, a member an evidence request does not carry. Only a nested `export` of the original
  request makes the re-derived text the text the caller proved against; the
  default re-derivation exports one obligation, and its text may differ from a
  multi-obligation text, which can make a proof fail to check and never makes
  one pass that should not.
- Order of checks. FSL SHALL check in this order and stop at the first
  failure: shape admission; re-derivation; the obligation's record; package
  equality; the support check (`apalache` and `tlaps` have no backend); the
  tool probe; reading `artifact` and `trace`; running the tool. The support
  check precedes the probe and every read, so `apalache` with a `trace`
  settles `unsupported-requested-capability`, never `tool-unavailable`; the
  probe precedes any artifact read, so a request naming an absent tool
  settles `tool-unavailable` whatever its artifact path.
- The obligation's record. The re-derived export SHALL hold a record for
  `obligation` whose disposition is `preserved` or `conditional`; a missing,
  `unrepresented` or `refused` record refuses `invalid_runtime_input`/
  `invalid-value` at `/export_evidence/obligation`, before the `package` is
  compared.
- Package equality. The caller's `package` member and the re-derived
  `package` member SHALL be equal as RFC 8785 canonical JSON values: source
  package identity and version, target profile, generator identity and
  version, each of the three export limits, and no other member. A caller's
  `package` that differs, in any member, or has an extra member, refuses
  `invalid_runtime_input`/`invalid-value` at `/export_evidence/package`. A
  source revision bump changes the version and so refuses. A model edit
  that leaves identity, version, profile, generator, limits and the checked
  text unchanged yields a result about the new text: FSL checks the artifact
  against the re-derived text, a deliberate deviation from FSpec FR-815-AC-5,
  stated here and requested of FSpec as a clarification.
- Re-derivation that does not assemble. When re-derivation itself refuses,
  or stops `incomplete`, its own outcome is the evidence outcome, unchanged
  in code, cause and exit: a construct refusal `unimplemented_capability`/
  `unimplemented-meaning` (exit `21`), an `incomplete` export naming its
  `export.*` setting (exit `22`), or the compile or admission refusal with
  its own code. No later check runs.
### Lean route

A Lean artifact is a Lean 4 source file, the module `FslArtifact`. The
checking rules below are the rules of FSpec FR-815 stated for Lean, with the
stricter parts FSL's own refinement, which FSpec is asked to adopt (the
refinement only refuses more).

- Principle. No byte that decides a verdict is produced by a process that ran
  caller-controlled code. A compiled olean is caller data, and Lean maps
  oleans without validating them, so a sandbox contains escape and not
  forgery; the Lean olean loader on untrusted input is therefore named in the
  trust base, and keeps the result `trusted`, never `certified`.
- Names. The export's module is `M_<pkg>` (FSpec FR-814); the artifact module
  is `FslArtifact`; the proof of the obligation `Ob_<m>` is the root-level
  theorem `Pf_<m>` of `FslArtifact`. FSL compiles the re-derived text itself
  into `M_<pkg>.olean` (phase 0, no caller code; a failure there is a mapper
  defect, exit `30`).
- Import rule. The artifact's imports, read from its olean data and not its
  text, SHALL be exactly `Init` and `M_<pkg>`; `Lean`, `Std`, Mathlib or any
  other module refuses at `/export_evidence/artifact`. To write `import Init`
  explicitly, start the source with `prelude` to suppress Lean's implicit
  `Init` import.
- Statement. `Pf_<m>` SHALL be a theorem without universe parameters whose
  type is structurally equal (expression equality, no definitional
  unfolding) to the constant `M_<pkg>.Ob_<m>` of the phase-0 olean. A
  statement wrapped in metadata, or written unfolded, refuses; users are told
  so, because the check is on the structure and not the meaning.
- Axioms. Every constant of the artifact is checked, not only the closure of
  `Pf_<m>`: an axiom outside the allowed set, and any reference to `sorryAx`,
  `Lean.reduceBool`, `Lean.reduceNat`, `Lean.ofReduceBool`,
  `Lean.ofReduceNat` or `Lean.trustCompiler`, refuses at
  `/export_evidence/artifact` naming it. The axioms `Pf_<m>` depends on SHALL
  be a subset of `propext`, `Classical.choice`, `Quot.sound` and the export's
  own declared axioms; the last set is empty until the mapper declares
  axioms, and an axiom found in `M_<pkg>.olean` before then is a mapper defect,
  exit `30`. A `conditional` record's result lists its conditions as
  assumptions (FSpec FR-815).
- Phases. Phase 1 compiles the artifact in the sandbox (the only phase that
  runs caller code) and its output, error text and exit status are
  diagnostics and never a verdict; FSL then reads exactly one file, the
  artifact olean. FSL opens it without following links, checks its
  regular-file type and size on that handle, and copies from that same
  handle under `export_evidence.max_artifact` into a directory it owns
  before any later phase reads it. Phase 2 runs the FSL-authored import,
  statement and axiom checks in a first-party child on the same proof
  budget as the compiler and kernel replay. Before launching phase 2,
  FSL checks the copied proof olean and phase-0 olean against the per-file
  size cap and charges their bytes to that budget. Both later phases read
  the same private copy and phase-0 olean through read-only mounts.
  Their module search resolves those files
  before host library paths. The inspector reads oleans as data and no
  initializer, attribute handler or interpreter code of the artifact
  runs. FSL probes the worker's private interface before reading the
  artifact. Only a recognized result from the first-party worker launched
  by that proof budget and sandbox on the phase-owned inputs can authorize
  replay. Direct and out-of-sandbox results carry no evidence authority.
  Phase 3 replays the artifact's declarations with the installed
  Lean toolchain's bundled `leanchecker` only after phase 2 accepted.
  A phase 2 crash or malformed result on the caller's olean or a replay
  rejection refuses at `/export_evidence/artifact` (exit `20`). A failure
  on FSL's own olean is a toolchain failure (exit `30`). The first recorded
  resource or route stop takes precedence over any child result. FSL
  never runs `lake`.
- Tool selection. The compiler and its libraries come from absolute
  host paths. FSL resolves the bundled `leanchecker` beside the canonical
  compiler in the same installation. An explicit host checker or sysroot
  must resolve to that installation's checker or root respectively. A
  missing or mismatched bundled checker, an unprobeable compiler, or an
  unavailable FSL inspector settles `unsupported`, `tool-unavailable`
  naming the unavailable tool (exit `21`). The shipped `fsl` executable
  hosts the first-party inspection child. An embedding or test host
  can select an absolute trusted first-party worker executable with
  `FSL_TOOL_LEAN_INSPECTOR`. No worker path is read from a request.
- Host configuration. `FSL_TOOL_LEAN` selects the installed compiler.
  `FSL_TOOL_LEANCHECKER` optionally identifies its bundled checker and
  `FSL_TOOL_LEAN_SYSROOT` optionally identifies the same installation.
  When these checks pass, the compiler's actual version report identifies
  the release of both tools. The bundled checker is invoked with its
  module replay interface without a version probe or fallback. FSL mounts
  the verified canonical installation root read-only at the exact path
  supplied as `LEAN_SYSROOT` in the sanitized sandbox environment. No
  particular release or executable digest is maintained in this requirement.
- Trust base. A `proved` Lean result names the mapper and its version, the
  runtime-reported Lean release and the attributed bundled `leanchecker`
  release from the same installation, the SHA-256 of the copied
  proof olean, and the olean loader on untrusted input. It does not include
  hashes of tool executables or libraries.

### Sandbox and platform limit

Every Lean phase after phase 0 runs in a Linux user-namespace sandbox with
no network, a private process-id space, a cleared environment, read-only
toolchain and phase-0 directories, and a size-bounded writable directory,
which FSL checks after the process exits; every executable is named by
absolute path. Before use FSL probes the sandbox with the host-configured
`lean --version` and records the reported Lean version. A failed probe, and
every host without the sandbox, is
`unsupported`, `unsupported_projection`/`tool-unavailable` naming `sandbox`,
exit `21`, never a Lean error. The sandbox exists on Linux only, so the Lean
route settles `tool-unavailable` naming `sandbox` elsewhere, even with Lean
installed, a stated limit of this version: caller Lean code is never run
unsandboxed. The TLC route does not use the sandbox.

### TLC route

- Configuration. A `tlc` artifact is a configuration of a closed grammar:
  ASCII, LF or CRLF line ends, no byte order mark, no comment, one
  `KEYWORD name...` per line with ASCII identifier names, and only the keywords
  `INVARIANT`, `PROPERTY`, `CONSTANT`, `CONSTANTS` (assignments of a closed
  value grammar that exclude `<-` substitutions), `CONSTRAINT` and
  `ACTION_CONSTRAINT`. Anything else, `SPECIFICATION`, `INIT`, `NEXT`,
  `VIEW`, `ALIAS`, `SYMMETRY` (unsound for liveness), `CHECK_DEADLOCK`, a
  continuation, a comment or a non-ASCII byte, refuses `invalid-value` at
  `/export_evidence/artifact`.
- Regeneration. FSL writes `SPECIFICATION` and `CHECK_DEADLOCK FALSE` itself
  and runs TLC on a configuration it regenerates from the parsed structure in
  its own directory, never on the caller's bytes.
- Pairing. The parsed `INVARIANT` and `PROPERTY` set SHALL contain the check
  definition the export wrote for the obligation, and the specification
  definition is the one the export wrote; both come from the lowering that
  writes them, not from the name map.
- Run. TLC runs with one worker, a heap bound and a direct-memory bound
  from `export_evidence.max_memory`, and a fingerprint-memory option sized to
  that bound, and writes its trace as JSON. TLC comes from an absolute path
  in host configuration, never from the request. FSL probes its runtime
  version and confirms the configured tool supports the JSON trace option
  before reading the artifact; it records the reported version in the trust
  base and does not compare it with a prose-maintained release or digest pin.
- Reading. TLC runs no caller code, so FSL reads its coded tool message
  stream: a complete run without violation settles `proved` with extent
  `unbounded`, or `bounded` naming the `CONSTRAINT` or `ACTION_CONSTRAINT`
  names when any is given; a violation is read from the trace file; any parse
  or semantic error, or an uncoded outcome, is a failure (exit `30`) and never
  `proved`. A `conditional` record lists its conditions as assumptions.

### Trace route

A `trace` is a caller file, not a tool result, and is sound because native
replay is the oracle: its states are read back through the package's name map
(FSpec FR-814), by a typed decoder of the FR-812 value encodings, and
replayed natively. `refuted` is settled only when replay reproduces the
violation, with basis the native replay. A trace that does not replay, and a
value the decoder cannot decode, settle nothing (`inconclusive`, exit `22`)
and are recorded as an observation. The `tool` is still probed (after the support check of 'Order of checks');
an absent tool settles `tool-unavailable`.

### Limits, tool identity and operator trust

- Four settings bound a tool run, outside the request key: `export_evidence.max_wall_time`
  (whole seconds, default 120), `export_evidence.max_memory` (bytes, 2147483648),
  `export_evidence.max_output` (bytes of the child's output, 4194304) and
  `export_evidence.max_artifact` (bytes of each artifact or trace read,
  16777216). TLC samples the child's summed process-group resident memory.
  For Lean, one proof owner shares the deadline, memory and cumulative
  output across all phases, including probes and inspection. FSL charges
  retained bytes first and requires hard containment over each child tree
  for the remaining proof memory. If enforcement is unavailable, the
  route settles `unsupported`, `tool-unavailable` before starting that
  child. A reached limit kills any running child group and settles
  `incomplete`, exit `22`, `limit-reached` naming limit, value and setting.
  FR-255 distinguishes time and memory limits from deterministic counters.
- A nested `export.limits` entry and a caller `--limit` for the same `export.*` setting
  refuse `invalid-request` naming it, as FR-1015 does.
- Tool identity. Executable paths, the TLC jar and required libraries come
  from host configuration and are never request-settable. FSL probes each
  configured tool at runtime before reading the artifact, records the
  reported version in the trust base, and checks the runtime interface needed
  by the route. No prose-maintained tool version or executable/library hash
  is an acceptance pin. The host-configured toolchain and its library tree
  are operator-trusted, as is the interval between probing a tool and running
  it. The Lean compiler's report is also the version source for its bundled
  checker. The FSL inspector belongs to the recorded FSL mapper and uses a
  private interface check. A tool that vanishes after admission settles
  `failed`, exit `30`.
  FSL, not the request, sets `LEAN_PATH` and `LEAN_SYSROOT`. The SHA-256 in a
  Lean trust base identifies the copied proof olean content, not a tool.
- `apalache` and `tlaps` are admitted names without a backend: they settle
  `unsupported_projection`/`unsupported-requested-capability` naming the
  tool, exit `21`, as FR-1015 does for an observer it does not run.

### Paths

`artifact` and `trace` are relative paths rooted at the directory of the
request file; absolute paths and any `..` component refuse
`invalid-value` at the member. A `.` component is normalized and is allowed
when the resulting path names a regular in-root file. FSL opens the request
directory and resolves each path component relative to the held directory
descriptor without following symlinks (or uses equivalent whole-path rooted
no-symlink resolution). It checks the regular-file type and metadata size on
the opened final descriptor, then copies from that same descriptor under the
per-file `export_evidence.max_artifact` cap. Path replacement cannot redirect
the copy, and the bounded copy also rejects growth past the cap.

### Result wire and exit codes

A settled evidence run returns `export_evidence`, one FR-331 entry:
`obligation`, `tool`, `value` (`proved`, `refuted`, `unsupported`,
`incomplete`, `inconclusive` or `failed`), `certification` (`trusted`),
`basis` (`decisive-witness` for a proof, the native replay for `refuted`),
`extent` (`unbounded`, or `bounded` naming the bounds), `assumptions`,
`trust_base`, `package` (the re-derived member), `export` (the request it was
re-derived under) and `diagnostics`. Exit codes follow FR-301's categories:

| Outcome | value | Exit |
| --- | --- | --- |
| proof accepted, complete run without violation | `proved` | 0 |
| native replay reproduces the violation | `refuted` | 10 |
| trace does not replay or cannot be decoded; a limit reached | `inconclusive`, `incomplete` | 22 |
| configured tool, bundled `leanchecker`, FSL inspector or sandbox absent, or the required runtime interface unavailable; `apalache` or `tlaps` | `unsupported` | 21 |
| artifact does not elaborate, `Pf_<m>` missing, wrong or not a theorem, forbidden axiom, bad configuration, trace pairing mismatch, unrepresented or refused obligation, stale package | refusal `invalid-value` at the member | 20 |
| tool vanishes after the probe, tool internal error, mapper defect | `failed` | 30 |

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1022-AC-1 | A Lean child compiles an artifact proving `Ob_Low`. FSL settles `proved`, `trusted`, extent `unbounded` only when the bounded FSL inspection child accepts the olean and the installed Lean compiler's bundled `leanchecker` replays it. The compile process cannot decide the verdict. An unavailable compiler, bundled checker or inspection worker settles `unsupported`, `tool-unavailable`, exit `21`. | Test (TC-2872) |
| FR-1022-AC-2 | A TLC trace of a seeded violation reads back through the name map and settles `refuted` after native replay; the same trace edited so it no longer replays settles nothing. | Test (TC-2872) |
| FR-1022-AC-3 | The admission-only pending-capability stopgap is withdrawn: after a request binds, FSL applies the support, tool, artifact/trace and settlement rules below. A bound request is never refused with `unimplemented_capability` solely because target-result verification is pending. | Test (TC-2872) |
| FR-1022-AC-4 | `export_evidence` admits the optional members `trace` (a non-empty string, with the tool `tlc` or `apalache`) and `export` (an object) beside `package`, `obligation`, `tool` and `artifact`, and refuses any other member `invalid_runtime_input`/`unknown-member` at that member; an `export` that is not an object, a `trace` that is not a non-empty string, and a `trace` with another tool refuse at their own member. | Test (TC-2872) |
| FR-1022-AC-5 | A nested `export` carrying `output`, carrying `observer`, or whose `obligations` omit the evidence `obligation` refuses `invalid-value` at `/export_evidence/export/output`, `/export_evidence/export/observer` and `/export_evidence/export/obligations`; a nested `export` whose profile is not the tool's refuses at `/export_evidence/export/profile`; a defect the export reader finds in the nested object is refused at `/export_evidence/export/<pointer>`; no tool is probed and no artifact read. | Test (TC-2872) |
| FR-1022-AC-6 | Binding checks run in this order and stop at the first failure: shape, re-derivation, the obligation's record, package equality. A request whose obligation record is `unrepresented`, `refused` or missing and whose `package` is also stale refuses at `/export_evidence/obligation`, not at `/export_evidence/package`. | Test (TC-2872) |
| FR-1022-AC-7 | The re-derivation of an `export_evidence` request equals the ordinary export of the same request over the same program: the same `package` member, records, `target_text` and `name_map`, with the profile fixed by the tool (`lean`: `filament.output.lean4/v1`; `tlc`, `apalache`, `tlaps`: `filament.output.tla2/v1`), the nested `export` or the default `[obligation]` export, and the floor `any`. | Test (TC-2872) |
| FR-1022-AC-8 | A `package` that differs from the re-derived member in its source identity, source version, profile, generator identity or version, any one of the three export limits, or by an extra member refuses `invalid-value` at `/export_evidence/package`; a source revision bump refuses there (FSpec FR-815-AC-5 within the deviation stated in "Binding by re-derivation"). A package equal under RFC 8785 canonical JSON, whatever its key order, binds. | Test (TC-2872) |
| FR-1022-AC-9 | When re-derivation refuses or stops `incomplete`, that outcome is the evidence outcome unchanged: a construct the build does not lower is exit `21` `unimplemented_capability` and an export limit reached is exit `22` `incomplete` naming the `export.*` setting, each with the export's own code and cause, and no obligation, package or tool check runs. | Test (TC-2872) |
| FR-1022-AC-10 | A Lean artifact whose olean imports are not exactly `Init` and `M_<pkg>`, or whose `Pf_<m>` is not a root-level theorem without universe parameters of module `FslArtifact`, refuses `invalid-value` at `/export_evidence/artifact`; `Pf_<m>` is named from the FR-814 `Ob_<m>`. | Test (TC-2872), real Lean host |
| FR-1022-AC-11 | A Lean theorem whose type is not structurally equal to `M_<pkg>.Ob_<m>` of the phase-0 olean, including one wrapped in metadata or written unfolded, refuses at `/export_evidence/artifact`. | Test (TC-2872), real Lean host |
| FR-1022-AC-12 | A Lean artifact declaring any axiom outside `propext`, `Classical.choice`, `Quot.sound` and the export's declared axioms, or any constant referring to `sorryAx`, `Lean.reduceBool`, `Lean.reduceNat`, `Lean.ofReduceBool`, `Lean.ofReduceNat` or `Lean.trustCompiler`, even in a declaration `Pf_<m>` does not use, refuses at `/export_evidence/artifact` naming it, before any replay; an axiom in the phase-0 olean is a mapper defect, exit `30`. | Test (TC-2872), real Lean host |
| FR-1022-AC-13 | Caller code runs only during the Lean artifact's compilation. FSL copies the one regular proof olean and ignores a symbolic link, FIFO or extra olean. Both later children resolve that same read-only copy and the same generated obligation module before host library paths. Replay rejection refuses at `/export_evidence/artifact`. | Test (TC-2872), real Lean host |
| FR-1022-AC-14 | A `proved` Lean or TLC result carries `trusted` certification and a trust base naming the mapper and its version and the runtime-reported tool release. For Lean it also names the bundled checker release attributed from the same compiler report, the SHA-256 of the copied proof olean, and the olean loader on untrusted input. A `conditional` result lists its conditions as assumptions. | Test (TC-2872), real tool host |
| FR-1022-AC-15 | On a host without the sandbox, or where its probe fails, the Lean route settles `unsupported`, `tool-unavailable` naming `sandbox`, exit `21`, and runs no caller code; the TLC route does not depend on it. | Test (TC-2872) |
| FR-1022-AC-16 | A TLC configuration outside the closed grammar (a comment, `SPECIFICATION`, `INIT`, `NEXT`, `VIEW`, `ALIAS`, `SYMMETRY`, `CHECK_DEADLOCK`, a continuation line, a byte order mark, a non-ASCII byte, a `<-` substitution) refuses `invalid-value` at `/export_evidence/artifact`; an accepted one is regenerated and TLC runs on the regenerated file, never the caller's bytes. | Test (TC-2872) |
| FR-1022-AC-17 | A TLC configuration whose `INVARIANT` and `PROPERTY` names do not contain the check definition the export wrote for the obligation refuses at `/export_evidence/artifact`; a complete TLC run settles `proved` with extent `unbounded`, or `bounded` naming the `CONSTRAINT` names when one is given; an uncoded or erroring TLC run is `failed`, exit `30`, never `proved`. | Test (TC-2872), real TLC host |
| FR-1022-AC-18 | A `trace` is read back through the name map and settles `refuted` only when native replay reproduces the violation; a trace that does not replay, or holds a value the decoder cannot decode, settles `inconclusive`, exit `22`, with an observation recorded and no `refuted`. | Test (TC-2872) |
| FR-1022-AC-19 | The four settings `export_evidence.max_wall_time` (120 seconds), `.max_memory` (2147483648 bytes), `.max_output` (4194304 bytes) and `.max_artifact` (16777216 bytes) bound a tool run. Lean charges both input oleans before launching the inspector and uses the same proof owner for inspection and the other children. Each Lean child tree receives hard containment for the remaining memory. Unavailable containment settles `tool-unavailable` before launch. A reached limit settles `incomplete`, exit `22`, naming limit, value and setting before any verdict. FR-255-AC-59 governs where limits apply. A duplicate `export.*` setting in a nested `export.limits` and in `--limit` refuses `invalid-request` naming it. | Test (TC-2872) |
| FR-1022-AC-20 | FSL records runtime tool versions and accepts a bundled `leanchecker` only when its canonical path belongs to the probed compiler installation. The compiler report supplies both release identities. FSL probes the first-party inspector interface before any artifact read. Missing tools, a failed probe, a different installation or an unavailable required interface settle `unsupported`, `tool-unavailable` naming the unavailable tool, exit `21`. A tool that vanishes after admission settles `failed`, exit `30`. `apalache` and `tlaps` settle `unsupported_projection`/`unsupported-requested-capability` naming the tool, exit `21`. | Test (TC-2872) |
| FR-1022-AC-21 | `artifact` and `trace` are relative paths resolved against the request file's directory; `.` components are normalized, while an absolute path, a `..` component, a symbolic link in any path component, a non-regular file or a file over `export_evidence.max_artifact` refuses at that member. FSL opens the request directory and resolves every artifact/trace path component relative to that held directory descriptor without following symlinks (or uses equivalent whole-path, request-directory-rooted no-symlink resolution). It checks file type and metadata size on the opened file descriptor, then enforces the same per-file size cap while copying from that same descriptor; path replacement cannot redirect the copy or bypass the cap. | Test (TC-2872) |
| FR-1022-AC-22 | A settled run returns `export_evidence` with `obligation`, `tool`, `value`, `certification`, `basis`, `extent`, `assumptions`, `trust_base`, `package`, `export` and `diagnostics`, and exits by the table in "Result wire and exit codes". | Test (TC-2872) |
| FR-1022-AC-23 | After binding, the checks continue in this order and stop at the first failure: the support check, the tool probe, the artifact and trace read, the run. `apalache` and `tlaps`, with or without a `trace`, settle `unsupported_projection`/`unsupported-requested-capability` naming the tool before any probe; a request with a bound package, a supported tool that is absent and an artifact that does not exist settles `tool-unavailable` and reads no artifact. | Test (TC-2872) |

## Dependencies

- FSpec FR-815 (the meaning of a target result), FSpec FR-814 (name map),
  FR-1015 (the export outcome).
