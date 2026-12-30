---
id: FR-644
title: "Stream observations through the monitor command"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-635
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-620
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-950
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/US-033
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-643
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-287
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-285
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-640
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-641
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-267
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-114
    type: implements
  - target: ix://agent-ix/filament-specification/FR-301
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-853
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-850
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-286
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-1047
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-251
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-895
    type: depends_on
---
# FR-644: Stream observations through the monitor command

## Description

FSL's library operation `command` SHALL accept a `native-monitor/1` request and
a stream of observation records, run them through FR-643's `MonitorSession`, and
hand the caller one monitor event per clause status change and a summary at the
end. The driver's `monitor` verb reaches it (FR-287): it reads records from a file
or standard input as they arrive and writes each event as one JSON line. `monitor`
is therefore both a stepping library API (FR-643) and a streaming command; it no
longer exits `unsupported` with no output.

An ingress adapter SHALL accept runtime events from applications and
industrial controllers, including PLCs, and emit the same record stream or
call the same session API. The adapter may receive events, log
records or metric samples directly or through an aggregator, but SHALL map
each selected source item to the checked model snapshot or record sample,
preserve source order and configured timestamps, and make source gaps or
refusals visible. It SHALL NOT coalesce away an item that can affect a clause,
or synthesize a watermark or completion assertion from silence. Direct and
aggregated delivery of the same admitted records SHALL have the same monitor
events and final summary. Source-specific network and PLC protocols are
outside this requirement; the adapter-to-monitor record contract is defined
here.

## Use case

`tail -f plant.jsonl | quire monitor monitor.json` prints a line
when a clause's status changes, with `settled` `true` on the line where a
clause settles; a consumer that acts only on settled lines acts once per
clause, and a pending clause's provisional line (`settled` `false`) never
counts as its verdict. When the log ends the command
prints a summary and exits 10 if any clause was violated.

## Inputs

The request file, a closed JSON envelope `{"format": "native-monitor/1",
"request": {...}}`, whose request holds:

- `models`, `program`, `libraries` and `clocks`: as in a `1-draft` native-run/1
  request (FR-100, FR-640); the command compiles the program once;
- `integer_division`: optional, the integer-division law name for the program,
  also admitted on each `libraries` entry, as in a native-run/1 request
  ([FR-767](FR-767-supply-the-integer-division-law-from-a-command-option-or-request-member.md));
- `clauses`: a non-empty array of `{"name": N, "over": R}`, `over` as FR-641
  states for snapshot positions and absent for samples;
- `trace`: `{"kind": "finite"|"progressed"|"timestamped"|"timed", "lower_boundary":
  B, "binding": T, "cover": C}`, the members FR-641 gives that kind (no positions);
- `ledger`: optional, an FR-641 ledger file;
- `state`: optional, the path of a `filament.monitor-state/5` checkpoint or a
  compatible `filament.monitor-state/4` checkpoint accepted by FR-643;
- `target`: optional, a closed object with the `MonitorTarget` inputs of
  FR-251: `counter`, `unit`, `width_bits`, `uncertainty`, `max_event_rate` and
  `max_reading_gap`. `counter` is a non-empty name; `unit` is the selected
  time unit; `width_bits` is the counter width; `uncertainty` and a non-null
  `max_event_rate` are exact rationals; and `max_reading_gap` is an unsigned
  tick count. `max_event_rate` may be `null`, which selects FR-251's default
  rate of one event per microsecond converted to the target unit. The request
  target does not carry `max_activations`: the command obtains that value
  from the `monitor.max_activations` caller setting (FR-255), required when
  `target` is present. Without `target`, the monitor uses the existing path
  and performs no plan preparation.
- `observations`: optional, a map from key to snapshot file, for records that name
  a snapshot by key.
- `records`: the relative path of a JSON Lines record file. It SHALL be
  required when the request is run through `command::run` (a missing
  `records` is listed as FR-1047 lists a missing required member), and the
  `monitor` entry, which reads the record stream its caller gives, SHALL
  refuse a request carrying it with `invalid-request` at stage `request`
  naming `records`. `command::run` over the request reads that file as the whole record stream,
  runs it to its end and returns one `filament.monitor-run/1` result document
  `{"format", "events": [...], "summary"}` holding every event in order and the
  summary, with the summary's exit code. This is the batch form of the same
  stream: a file of records gives the events a live stream of the same records
  gives.
- A runtime ingress adapter may supply those records directly from an
  application, log/metric collector or PLC, or through an aggregator. Every
  adapter SHALL produce the same closed JSON Lines records described below;
  an adapter that calls `MonitorSession` directly SHALL supply the corresponding
  typed observation, progress, through or checkpoint call. The monitor records
  accepted inputs in arrival order and enforces the same admission, clock and
  progress rules regardless of source.
- `deadline_ms`: optional, a finite non-negative integer that may shorten the
  inherited deadline for opening, resuming and each record or batch call.
  It applies to temporal and protocol streams and to provider-routed items
  within the open call.
- `items`: optional, a non-empty array of FSpec FR-520 analysis items, with
  `subject` and `documents` optional beside it, each member
  read as FR-620 reads it in a `native-analyze/1` request. These are the
  monitor request's provider-routed items ("Provider-routed items" below).
- `protocol`: optional, selects the protocol variant ("Protocol obligations"
  below): a closed object `{"name": N, "recording": R, "assessed_root": A?,
  "execution_instance": K?}`. `N` is the protocol's name; `recording`,
  `assessed_root` and `execution_instance` are FR-896's recording-mode item
  members of those names, spelled and read as FR-896 reads them, `recording`
  naming the identity the stream's recording is assessed under. A missing
  `name` or `recording` is refused `invalid-request` before any record; a
  missing `assessed_root` or root member settles as FR-896-AC-12 settles it. It
  cannot be combined with `clauses`, `trace`, `ledger`, `state`, `target`,
  `observations`, `items` or `require_certified`; each is
  refused `invalid-request` at stage `request` naming the member, before any
  record. Beside it, `subject` (FR-1033) and `documents` are read as FR-620
  reads them in a `native-analyze/1` request: the protocol subject, role
  bindings and `over`, and the model documents the recording item is assessed
  under. `clocks` stays the compile selection it is for every monitor request
  (FR-640): the program's package is emitted under it, and the recording item
  reads the clocks that package records as its `temporal_bindings` rows, as
  a package-route `native-analyze/1` request over the same compile does
  ("Decision: a clocked monitor's items are compared with the package route"
  below). A protocol request still requires `models` and `program`;
  `libraries` is optional, as for every monitor request.

The record stream is JSON Lines: one closed JSON object per line, each exactly
one of

- `{"observation": P, "stamp": S, "order_key": {"authority": A, "key": Z}, "missing": [M, ...]}`: one
  position, `P` an FR-641 position (an `observations` key, an inline snapshot
  document object `{"snapshot": {...}}`, or `{"sample": R}`), `S` an integer tick
  or an exact rational string as the kind requires, `stamp` and `order_key`
  optional as the kind allows; `missing` optional on a `timestamped` observation
  only, absent meaning an empty list, each `M` exactly FR-641's closed
  `{"position": N, "atom": N}` entry (non-negative JSON integers representable
  in `u64`), passed to FR-643 unchanged;
- `{"progress": G}`: a progress assertion (FR-641's `G`);
- `{"through": X}`: for the `timed` kind only, FR-642's completeness stamp,
  FR-643's `assert_through`;
- `{"checkpoint": PATH}`: write the session's checkpoint to `PATH`;
- `{"end": true}`: the last record; end of input without it ends the stream
  the same way. It ends the stream and adds no closure: the trace's closure
  comes from its kind, its latest progress assertion and its latest
  `through` (FR-643 "Trace end"). A caller closes a progressed trace with a
  `progress` record whose scope is `closed`.

In process: `command::monitor(path: &Path, records: impl Iterator<Item =
Result<Vec<u8>, std::io::Error>>, sink: &mut dyn FnMut(&MonitorEvent), limits:
RunLimits, cancel: &Cancel) -> Result<MonitorSummary, Box<RunError>>`. It also
takes the started process providers as `providers` and the run's
`ProviderOptions` as `options`, by FR-635's rule for every provider-routing
entry (FR-635 "One rule for every provider-routing entry"), and the caller's
negotiator as `negotiate: &dyn Negotiate`, the one `analyze_with_providers`
and `run` take (FR-961 "The negotiator is a parameter").

`RunLimits` SHALL carry a finite monotonic per-call deadline, defaulting to
FR-255's finite default (`TBD(measurement)`). The command SHALL apply it to
session open or resume and independently to processing each input record,
including each batch-file record. The frontend arms the corresponding
`Cancel` handle; the command reads no clock. A stream's total lifetime may
span many bounded record calls, but neither a record call nor open/resume may
be unbounded. A deadline stop returns the direct cancellation cause and a
summary for the admitted prefix with an incomplete/cancelled status; it never
creates a satisfied, violated or other clause verdict for unfinished work.
The protocol and provider-routed paths use the same finite deadlines, and
their request members cannot disable them.

### Provider-routed items

A provider receives a checked package and request items (FSpec FR-331); no
FR-331 member carries an observation record. The verdict of a monitored
clause over the observed stream is therefore always the session's (FR-643),
and the `clauses` never route to a provider. What a monitor request routes
is its `items`: claims of the same compiled program decided over the
program's behaviours, such as a clause monitored at run time that is also
proved over its model. `monitor` SHALL settle them exactly as
`analyze_with_providers` settles the items of the equivalent
`native-analyze/1` request (below), over the registry selected by
`options.engine_set` (FR-964) together with `providers`: route each item
(FR-620), negotiate it with `negotiate`, settle the items
`Supported` on a linked engine in process, and send the items `Supported`
on a provider through `fsl_analyze::provider::settle_items`, one FR-950
`ProviderRequest` per backend whose `package` is the admitted bytes of this
monitor's own compile, by one `ExternalProvider::settle` call per request
under `cancel`. A provider's `proved` is recorded `trusted`, its `refuted`
only after S6a replay reproduces its counterexample, and its `unknown` as
`inconclusive` `solver-inconclusive` (FR-290, FR-635).

The equivalent `native-analyze/1` request carries the monitor request's
`items`, `subject`, `documents` and `deadline_ms`, and selects the program
the monitor compiled. A monitor request without `clocks` selects it as the
analyze request's `program`, with the monitor request's `models`,
`libraries` and `integer_division`. A monitor request with `clocks` selects
it as `package` (FR-850): the handoff directory of the `native-compile/1`
request with the monitor request's `models`, `program`, `libraries`,
`integer_division` and `clocks` and a `handoff` member (FR-665), with the
same `models`.

The items SHALL settle after the program compiles and before the first
record is read, so a refused item is known before any event. With opening
completed, event and clause entries SHALL be those of the same request
without `items`. Once `cancel` fires no further provider request is sent.
Cancellation or deadline expiry during preparation or item settlement stops
opening with its direct cause and no session or event; no unfinished item
receives a verdict. A request without `items` calls neither the negotiator
nor any provider.

### Decision: a clocked monitor's items are compared with the package route

A clock selection is a compile input whose result the checked package
records as its `temporal_bindings` rows (FR-640). A source-route
`native-analyze/1` request carries `clocks` beside `program` (FSpec FR-520)
and compiles under them; a package-route one refuses `clocks`, because the
package already records them. The monitor's items are compared with the
package-route request over the package of the same compile, because that
package is exactly the bytes the monitor's providers receive. Comparing with it keeps every item family of the monitor's
program, temporal clauses on a clock included, under the one equality, where
a request over only the unit's value declarations would drop the clauses a
monitor is most likely to also prove over its model.

### Protocol obligations

A request with `protocol` replaces `clauses` and the trace members: the command
compiles the program, emits its package as the provider items above do (under
the request's `clocks` selections) and admits those bytes as the same bare
package a `native-analyze/1` `package` request admits. The session reads
that package only; it never falls back to the source route. FR-895 "Stream
assessment" owns the semantics; this requirement owns the command surface.

Each record is exactly one of:

- `{"observation": O, "correlates": k?}`: `O` one FSpec FR-737 recording
  observation; `correlates` the stream index of an observation already admitted;
- `{"closure": C, "lifecycle": L?}`: the recording's own closure record
  (FSpec FR-247) and its covering native prefix; only the full recording carries
  authority (FR-895 "Covering prefix");
- `{"end": true}`: adds no closure.

The command SHALL emit one event per changed row: a new row, or a change in a
row's verdict or cause, or a replacement of duplicate-effect evidence
under FR-895. For `duplicate-effect`, use `row.witness[1]` as the stable
identity when replacing the earlier row. The wire row omits the FR-990
publication rank, so a change in rank alone emits no command event. A
different first witness does emit a replacement. The event is `{"format": "filament.monitor-event/1",
"record": N, "protocol": P, "settled": B, "row": R}`, `R` the FR-895 row and
`settled` as FR-895 "Stream assessment" defines it. A record the session
refuses gives `{"format", "record", "protocol", "settled": false, "refusal":
{"stage": "request", "category": "refusal", "cause", "member", "message"}}`. A
retention limit that settles the session `incomplete` gives one event with
`settled` `true` and `limit` `{"limit", "value", "setting"}` in place of `row`.
The command then stops reading: no later record is read, parsed or refused,
and the summary is that of the settled session. A record line longer than
`observation.input_bytes`, counted on the raw line, is refused for that
record with cause `stage_limit_exceeded` and the refusal's `setting`
(`observation.input_bytes`), `bound` and `actual`; the state is unchanged
and the stream continues. A record is exactly one shape: `end` is admitted
only as `{"end": true}`, and any member beside a record's own (an `end` of
any value beside an observation or a closure included) refuses that record.
The `Cancel` handle is read again after each record is fetched and before it
is dispatched, so a record fetched after cancellation is neither stepped nor
refused, and the summary carries `cancelled`.

The stream settles through FR-896's recording-mode `global-conformance`
item: at `end`, at the end of input, and after a closure, the command builds the
FSpec FR-737 recording of the admitted evidence (observations, local orders,
correlations, the closure record or an `open` closure, and the lifecycle) and
settles that item over it on the same package run, under the request's
`recording`, `assessed_root`, `execution_instance`, `subject` and `documents`,
over the package the request's `clocks` compiled, with the same model input, invocation authority and cumulative native
budget the session read. The stream has no qualification of its own: a
proof needs the item's native lifecycle qualification, and a missing,
invalid, mismatched or stopped lifecycle settles exactly as the finite item
settles it. A stream that a retention limit settled `incomplete`, or that was
cancelled, does not settle through the item: its summary is the admitted
prefix's, which never proves.

The summary is `{"format": "filament.monitor-summary/1", "protocol": {"name",
"closure", "global", "obligations", "terminal", "item"?}, "records", "refused"}`,
and `cancelled` exactly when the stream was cancelled. When the stream settled
through the item, `obligations` and `global` are that item's FR-895 rows and
global result (the stream's own rows when the item declined before
assessment), `terminal` is its terminal record, `Uncertified` when `proved`,
and `item` its FR-621 entry, as `native-analyze/1` writes it. The exit code
follows FR-285 over that terminal as `native-analyze` maps it.

| State | observation | closure | end / end of input | checkpoint | progress / through | cancel |
| --- | --- | --- | --- | --- | --- | --- |
| open | admit or refuse the record | admit, then closed | summary (open) | refused `invalid-request` naming `checkpoint` | refused `invalid-request` naming the member | summary of the admitted prefix, cause cancelled |
| closed | refused `invalid-request` naming `observation` | refused naming `closure` | summary (closed) | refused | refused | summary |

A refused record leaves the state unchanged and the stream continues
(FR-644-AC-2). `checkpoint` is declined for a protocol stream: the session holds
no resumable state document. A protocol request is refused at open, before any
record, with the command-error envelope, exit 20 and no event, when its
emission is refused by its `clocks` selections or when it names a protocol the
admitted package does not hold; no source-route assessment is attempted.

## Outputs

- Every monitor event and summary carries `checking: "not-checked"`: the
  streaming monitor has no independent evidence checker. It does not build
  portable residual evidence for its temporal findings. Provider-routed items
  retain their own `checking` result under the request's evidence mode.
  Readers admit older events and summaries with no `checking` member
  and preserve the absent status.
- One `filament.monitor-event/1` object per status of each clause whose status
  changed at a record, in `clauses` order (one, or one per breach when the
  record shows several, FR-643 "Later breaches"): `{"format", "record", "position", "clause",
  "settled", "category", "basis", "disposition", "settlement"}`, `settlement`
  present exactly when `settled` is `true`, where `settled` is `true`
  exactly when the clause's status is `Settled` after the record, `record` is the zero-based line
  number, `position` the trace position, and `disposition` FR-267's clause-run
  disposition for that clause, written as FR-267 writes it. The `disposition`
  is that of the clause's report, `B(k)` or `B(s)` (FR-643 "Batch
  equality"), and carries no member of the reading that settled it. An
  event whose `settled` is `true` also carries `settlement`, FR-643's
  `Settlement` as the closed JSON object `{"step", "trigger", "basis",
  "horizon", "position", "through", "cause"}` with each member present exactly
  when FR-643 "Settlement" gives it, `cause` (`requested` or `deadline`)
  present exactly when `trigger` is `cancelled` (FR-853), decimal positions and counts as strings and
  `position` `null` where the reading names none, for example
  `{"step": "3", "trigger": "decided", "basis": "decisive-witness",
  "horizon": "2", "position": "2"}`; an event whose `settled` is `false`
  carries no `settlement`.
- At the end, one `filament.monitor-summary/1` object: each clause's final
  `settled` (`true` for a clause settled before the end, `false` for one
  settled by the end itself), category, basis and disposition, and
  `settlement` with the event's shape, present for every clause: a clause
  settled before the end carries the `settlement` of the event that settled
  it, the first of them when later breaches gave more, and a clause settled by the end itself carries `{"step": "<n>",
  "trigger": "finish"}`, `n` the number of counted calls made before
  `finish` (FR-643 "Counted calls": refused records do not count), and a clause
  still open when the stream is cancelled carries `{"step": "<n>",
  "trigger": "cancelled", "cause": "<cause>"}` (FR-853); the number of records
  read; `cancelled`, the handle's cause `requested` or `deadline`, present
  exactly when the stream was cancelled (FR-853); and the final ledger exactly when the kind carries progress (`progressed` or
  `timestamped`), so a `finite` stream's summary carries no ledger. A
  request carrying `items` adds the summary member `items`, one record per
  item in request order, each the item record FR-621 writes for that item in
  the outcome of the equivalent `native-analyze/1` request ("Provider-routed
  items"), and the `registry` member that outcome carries (FR-635); a
  request without `items` carries neither member.
- The temporal summary SHALL carry the cumulative unsigned integer counts
  `checked` (accepted observations), `violations` (all definite breaches),
  and `gaps` (refused input records and accepted observations with non-empty
  `missing`). Each of its clauses carries `breaches` and
  `breaches_complete`; the latter is false when a resource limit stopped
  tracking breaches for the clause. These counts continue after resume
  (FR-643). `records` and `refused` count the current invocation. The
  protocol summary arm has its own inputs and obligations below.
- The exit code: FR-285's code of the most severe final category, a settled
  item's category counted beside the clauses', under FR-285's one ranking
  (30, 20, 21, 22, 10, 11, 0). The monitor has no order of its own: every verb
  ranks categories the same way so a caller reads an exit code the same way
  everywhere, and an incomplete or unsupported item means the run did not
  decide everything, which outranks a decided violation. A violation beside
  an `unknown` or incomplete item therefore exits 22. A stream that refused
  at least one record and took none has judged nothing: FR-285's refusal
  code is counted beside the others, so it never exits 0. An observation, a
  progress record and a `through` record are records taken; a checkpoint and
  the end record are not.

## Behavior

- `command::monitor` SHALL write nothing to the process streams; it hands each
  event to `sink` before reading the next record, so a driver that writes events
  as they come gives a live monitor.
- The events SHALL be exactly the status changes FR-643's `step` reports (a
  change of the clause's settled status, category or published FR-267
  disposition, including its counterexample or refusal details even when the
  temporal verdict is unchanged), so the events plus the
  summary agree with a batch run over the same records in FR-643's "Batch
  equality" sense (FSpec FR-114): a pending clause's latest event carries the
  batch disposition over the records so far, a settled clause's carries
  the batch disposition over the records that decided it (an event for a later
  breach adds to that one and does not replace it), and a clause
  settled on a limit carries its `incomplete` limit report instead, which no
  batch run produces (FR-643 "Settlement").
- The observation reader SHALL reject a `missing` value that is `null` or not
  an array, and an entry with an unknown, duplicate, absent or `null` member,
  or a `position` or `atom` of the wrong JSON type or outside `u64`, as a
  malformed record naming the offending member (for example
  `missing[0].atom`). The reader SHALL likewise refuse a repeated top-level
  `missing` member. These refusals produce the existing `invalid-request` refusal event
  at stage `request`, leave the session unchanged and allow the next record.
  The reader SHALL refuse a `missing` member on a non-observation record as
  an unknown member. When an observation is not `timestamped`, the reader SHALL
  refuse its `missing` member, even for an empty array. Position and atom admission remains the
  session's rule in
  [FR-643](FR-643-monitor-a-trace-incrementally-one-observation-at-a-time.md).
- A malformed record (not one closed object of the forms above, an observation
  key `observations` lacks, a stamp of the wrong form for the kind) SHALL produce
  a `filament.monitor-event/1` with `category` `refusal`, `invalid-request`,
  naming the record and member, and SHALL leave the session unchanged; the stream
  continues. A step refused by FR-643 (order, admission, contradiction) is reported
  the same way with FR-643's record. The summary counts refused records.
- A request-file defect, a compile refusal, an `open` refusal or a `resume`
  refusal SHALL return the command-error envelope before any record is read, as
  FR-100 refuses a run request, exit 20.
- The monitor request reader SHALL validate a present `target` against FR-251
  before reading records. A malformed or inadmissible target SHALL return
  `invalid-request` at stage `request`, exit 20, with message
  `invalid request member /request/target: invalid MonitorTarget`, details
  `{"path":"/request/target"}`, and a diagnostic naming `target`; the sink
  receives no event. An absent `target` SHALL preserve the existing monitor
  behavior and SHALL NOT prepare a plan.
- When `target` is present, `command::monitor` SHALL prepare the monitor plan
  before reading the first record. It SHALL derive the `PlanRoot` and its
  authority from the request target and checked emission through
  `PlanRoot::admit_authority` as FR-251 requires; downstream selection SHALL
  use that admitted authority. It SHALL NOT perform a second strict read of
  the same emission. Preparation SHALL enforce the caller-supplied
  `monitor.preparation_work_units` and `monitor.preparation_storage` caller
  bounds, and use the caller-supplied `monitor.max_activations` setting for the
  plan's activation capacity. A reached preparation bound SHALL return
  FR-255's `stage_limit_exceeded` outcome with `kind`, `bound`, `actual` and
  `setting`, naming the setting and how to raise it, before any record is read
  and with no event.
- The driver's `monitor` verb SHALL take the request file operand and `--input
  <file>` (default standard input), write each event and the summary as one JSON
  line to standard output, and follow FR-287's stream, usage and exit rules.
  It SHALL accept `--provider-config` and `--provider-limit` as every
  provider-routing verb does (FR-287, FSpec FR-561), passing the processes it
  started as `providers` and the resolved limits as
  `options.provider_limits`, and its production negotiator as `negotiate`;
  it refuses neither option on `monitor`.
- Every event and summary `command::monitor` hands back shall validate
  against its published schema.
- The driver and `command::run` shall encode every event and summary
  through FR-286's one encoder, `fsl_foundation::canonical_json::encode`.

### Published schemas

The event and the summary are published as two JSON Schemas (draft
2020-12) beside the types that build them in `fsl-command`:

| Object | File | `$id` | Constant |
| --- | --- | --- | --- |
| `filament.monitor-event/1` | `fsl-command/schemas/filament-monitor-event-1.schema.json` | `urn:filament:monitor-event:1` | `fsl_command::command::monitor::MONITOR_EVENT_SCHEMA_1` |
| `filament.monitor-summary/1` | `fsl-command/schemas/filament-monitor-summary-1.schema.json` | `urn:filament:monitor-summary:1` | `fsl_command::command::monitor::MONITOR_SUMMARY_SCHEMA_1` |

Each constant is its file's text (`include_str!`), so the driver's tests of
`fsl monitor` (driver FR-025) validate each line it writes against the same
bytes. A refusal or failure the stream ends with is a `filament-outcome/1`
document and validates against FR-286's `urn:filament:outcome:1`.

- Each schema describes every member at every depth and closes every object
  (`unevaluatedProperties: false`). The event's `settlement` is required
  exactly when `settled` is `true` and absent when it is `false`, and its
  `cause` is required exactly when `trigger` is `cancelled`. The summary schema admits `ledger` as a structurally optional member: the
  summary does not identify its request kind, so that schema alone cannot
  determine its presence. After structural validation, a consumer SHALL check
  the ledger presence rule against the actual request's trace kind: `ledger` is
  required for `progressed` and `timestamped`, and forbidden for `finite` and
  `timed`, including a present `null`. This rule reports a presence mismatch at the root
  pointer; it SHALL NOT infer kind from a result, basis, settlement or ledger
  value. The existing present-ledger object/null spelling remains unchanged.
  The summary's `cancelled` is present exactly when the stream was cancelled,
  and its `items` and `registry` occur together or not at all.
- `disposition` is described by a `$defs` entry transcribed from FR-267's
  clause-run disposition spelling, for an event that names a clause. A
  refusal event names none: its `clause` is `null`, `settled` `false`,
  `basis` `unavailable`, and its `disposition` is one of two closed shapes.
  A malformed record gives the request refusal `{"stage": "request",
  "category": "refusal", "cause": "invalid-request", "member", "message"}`,
  `member` the record member it names; a step FR-643 refuses (order,
  admission, contradiction) gives FR-643's refusal record, the
  `filament-outcome/1` document of the refusal, a `$ref` to
  `urn:filament:outcome:1`. The schema selects the shape by `clause`:
  `null` admits only these two, a clause name only FR-267's disposition. The summary's `items` entries and
  `registry` are FR-621's analyze item and FR-635's registry, and are a
  `$ref` into `urn:filament:outcome:1`, so one description serves the
  monitor summary and the analyze document.
- Each schema is versioned with its object's format as FR-286 "Published
  schema" states for the outcome document: an added optional member updates
  the `/1` file in the same change as the type; a change an existing reader
  cannot read is `/2` with its own file and `$id`.

The schemas are checked against a golden corpus,
`fsl-command/tests/fixtures/monitor-golden/`, one JSON Lines file per
stream an acceptance criterion of this requirement runs (AC-1, AC-2, AC-6,
AC-7, AC-8 and a cancelled stream), holding the canonical encoding of each
event and of the summary, in order, as the driver writes them. The corpus
test reruns each stream, compares each line with the file, checks each line
is its own RFC 8785 re-encoding, and validates each event line against
`MONITOR_EVENT_SCHEMA_1` and the summary line against
`MONITOR_SUMMARY_SCHEMA_1`.

- A request with provider-routed `items` MAY carry `require_certified`, a JSON
  boolean, absent meaning `false`, read only beside `items`, which settles
  them under [FR-1052](FR-1052-settle-a-proof-that-is-not-certified-inconclusive-when-the-request-requires-certified-proofs.md).

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-644-AC-1 | `command::monitor` over FR-643-AC-1's three clauses and five snapshot records ending `{"end": true}` hands the sink one event per status change, at the record that caused it, and returns a summary whose dispositions equal FR-283's batch `monitor` over the closed trace; the exit code is 10. | Test (TC-1668) |
| FR-644-AC-2 | A record with an unknown member between two good records gives one `refusal` event naming that record, and the events and summary for the good records equal those of the stream without it. | Test (TC-1668) |
| FR-644-AC-3 | A `{"checkpoint": PATH}` record after record 2, then a second `command::monitor` call whose request names that file as `state` and whose stream holds records 3 to 5, gives the events of records 3 to 5 that the uninterrupted stream gives. | Test (TC-1669) |
| FR-644-AC-4 | A request naming a clause the program lacks returns the command-error envelope, exit 20, and the sink receives nothing; `command::monitor` writes no byte to stdout or stderr. | Test (TC-1669) |
| FR-644-AC-5 | Through `command::run`, a `native-monitor/1` request whose `records` file holds sample observations for two infinite-trace clauses over a record trace subject, `Reaches` (`eventually holds(r.level = 2)`) and `Never` (`always holds(r.level < 2)`), over levels 0, 1, 2, 1 then `{"end": true}` returns a `filament.monitor-run/1` document in which, for each clause after each observation record `k`: the `category` of the clause's latest event equals the `category` of the clause-run result of the native-run/1 request over the `finite` trace of samples 0 to `k`; that event's `disposition` equals the clause-run disposition over samples 0 to `j`, `j` the record of the latest event (`Never` settles `violation` at record 2, its event `settled` `true`, so from record 2 on `j` is 2 and its disposition carries the three-sample counterexample while the run over four samples carries four; `Reaches` is `pending` with events `settled` `false` at records 0 and 1 and settles `success` at record 2, its witness and good prefix (FR-643-AC-1, AC-6), its event `settled` `true`, so from record 2 on `j` is 2); the summary's `settled` and disposition for each clause equal its latest event's, both `settled` `true`; the summary's `settlement` is the settling event's for each clause, `step` `"3"` and `trigger` `decided`; and the exit code is 10 (`Never` is violated). | Test (TC-1668) |
| FR-644-AC-6 | A `timed` stream of FR-643-AC-10's `Ack` with the one record `req` at 0, followed by `{"through": "250"}`, gives, at the `through` record, an event for `Ack` with `settled` `true` and category `violation`; a `{"through": X}` record on a `finite` stream, and a record `{"end": "closed"}`, each give a `refusal` event, `invalid-request`, naming `through` and `end` respectively, and leave the session unchanged. | Test (TC-2324) |
| FR-644-AC-7 | Through `command::run`, a `finite` stream of FR-643-AC-7's `E` over levels 0, 1, 2 then `{"end": true}` gives at record 2 an event with `settled` `true`, a `disposition` equal to the native-run/1 clause run over samples 0 to 2 (category `success`, basis `closed-scope`, no `finite_window`), and `settlement` `{"step": "3", "trigger": "decided", "basis": "decisive-witness", "horizon": "2", "position": "2"}`; the events at records 0 and 1 carry `settled` `false` and no `settlement`; the summary entry carries the same `settlement`, and the summary has no `ledger`. | Test (TC-2340) |
| FR-644-AC-8 | `command::monitor` over AC-1's stream, its unit adding `function Even using v(n: Integer): Boolean pure { n * 2 - n = n }`, with `items` `[{"claim": "Even", "kind": "value-validity", "backend": "fsl.test-recording-provider"}]` and the recording provider (advertising `value-validity` `unbounded`, answering `proved`) in `providers`, calls the provider's `settle` exactly once, before the sink receives its first event, with one `ProviderRequest` holding the items of `Even` whose `package` decodes to the monitor's admitted package; the summary's `items` and `registry` equal those of `analyze_with_providers` over the equivalent `native-analyze/1` request, which, since AC-1's request carries `clocks`, is the `package` request over the handoff directory of the `native-compile/1` request with AC-8's `models`, `program` and `clocks` ("Provider-routed items"), each item `proved` with certification `trusted`; the events and the summary's clause entries equal those of the same stream without `items`, and the exit code is 10. | Test (TC-2984) |
| FR-644-AC-9 | AC-1's stream with the recording provider in `providers` and no `items` calls neither the negotiator nor the provider, and its events and summary are byte-equal to the stream's with `providers` empty. | Test (TC-2984) |
| FR-644-AC-10 | AC-8's request whose item names the unregistered backend `fsl.absent` settles that item `invalid-request` `unknown-backend` in the summary's `items`, calls no provider, still streams every record with AC-1's events, and exits 20; AC-8's request with a provider answering `unknown` settles the item `inconclusive` `solver-inconclusive` and, beside AC-8's violation, exits 22 (FR-285's ranking: an inconclusive item outranks the violation), and with every clause successful exits 22; two providers of one `BackendId` refuse `invalid-request` naming `providers`, exit 20, before any record is read and with no event. | Test (TC-2984) |
| FR-644-AC-11 | AC-8's request with `cancel` fired before `monitor` is called returns a cancelled open outcome with cause `requested`, exit 22, and produces no session, event, provider request or verdict; the driver's `fsl monitor monitor.json --provider-config providers.json --input records.jsonl` over AC-8's request and a configured test plugin writes AC-8's events and a summary carrying its `items`, and does not refuse `--provider-config`. | Test (TC-2984) |
| FR-644-AC-12 | Every line of `fsl-command/tests/fixtures/monitor-golden/` equals the canonical encoding of the event or summary its stream gives, is its own RFC 8785 re-encoding, and validates against `MONITOR_EVENT_SCHEMA_1` or `MONITOR_SUMMARY_SCHEMA_1`. AC-7's record-2 event fails validation with `settlement` removed (an error at the root pointer, keyword `required`), with `/settlement/trigger` set to `"decide"` (an error at `/settlement/trigger`) and with a member `extra` added (an error at the root pointer); AC-7's record-0 event with a `settlement` added fails at the root pointer; AC-2's refusal event validates, and fails with `/disposition/member` removed (an error at `/disposition`) and with `clause` set to a clause name while its `disposition` stays the request refusal (an error at `/disposition`); AC-6's `through` refusal event validates; The generic summary schema plus the ledger presence rule for the actual request kind refuses AC-7's finite summary with any `ledger` added (including `null`) and refuses a progressed or timestamped summary with `ledger` removed, each at the root pointer. A finite summary without `ledger` and a progress-carrying summary with its real existing ledger value pass both checks. AC-8's summary with `registry` removed fails structural validation at the root pointer; unknown fields remain structurally refused. | Test (TC-3115) |
| FR-644-AC-13 | Stream FR-643-AC-13's timestamped observations with `missing: [{"position": 18, "atom": A}]` on observation 18. Events and final summary match the session and batch reports, including `MissingValuation { position: 18, atom: A }` and exit 11. An omitted `missing` and `missing: []` give identical events and summary for the same timestamped stream. | Test |
| FR-644-AC-14 | Between good timestamped observations, supply records with `missing: null`, a non-array value, entries with absent, unknown, duplicate or null members, negative, fractional, string or overflowing-u64 `position` or `atom`, and a duplicate top-level `missing`. Each yields one stage-`request` `invalid-request` refusal event naming the member and changes no session state; subsequent good records give the events and final clause reports of the stream without the refused records. A `missing` member on a progress record, or on a non-timestamped observation even as `[]`, is likewise refused naming `missing`. | Test |
| FR-644-AC-15 | An AC-1 `native-monitor/1` request without `target` admits and streams as before; with `monitor.preparation_work_units=0` and `monitor.preparation_storage=0`, it performs no plan preparation and the same events and summary are returned. | Test (TC-721) |
| FR-644-AC-16 | The `timed` `Ack` request for FR-251-AC-1's clause and target, with `target.max_event_rate: null` and `monitor.max_activations=8`, prepares one plan before reading the first record, uses the default event rate and activation capacity 8, and obtains the selected plan and package only through the authority returned by `PlanRoot::admit_authority`; the request at tick 0, `ack` at tick 2998 and completeness assertion through tick 2999 produce the same settled result as FR-251-AC-1. No plan is prepared before request validation or after the first record. | Test (TC-721) |
| FR-644-AC-17 | A present `target` with an unknown or repeated member, a missing required member, wrong member type, invalid counter, invalid unit, out-of-range width, invalid uncertainty, invalid non-null rate or zero reading gap is refused `invalid-request`, stage `request`, exit 20, with message `invalid request member /request/target: invalid MonitorTarget`, details `{"path":"/request/target"}` and a diagnostic naming `target`; the monitor reads no record and the sink receives no event. A `null` `max_event_rate` is admitted. | Test (TC-721) |
| FR-644-AC-18 | With AC-16's target and W discrete preparation visits, `monitor.preparation_work_units=W-1` returns `stage_limit_exceeded` before records with cause `search-limit`, bound W-1, needed count W and setting `monitor.preparation_work_units`; at W the plan is admitted and the stream runs. This limit counts only this stage's own visits. | Test (TC-721) |
| FR-644-AC-19 | With AC-16's target and measured preparation storage S, `monitor.preparation_storage=S-1` returns `stage_limit_exceeded` before records with `kind` `storage`, `bound` S-1, `actual` S and `setting` `monitor.preparation_storage`; at S the plan is admitted and the stream runs. | Test (TC-721) |
| FR-644-AC-20 | With the `native-monitor/1` request `examples/rover/requests/monitor-event-position.json` (clause `ReachesWithin2Events`) and records `examples/rover/records/monitor-event-position.jsonl` (levels 0, 1, 2; closed progress through event position 2; `end: true`), `command::monitor` returns exit 0 and `summary.clauses[0].category` is `success`; the sink receives at least one `success` event. | Test (TC-1668) |
| FR-644-AC-21 | With the request of AC-20 and `examples/rover/records/monitor-event-position-late.jsonl` (levels 0, 1, 1; closed progress through event position 2; `end: true`), `command::monitor` returns exit 10 and `summary.clauses[0].category` is `violation`; the sink receives at least one `violation` event. | Test (TC-1668) |
| FR-644-AC-22 | With the `native-monitor/1` request `examples/rover/requests/monitor-fixed-sample.json` (clause `ReachesWithin2Samples`, epoch 0 ms, period 1 ms) and records `examples/rover/records/monitor-fixed-sample.jsonl` (levels 0, 1, 2; closed progress through sample 2; `end: true`), `command::monitor` returns exit 0 and `summary.clauses[0].category` is `success`; the sink receives at least one `success` event. | Test (TC-1668) |
| FR-644-AC-23 | With the request of AC-22 and `examples/rover/records/monitor-fixed-sample-late.jsonl` (levels 0, 1, 1; closed progress through sample 2; `end: true`), `command::monitor` returns exit 10 and `summary.clauses[0].category` is `violation`; the sink receives at least one `violation` event. | Test (TC-1668) |
| FR-644-AC-24 | With the `native-monitor/1` request `examples/rover/requests/monitor-timestamped.json` (clause `ReachesWithin200ms`) and records `examples/rover/records/monitor-timestamped.jsonl` (levels 0, 1, 2 at 0, 100, 200 ms; closed progress through 200 ms; `end: true`), `command::monitor` returns exit 0 and `summary.clauses[0].category` is `success`; the sink receives at least one `success` event. | Test (TC-1668) |
| FR-644-AC-25 | With the request of AC-24 and `examples/rover/records/monitor-timestamped-late.jsonl` (levels 0, 1, 2 at 0, 100, 300 ms; closed progress through 300 ms; `end: true`), `command::monitor` returns exit 10 and `summary.clauses[0].category` is `violation`; the sink receives at least one `violation` event. | Test (TC-1668) |
| FR-644-AC-26 | A request with `protocol` together with each of `clauses`, `trace`, `ledger`, `state`, `target` or `observations` is refused `invalid-request` naming that member, exit 20, before any record. `checkpoint`, `progress` and `through` records are refused for that record with `invalid-request` naming the member, and the state is unchanged. | Test |
| FR-644-AC-27 | A conforming protocol stream of observations ending `{"end": true}` without a closure gives one event per changed row, a summary whose `global` is `inconclusive` with `open-history`, and a terminal and exit code equal to the finite recording item's over the same recording. For `a`, `z` then independent `m`, the two duplicate events carry `[0,1]` and `[0,2]`. For `z`, `a` then independent `m`, the three events carry `[0,1]`, `[2,0]` and `[2,1]`. | Test |
| FR-644-AC-28 | A closure and lifecycle stream whose lifecycle the native qualification admits gives a summary terminal of `proved`, `Uncertified`, and an exit code, rows and item entry equal to the native-analyze global-conformance item over the same recording on the package route. The same stream with no lifecycle, with a mismatched lifecycle or with an invalid one gives the finite item's terminal, rows and exit code for that recording, never a proof. | Test |
| FR-644-AC-29 | A stream that observes a node a second time outside a repeat gives a violated row whose event has `settled` `true`, a summary whose `global` is `refuted`, and a terminal and exit code equal to the finite recording item's over the same recording. | Test |
| FR-644-AC-30 | A compensation that is pending, one that failed and one that completed, each as a stream, give rows and a summary equal to the finite recording item's for the same evidence. | Test |
| FR-644-AC-31 | An await with no reading stays `pending` through unrelated records and becomes `violated` `missing` at a `closed` closure. A later reading outside the window decides it `violated` at that record. | Test |
| FR-644-AC-32 | A malformed observation between two good records gives one refusal event naming the record and the pointer; later events equal those of the stream without it. | Test |
| FR-644-AC-33 | An obligation with no deciding observation is `pending` while the closure is open and `violated` `missing` once it is closed (FR-895-AC-52 through the stream). | Test |
| FR-644-AC-34 | A `Cancel` fired during a protocol stream gives the summary of the admitted prefix with `cancelled`; no satisfied, violated or other verdict row is made up for unfinished work. | Test |
| FR-644-AC-35 | A protocol request is refused at open, before any record, with the command-error envelope, exit 20 and no event, when its emission is refused by its `clocks` selections (FSpec FR-331 `package-not-emitted`) or when it names a protocol the admitted package does not hold; no source-route assessment is attempted. | Test |
| FR-644-AC-36 | A protocol request without `assessed_root`, or whose `assessed_root` lacks `observation`, `subject` or a required object-subject member, streams its rows and settles its summary `declined` `invalid-input` with `invalid_runtime_input`/`missing-member` naming that member, as FR-896-AC-12 settles the finite item; a request without `recording` is refused `invalid-request` before any record. | Test |
| FR-644-AC-37 | A deadline expiring during open or resume produces no session, event or verdict. A deadline expiring while a record is admitted returns the summary of the prior admitted prefix with the direct deadline cancellation cause; batch-file records have the same per-record bound, and neither the protocol nor provider-routed request may opt out. | Test |
| FR-644-AC-38 | A stream whose every observation is refused exits 20, with a checkpoint record among them or without. | Test |
| FR-644-AC-39 | Each breach first decided by finish is emitted before the summary, with its absolute observation position and settlement trigger `finish`. Its `record` is the end record's index when present or the number of records read at exhaustion. A cancelled finish emits no finish breach. | Test |
| FR-644-AC-40 | Through `command::run`, 100 accepted observations, three breaches and one refused record yield `checked: 100`, `violations: 3`, `gaps: 1` and three breaches for the clause, with the same cumulative counts after checkpoint and resume. An accepted observation with nonempty `missing` counts as one gap. The temporal stream's schema and golden records carry the added summary counts. | Test |
| FR-644-AC-41 | Deliver an equivalent ordered sequence of snapshots, record samples and explicit progress through a direct application adapter, a log/metric collector, and a PLC-to-aggregator adapter. Each path produces the same JSON Lines input sequence or typed session calls, the same ordered monitor events and the same final summary. Remove one source item and the adapter reports a visible gap or refusal; provide only silence or an empty poll and no progress is asserted. A corrected item at the next accepted source position continues the same session. | Test |

## Dependencies

- [FR-643](FR-643-monitor-a-trace-incrementally-one-observation-at-a-time.md):
  the session the command drives.
- [FR-287](FR-287-reach-fsl-through-the-driver-cli.md),
  [FR-285](FR-285-map-every-outcome-category-to-one-exit-code.md): the verb and
  exit codes; [FR-267](FR-267-write-run-results-as-native-run-result-2.md): the
  disposition encoding.
- FSpec FR-114, FR-301.
