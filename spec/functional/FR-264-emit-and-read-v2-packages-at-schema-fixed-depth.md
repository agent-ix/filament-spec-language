---
id: FR-264
title: "Emit and read v2 checked packages whose depth the schema fixes"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-027
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-030
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-093
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-096
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-258
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-322
    type: depends_on
---
# FR-264: Emit and read v2 checked packages whose depth the schema fixes

## Description

FSpec FR-322 defines a v2 node `body` by a stratified grammar in which no
production names itself or a higher stratum, so the JSON depth of every v2
package is fixed by the schema, whatever the model's size (ADR-030 D-2).
The S4 emitter and FSL's I2 read SHALL keep to that grammar: the emitter
writes every package in it, and the read bounds v2 packages by size and work
limits only (ADR-030 D-4.9).

## Behavior

1. **Emission.** The S4 v2 emitter SHALL write every node body in FSpec
   FR-322's stratified body grammar, with each composite subterm as its own
   node reached by `reference` (FR-258).
2. **Read limits.** FSL's I2 read SHALL bound a v2 artifact by `i2.input_bytes`,
   `i2.nodes`, `i2.edges`, `i2.occurrences`, `i2.diagnostics`, `i2.work_units` and
   `i2.native_join_storage`, passed to IR's checked-package reader, with published
   defaults of 16777216 bytes, 10000 nodes, 100000 edges, 100000
   occurrences, 10000 diagnostics, 16777216 work units and 16777216 logical storage units (the last supplied by the outer configuration, FR-255), each with no
   ceiling, and no depth limit
   or setting. When IR's reader reports one of those limits, FSL SHALL return `StageFailure::Limit` with
   its kind, bound, count reached, setting (FR-255) and the locus FR-096
   defines.
3. **Malformed wire.** When IR's reader refuses a node body outside FR-322's
   stratified grammar, FSL's I2 read SHALL return the refusal with code
   `malformed_wire` (FSpec FR-322-AC-40).
4. **Fixed-depth decoded nodes.** The decoded nodes of a `V2Read` SHALL be
   fixed-depth types, so that cloning, comparing, formatting for debug and
   dropping a `V2Read` visit its nodes without native recursion.
5. **Emission output ceiling.** The S4 v2 emitter SHALL bound the canonical
   bytes it writes for one package by `emit.output_bytes` (FR-255), a ceiling
   the caller owns: every emit entry takes it as an argument, and no emit path
   below the outer configuration is unbounded. The bound is inclusive: a
   package whose canonical bytes number exactly the bound is emitted, and the
   emitter writes no bytes for one byte more. A package the emitter returns
   from its remembered emission counts the same bytes against the bound
   supplied by the call. When the package would exceed the bound the emitter SHALL return
   `EmitRefusal::OutputLimit`, whose catalog code is `stage_limit_exceeded`
   with cause `input-bytes-exceeded`, carrying kind `input bytes`, the
   configured bound, the first unpaid byte count (`bound + 1`), and
   setting `emit.output_bytes`; the compile lifecycle returns it as its
   `Limit` refusal. The published default is 16777216 bytes, supplied by the
   outer configuration (FR-255). The `body_locations` rows of a function body
   carry each term's path relative to the previous term of the body walk
   (FSpec FR-322 `{origin, up, down}`), so a body's rows grow linearly with
   its size, not with the square of its depth: the emitter charges each row
   the bytes it is written in, its `up` and `down` as they serialize and the
   row's other members, against this bound before it builds the row, and a
   body whose rows would exceed it is refused with the same `OutputLimit`,
   whose actual count is `bound + 1`, even when a complete row or encoder
   fragment would cross the bound by several bytes. The same first-unpaid
   count applies to a refused remembered emission; its complete remembered
   length is not the refusal's actual count. No refusal returns a partial package.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-264-AC-1 | On a thread with a 512 KiB stack, a package holding a 2,000-term sum, compiled under limits raised to fit it, is emitted, read back through FSL's I2 read with `i2.*` raised to fit it, and verified at its emitted `package_id`. The `V2Read` clones, compares equal to its clone, formats for debug and drops on the same thread. | Test (TC-738) |
| FR-264-AC-2 | Every node body of every package the emitter writes for the TC-415 corpus and for AC-1 is in FR-322's stratified grammar, checked by a walk of the emitted JSON that classifies each body position as Leaf, Group, Tuple, Member or Body. | Test (TC-738) |
| FR-264-AC-3 | A v2 artifact identical to an emitted one except that one `application` argument is an inline `application` term is refused by FSL's I2 read with code `malformed_wire`, with no limit outcome. | Test (TC-739) |
| FR-264-AC-4 | A v2 artifact with more nodes than `i2.nodes` at bound `B` returns `StageFailure::Limit` with kind node count, bound `B`, IR's consumed count and setting `i2.nodes`, with `Locus::Artifact`; read again with `i2.nodes` raised through the v2 read limits' builder and through FR-255's settings operation given `i2.nodes=<n>` (FR-255), which the driver CLI exposes as `--limit` (ADR-029 CB-1), it verifies. | Test (TC-739) |
| FR-264-AC-5 | On a thread with a 512 KiB stack and the default limits, a v2 artifact whose JSON is 100,000 arrays deep is refused by FSL's I2 read with code `malformed_wire`, with no limit outcome and no outcome naming a depth. | Test (TC-739) |
| FR-264-AC-6 | A package whose canonical emitted bytes number `N` is emitted at `emit.output_bytes` `N`, with bytes equal to the bytes emitted under a larger bound. At bound `N - 1` it returns `EmitRefusal::OutputLimit` with code `stage_limit_exceeded`, cause `input-bytes-exceeded`, kind input bytes, bound `N - 1`, actual first unpaid byte `N` and setting `emit.output_bytes`, and returns no partial package. At bound 0 it returns the same refusal with bound 0 and actual first unpaid byte 1. | Test (TC-738) |
| FR-264-AC-7 | A package emitted once with canonical byte length `N` and then offered again to an emit entry at a bound `B < N` returns the same `OutputLimit` refusal with configured bound `B` and actual first unpaid byte `B + 1`, including actual 1 at bound 0; at bound `N` it returns the remembered emission unchanged. The compile lifecycle given `emit.output_bytes` `N - 1` returns `CompileRefusal::Limit` naming `emit.output_bytes`, and given `N` emits. | Test (TC-738) |
| FR-264-AC-8 | A sum `x + x + ... + x` with 100,000 `+` applications (100,001 terms) nested on the left emits a complete package on a thread with a 512 KiB stack under finite explicit caller ceilings derived before emission from the checked input and fixed schema/body-walk coefficients, as FR-531-AC-41 states. Its `body_locations` rows have at most 200,000 relative entries (one `up` per row plus its `down` entries; FSpec FR-322-AC-510 BL-D1), and its actual complete bytes and charged native strict-read and lending-cursor work are recorded against those bounds. With the same checked input and other stage ceilings unchanged, setting only `emit.output_bytes` to the published default 16777216 instead returns `EmitRefusal::OutputLimit` with code `stage_limit_exceeded`, setting `emit.output_bytes`, configured bound 16777216 and actual first unpaid byte 16777217, and no partial package. | Test (TC-738) |
| FR-264-AC-9 | The emit entries meter `emit.output_bytes` as each typed section (source map, temporal rows, claim names, term-data rows including `body_locations`, requirement rows) is built, so a bound the package exceeds refuses before the sections after the crossing section are allocated: for a package of `N` canonical bytes, the allocations (counted, not wall time) of an emit at bound `N / 10` are fewer than two thirds of those of an emit at bound `N - 1`, and the refusal is the same `OutputLimit` refusal as FR-264-AC-6. | Test (TC-738) |
| FR-264-AC-10 | The checked package emitted from TC-3242's source with exactly 1,000 nested Boolean `not` nodes reads through I2 and verifies at its emitted `package_id`. At the exact encoded byte count and I2 node count it reads; one byte below the encoded byte count returns `StageFailure::Limit` with `stage_limit_exceeded` naming `i2.input_bytes`, and one node below the reader count returns the same typed limit naming `i2.nodes`. | Test (TC-3242) |
| FR-264-AC-11 | The checked package emitted from TC-3242's left-associated 10,000-term sum reads through I2 and verifies at its `package_id` with `i2.nodes` and `i2.input_bytes` raised to the counted values. One node below the I2 node count returns `StageFailure::Limit` with kind node count, the bound and consumed count, and setting `i2.nodes`; the byte counter is separate. | Test (TC-3242) |
| FR-264-AC-12 | The checked package emitted from TC-3242's 1,000 enum declarations reads through I2 and retains all declarations and its `package_id` when `i2.nodes` and `i2.input_bytes` fit. One node below the I2 count returns `StageFailure::Limit`/`stage_limit_exceeded` naming `i2.nodes`; one byte below the encoded artifact length returns that typed limit naming `i2.input_bytes`. | Test (TC-3242) |
| FR-264-AC-13 | I2 reads both checked packages from TC-3242's link row and retains each emitted `package_id`: the inheritance package has 1,001 types connected by `extends`; the redefinition package has 1,001 types; its source-object identity rows list each type's supertype as for the inheritance package, and each type's own `operations` holds exactly one entry `Link<n>::query` with `query` true and no parameters. The redefined target is not carried on the wire or in the identity rows (FSpec FR-610 "Identity rows"), so no `redefines` edge is retained or counted. A source `extends` is not a graph dependency edge: it is read from the admitted package's source-object identity rows (FR-569 "Source-object identity rows"), where the root type lists no supertype and each of the other 1,000 types lists exactly its parent. The inheritance package holds 1,001 nodes, one for each type: `i2.nodes` 1,001 reads it and `i2.nodes` 1,000 returns `StageFailure::Limit`/`stage_limit_exceeded` naming `i2.nodes`. An `i2.nodes` bound one below the redefinition package's node count returns the same typed limit; encoded bytes use separate `i2.input_bytes`. | Test (TC-3242) |
| FR-264-AC-14 | I2 reads the TC-3242 checked package carrying the ordered 100,000-value collection and verifies its `package_id` and all values when `i2.nodes` and `i2.input_bytes` fit. One node below the reader's node count returns `StageFailure::Limit`/`stage_limit_exceeded` naming `i2.nodes`; one byte below the encoded artifact length returns that result naming `i2.input_bytes`. `identity.input_bytes` does not bound this v2 artifact read. | Test (TC-3242) |

## Dependencies

- [ADR-030](../decisions/ADR-030-arbitrary-nesting-depth-no-fixed-caps.md)
  D-2, D-4.9 and D-8 overlap item O-1.
- [FR-093](FR-093-lower-checked-value-expressions-to-fr-322-terms.md) and
  [FR-258](FR-258-check-and-lower-expressions-at-any-depth.md) define the
  terms lowering writes.
- [FR-096](FR-096-stage-limits-refusal-records-and-readers-carry-a-locus.md)
  defines the I2 reader's limit loci.
- [FR-255](FR-255-name-the-setting-that-raises-a-reached-limit.md) names the
  `i2.*` and `emit.output_bytes` settings.

## Overlap

Enforcing FR-322's stratified grammar in IR's checked-package reader, and
removing that reader's depth limit and recursive decode, are IR's work
(ADR-030 D-8 O-1, Linear IR-495), which IR has merged. FSL's read has no
depth member, no depth limit kind and no clamp.

## References

- FSpec FR-322 (checked-package artifact and its v2 body grammar).
- FSpec FR-322 AC-39 to AC-42, the stratified v2 body grammar (Linear
  STD-143, which supersedes STD-125).
- Linear IR-495 (IR's reader work for overlap item O-1).
- Linear QSL-381.
