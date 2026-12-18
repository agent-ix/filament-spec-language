# Original-profile positive oracle value (RUN006)

`fixture.json`, `monitor.native`, `model.semantic-ir.json` and `progress.request.json` are the original independently authored source, model and progress descriptor (`fixture.original.json` and `progress.request.original.json` in the off-repo packet; only the progress file name differs). They are the only system-under-test inputs. The native producer and owner run on them unchanged; no package, ledger or golden mode is substituted.

## Expected value (R6 package, counters pinned owner-observed)

`expected-observation.json` is the ORIGINAL-PROFILE-R6 oracle value (inputs independently authored; package byte-compared with the owner's and derived with owner-dumped doc-held nodes; counters owner-pinned) (`expected.value.r6.json` in `r6-correction/` of the off-repo packet, SHA256 `4a2d1c7863f78300b8151ee970864f64b40f1c7caed874330346da7729344be2`) with the specific changes documented below. It was authored off-repo without running the product and is never a system input.

Compared exactly against the oracle value: the package bytes (`payload.package_bytes`, currently 9,192,101 bytes with no trailing newline, SHA256 `1abaa7f84c14658832044b4d6854d03955bef40095431e03d80fbdda46802d36`; the R6 package of 9,189,759 bytes (SHA256 `4c27f59e2846ff8556db08d3c2b5640cb01de9bce174ea3e9a6a6a5460a5ffd2`) plus the authored temporal interval retention and source-derived changes below) and every non-counter field (association, progress, limits, owner, variant, first_unpaid and so on). The package bytes are carried inside `expected-observation.json`; no separate package file is stored.

`expected-observation.json` is 10.8 MB because it carries the package inline. The largest previously tracked `fsl-conformance` file is about 94 KB, so there is no precedent for a fixture this size.

## Re-pin after temporal interval retention (QSL-4284)

FSL #4878 added the test against the R6 value on a base that lacked FSL #4901 (QSL-2794, IR-1652: temporal clauses emit `temporal_intervals` source-map pairs and `TemporalInterval` use rows, FR-322-AC-662) and the filament-contract-ir reader pin it moved to. The same observation is reproduced at each commit measured from the first commit after #4878 (9d11561470, f81ff7dad8, 8d69226288^) to now, so the R6 value is stale, not a later accounting change. Three members of `expected-observation.json` changed and nothing else:

- `payload.package_bytes`: +955 bytes, exactly two additions to the R6 package. `source_map[11890]` (the `eventually[0 ms, 3 ms]` expression, region 561..610) gains `temporal_intervals` with `operator_region` 561..610, `region` 571..583 and `source_ordinal` 3; `checked_term_data.use_locations` gains the matching `temporal_interval` row (formula_ordinal 3, region 571..583). Bytes 561..610 and 571..583 of `monitor.native` are `eventually[0 ms, 3 ms] holds(c.versionNumber = 3)` and `[0 ms, 3 ms]`, the authored operator and interval. No other package member differs.
- `budget.consumed.work`: 12,142,069 to 323,823.
- `budget.read_storage_consumed`: 85,521,375 to 84,175,047.

The two counters are owner-observed regression pins (see below), re-pinned to the owner's admitted run on these unchanged inputs; the independent-derivation columns below describe the R6 package and are not rederived. `consumed.storage` (6,079) and `last_success_delta` are unchanged.

The counter drops (work 12,142,069 to 323,823; read storage 85,521,375 to 84,175,047) are caused by filament-contract-ir #1263 (commit 1fa65d39d, "Reuse paid source-occurrence tables in strict admission"; FR-038-AC-612 and FR-038-AC-663), not by the reader pin alone: with #1263 reverted the same package observes work 12,166,117 and read storage 85,927,175.

## Re-pin after checked clause-population and timed-root writer changes (QSL-4536)

The source and model inputs remain unchanged. The expected package remains the independently authored R6 package with only the following source/rule-derived paths updated; it was not regenerated from the producer:

| Path | Previous value | Current value | Writer change and requirement |
|---|---|---|---|
| `checked_term_data.clause_population_bounds` | absent | One row for the existing `temporal_clause` node and claim occurrence, with `bounds: []`; the source declares no finite bound for `config_history` | FSL `c72d150ce8`; FSpec FR-322-AC-676/677 and FR-380-AC-6 |
| `checked_term_data.clause_population_domains` | absent | One row for that same clause and occurrence; domain `{model: example/config-version, population: ix://example/config-version/config_history, maximum: null}` | FSL `45fe3aec1a`, narrowed by `efacb49c49`; FSpec FR-322-AC-682/683 |
| `semantic_graph.nodes[1130].declaration.qualified_name[0]` | `M` | `M_example_u2F_config_u2D_version` | FSL `74a38a0c15`; FR-480-AC-22 and FSpec FR-814-AC-2 |
| `semantic_graph.nodes[1130].node_id.path[0]` | `M` | `M_example_u2F_config_u2D_version` | Same timed-root identity change and clauses |
| `semantic_graph.nodes[1130].semantic_type.path[0]` | `M` | `M_example_u2F_config_u2D_version` | Same timed-root identity change and clauses |
| `source_map[21886].node_id.path[0]` | `M` | `M_example_u2F_config_u2D_version` | Same timed-root identity change and clauses |

The temporal clause handle in both population rows is copied from the pre-existing expected package's `source_map` entry for the `temporal_clause` claim, not derived from current producer output. Its document-held path uses node index segments. This is the same structural ID as the graph-held `semantic_graph` node, whose path uses operand slots: graph node 258 has `operand_rows` `[67, 9, 2, 256, 5, 248, 257]`, so the clause slots 5, 0, 0, 6, 4, 4 resolve to node indexes 248, 67, 67, 257, 5, 5. The population values come from `monitor.native` and `model.semantic-ir.json`: the clause context is `M::ConfigVersion`, the selected model is `example/config-version`, and its `config_history` population has no authored maximum. The encoded root name uses that selected package identity under FSpec FR-814-AC-2; alias `M` alone is not unique across packages (FR-480-AC-22). The four root/source-map entries express one identity change. No separate array-position change was needed.

That revision's owner-observed budget pins are work `328,871` and read-storage `85,115,630`. The added census data and its validation are from FSL #6235 and Contract IR #1336/#1337. These counters remain regression pins, not independent derivations (QSL-4221); `storage` and `last_success_delta` remain unchanged.

## Checked-package accounting identity (QSL-4897)

The independent package changes by three wire-schema edits (FR-096-AC-26 and FR-096-AC-33). The `contract_version` is `filament.checked-package/v3`, the required root `accounting_identity` is `filament.value.accounting/v2`, and `/lock/definition_selections` omits the former `filament.value.accounting/v1` reference. These edits shorten the package by 14 bytes.

The base also includes FSL `bd96bff716` (QSL-4857). Its `retain_object_value_nodes` records a generated occurrence for each distinct selected model member type at the model selection site. The source declaration at bytes 170..205 of `monitor.native` is `model M = "example/config-version";`. The selected model's `ConfigVersion.parent` refers to `ConfigVersion`, its `attemptUpdate` operation returns Boolean, and `versionNumber` is bounded by 0..1000. The expected package gains `generated` occurrence 0 in `semantic_graph.nodes[2]` (reference) and `[5]` (Boolean), with matching generated source-map rows at the selected model declaration, inserted at source-map indices 2 and 6. The existing bounded integer domain's generated row (previous index 184, now 186) changes region from 450..451 to 170..205. Those five source-derived changes add 494 bytes. They were applied to the independent expected package using its existing node identities and the model-selection region; r18722's actual package confirmed the resulting bytes, and every field outside `package_bytes` already agreed after the counter update. The source, model and progress inputs remain unchanged.

The unchanged inputs observed through the current owner (ix-build r18715) give work `328,866` and read-storage `85,117,768`; the budget regression pins follow these observations. Storage remains `6,079`, and the last successful delta remains `{work: 7, storage: 1}`.

## Provenance

Two facts about the R6 package that the paragraphs above do not state:

1. The scripts that derived the R6 package (`apply-region-rule.jq`, `mkemu2.sh`, `gate4.sh` in `r6-correction/`) read data dumped from the owner run: the owner's doc-held nodes (`in-owner.json`), owner source_map starts (`kas-a.json`, gate only) and walks computed over those nodes (`walk-*.json`). The package bytes therefore cannot be rebuilt from spec, source and the packet alone, and R6-NOTE's "never as an input" is not strictly true for the doc-held nodes.
2. The final R6 package was verified byte-identical to the owner's package (sha256 above). That is a comparison with the owner's output, not an independent derivation.

Copies of the inputs, their SHA256 and the per-file detail are in `r15-provenance/` of the off-repo packet (`PROVENANCE.md`, `inputs/SHA256SUMS`).

The four budget counters are NOT independent. They are regression pins of the owner-observed values (the admitted owner run on these unchanged inputs), kept because the independent derivation has not closed on them (QSL-4221, spec gap: the budget charging rules are not fully specified). Residual means the owner-observed pin minus the final independent derivation.

| Counter | R6 independent value | Final independent derivation | Owner-observed pin | Residual (pin minus derivation) |
|---|---|---|---|---|
| `budget.read_storage_consumed` | 85,513,985 | 85,521,471 (owner + 96 B) | 85,521,375 | -96 |
| `budget.consumed.work` | 12,141,288 | 12,142,080 / 12,142,081 (owner minus 11 / minus 12; two readings of one -12 constant) | 12,142,069 | +11 / +12 |
| `budget.consumed.storage` | 6,079 | 6,079 | 6,079 | 0 (equals the owner) |
| `budget.last_success_delta` | {work 7, storage 1} | {work 7, storage 1} | {work 7, storage 1} | 0 (equals the owner) |

Only `read_storage_consumed` and `consumed.work` differ from the R6 file; storage and last_success_delta in R6 already equal the owner. The unchanged caller ceilings are 100000000 each for work, storage and read storage, with the fixture read caps.

Sources: r6 values and the R6 package from `r6-correction/` (R6-NOTE.md: remaining vs owner RS +7,390, W +781 at R6). The read-storage derivation 85,521,471 is from `r7-correction` through `r14-readstorage` (`r8-readstorage`, `r9-readstorage`, `r10-readstorage`, `r11-readstorage`, `r12-readstorage`, `r13-readstorage`, `r14-readstorage/RS-NOTE.md`: Z1 exact, the +96 lies between name_sources and the 80,676,379 anchor and is not closed). The work derivation 12,142,080/81 is from `r8-work` through `r12-work` (`r12-work/WORK-NOTE.md`: every anchor exact from store #513 onward; the -12 sits in the segment between the 72M source-map reading and store #513). The owner-observed values are from the owner's admitted run row on the unchanged inputs. The open derivation gaps are tracked in QSL-4221. A residual here is a finding on the derivation or the spec, not a reason to change the pins without a new owner observation.

## Progress request corrections

`progress.request.json` is the R4 request (SHA256 `bd73b5ab7f75bb6db5c4c30f1347b6d9732256cb58215a508c541501b7b545c3`, 26660 bytes), byte-identical to `progress.request.corrected4.json` in the off-repo packet's `r4-correction/`. The original request (SHA256 `8740d52b3126910810fad1115ba6cc66c04a1c87f88a3091cbbd72977743756a`) had defects found by the pinned owners refusing it before any native work:

1. Missing top-level `observation_source` (`PROGRESS-REQUEST-DEFECT-AND-JUSTIFICATION.md`, `progress-request-correction/`).
2. Producer raw `configuration.digest` in folded form, not `{algorithm, domain, version, value}` (`PRODUCER-DIGEST-SHAPE-DEFECT-AND-AUDIT.md`, `progress-request-correction-2/`).
3. The clause key used the narrow node; the claim stage refused it (`CLAIM-REFUSAL-ROOT-CAUSE.md`, `progress-request-correction-3/`).


## Fixture descriptor correction

`fixture.json` carries the independently derived R4 `checked_claim` (`checked_claim.r4.json` in `r4-correction/`), so the clause key matches the request (`CLAIM-REFUSAL-ROOT-CAUSE.md`, `progress-request-correction-3/`). SHA256 d99949ec7b8e9f6a5f25141dc26d38a6a106a9eb0be7eb18e2690f087caed2be. The earlier descriptor (SHA256 c3e347b0e6826b01b89d4928bd3163072eddeff8a742780867e78ba60cd81d93, original `checked_claim` with the narrow-node clause key) is withdrawn. Every other member is unchanged and in the original order.

## Narrow-node semantic_form correction

The narrow node's second path segment is the semantic_form `conversion`, not `convert` (`R4-PARTIAL-STATUS.md`, `r4-correction/`). The request and the fixture's `checked_claim` were regenerated: `progress.request.json` is now `progress.request.corrected4.json` (SHA256 2a974f354f48f7895e00e5c29828c2c50dbe5a277ac39f9fa102cd245ac6f27b) and `fixture.json` (SHA256 29ac03acc06bab940de20ce1b10491a70dfcd6050ae1110cad8a8e1b9112ca96) carries the new `checked_claim.r4.json`. The previous fixture (SHA256 d99949ec7b8e9f6a5f25141dc26d38a6a106a9eb0be7eb18e2690f087caed2be) and the previous request are withdrawn. Every other fixture member is unchanged.

## Corrections list and hashes (final state)

1. R3 to R4: request `observation_source`, producer digest shape, wide clause node key (descriptor `checked_claim.r4`).
2. R4 to R5/R6: narrow-node `conversion` semantic_form; package rules through R6 (source_map region rule for all 905 multi-use nodes, literal-3 occurrence count); R6 package is byte-identical to the owner's package.
3. R7 to R14: read-storage and work derivations (see the table).
4. QSL-4536: source-derived clause population rows and package-owner timed-root identity above; updated owner-observed work and read-storage pins.

Current `fixture.json` SHA256 29ac03acc06bab940de20ce1b10491a70dfcd6050ae1110cad8a8e1b9112ca96; `progress.request.json` SHA256 2a974f354f48f7895e00e5c29828c2c50dbe5a277ac39f9fa102cd245ac6f27b; package SHA256 1abaa7f84c14658832044b4d6854d03955bef40095431e03d80fbdda46802d36; `expected-observation.json` SHA256 bc1eedf3837f892abbef1090def6030681a2068c2ec273e3d6c8b190e47338ef.
