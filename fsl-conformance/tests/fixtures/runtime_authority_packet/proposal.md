# RUN006 independent positive packet proposal — incomplete

This is an off-repository authoring delivery for STD-705/QSL-4170. It is not an executable corpus row, expected.value, observed result, or PASS. No emitter, adapter, Driver, owner admission, Cargo, candidate-produced observation, or alternative generator was executed or consumed. Existing receipts, pins and corpus remain unchanged.

## Reviewable authored raw inputs

- `inputs/monitor.native`: manually expanded immutable RUN006 source recipe. Includes the original trailing empty-extra newline. Source authority/identity are `agent-ix` / `monitor-root`, source path `monitor.native`, package `fixture`, clause `C`.
- `inputs/model.semantic-ir.json`: manually adapted immutable original SemanticIR document. The sole semantic edit replaces the operation frame's `modifies:[versionNumber]` with `modifies:[]` and `modifies_receiver:[versionNumber]`, retaining creates/deletes. This follows `Domain::config_version`. Whitespace remains the original pretty spelling; it is a newly authored raw input, not a claim of byte equality to serde_json's compact `document.to_string()` in the original constructor.
- `provenance/original-model.semantic-ir.json` and license: exact immutable input copies, not emitted monitor artifacts.
- `native-input-facts.json`: authored facts and proposed independent caller configuration; deliberately not a transport descriptor or an expected observation. Structural codecs, full closure and ledger remain unresolved. Missing facts are listed below rather than encoded as fake native nulls.

## Independent provenance

FSpec commit `992c84abbc0d40d7be68d21eab3896f88532eac1`, `docs/protocol-runtime-conformance-inputs.md`, blob `c2403a4cd1ec9a8f4ac267cc01a0b8f0b5f6c657`, RUN006 selects the genuine authority/final-read-evidence constructors. FSL immutable public H is `4c24e70a074dfff82440f16c582cb92fd442cdbf`.

At that FSL commit:

| Native fact | Independent original-input basis |
| --- | --- |
| Complete source text, clause formula, exact tick declaration 2 ms | `fsl-analyze/tests/it/monitor_authority.rs::tick_root`, `monitor_root.rs::authored`, `monitor_plan.rs::unit_source`, `TIME_UNITS` |
| Model identity and document | `examples/config-version/spine_unit.rs::PACKAGE_IDENTITY`, `DOMAIN_PACKAGE`, `examples/config-version/model.semantic-ir.json` |
| Receiver-only operation-frame adaptation | `fsl-analyze/tests/it/units.rs::Domain::config_version`, lines61–74 |
| Source pair/path, package/clause | `monitor_root.rs::root_of`, `monitor_authority.rs::tick_root` |
| Counter counter, unit us, width12, uncertainty0/1, rate2/1000 (=1/500), gap3600, capacity8 | `monitor_root.rs::target`, `monitor_entries.rs::microsecond_target`, `monitor_plan.rs::base_target` |
| Checked period2/1 | Authored tick declaration; a mathematical fact in model unit ms, not an asserted complete checked-source object |
| Read caps bytes67108864/nodes1000000/edges10000000/occurrences10000000/diagnostics10000/work1000000000 | `monitor_root.rs::LIMITS` |
| Order byte ceiling1048576 | `monitor_authority.rs::limits` |
| Original work/storage ceilings100000000 each | `monitor_authority.rs::native_budget` |
| Original reached-row37 / form fsl_authority_selection | `monitor_authority.rs::native_locus` |
| Proposed read-storage ceiling100000000 | New explicit author-selected caller configuration; not a published-guide numeric bound or measured receipt |

Immutable owner requirements: FR251 blob `f1cd221b7efd99a309528cbab64b449cec6c6e72`; FR350 blob `d014b061fbed63d192f4349d51c361d5479cd341` at public H. Runtime worktree FR1060/1062 exact SHA256s appear in `contract-sha256.txt`. No inference from runtime candidate-produced actual observations is used.

## Supported and missing observation fields

Supported independently: original source pair; authored model/unit/source kind; operation name; exact mathematical checked period2/1; explicit caller input ceilings and reached-row locus listed above. These facts do not support a partial expected.value PASS.

Missing complete expected fields:

1. `payload.package_bytes`: complete final attached canonical monitor plan and implementation graph. Original raw model is not that graph; the IR805c monitor-base producer snapshot is preattachment and was not reused.
2. `payload.order_bytes`, `progress_bytes`, `association_bytes`: complete canonical owner documents, including every structural identity, owner-derived record/population identity and actual association. Immutable helper derives these through owners; it does not publish their independent full expected bytes. The original progress request and independently supplied full checked claim are not present in this proposal, so the raw closure is incomplete.
3. `checked_time_source`: structural model/unit/dimension/operation nodes, complete nominal nodes/payloads/dependencies/origins and spans/anchors. A model alias or name cannot substitute. No producer-derived root selection was copied into independent checked inputs.
4. `budget`: original recipe's read_storage_limit is `strict_read_storage(root)`, measured from the actual emitted package. The proposal instead selects an explicit100000000 ceiling and does not claim exact original-guide-case equivalence. Neither configuration supplies independent consumed work/storage/read-storage or last-success deltas. First-unpaid fields and locus are required material nullable members; admission has not been independently established, so no nulls/zeros are invented.
5. Actual opaque AdmissionBinding and same-emission retention cannot be serialized into an oracle. They remain native in-process FR251 obligations, separately checked against the retained typed result. Identical wire bytes do not satisfy them.

## Smallest owning normative applicability decision

For FR350 corpus qualification, may RUN006's constructor recipe be instantiated with the attached independently authored source/model spellings, independently supplied checked selection/progress closure, and explicit caller ceilings work/storage/read-storage=100000000 each, as a newly authored positive packet, rather than requiring reproduction of the original constructor's output-measured read-storage ceiling?

Recommended answer: yes, as a newly authored caller configuration only; retain the original exact measured-guide case as distinct owner evidence. This fixes input applicability, not qualification. Before admitting a common-corpus row, the packet owner must supply the remaining immutable raw closure and independently justified complete final expected package/order/progress/association/time-source/ledger for that chosen configuration. FR251's same-emission/opaque capability obligations remain native checks; a component reference comparison is not corpus PASS.

If exact guide-case preservation is required instead, its independent numeric read-storage ceiling and complete native ledger need an owning normative accounting basis that does not sample the implementation under test. This authoring attempt stops here because neither is supplied by the selected published recipe. It does not assert that such a basis is impossible, only that these inputs do not establish it.

## Independent authoring continuation

Under Peter/Arch's recorded Option A direction (`4170bc4df00f`), preserve the full independent positive oracle gate; no narrowed owner-reference corpus mode or silent PASS is proposed. `negative-empty-progress/` now contains one separately authored complete negative fixture observation and its standalone constructor closure. Its canonical `{}` request fails the pinned progress owner's required request shape before any join-budget call. The exact expected typed payload and every budget member are derived in that directory's README. This is concrete negative packet authoring progress, not completion of this positive proposal. The original measured-guide case and every positive missing field above remain distinct and unchanged.
