# RUN007 independently authored field proof

Status: raw input and first-stage identity arithmetic authored; full positive native expected closure remains incomplete. No PASS, corpus mapping, candidate execution, owner execution or owner-reference mode is asserted. There is no expected.value file: the count witnesses below cannot substitute for the complete native result.

## Provenance and method

Normative guide: filament-specification 992c84abbc0d40d7be68d21eab3896f88532eac1 docs/protocol-runtime-conformance-inputs.md:687. This guide selects historical observation 7d8387fbab1a9559410b5a90fac5f9e94dd8aa6e. Current producer and public algorithms are selected observation 1e4c2d27729ca86d614c00e9961ffb6734f23855. The guide's original literals are retained through the current constructor shapes; the old bundle was never relabeled as current.

Current immutable input basis: tests/authority.rs query_range:3732, query_boundary:3739, query_request_in_scope:3757, query_lineage_with_scope_and_conflict:4079; partial_selection:336; activation_interval:358; owner:294. The two original test selectors supply first-window records (start,1,0),(last,1,29); second-window (boundary,1,30); snapshot (S1,4,-100),(S2,6,100) with exposure order [1,0]. No generated expected Evaluation or candidate actual output was used. Source-only recipe inventory in the own runtime query context/components modules supplied transport tuple encoding, not golden values.

producer.original.json is the complete selected tests/fixtures/fcd-static-bundle-1.2.json, copied byte-for-byte. Current producer bundle identity/revision/digest/configuration are retained from that original file, including expanded inventory. No digest is zeroed. Package digest [1;32], closure digest [4;32], authority digest [9;32] are literal original fixture inputs, not inferred placeholders. The original zero required-relationship ceiling is retained because the required list is explicitly empty.

## Concrete supported closure

raw-facts.json records the original primitives; component-constructor-facts.json records all constructor coordinates and original limits. Three *-context.json files encode those facts in the main coder's current ContextInput shape, with byte vectors for subject/relationship/effect identities and original full digest arrays. They include independently computed subject selections. These files have not been submitted to the product.

The *.jcs preimages use the closed source-declared JCS domain (ASCII string keys sorted lexicographically; compact UTF-8; integers in source-required decimal strings; byte slices as integer arrays). SHA-256 was calculated using standard Python json/hashlib arithmetic only; no product function was called and no alternative owner program was saved. common.rs sha256_jcs:1312 explicitly documents this domain and sha256-jcs prefix. observation.rs record_identity:479, ObservationIdentityPreimage/ObservationWithoutIdentity:439 onward, and without_identity:634 define every observation preimage field. population.rs membership_identity:313 and population_identity:398 define membership/population preimages. ProducerDigest folds declared domain/version into label exactly as producer.rs:150 onward. The first-stage identities JSON records those independently calculated results; preimages are preserved for independent review.

Native explicit-members bytes are complete canonical MembershipWire documents, source population.rs:248,329. Their field order is contract,identity,digest,members; digest is lowercase raw digest hex. They are independently authored, not obtained by invoking derive_membership.

## Every query axis

| Native Selection argument | Independently supported value / remaining exact derivation |
| --- | --- |
| 1 lineage identity | Missing: SHA identity and original full canonical LineageWire bytes; bundle.rs lineage_identity:1842 and lineage construction. Requires original bundle identity/bytes below. |
| 2 head bundle identity | Missing: original canonical bundle Document and its content-derived identity; bundle.rs publish_for:991 and common.rs build_document:955. |
| 3 bundle revision | 1, original Context literal. |
| 4 population component identity | Missing: population::derive envelope identity over original population payload/context. Population identity itself is independently computed. |
| 5 position component identity | Missing: position::derive envelope identity over ledger:query and case exposure order. |
| 6 progress component identity | Missing: progress::derive envelope identity over complete case boundary/state/trigger/cutoff/restoration facts. |
| 7 closure component identity | Missing: closure::derive envelope identity over original complete boundary. |
| 8 completeness component identity | Missing: completeness::derive envelope identity over boundary:O1 and original Available member/record facts. |
| 9 capture component identity | Present original capture selection requires a real derived capture Document identity; missing arithmetic expansion. Must not replace with null. |
| 10 activation component identity | Present original activation selection requires a real derived activation Document identity and original proof digests; missing arithmetic expansion. Must not replace with null. |
| 11 population identity | Concrete independently computed per case in independent-first-stage-identities.json. |
| 12 scope identity | window:O1 / window:O1-next / snapshot:O1. |
| 13 membership-rule identity | Concrete independently computed per case in independent-first-stage-identities.json. |
| 14 relationship declaration | ix://agent-ix/commerce/relationship/Order-shipment. |
| 15 root endpoint | Source. |
| 16 root kind | Exact UTF-8 bytes of ix://agent-ix/commerce/type/Order. |
| 17 grouping key | Exact UTF-8 bytes of order:O1. |
| 18 effect kind | Exact UTF-8 bytes of ix://agent-ix/commerce/type/Shipment. |
| 19 signal | signal:refund. |
| 20 duplicate policy | OccurrencePreserving. |
| 21 plan | Count(identity=query:count-refunds,predicate=All). |

No partial 21-axis executable array with guessed identities is supplied.

## Native expected field closure still required

query.rs EvaluationWire:1636 declares 24 top-level fields in exact struct order. It does not put Evaluation.identity or output_bytes in its native bytes. The six UsageWire fields at1779 are input_bytes,members,occurrences,arithmetic_steps,work,state_bytes. Evaluation::identity at645 is sha256 of the complete native bytes. Evaluation::usage.output_bytes is their length. External comparison must preserve these seventh usage and identity observations separately, retaining the original native bytes unmodified.

For all three positives, exact remaining bytes are every original component Document (including Clock/Partial/Availability and each Observation), the Bundle Document with full embedded facts, and the complete lineage document. No corresponding canonical assets exist in this packet yet. The algorithms and their complete raw inputs are available in pinned source; these are outstanding independent derivations, not claims of an unavailable public API.

The downstream unresolved native fields are lineage_identity,bundle_identity,component identities (including non-null capture/activation), outcome.participation observation identities/order-dependent positions and final usage. Original record identities are supplied; the native observation component identity may differ and must follow the native join algorithm rather than aliasing a record or subject identity. All participation rows must retain position,member_identity,observation_identity,effect_kind,effect_identity,relationship_identity,predicate_matches,included. query.rs join_members:1198 and aggregate:1430 determine exact joins and charge state. Native usage input_bytes requires original lineage bytes length + head bundle bytes length + selection_input_bytes (query.rs:665); work/state require the exact deterministic traversal in decide/authority/join_members/aggregate; arithmetic_steps follows that actual count plan. Output_bytes and identity require complete final native bytes. None is safely replaced by zero.

The expected mathematical counts are 2,1,2 from the guide and FR-1060-AC-3 / FR-1063-AC-2; event30 belongs only to [30,60). Snapshot membership is explicit and its declared exposure is S2 then S1 despite event100 then -100. These field proofs are not standalone expected native documents and do not qualify a count-only comparison.

## Additional completed independent expansion

Three *-component-selections.json files now expand every raw component constructor coordinate to concrete original record identities and original case literals; no default identity or byte-path placeholder is used. Explicit verdict/settlement contributions are null because activation.rs Selection::new:484 stores exactly None,None. They are selection evidence, not executable component descriptors because no guessed bytes paths are supplied.

Three *-cutoff-preimage.jcs files and *-cutoff-identity.txt materialize original cutoff identity arithmetic from observation.rs:490; their inputs include exact clock/revision/instant/rule/ruleRevision, with no query-view reflection.

Three *-clock.native.json documents and *-clock-envelope-preimage.json fully materialize the Clock component. Their original clock.rs:163 payload has clock_identity,clock_revision,selection(family,start_nanos,end_exclusive_nanos). Common envelope derivation follows common.rs build_document:955 and derive_envelope_identity:1300: SHA-256(contract UTF-8 || NUL || original ordered compact EnvelopeWithoutIdentity JSON), prefixed sha256:. Canonical root order is contract,identity,revision,authority,subject,payload,predecessor,limits. The clock envelope scanner field proof has depth4, maximum string75bytes (original sha256-jcs population identity), visited_fields38, population/positions/capture/source counts0. Wire-byte fixed points are1055/1061/1057. There was no product invocation or product scan. Thus the earlier general statement that all component bytes are outstanding is superseded for Clock alone.

The exact normative reference-input deficit for completing native usage.state_bytes is in exact-abi-deficit.md; state-bytes-independent-expressions.json proves all raw-string terms. Required native layout sizes J and P are not supplied by these fixture contracts. Remaining independent component/bundle/lineage derivations are separate unfinished work; these do not cure that exact downstream deficit.

## Frozen old-profile authoring progress and graph hold

The independent ABI reference supplied by root in abi-reference.md resolves J=128,P=136 only for observation1e4c2d2, x86_64 little-endian, rustc1.100.0. Corresponding source arithmetic yields1170,592,1160 state bytes. This supersedes the earlier missing-ABI condition for that frozen profile only.

All original component Documents for the frozen observation1e4c2d2 profile have now been expanded independently: Population,Position,Clock,Partial,Capture,Progress,Activation,Closure,Completeness,Availability, and each Observation. Every non-Clock payload has a separate *-payload.json plus ordered *-envelope-preimage.json; every component has complete canonical *.native.json bytes. Progress and Activation identities have additional JCS preimages. Envelope structural accounting uses generic JSON key/item counting, depth and maximum encoded-string arithmetic; semantic count floors remain explicit original role-specific data. All encoding/hashing calculations were inline arithmetic over authored data, no saved generator/alternate owner, product invocation or query output.

2026-12-03 root instructed a graph hold: actual merged H now selects observation04af instead of1e4. These files remain frozen old-profile independent authoring evidence. They are NOT authorized final expected bytes for the new graph, NOT a current-graph oracle and NOT PASS. Bundle/lineage/query final wire publication is paused until the owning dependency audit establishes exact relevant source/data equivalence or supplies the changed public algorithm and independent new-profile ABI basis. No private dependency pin is made.
