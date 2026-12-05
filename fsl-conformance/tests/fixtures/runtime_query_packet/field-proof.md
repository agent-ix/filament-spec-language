# RUN007 complete independent positive authoring proof

Status: complete independently authored positive fixture closure and native expected artifacts for all three original cases. No owner/product execution, candidate observations, generated helper expected values or runtime PASS are claimed. The new04af compiled ABI confirmation remains a separate root-owned qualification check.

## Source and profile provenance

Normative guide: filament-specification992c84abbc0d40d7be68d21eab3896f88532eac1 docs/protocol-runtime-conformance-inputs.md:687. Original guide selects historical observation7d8387fbab1a9559410b5a90fac5f9e94dd8aa6e. Current immutable producer and public algorithms were authored against selected observation1e4c2d27729ca86d614c00e9961ffb6734f23855, then reconciled with actual merged dependency04af8d9b9e62adebc28ec16e5f92fa39aec45e0c.

Read-only git diff --name-status1e4..04af reports exactly Cargo.toml,Cargo.lock. Root's source/data audit confirms only the declared filament-exact revision moved36ac→beec; all src/tests/fixture blobs are unchanged and no src usage of filament_exact was found. Therefore the public algorithms, native contracts, original fixture data, observation/query type definitions and producer inventory used here are source/data identical. This is no private dependency pin.

The independent ABI reference in abi-reference.md/abi-layout.txt supplies J=128,P=136 from read-only ELF/DWARF structure metadata of the already compiled1e4 owner artifact, with rustc1.100.0,x86_64 little-endian profile. No query result was observed. Root will confirm these same structure sizes in the newly compiled04af artifact before qualification. The reference is compiler/target-specific, not a universal size constant. The prior exact-abi-deficit.md and field-proof-before-completion.md preserve earlier authoring history and are superseded by this profile evidence and completed closure.

Original immutable input basis: observation tests/authority.rs query_range:3732, query_boundary:3739, query_request_in_scope:3757, query_lineage_with_scope_and_conflict:4079; partial_selection:336; activation_interval:358; owner:294. Main's runtime query context/components source supplied transport tuple encoding only. No selection was reflected from any queried product view.

## Original raw closure

producer.original.json is byte-for-byte selected tests/fixtures/fcd-static-bundle-1.2.json, preserving current full inventory, bundle/revision/digest/configuration. It is not an older producer relabeled current. Raw package digest[1;32], closure[4;32], authority[9;32], required-relationships[] and maximum-required-relationships0 are actual original literals.

raw-facts.json preserves original case records, explicit members, relationship identities/extents, scopes, clocks, limits, anchors, boundaries and cutoffs. Each *-context.json contains exact transport-shaped primitives and independently computed subject selections. Snapshot retains original event times-100,100, range[0,30), anchors10 and explicit exposure[1,0]; no nominal-time filtering is imposed. Its original ingestion101 is late relative to cutoff40 in the Observation payload, preserving native classification without dropping explicit membership.

Each *-component-selections.json contains every concrete original constructor coordinate. *-components.json references every complete original canonical component asset. *-fixture.json provides context/components/bundle/lineage/children[], all21 independent query axes and the original13/6 authority/query limits. *-listed-inputs.json lists each selected dependency once. These descriptors have not been submitted to the product.

## Independent identity and envelope arithmetic

All *.jcs files preserve complete original preimages. common.rs sha256_jcs:1312 specifies the closed ASCII JSON domain: compact UTF-8, lexicographically sorted object keys, original decimal timestamp strings, byte slices as integer arrays. observation.rs record_identity:479/without_identity:634 define each record preimage. population.rs membership_identity:313/population_identity:398 define membership/population preimages. ProducerDigest folds original domain/version into label exactly as producer.rs:150 onward. Native membership documents preserve source struct order contract,identity,digest,members.

Observation cutoff preimages follow observation.rs:490. Progress authority preimages follow progress.rs AuthorityIdentityPreimage:769/derive:825, retaining omitted optional binding for present triggers. Activation preimages follow activation.rs:1358/1412, retaining original snake-case field names, source-defined omitted binding for present triggers, original interval/capture facts and all capture values/provenance.

All component payloads are explicit authored data in *-payload.json (Clock payload is retained inside its complete envelope preimage). Each component's ordered EnvelopeWithoutIdentity is preserved in *-envelope-preimage.json. common.rs build_document:955 and derive_envelope_identity:1300 define SHA-256(contract UTF-8 || NUL || ordered compact preimageJSON), prefix sha256:. Envelope order is contract,identity,revision,authority,subject,payload,predecessor,limits. Generic JSON depth, encoded string length, key count and array-item count arithmetic gives structural usage; original semantic population/position/capture/source count floors are retained. Wire-byte/hash fixed points are calculated as data arithmetic, with no product scanner or owner invoked.

Source payload bases: population.rs PopulationView/payload_from_qualified; position.rs PositionLedgerView/derive; clock.rs ClockView/derive; partial.rs PartialView/derive; capture.rs CaptureView/derive; progress.rs ProgressView/derive; closure.rs ClosureView/derive; completeness.rs CompletenessView/derive; activation.rs ActivationView/derive; availability.rs AvailabilityView/derive; observation.rs RecordView/derive. Complete native component bytes remain separate *.native.json assets.

## Bundle and lineage arithmetic

bundle.rs ComponentRole declaration gives ordering Observation,Population,Position,Clock,Partial,Capture,Progress,Activation,Closure,Completeness,Availability. Within role, identities are sorted lexicographically, independently calculated from authored documents. ComponentWire retains role,contract,identity,raw SHA256 digest,revision. component_subject:1634 supplies every role's exact semantic key and optional observation identity. Semantic keys are serde_json::Value objects and therefore retain lexicographically ordered object maps; typed embedded payloads retain their declared struct order. Original canonical_document strings remain exact component bytes.

bundle.rs payload:1360 groups complete embedded facts into records (Observation,Partial,Capture,Activation,Availability), populations(Population,Completeness), positions(Position,Clock), progress(Progress,Closure). Replacements/conflicts are original empty lists; bounds10000 each and exact component count are retained. *-bundle-payload.json and *-bundle-envelope-preimage.json preserve this full derivation. Generic envelope structural counts include nested original byte-vector arrays and escaped canonical-document strings. Bundle bytes lengths46056,36816,45969.

Lineage uses bundle.rs bundle_stamp/lineage_identity:1830/1842: revision1, exact independent bundle identity, raw SHA256 of full bundle bytes, original authority/subject, children[],max_direct_children10000. SHA-256(lineage-contract || NUL || ordered LineageEnvelopeWithoutIdentity) gives lineage identity. Complete preimages and native bytes are separate assets. Lineage byte lengths687,692,689.

## All21 independent query axes

Each *-query-selection.json contains exactly21 arguments in query.rs Selection::new:248 order: independently calculated lineage identity; bundle identity; original revision1; independently calculated Population,Position,Progress,Closure,Completeness,Capture,Activation component identities; independently calculated population identity; original scope identity; independently calculated membership-rule identity; original Order-shipment declaration; Source; original Order-kind UTF-8 bytes; order:O1 bytes; original Shipment-kind UTF-8 bytes; signal:refund; OccurrencePreserving; Count(query:count-refunds,All). Capture/Activation identities are genuine present values, never null defaults. None of these identities is read from a candidate output or queried view.

## Exact native query and every usage field

query.rs EvaluationWire:1636 defines native order and all conditional fields. Each *-query.expected.native.json is the complete original canonical wire document, including all selections, full ordered participation and aggregate. Native wire has six usage fields and no external Evaluation identity. Each *-query.expected.observation.json uses the main coder's exact explicit observation transport, owner=closed-population-query,variant=evaluated,payload.native_bytes unchanged plus SHA256 identity and all seven native Usage members.

Participation source: query.rs join_members:1198 and aggregate:1430. Original completeness fact/member order is[0,1] (or[0]); source position lookup and insertion ordering gives first[0,1],second[0],snapshot[1,0]. Every row preserves position,original member identity,original record observation identity,effect-kind/effect/relationship hex bytes,predicate_matches=true,included=true. Original Count/All plus OccurrencePreserving gives2,1,2. Boundary event30 occurs only in second[30,60); snapshot ignores nominal range and uses its explicit declared membership.

Input-byte arithmetic is retained in each *-query-accounting-proof.json: exact lineage bytes + exact head bundle bytes + selection_input_bytes from query.rs:655. Original13 required identity lengths,2 optional component identity lengths,root/group/effect bytes,u64=8,enum axes2,predicateAll1 are individually retained. Totals47711,38481,47628.

Work proof for N original members: decide entry1; selected_fact traversals Population1+Completeness2+Position1+Progress1+Closure2+Capture(N+2)+Activation(N+3)=12+2N; equal_required_sources1; completeness member-order validationN; each member joins with1 entry +find_record(N+4) +find_positionN +all capture bindingsN +all activation capturesN =5+4N; original insertion compares1 whenN2,0 whenN1; aggregate participationN and CountN. Totals51,28,51. Source find_record/find_position scan all entries; business_effect_is_bound scans all captures; Count checked_add does not call arithmetic_step, so arithmetic_steps0. Members/occurrences2,1,2.

State-byte source query.rs:1562/1582 charges J+P plus twice the5 original string/byte lengths per participating member. Independent expressions are2*(J+P)+642,1*(J+P)+328,2*(J+P)+632; frozen J128/P136 yields1170,592,1160. Raw term lengths are preserved in state-bytes-independent-expressions.json.

Output_bytes is exact native byte length2728,2340,2720. Evaluation identity is sha256 of these exact unchanged native bytes, preserving source query.rs:645. Full identities/usage appear in expected-summaries.json. No part of a native expected value was sampled from the product.
