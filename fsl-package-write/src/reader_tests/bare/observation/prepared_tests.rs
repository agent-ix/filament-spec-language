// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original package-world authority retained by a prepared native model.

use std::collections::BTreeMap;

use filament_checked::model::domain_package::DomainPackageRef;
use filament_exact::{Integer, Value};
use filament_semantic_value::admission::ObservationAdmission;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_semantics::check::{PackageDeclarations, StateModelAssembly};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::clock_reference::identity::{PathEntry, PlaceIdentity};
use fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::observation::{
    AdmissionFailure, DocumentRef, ModelSelections, ObservationLimits,
};
use fsl_semantics::model::state::{ModelState, StateModel};
use ix_trace_rs::trace;
use serde_json::json;

use super::PreparedProtocolModel;
use crate::{BarePackage, BareSupply, CheckedPackage, EmitLimits, V2ReadLimits};

const MODEL: &str = "example/config-version";
const POPULATION: &str = "ix://example/config-version/config_history";
const OBJECT: &str = "ix://example/config-version/ConfigVersion";
const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.model.complete/v1\";\n\
    model Config = \"example/config-version\";\n";
const DOCUMENT: &[u8] =
    include_bytes!("../../../../../examples/config-version/model.semantic-ir.json");

fn selection() -> DomainPackageRef {
    DomainPackageRef {
        identity: MODEL.to_owned(),
    }
}

fn identity() -> DocumentRef {
    DocumentRef {
        authority: "test".to_owned(),
        identity: "prepared-native-state".to_owned(),
    }
}

fn with_bare(
    name: &str,
    text: &str,
    packages: &ModelPackageInput,
    run: impl FnOnce(&BarePackage<'_>),
) {
    let (bounds, storage) = crate::emit::tests::execution();
    let parser = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &parser,
        fsl_foundation::SourceIdentity::new("test", name),
        "prepared.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the authored source parses");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("the actual source forms");
    let models = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        packages,
        ModelNormalizationLimits::default(),
     &bounds, &storage)
    .expect("the authored model selections admit");
    let source = CheckedPackage::link(
        PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            name.to_owned(),
            unit,
            models,
            Vec::new(),
         &bounds, &storage)
        .expect("the actual declarations assemble")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .expect("the actual declarations check"),
    );
    let read = crate::read_evaluation_package(
        &source,
        fsl_semantics::library::LibraryName::new(name).expect("library name"),
        packages,
        V2ReadLimits::fixture(),
        EmitLimits::fixture(),
    )
    .expect("the emitted checked source strictly admits");
    let rows = crate::emit::identity_rows::identity_rows(
        read.emission(),
        read.admitted(),
        &bounds,
        &storage,
    )
    .expect("the actual emitted native identity rows");
    let equality = crate::emit::equality_reader::equality_witness(
        read.emission(),
        read.admitted(),
        &bounds,
        &storage,
    )
    .expect("the actual emitted equality witness");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &rows,
                equality: Some(&equality),
            },
            &bounds,
            &storage,
        )
        .expect("the actual native rows join once");
    run(&bare);
}

fn snapshot(clock: Option<&str>) -> BTreeMap<DocumentRef, Vec<u8>> {
    let mut fields = json!({"versionNumber": {"integer": "1"}, "parent": {"absent": {}}});
    if let Some(clock) = clock {
        fields["r"] = json!({"reference": {"population": POPULATION, "key": clock}});
    }
    let document = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "prepared-native-state"},
        "observation": "current", "model": {"identity": MODEL},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": POPULATION, "complete": true,
            "objects": [{"key": "c1", "type": OBJECT, "fields": fields}]}]
    });
    BTreeMap::from([(
        identity(),
        serde_json::to_vec(&document).expect("the authentic initial snapshot's bytes"),
    )])
}

fn admit_state(prepared: &PreparedProtocolModel, clock: Option<&str>) -> ModelState {
    let (bounds, storage) = crate::emit::tests::execution();
    prepared
        .model()
        .admit_initial(&snapshot(clock), &identity(), ObservationLimits::default(), &bounds, &storage)
        .expect("the prepared model admits its actual initial state")
        .0
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn proof_observation_retains_exact_admission_and_population_binding() {
    let (bounds, storage) = crate::emit::tests::execution();
    let packages = fsl_model_intake::package_input([DOCUMENT], &bounds, &storage).unwrap();
    with_bare("prepared-proof", HEADER, &packages, |bare| {
        let world = bare.world(&bounds, &storage).unwrap();
        let selections = [selection()];
        let prepared = bare.prepare_protocol_model(
            &world, ModelSelections::new(&selections, &[]), &packages,
            ModelNormalizationLimits::default(), &bounds, &storage,
        ).unwrap();
        let state = admit_state(&prepared, None);
        let admit = || bare.admit_prepared_protocol_state(
            &prepared, &selection(), &state, identity(), &bounds, &storage,
        ).unwrap();
        let first = admit();
        let second = admit();
        let original = first.authority().expect("the original prepared observation");
        let substitute = second.authority().expect("an independently admitted identical snapshot");
        let borrowed = bare.proof_observation(&prepared, original).unwrap();
        assert!(borrowed.same(original));
        assert!(!borrowed.same(substitute));
        assert!(BarePackage::new(bare.package()).proof_observation(&prepared, original).is_none());
        let foreign_preparation = bare.prepare_protocol_model(
            &world, ModelSelections::new(&selections, &[]), &packages,
            ModelNormalizationLimits::default(), &bounds, &storage,
        ).unwrap();
        assert!(bare.proof_observation(&foreign_preparation, original).is_none());
        let key = PopulationKey::decode(POPULATION.to_owned());
        let environment = original.environment();
        let node = environment.population_node(&key).unwrap();
        let binding = environment.population_provenance(node).expect("original population");
        assert!(std::ptr::eq(borrowed.population(&key).unwrap(), binding));
        let object = &original.environment().population_members(&key).unwrap()[0];
        let domain = borrowed.reference(&key, object.object_type(), &bounds, &storage).unwrap().expect("typed original reference domain");
        assert!(std::ptr::eq(domain.population(), binding.population_id()));
    });
}

#[test]
#[trace("FSpec-FR-840-AC-6", "FR-106-AC-72")]
fn reified_snapshot_rechecks_rows_under_the_original_preparation() {
    use filament_checked::key::DeclarationKey;
    use filament_exact::FieldValue;
    use fsl_package_read::ProofSnapshotCandidate;
    use fsl_semantics::model::observation::{
        EnvironmentObject, EnvironmentPopulation, EnvironmentRelationship, SnapshotValue,
    };

    let (bounds, storage) = crate::emit::tests::execution();
    let packages = fsl_model_intake::package_input([DOCUMENT], &bounds, &storage).unwrap();
    with_bare("prepared-candidate", HEADER, &packages, |bare| {
        let world = bare.world(&bounds, &storage).unwrap();
        let selections = [selection()];
        let prepared = bare
            .prepare_protocol_model(
                &world,
                ModelSelections::new(&selections, &[]),
                &packages,
                ModelNormalizationLimits::default(),
                &bounds,
                &storage,
            )
            .unwrap();
        let first = bare
            .admit_prepared_protocol_state(
                &prepared,
                &selections[0],
                &admit_state(&prepared, None),
                identity(),
                &bounds,
                &storage,
            )
            .unwrap();
        let original = first.authority().unwrap();
        let proof = bare.proof_observation(&prepared, original).unwrap();
        let population = PopulationKey::decode(POPULATION.to_owned());
        let reference = &original.environment().population_members(&population).unwrap()[0];
        let rows = [EnvironmentPopulation {
            population,
            complete: true,
            objects: vec![EnvironmentObject {
                key: "c1".to_owned(),
                type_identity: DeclarationKey {
                    package: MODEL.to_owned(),
                    node: OBJECT.to_owned(),
                },
                fields: vec![
                    ("versionNumber".to_owned(), SnapshotValue::integer("2")),
                    ("parent".to_owned(), SnapshotValue::absent()),
                ],
            }],
        }];
        let candidate = ProofSnapshotCandidate {
            populations: &rows,
            relationships: &[],
        };
        let limits = ObservationLimits::default();
        let confirmed = bare
            .admit_proof_snapshot(proof, candidate, limits, &bounds, &storage)
            .unwrap();
        let confirmed = confirmed.authority().expect("the changed field admits");
        assert!(!proof.same(confirmed));
        assert!(bare.proof_observation(&prepared, confirmed).is_some());
        use fsl_package_read::evaluation_view::AdmittedProtocolObservation;
        let check_version = |observation: &AdmittedProtocolObservation<'_>, version: i64| {
            let (_, field) = observation
                .environment()
                .objects()
                .object(reference)
                .unwrap()
                .iter()
                .find(|(name, _)| *name == "versionNumber")
                .unwrap();
            assert!(matches!(field,
                FieldValue::Present(Value::Integer(value)) if *value == Integer::from(version)
            ));
        };
        check_version(original, 1);
        check_version(confirmed, 2);

        let foreign = BarePackage::new(bare.package());
        assert!(matches!(
            foreign.admit_proof_snapshot(proof, candidate, limits, &bounds, &storage),
            Ok(ObservationAdmission::Refused(_))
        ));
        let relationships = [EnvironmentRelationship {
            relationship: "ix://example/config-version/no-such-relationship",
            complete: true,
            instances: &[],
        }];
        let invalid = ProofSnapshotCandidate {
            relationships: &relationships,
            ..candidate
        };
        assert!(matches!(
            bare.admit_proof_snapshot(proof, invalid, limits, &bounds, &storage),
            Ok(ObservationAdmission::Refused(_))
        ));
    });
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6", "FR-106-AC-72")]
fn reified_snapshot_keeps_authored_link_ends_when_populations_share_objects() {
    use filament_checked::key::DeclarationKey;
    use fsl_package_read::ProofSnapshotCandidate;
    use fsl_semantics::model::observation::{
        EnvironmentObject, EnvironmentPopulation, EnvironmentRelationship,
        EnvironmentRelationshipEnd, EnvironmentRelationshipInstance, SnapshotValue,
    };

    const ALIAS: &str = "ix://example/config-version/other_configs";
    const LINK: &str = "ix://example/config-version/relationship/ConfigVersion-links-ConfigVersion";
    let mut document: serde_json::Value = serde_json::from_slice(DOCUMENT).unwrap();
    let mut alternate = document["populations"][0].clone();
    alternate["identity"] = json!(ALIAS);
    alternate["displayName"] = json!(ALIAS);
    alternate["origin"]["generated"]["generatorIdentity"] = json!(ALIAS);
    alternate["origin"]["generated"]["inputIdentities"] = json!([ALIAS]);
    document["populations"].as_array_mut().unwrap().push(alternate);
    let object = document["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|ty| ty["identity"] == OBJECT)
        .unwrap();
    let end = |role| json!({
        "type": OBJECT, "role": role,
        "multiplicity": {"lower": 0, "upper": 3, "ordered": true, "unique": true},
    });
    object["relationships"] = json!([{
        "identity": LINK, "category": "structural", "composite": false,
        "direction": "bidirectional",
        "sourceEnd": end("peers"), "targetEnd": end("reversePeers"),
        "origin": {"source": {
            "sourceIdentity": "ix://example/config-version/spec",
            "path": "spec.fspec", "startLine": 1, "startColumn": 1,
        }},
    }]);
    let document = crate::emit::tests::wire_bytes(&document).unwrap();
    let (bounds, storage) = crate::emit::tests::execution();
    let packages = fsl_model_intake::package_input([document.as_slice()], &bounds, &storage)
        .unwrap();
    with_bare("prepared-relationship", HEADER, &packages, |bare| {
        let world = bare.world(&bounds, &storage).unwrap();
        let selections = [selection()];
        let prepared = bare
            .prepare_protocol_model(
                &world,
                ModelSelections::new(&selections, &[]),
                &packages,
                ModelNormalizationLimits::default(),
                &bounds,
                &storage,
            )
            .unwrap();
        let initial = bare
            .admit_prepared_protocol_state(
                &prepared,
                &selections[0],
                &admit_state(&prepared, None),
                identity(),
                &bounds,
                &storage,
            )
            .unwrap();
        let initial = initial.authority().unwrap();
        let proof = bare.proof_observation(&prepared, initial).unwrap();
        let population = PopulationKey::decode(POPULATION.to_owned());
        let c1 = &initial.environment().population_members(&population).unwrap()[0];
        let mut domains = Vec::new();
        assert!(proof
            .visit_endpoint_references(c1.object_type(), &bounds, &storage, |owner, ty, universe| {
                assert_eq!(ty, c1.object_type());
                assert_eq!(universe, c1.universe());
                domains.push(owner.node.as_str());
                Ok(())
            })
            .unwrap());
        assert_eq!(domains.len(), 2);
        assert!(domains.contains(&POPULATION) && domains.contains(&ALIAS));
        let mut universes = Vec::new();
        proof.visit_clock_universes(&bounds, &storage, |universe| {
            universes.push(universe);
            Ok(())
        }).unwrap();
        assert_eq!(universes, [c1.universe()]);

        let rows = [POPULATION, ALIAS].map(|population| EnvironmentPopulation {
            population: PopulationKey::decode(population.to_owned()),
            complete: true,
            objects: ["c1", "c9"]
                .map(|key| EnvironmentObject {
                    key: key.to_owned(),
                    type_identity: DeclarationKey { package: MODEL.to_owned(), node: OBJECT.to_owned() },
                    fields: vec![
                        ("versionNumber".to_owned(), SnapshotValue::integer("1")),
                        ("parent".to_owned(), SnapshotValue::absent()),
                    ],
                })
                .into(),
        });
        let end = |population, key| EnvironmentRelationshipEnd { population, key };
        let instances = [
            EnvironmentRelationshipInstance {
                ends: [end(ALIAS, "c9"), end(POPULATION, "c1")],
                positions: [Some(17), Some(31)],
            },
            EnvironmentRelationshipInstance {
                ends: [end(POPULATION, "c1"), end(ALIAS, "c9")],
                positions: [Some(9), Some(23)],
            },
        ];
        let relationships = [EnvironmentRelationship {
            relationship: LINK,
            complete: true,
            instances: &instances,
        }];
        let candidate = bare
            .admit_proof_snapshot(
                proof,
                ProofSnapshotCandidate { populations: &rows, relationships: &relationships },
                ObservationLimits::default(),
                &bounds,
                &storage,
            )
            .unwrap();
        let observed = candidate.authority().expect("the linked candidate admits");
        let extents = observed.environment().extents().unwrap();
        let key = DeclarationKey { package: MODEL.to_owned(), node: LINK.to_owned() };
        let extent = extents.document_extent(&key, &bounds).unwrap().unwrap();
        assert!(extent.complete());
        let projected = extent.links().collect::<Vec<_>>();
        assert_eq!(projected.len(), 2);
        for (link, expected) in projected.iter().zip(instances) {
            assert_eq!(link.authored, expected.ends);
            assert_eq!([link.positions.source, link.positions.target], expected.positions);
        }
        let native = extents.observed_extent(&key, &bounds, &storage).unwrap().unwrap();
        assert_eq!(native.links().next().unwrap().source.object().as_str(), "c1");
        assert_eq!(projected[0].ends[0].object().as_str(), "c9");

        use filament_exact::FieldValue;
        use filament_semantic_value::declaration::FieldRef;
        use fsl_package_read::{
            NativeFieldReference, NativeSnapshotCandidate, NativeSnapshotField,
            NativeSnapshotObject, NativeSnapshotPopulation,
        };
        use fsl_semantics::model::observation::admit_native_snapshot;
        let first = projected[1].ends[0];
        let second = projected[0].ends[0];
        let population_refs = [first, second];
        let bindings = [POPULATION, ALIAS].map(|name| {
            proof.population(&PopulationKey::decode(name.to_owned())).unwrap()
        });
        let populations = bindings.map(|binding| NativeSnapshotPopulation {
            population: binding.population_id(),
            complete: true,
            members: &population_refs,
        });
        let concrete = DeclarationKey { package: MODEL.to_owned(), node: OBJECT.to_owned() };
        let fields = prepared.model().fields_shared(&concrete, &bounds, &storage).unwrap().unwrap();
        let version = FieldValue::Present(Value::Integer(Integer::from(1_i64)));
        let parent = FieldValue::Present(Value::Reference(second.clone()));
        let absent = FieldValue::Absent;
        let attributes = [&parent, &absent].map(|parent| {
            fields.iter().map(|field| NativeSnapshotField {
                declaration: &field.key,
                value: if field.name == "parent" { parent } else { &version },
            }).collect::<Vec<_>>()
        });
        let objects = std::array::from_fn::<_, 2, _>(|index| NativeSnapshotObject {
            reference: population_refs[index],
            attributes: &attributes[index],
        });
        let candidate = NativeSnapshotCandidate { objects: &objects, populations: &populations, relationships: &[] };
        let origin = NativeFieldReference {
            owner: first,
            holder_population: bindings[0].population_id(),
            field: &fields.iter().find(|field| field.name == "parent").unwrap().key,
            path: &[],
            map_key: None,
            population: bindings[1].population_id(),
        };
        let alternate = NativeFieldReference {
            holder_population: bindings[1].population_id(),
            population: bindings[0].population_id(),
            ..origin
        };
        let restore = |origins: &[NativeFieldReference<'_>]| {
            admit_native_snapshot(prepared.model(), initial.observation(), candidate, origins, &bounds, &storage)
        };
        assert!(matches!(restore(&[]), Err(AdmissionFailure::Incomplete(_))));
        assert!(matches!(restore(&[origin]), Err(AdmissionFailure::Incomplete(_))));
        let restored = restore(&[origin, alternate])
            .expect("each holder's supplied alias authenticates its field reference");
        let parent = FieldRef::new(first.object_type().clone(), "parent");
        assert_eq!(
            restored.environment.field_reference_origins(bindings[0].node(), "c1", &parent)
                .unwrap().population(),
            Some(bindings[1].node())
        );
        assert_eq!(
            restored.environment.field_reference_origins(bindings[1].node(), "c1", &parent)
                .unwrap().population(),
            Some(bindings[0].node())
        );
        let dependencies = restored.environment.population_reference_closure(
            &PopulationKey::decode(POPULATION.to_owned()),
        ).unwrap();
        assert!(dependencies.iter().any(|population| population.as_str() == ALIAS));
        assert!(matches!(
            restore(&[origin, alternate, origin]),
            Err(AdmissionFailure::Refused(_))
        ));

        let replay_storage = filament_exact::StorageBudget::new(
            filament_exact::StorageClass::Workspace, 1 << 20,
        );
        admit_native_snapshot(
            prepared.model(), initial.observation(), candidate, &[origin, alternate],
            &bounds, &replay_storage,
        ).expect("the short keys and their two qualified origins fit the replay workspace");
        let authored = "k".repeat(1 << 20);
        let long = filament_exact::ObjectReference::construct(
            first.universe().clone(), first.object_type().clone(),
            filament_exact::ObjectId::construct(authored, &bounds, &storage).unwrap(),
            &bounds, &storage,
        ).unwrap();
        let long_refs = [second, &long];
        let long_members = populations.map(|membership| NativeSnapshotPopulation {
            members: &long_refs, ..membership
        });
        let long_objects = [NativeSnapshotObject { reference: &long, ..objects[0] }, objects[1]];
        let long_candidate = NativeSnapshotCandidate {
            objects: &long_objects, populations: &long_members, relationships: &[],
        };
        let no_origin_objects = [NativeSnapshotObject { attributes: &attributes[1], ..long_objects[0] }, long_objects[1]];
        admit_native_snapshot(
            prepared.model(), initial.observation(),
            NativeSnapshotCandidate { objects: &no_origin_objects, ..long_candidate },
            &[], &bounds, &replay_storage,
        ).expect("long membership keys are borrowed when no authored origin needs an owned copy");
        let long_origin = NativeFieldReference { owner: &long, ..origin };
        let long_alternate = NativeFieldReference { owner: &long, ..alternate };
        assert!(matches!(
            admit_native_snapshot(
                prepared.model(), initial.observation(), long_candidate, &[long_origin, long_alternate],
                &bounds, &replay_storage,
            ),
            Err(AdmissionFailure::Stopped(filament_exact::Stop::Physical(
                filament_exact::PhysicalStop::WorkspaceLimit { .. }
            )))
        ));
    });
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn explicit_child_population_admits_compatible_ancestor_references() {
    use filament_checked::key::DeclarationKey;
    use filament_exact::ObjectReference;

    const CHILD: &str = "ix://example/config-version/Child";
    const SIBLING: &str = "ix://example/config-version/Sibling";
    let (bounds, storage) = crate::emit::tests::execution();
    let mut document: serde_json::Value = serde_json::from_slice(DOCUMENT).unwrap();
    let base = document["types"][1].clone();
    for (key, name) in [(CHILD, "Child"), (SIBLING, "Sibling")] {
        let mut child = base.clone();
        child["identity"] = json!(key);
        child["displayName"] = json!(name);
        child["origin"]["generated"]["generatorIdentity"] = json!(key);
        child["origin"]["generated"]["inputIdentities"] = json!([key]);
        child["supertypes"] = json!([OBJECT]);
        child["fields"] = json!([]);
        child["operations"] = json!([]);
        document["types"].as_array_mut().unwrap().push(child);
    }
    document["populations"][0]["members"] = json!([CHILD]);
    let document = crate::emit::tests::wire_bytes(&document).unwrap();
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let text = format!(
        "{HEADER} invariant ChildSafe using v on Config::Child at current {{ self.versionNumber >= 0 }}\n\
         invariant SiblingSafe using v on Config::Sibling at current {{ self.versionNumber >= 0 }}"
    );
    with_bare("prepared-child-population", &text, &packages, |bare| {
        let world = bare.world(&bounds, &storage).unwrap();
        let selections = [selection()];
        let prepared = bare.prepare_protocol_model(
            &world, ModelSelections::new(&selections, &[]), &packages,
            ModelNormalizationLimits::default(), &bounds, &storage,
        ).unwrap();
        let document = snapshot(None);
        let mut state: serde_json::Value = serde_json::from_slice(&document[&identity()]).unwrap();
        state["populations"][0]["objects"][0]["type"] = json!(CHILD);
        let documents = BTreeMap::from([(identity(), serde_json::to_vec(&state).unwrap())]);
        let state = prepared.model().admit_initial(
            &documents, &identity(), ObservationLimits::default(), &bounds, &storage,
        ).unwrap().0;
        let original = bare.admit_prepared_protocol_state(
            &prepared, &selections[0], &state,
            identity(), &bounds, &storage,
        ).unwrap();
        let original = original.authority().unwrap();
        let proof = bare.proof_observation(&prepared, original).unwrap();
        let target = |id: &str| prepared.model().type_identity(&DeclarationKey {
            package: MODEL.to_owned(), node: id.to_owned(),
        }).unwrap();
        let base = target(OBJECT);
        let child = target(CHILD);
        let sibling = target(SIBLING);
        let key = PopulationKey::decode(POPULATION.to_owned());
        let provenance = proof.population(&key).unwrap();
        let [(declared, universe)] = provenance.member_types() else {
            panic!("the named population declares only Child");
        };
        assert_eq!(declared, &child);
        let domain = proof.reference(&key, &base, &bounds, &storage).unwrap().unwrap();
        let concrete = &original.environment().population_members(&key).unwrap()[0];
        assert_eq!(concrete.object_type(), &child);
        assert_eq!(concrete.universe(), universe);
        let unrelated = ObjectReference::construct(
            universe.clone(), sibling.clone(), concrete.object().clone(), &bounds, &storage,
        ).unwrap();
        assert_eq!(domain.admits(concrete, &bounds, &storage).unwrap(), Some(true));
        assert_eq!(domain.admits(&unrelated, &bounds, &storage).unwrap(), Some(false));
        assert!(proof.reference(&key, &sibling, &bounds, &storage).unwrap().is_none());
    });
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn observed_member_material_borrows_the_original_admission() {
    check_observed_member(false);
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn named_population_material_replays_through_the_original_bounded_read() {
    check_observed_member(true);
}

fn check_observed_member(uses_named_population: bool) {
    use filament_contract_model::{
        CheckedNodeKind, CheckedOccurrenceRole, SelectedExactIdentities, StateForm,
    };
    use filament_exact::{PopulationId, ValueType};
    use fsl_package_read::ObservedProofMember;
    use fsl_proof_ir::inventory::ProofTool;
    use fsl_proof_ir::rule::RuleKind;
    use fsl_proof_ir::shape::{Declarations, DomainSite, Nominal, ReferenceDomain, Shape};
    use fsl_proof_ir::term::{
        invariant_members, original_reads, BoundId, Bounds, CheckedOperation, Encoding, Invocation,
        MemberOrigin, MemberSource, Occurrence, PhysicalPlan, ProgramId, ProofRefusal, ReadSite, Receipt,
        Representation,
    };

    struct Original<'a> {
        claim: Occurrence<'a>,
        selected: MemberOrigin<'a>,
        types: Types<'a>,
        bounds: Bounds,
        reads: Vec<ReadSite<'a>>,
    }

    impl<'a> MemberSource<'a, (), ()> for Original<'a> {
        type Declarations = Types<'a>;

        fn declarations(&'a self) -> &'a Self::Declarations {
            &self.types
        }
        fn selection(&self) -> Option<MemberOrigin<'a>> {
            Some(self.selected)
        }
        fn original(&self) -> Occurrence<'a> {
            self.claim
        }
        fn kind(&self) -> RuleKind {
            RuleKind::Initial
        }
        fn bounds(&self) -> &Bounds {
            &self.bounds
        }
        fn reads(&self) -> &[ReadSite<'a>] {
            &self.reads
        }
        fn invocation(&self) -> &Invocation<'a, (), ()> {
            &Invocation::InputsOnly
        }
    }

    struct Types<'a>(&'a SelectedExactIdentities);

    impl<'a> Declarations<'a> for Types<'_> {
        fn exact_identities(&self) -> &SelectedExactIdentities {
            self.0
        }
        fn nominal(&'a self, _: &filament_exact::NodeKey) -> Option<Nominal<'a>> {
            None
        }
        fn reference(
            &self,
            _: DomainSite<'_, 'a>,
        ) -> Result<Option<ReferenceDomain<'a>>, ProofRefusal<'a>> {
            Ok(None)
        }
        fn population(
            &self,
            _: DomainSite<'_, 'a>,
        ) -> Result<Option<(&'a ValueType, &'a PopulationId)>, ProofRefusal<'a>> {
            Ok(None)
        }
    }

    struct Plan<'a>(ProgramId, std::marker::PhantomData<Original<'a>>);

    impl<'a> PhysicalPlan for Plan<'a> {
        type Source = ObservedProofMember<'a, Original<'a>, Types<'a>>;
        type Agreement = ();
        type Invocation = ();
        fn program(&self) -> ProgramId {
            self.0
        }
        fn backend(&self) -> ProofTool {
            ProofTool::Lean
        }
        fn invocation(&self) -> Option<(CheckedOperation<'_>, &Self::Invocation)> {
            None
        }
        fn encodings(&self) -> &[Encoding<'_, Self::Agreement>] {
            &[]
        }
        fn layout(&self) -> &[Representation] {
            &[]
        }
        fn unwind(&self) -> &[BoundId] {
            &[]
        }
        fn lemmas(&self) -> &[Receipt] {
            &[]
        }
    }

    let (bounds, storage) = crate::emit::tests::execution();
    let packages = fsl_model_intake::package_input([DOCUMENT], &bounds, &storage).unwrap();
    let text = if uses_named_population {
        format!(
            "{HEADER} bound Capacity on Config::config_history [4]\n\
             invariant Safe using v on Config::ConfigVersion at current {{ \
             self.versionNumber >= 0 and \
             forall(c in allInstances<Config::ConfigVersion>(Config::config_history) : c.versionNumber >= 0) }}"
        )
    } else {
        format!("{HEADER} invariant Safe using v on Config::ConfigVersion at current {{ self.versionNumber >= 0 }}")
    };
    with_bare("prepared-proof-member", &text, &packages, |bare| {
        let world = bare.world(&bounds, &storage).unwrap();
        let selections = [selection()];
        let prepared_model = bare
            .prepare_protocol_model(
                &world,
                ModelSelections::new(&selections, &[]),
                &packages,
                ModelNormalizationLimits::default(),
                &bounds,
                &storage,
            )
            .unwrap();
        let state = admit_state(&prepared_model, None);
        let admit = || {
            bare.admit_prepared_protocol_state(
                &prepared_model,
                &selection(),
                &state,
                identity(),
             &bounds, &storage)
            .unwrap()
        };
        let first = admit();
        let second = admit();
        let first = first.authority().expect("selected original observation");
        let second = second
            .authority()
            .expect("independent identical observation");
        let borrowed = bare.proof_observation(&prepared_model, first).unwrap();
        let package = bare.package();
        let requirement = package
            .requirement_items()
            .iter()
            .find(|row| {
                row.occurrence.role == CheckedOccurrenceRole::Claim
                    && package.node_kind(&row.claim)
                        == Some(CheckedNodeKind::State(StateForm::StateClause))
            })
            .unwrap();
        let claim =
            Occurrence::from_checked(package, &requirement.claim, &requirement.occurrence).unwrap();
        let identities = bare.identities().unwrap();
        let census = invariant_members(claim, requirement, None, &bounds, &storage).unwrap();
        let selection = MemberOrigin::Invariant(census.iter().next().unwrap());
        let census = original_reads(
            selection,
            RuleKind::Initial,
            claim,
            &Invocation::<(), ()>::InputsOnly,
            &bounds,
            &storage,
        )
        .unwrap();
        let mut inputs = census.bindings();
        let receiver = inputs.next().expect("the original receiver binding");
        assert_eq!(receiver.position(), 0);
        let population = inputs.next();
        assert_eq!(population.is_some(), uses_named_population);
        if let Some(population) = population {
            let named = population.population().unwrap();
            assert_eq!((named.model, named.population, named.maximum), (MODEL, POPULATION, 4));
            assert_eq!(population.position(), 1);
            assert!(population.project(&ValueType::Population(Some(5))).is_err());
        }
        assert!(inputs.next().is_none());
        let domain = package
            .project_exact_type_bounded(receiver.target(), identities, &bounds, &storage)
            .unwrap();
        let condition = census.condition();
        let boolean = package
            .project_exact_type_bounded(condition.type_subject(), identities, &bounds, &storage)
            .unwrap();
        let population_type = population.and_then(fsl_proof_ir::term::ReadBinding::population_domain);
        let mut reads = vec![receiver.project(domain.value_type()).unwrap()];
        if let Some((binding, ty)) = population.zip(population_type.as_ref()) {
            reads.push(binding.project(ty).unwrap());
        }
        reads.push(ReadSite::project(
            condition.original(), condition.phase(), 0, condition.path(), boolean.value_type(),
        ));
        let original = Original {
            claim,
            selected: selection,
            types: Types(identities),
            bounds: Bounds::admit(Box::new([]), Box::new([]), 0, None).unwrap(),
            reads,
        };
        let selected = borrowed.member(&original, &bounds, &storage).unwrap();
        use fsl_proof_ir::term::prepare_member;
        assert!(prepare_member(&original, &bounds, &storage).is_err());
        let direct = prepare_member(&selected, &bounds, &storage).unwrap();
        let direct_program = direct.program();
        let Some(Shape::Ref(domain)) =
            direct_program.shape(direct_program.reads().next().unwrap().shape())
        else {
            panic!("the direct producer uses the authenticated observation");
        };
        let key = PopulationKey::decode(POPULATION.to_owned());
        assert!(std::ptr::eq(
            domain.population(),
            borrowed.population(&key).unwrap().population_id()
        ));
        let (different_bounds, different_storage) = crate::emit::tests::execution();
        assert!(prepare_member(&selected, &different_bounds, &storage).is_err());
        assert!(prepare_member(&selected, &bounds, &different_storage).is_err());
        let prepared = bare.prepare_observed_member(&selected).unwrap();
        let program = prepared.program();
        let scope = selected.population_scope();
        assert!(scope.owns_program(program));
        assert!(scope.observation().same(first));
        assert!(std::ptr::eq(scope.execution().0, &bounds));
        assert!(std::ptr::eq(scope.execution().1, &storage));
        assert_eq!(scope.relationship_rows(), None);
        use fsl_package_read::{
            NativeSnapshotCandidate, NativeSnapshotField, NativeSnapshotObject,
            NativeSnapshotPopulation,
        };
        let binding = borrowed.population(&key).unwrap();
        let reference = &first.environment().population_members(&key).unwrap()[0];
        let population_members = [reference];
        let populations = [NativeSnapshotPopulation {
            population: binding.population_id(),
            complete: true,
            members: &population_members,
        }];
        let declaration = prepared_model
            .model()
            .declaration_key_with_work(reference.object_type(), &mut |_| bounds.poll())
            .unwrap()
            .unwrap();
        let fields = prepared_model
            .model()
            .fields_shared(declaration, &bounds, &storage)
            .unwrap()
            .unwrap();
        let changed = filament_exact::FieldValue::Present(Value::Integer(Integer::from(2_i64)));
        let absent = filament_exact::FieldValue::Absent;
        let attributes = fields
            .iter()
            .map(|field| NativeSnapshotField {
                declaration: &field.key,
                value: if field.name == "versionNumber" { &changed } else { &absent },
            })
            .collect::<Vec<_>>();
        let objects = [NativeSnapshotObject { reference, attributes: &attributes }];
        let candidate = NativeSnapshotCandidate { objects: &objects, populations: &populations, relationships: &[] };
        let reified = bare.admit_native_proof_snapshot(scope, program, candidate).unwrap();
        let reified = reified.authority().expect("the changed native field re-admits");
        assert!(!scope.observation().same(reified));
        if uses_named_population {
            let population_shape = program.reads().nth(1).unwrap().shape();
            let Some(Shape::Population { key, cap, .. }) = program.shape(population_shape) else {
                panic!("the original named population is a checked read")
            };
            assert!(std::ptr::eq(*key, binding.population_id()));
            assert!(matches!(cap, fsl_proof_ir::shape::Size::Finite(bound) if bound.maximum() == 4));
            let handle = Value::Population(binding.population_id().clone());
            let observed = fsl_proof_ir::transport::admit(
                program, population_shape, &handle, &bounds, &storage,
            ).unwrap();
            let rows = borrowed.candidate_rows(reified).unwrap();
            let mut changed_seen = false;
            observed.walk_snapshot(&rows, &bounds, &storage, |event| {
                if matches!(event, fsl_proof_ir::transport::Occurrence::Exact(Value::Integer(value))
                    if *value == Integer::from(2_i64))
                {
                    changed_seen = true;
                }
                Ok(())
            }).unwrap();
            assert!(changed_seen);
        }
        assert!(matches!(
            reified.environment().objects().object(reference).unwrap().iter()
                .find(|(name, _)| *name == "versionNumber"),
            Some((_, filament_exact::FieldValue::Present(Value::Integer(value))))
                if *value == Integer::from(2_i64)
        ));
        let wrong_fields = [NativeSnapshotObject { attributes: &attributes[1..], ..objects[0] }];
        let invalid = NativeSnapshotCandidate { objects: &wrong_fields, ..candidate };
        assert!(matches!(
            bare.admit_native_proof_snapshot(scope, program, invalid),
            Ok(ObservationAdmission::Refused(_))
        ));
        if uses_named_population {
            use fsl_package_read::{EnvironmentRelationship, EnvironmentRelationshipEnd,
                EnvironmentRelationshipInstance, ProofSnapshotCandidate};
            use fsl_semantics::model::observation::{EnvironmentObject, EnvironmentPopulation, SnapshotValue};

            let document_populations = [EnvironmentPopulation {
                population: key.clone(),
                complete: true,
                objects: vec![EnvironmentObject {
                    key: reference.object().as_str().to_owned(),
                    type_identity: declaration.clone(),
                    fields: vec![
                        ("versionNumber".to_owned(), SnapshotValue::integer("1")),
                        ("parent".to_owned(), SnapshotValue::absent()),
                    ],
                }],
            }];
            let limits = ObservationLimits { values_per_document: 8, ..ObservationLimits::default() };
            let document = bare.admit_proof_snapshot(
                borrowed,
                ProofSnapshotCandidate { populations: &document_populations, relationships: &[] },
                limits, &bounds, &storage,
            ).unwrap();
            let document = document.authority().unwrap();
            let first_scope = bare.proof_observation(&prepared_model, document).unwrap()
                .member(&original, &bounds, &storage).unwrap();
            let first_program = bare.prepare_observed_member(&first_scope).unwrap();
            let first_scope = first_scope.population_scope();
            assert_eq!(first_scope.relationship_rows(), Some(8));
            let successor = bare.admit_native_proof_snapshot(first_scope, first_program.program(), candidate)
                .unwrap();
            let successor = successor.authority().unwrap();
            let second_scope = bare.proof_observation(&prepared_model, successor).unwrap()
                .member(&original, &bounds, &storage).unwrap();
            let second_program = bare.prepare_observed_member(&second_scope).unwrap();
            let second_scope = second_scope.population_scope();
            assert_eq!(second_scope.relationship_rows(), Some(8));

            let endpoint = EnvironmentRelationshipEnd { population: POPULATION, key: "c1" };
            let instances = [EnvironmentRelationshipInstance {
                ends: [endpoint, endpoint],
                positions: [None, None],
            }; 9];
            let relationships = [EnvironmentRelationship {
                relationship: "unresolved",
                complete: true,
                instances: &instances,
            }];
            let refused = bare.admit_native_proof_snapshot(
                second_scope, second_program.program(),
                NativeSnapshotCandidate { relationships: &relationships, ..candidate },
            ).unwrap();
            let ObservationAdmission::Refused(record) = refused else {
                panic!("the inherited preflight ceiling must refuse these rows");
            };
            assert_eq!(record.catalog.cause(), "values-per-document-exceeded");
        }
        assert!(matches!(
            program.shape(program.reads().next().unwrap().shape()),
            Some(Shape::Ref(_))
        ));
        let material = prepared
            .material(Plan(program.id(), std::marker::PhantomData))
            .unwrap();
        assert!(std::ptr::eq(material.source().job(), &original));
        assert!(material.source().observation().same(first));
        assert!(!material.source().observation().same(second));
        let independent = bare
            .proof_observation(&prepared_model, second)
            .unwrap()
            .member(&original, &bounds, &storage)
            .unwrap();
        let other = bare.prepare_observed_member(&independent).unwrap();
        assert!(other
            .material(Plan(program.id(), std::marker::PhantomData))
            .is_err());
    });
}

fn assert_wrong_selection<T: std::fmt::Debug>(admission: ObservationAdmission<T>) {
    let ObservationAdmission::Refused(record) = admission else {
        panic!("foreign authority refuses: {admission:?}");
    };
    assert_eq!(record.catalog.code(), "invalid_model_binding");
    assert_eq!(record.catalog.cause(), "wrong-model-selection");
}

#[trace("FR-533-AC-5", "FR-533-AC-6", "FR-226-AC-9")]
#[test]
fn prepared_protocol_state_keeps_the_original_owner_model_and_exact_selection() {
    let (bounds, storage) = crate::emit::tests::execution();
    let packages = crate::emit::tests::model_input([DOCUMENT]).expect("model input");
    with_bare("prepared-plain", HEADER, &packages, |bare| {
        let world = bare.world(&bounds, &storage).expect("the original admitted world");
        let selected = [selection()];
        let prepared = bare
            .prepare_protocol_model(
                &world,
                ModelSelections::new(&selected, &[]),
                &packages,
                ModelNormalizationLimits::default(),
             &bounds, &storage)
            .expect("original model preparation");
        let original = std::ptr::from_ref(prepared.model());
        let mut state = admit_state(&prepared, None);
        let population = prepared
            .model()
            .populations()
            .into_iter()
            .find(|population| population.key.node == POPULATION)
            .expect("actual population");
        let field = filament_checked::key::DeclarationKey {
            package: MODEL.to_owned(),
            node: format!("{OBJECT}/versionNumber"),
        };
        for version in [1_i64, 2] {
            state
                .object_mut(&population.key, "c1")
                .expect("the actual native object")
                .fields
                .insert(
                    field.clone(),
                    filament_exact::StorageBox::admitted(
                        Value::Integer(Integer::from(version)),
                        &bounds,
                        &storage,
                    )
                    .expect("a small value"),
                );
            let admission =
                bare.admit_prepared_protocol_state(&prepared, &selection(), &state, identity(), &bounds, &storage);
            let admitted = admission.expect("the generous fixture allowance admits");
            let authority = admitted.authority().expect("native reuse admits");
            assert!(authority.is_for_bare_package(bare));
            assert_eq!(authority.model_selection(), &selection());
            assert_eq!(authority.identity(), &identity());
            assert!(authority
                .environment()
                .population_complete(&PopulationKey::decode(POPULATION.to_owned())));
            assert_eq!(
                authority
                    .environment()
                    .population_members(&PopulationKey::decode(POPULATION.to_owned()))
                    .expect("members")
                    .len(),
                1
            );
            let owner = &authority
                .environment()
                .population_members(&PopulationKey::decode(POPULATION.to_owned()))
                .expect("members")[0];
            let attribute = world
                .types()
                .attributes(owner.object_type().clone())
                .expect("actual object attributes")
                .iter()
                .find(|attribute| attribute.field().name() == "versionNumber")
                .expect("actual version field")
                .identity();
            assert!(
                matches!(authority.environment().attribute(world.types(), owner, &attribute),
                Some(filament_exact::FieldValue::Present(Value::Integer(actual))) if actual == &Integer::from(version))
            );
            assert_eq!(original, std::ptr::from_ref(prepared.model()));
        }
        let foreign = BarePackage::new(bare.package())
            .with_supply(
                *bare.supply().expect("original supply"),
                &bounds,
                &storage,
            )
            .expect("the identical package under another actual owner");
        assert_wrong_selection(foreign.admit_prepared_protocol_state(
            &prepared,
            &selection(),
            &state,
            identity(),
         &bounds, &storage).expect("the generous fixture allowance admits"));
        let absent = DomainPackageRef {
            identity: "test/unselected".to_owned(),
        };
        assert!(!prepared.model().selects_model(&absent));
        assert_wrong_selection(bare.admit_prepared_protocol_state(
            &prepared,
            &absent,
            &state,
            identity(),
         &bounds, &storage).expect("the generous fixture allowance admits"));
        let failure = bare
            .prepare_protocol_model(
                &foreign.world(&bounds, &storage).expect("foreign world"),
                ModelSelections::new(&selected, &[]),
                &packages,
                ModelNormalizationLimits::default(),
             &bounds, &storage)
            .expect_err("a foreign original world cannot stamp this package's model");
        assert!(matches!(failure, AdmissionFailure::Refused(record)
            if record.catalog.code() == "invalid_model_binding" && record.catalog.cause() == "wrong-model-selection"));
        let failure = bare
            .prepare_protocol_model(
                &world,
                ModelSelections::new(std::slice::from_ref(&absent), &[]),
                &packages,
                ModelNormalizationLimits::default(),
             &bounds, &storage)
            .expect_err("an unselected external model refuses before admission");
        assert!(matches!(failure, AdmissionFailure::Refused(record)
            if record.catalog.code() == "invalid_model_binding" && record.catalog.cause() == "wrong-model-selection"));
    });
}

#[trace("FR-533-AC-5", "FR-569-AC-6")]
#[test]
fn prepared_protocol_model_keeps_authentic_source_definition_selections() {
    let (bounds, storage) = crate::emit::tests::execution();
    let packages = crate::emit::tests::model_input(std::iter::empty::<&[u8]>())
        .expect("no external model documents");
    let text = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.model.complete/v1\";\n\
        object Marker { population markers; }\n";
    with_bare("prepared-source", text, &packages, |bare| {
        let source = bare.source_model(&bounds, &storage).expect("actual source model rows");
        let selected: Vec<_> = source
            .packages
            .iter()
            .map(|package| package.model_selection.clone())
            .collect();
        assert_eq!(selected.len(), 1);
        assert!(!bare.model_selections().contains(&selected[0]));
        let world = bare
            .world_with_source_objects(&bounds, &storage)
            .expect("the original source-object world");
        let prepared = bare
            .prepare_protocol_model(
                &world,
                ModelSelections::new(&selected, &source.packages),
                &packages,
                ModelNormalizationLimits::default(),
             &bounds, &storage)
            .expect("a genuine source selection remains admitted");
        assert!(prepared.model().selects_model(&selected[0]));
        let state = ModelState {
            populations: prepared
                .model()
                .populations()
                .into_iter()
                .map(|population| (population.key, std::sync::Arc::new(BTreeMap::new())))
                .collect(),
            extents: Vec::new(),
        };
        let admission =
            bare.admit_prepared_protocol_state(&prepared, &selected[0], &state, identity(), &bounds, &storage);
        assert!(admission.expect("the generous fixture allowance admits")
            .authority()
            .expect("actual closed empty source state")
            .is_for_bare_package(bare));
    });
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn native_candidate_admits_exact_map_fields_of_a_checked_source_object() {
    use filament_exact::{from_admitted_map, FieldValue, ValueType};
    use fsl_package_read::{
        NativeSnapshotCandidate, NativeSnapshotField, NativeSnapshotObject,
        NativeSnapshotPopulation,
    };
    use fsl_semantics::model::observation::admit_native_snapshot;

    let (bounds, storage) = crate::emit::tests::execution();
    let packages = crate::emit::tests::model_input(std::iter::empty::<&[u8]>()).unwrap();
    let text = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.model.complete/v1\";\n\
        object Marker { flags: Map<Integer, Boolean>[0, 2]; population markers; }\n";
    with_bare("prepared-native-map", text, &packages, |bare| {
        let source = bare.source_model(&bounds, &storage).unwrap();
        let selections: Vec<_> = source
            .packages.iter().map(|package| package.model_selection.clone()).collect();
        let world = bare.world_with_source_objects(&bounds, &storage).unwrap();
        let prepared = bare
            .prepare_protocol_model(
                &world,
                ModelSelections::new(&selections, &source.packages),
                &packages,
                ModelNormalizationLimits::default(),
                &bounds,
                &storage,
            )
            .unwrap();
        let model = prepared.model();
        let populations = model.populations();
        let [population] = populations.as_slice() else {
            panic!("the source declares one population");
        };
        let original_state = ModelState {
            populations: BTreeMap::from([(
                population.key.clone(),
                std::sync::Arc::new(BTreeMap::new()),
            )]),
            extents: Vec::new(),
        };
        let original = bare
            .admit_prepared_protocol_state(
                &prepared, &selections[0], &original_state, identity(), &bounds, &storage,
            )
            .unwrap();
        let original = original.authority().expect("the source's empty population admits");
        let concrete = &population.member_types[0];
        let reference = model.object_reference(concrete, "first", &bounds, &storage).unwrap();
        let key = PopulationKey::decode(population.key.node.clone());
        let proof = bare.proof_observation(&prepared, original).unwrap();
        let members = [&reference];
        let populations = [NativeSnapshotPopulation {
            population: proof.population(&key).unwrap().population_id(),
            complete: true,
            members: &members,
        }];
        let fields = model.fields_shared(concrete, &bounds, &storage).unwrap().unwrap();
        let [field] = fields.as_slice() else {
            panic!("the source declares one field");
        };
        assert_eq!(field.name, "flags");
        let ValueType::Map(map) = field.value_type.as_ref() else {
            panic!("the actual checked field is a Map");
        };
        let map = FieldValue::Present(from_admitted_map(
            map.checked_copy(&bounds, &storage).unwrap(),
            vec![(Value::Integer(Integer::from(3_i64)), Value::Boolean(true))],
            &bounds,
            &storage,
        ).unwrap());
        let attributes = [NativeSnapshotField { declaration: &field.key, value: &map }];
        let objects = [NativeSnapshotObject { reference: &reference, attributes: &attributes }];
        let reconstructed = admit_native_snapshot(
            model, original.observation(),
            NativeSnapshotCandidate { objects: &objects, populations: &populations, relationships: &[] },
            &[], &bounds, &storage,
        ).expect("the original model re-admits the exact Map through its native object closure");
        let object = reconstructed.environment.objects().object(&reference).unwrap();
        let (_, FieldValue::Present(Value::Map(held))) = object.iter().next().unwrap() else {
            panic!("the original field retained the native Map");
        };
        let [(Value::Integer(key), Value::Boolean(true))] = held.entries() else {
            panic!("the native Map retained its original entry");
        };
        assert_eq!(*key, Integer::from(3_i64));
    });
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FR-359-AC-3", "FR-359-AC-9")]
fn proof_record_families_follow_the_original_model_conformance_table() {
    use crate::emit::tests::child_composite::fixture;
    use filament_contract_model::{CheckedOccurrenceRole, SelectedExactIdentities, SelectedExactIdentity};
    use filament_exact::{NodeKey, PopulationId, Stop, ValueType};
    use filament_semantic_value::declaration::CompositeShape;
    use fsl_proof_ir::rule::RuleKind;
    use fsl_proof_ir::shape::{
        Declarations, DeclaredField, DomainSite, FieldInput, Nominal, Presence, ProductDeclaration,
        ReferenceDomain,
    };
    use fsl_proof_ir::term::{
        Bounds, Invocation, MemberSource, Occurrence, Phase, ProgramBuilder, ProofRefusal, ReadSite,
    };

    #[derive(Clone)]
    struct Record<'a> {
        key: &'a NodeKey,
        declaration: Occurrence<'a>,
        fields: Vec<DeclaredField<'a>>,
    }

    struct Records<'a> {
        identities: &'a SelectedExactIdentities,
        model: &'a PreparedProtocolModel,
        records: &'a [Record<'a>],
        bounds: Bounds,
    }

    impl<'a> Declarations<'a> for Records<'a> {
        fn exact_identities(&self) -> &SelectedExactIdentities { self.identities }
        fn nominal(&'a self, key: &NodeKey) -> Option<Nominal<'a>> {
            let record = self.records.iter().find(|record| record.key == key)?;
            Some(Nominal::Product(ProductDeclaration::Record(record.declaration), &record.fields))
        }
        fn record_descendants(
            &self,
            ancestor: &NodeKey,
            bounds: &filament_exact::Bounds,
            storage: &filament_exact::StorageBudget,
            visit: &mut dyn FnMut(NodeKey) -> Result<(), ProofRefusal<'a>>,
        ) -> Result<bool, ProofRefusal<'a>> {
            self.model.visit_record_descendants(ancestor, bounds, storage, visit)
        }
        fn reference(&self, _: DomainSite<'_, 'a>) -> Result<Option<ReferenceDomain<'a>>, ProofRefusal<'a>> {
            Ok(None)
        }
        fn population(&self, _: DomainSite<'_, 'a>) -> Result<Option<(&'a ValueType, &'a PopulationId)>, ProofRefusal<'a>> {
            Ok(None)
        }
    }

    impl<'a> MemberSource<'a, (), ()> for Records<'a> {
        type Declarations = Self;

        fn declarations(&self) -> &Self { self }
        fn original(&self) -> Occurrence<'a> { self.records[0].declaration }
        fn kind(&self) -> RuleKind { RuleKind::Function }
        fn bounds(&self) -> &Bounds { &self.bounds }
        fn reads(&self) -> &[ReadSite<'a>] { &[] }
        fn invocation(&self) -> &Invocation<'a, (), ()> { &Invocation::InputsOnly }
    }

    let (bounds, storage) = crate::emit::tests::execution();
    let keys = ["OrderPlaced", "ExpressOrderPlaced", "RushOrderPlaced"].map(fixture::id);
    let mut document = fixture::document();
    document["types"].as_array_mut().unwrap().retain(|declaration| {
        keys.iter().any(|key| declaration["identity"] == key.as_str())
    });
    document["constructs"].as_array_mut().unwrap().truncate(1);
    document["populations"] = json!([]);
    let document = crate::emit::tests::wire_bytes(&document).unwrap();
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         model M = {package:?};\n\
         tuple Unrelated(Boolean);\n\
         function occurredAt using v(e: M::OrderPlaced): Integer pure {{ e.occurred_at }}\n\
         function fromExpress using v(e: M::ExpressOrderPlaced): Integer pure {{ occurredAt(e) }}\n\
         function fromRush using v(e: M::RushOrderPlaced): Integer pure {{ occurredAt(e) }}\n",
        package = fixture::PACKAGE,
    );
    with_bare("prepared-record-family", &text, &packages, |bare| {
        let selections = [DomainPackageRef { identity: fixture::PACKAGE.to_owned() }];
        let world = bare.world(&bounds, &storage).unwrap();
        let prepared = bare.prepare_protocol_model(
            &world, ModelSelections::new(&selections, &[]), &packages,
            ModelNormalizationLimits::default(), &bounds, &storage,
        ).unwrap();
        let identities = bare.identities().unwrap();
        let package = bare.package();
        let types = prepared.model().type_environment();
        let records = keys.iter().map(|requested| {
            let row = identities.declaration_rows().find(|row| row.original_identity.as_ref() == requested.as_str())
                .expect("the admitted model record identity");
            let SelectedExactIdentity::Record(key) = &row.exact_identity else {
                panic!("the identity has the exact record form")
            };
            let node = package.resolved_graph().nodes.iter().find(|node| {
                package.structural_key(&node.node_id) == Some(&row.structural_node)
            }).unwrap();
            let site = node.occurrences.iter()
                .find(|site| site.role == CheckedOccurrenceRole::Generated).unwrap();
            let declaration = Occurrence::from_checked(package, &node.node_id, site).unwrap();
            let composite = types.composite(key, &bounds, &storage).unwrap().unwrap();
            let CompositeShape::Record(fields) = composite.shape() else {
                panic!("the original runtime record layout")
            };
            let fields = fields.iter().enumerate().map(|(position, field)| DeclaredField {
                identity: FieldInput::Named {
                    declaration, name: field.name(), position: u32::try_from(position).unwrap(),
                },
                ty: field.value_type(),
                presence: match field.presence() {
                    filament_exact::Presence::Required => Presence::Required,
                    filament_exact::Presence::Optional => Presence::OptionalNullable,
                },
            }).collect();
            Record { key, declaration, fields }
        }).collect::<Vec<_>>();
        let ancestor = records[0].key;
        let express = records[1].key;
        let rush = records[2].key;
        let mut descendants = Vec::new();
        assert!(prepared.visit_record_descendants(ancestor, &bounds, &storage, |key| {
            descendants.push(key);
            Ok::<_, Stop>(())
        }).unwrap());
        assert_eq!(descendants.len(), 2);
        assert!(descendants.contains(express) && descendants.contains(rush));
        let mut leaf = Vec::new();
        assert!(prepared.visit_record_descendants(rush, &bounds, &storage, |key| {
            leaf.push(key);
            Ok::<_, Stop>(())
        }).unwrap());
        assert!(leaf.is_empty());
        let foreign = &identities.source_tuple_rows().next().unwrap().type_handle;
        assert!(!prepared.visit_record_descendants(foreign, &bounds, &storage, |_| {
            panic!("a source tuple key has no model record catalogue")
        }).unwrap_or_else(|stop: Stop| panic!("{stop:?}")));

        let declaration = records[0].declaration;
        let domain = ValueType::Composite(ancestor.clone());
        let read = ReadSite::project(
            declaration, Phase::Entry, 0, &declaration.original().body, &domain,
        );
        let mut reordered = records.clone();
        let altered = &mut reordered[0];
        altered.fields.reverse();
        for (position, field) in altered.fields.iter_mut().enumerate() {
            let FieldInput::Named { name, .. } = field.identity else { unreachable!() };
            field.identity = FieldInput::Named {
                declaration, name, position: u32::try_from(position).unwrap(),
            };
        }
        let project = |records| {
            let source = Records {
                identities, model: &prepared, records,
                bounds: Bounds::admit(Box::new([]), Box::new([]), 0, None).unwrap(),
            };
            ProgramBuilder::new(&source).unwrap().project_shape(read, &source, &bounds, &storage)
                .map_err(|failure| match failure {
                    ProofRefusal::Admission(diagnostic) => diagnostic.code(),
                    ProofRefusal::Stopped(stop) => panic!("the record projection stopped: {stop:?}"),
                })
        };
        assert!(project(&records).is_ok(), "the shared projection admits the original model slot order");
        assert!(project(&reordered).is_err(), "changing the original slot order refuses the family");
    });
}

/// The existing ConfigVersion model with one physical clock and one stored
/// Clock-reference DATA field, as the actual typed clock fixtures declare.
fn clock_document(place: &str) -> Vec<u8> {
    let mut document: serde_json::Value = serde_json::from_slice(DOCUMENT).expect("model JSON");
    let reference = "ix://example/config-version/ClockRef";
    document["types"].as_array_mut().expect("types").push(json!({
        "identity": reference, "displayName": "ClockRef", "kind": "reference",
        "target": "ix://filament/native/Clock", "roles": [], "constraints": [],
        "extensions": [], "unknownPolicy": "reject", "origin": {"generated": {
            "generatorIdentity": reference, "generatorVersion": "1.0.0", "inputIdentities": [reference]
        }}
    }));
    let fields = document["types"][1]["fields"]
        .as_array_mut()
        .expect("fields");
    let template = fields[0].clone();
    for (name, target) in [(place, "ix://filament/native/Clock"), ("r", reference)] {
        let identity = format!("{OBJECT}/{name}");
        let mut field = template.clone();
        field["identity"] = json!(identity);
        field["name"] = json!(name);
        field["typeRef"] = json!(target);
        field["multiplicity"] = json!({"lower": 1, "upper": 1, "ordered": false, "unique": true});
        field["origin"]["generated"]["generatorIdentity"] = json!(identity);
        field["origin"]["generated"]["inputIdentities"] = json!([identity]);
        fields.push(field);
    }
    serde_json::to_vec(&document).expect("clock model bytes")
}

fn declared_place(table: &ClockDeclarationTable) -> String {
    let (template, _) = table
        .entries()
        .next()
        .expect("the actual declared clock template");
    let population = table
        .source_declarations()
        .scope(&filament_checked::key::DeclarationKey {
            package: MODEL.to_owned(),
            node: POPULATION.to_owned(),
        })
        .expect("the authenticated declared population");
    PlaceIdentity {
        population,
        owner: "c1".to_owned(),
        template: template.clone(),
        indices: Vec::new(),
    }
    .encode(filament_canonical::Limits::new(1 << 16))
    .expect("the actual template's transport identity")
}

#[trace(
    "FSpec-FR-840-AC-5",
    "FR-056-AC-43",
    "FR-106-AC-72",
    "FR-106-AC-73",
    "FR-533-AC-5",
    "FR-226-AC-9"
)]
#[test]
fn prepared_protocol_model_retains_the_original_dense_world_and_clock_authority() {
    use filament_exact::ObjectReference;
    use fsl_proof_ir::shape::{ReferenceDomain, ReferenceTypeCatalog};

    let (bounds, storage) = crate::emit::tests::execution();
    let header = HEADER.replace(
        "model Config =",
        "profile t = \"filament.temporal.complete/v1\";\nmodel Config =",
    );
    let text = format!(
        "{header}dimension Time; unit ms : Time = rational(1, 1); time Config dense unit ms;\n\
         object Unselected {{ n: Integer; }}"
    );
    let mut document: serde_json::Value =
        serde_json::from_slice(&clock_document("x")).expect("clock JSON");
    let fields = document["types"][1]["fields"]
        .as_array_mut()
        .expect("fields");
    let mut note = fields[0].clone();
    note["identity"] = json!(format!("{OBJECT}/note"));
    note["name"] = json!("note");
    note["typeRef"] = json!("ix://filament/native/Text");
    note["origin"]["generated"]["generatorIdentity"] = note["identity"].clone();
    note["origin"]["generated"]["inputIdentities"] = json!([note["identity"]]);
    fields.push(note);
    let document = serde_json::to_vec(&document).expect("clock model with untyped note");
    let packages = crate::emit::tests::model_input([document.as_slice()]).expect("clock input");
    with_bare("prepared-clock", &text, &packages, |bare| {
        let mut world = bare.world(&bounds, &storage).expect("the original package world");
        let selected = [selection()];
        let mut original = StateModel::new_retaining(
            ModelSelections::new(&selected, &[]),
            world
                .types()
                .checked_copy(&bounds, &storage)
                .expect("the original types copy"),
            &packages,
            ModelNormalizationLimits::default(),
         &bounds, &storage)
        .expect("the original model input");
        let operations = original
            .operation_table(&std::collections::BTreeMap::new(), &bounds, &storage)
            .expect("the original fixture operation table");
        let (timed, sources, clock_sizes) = {
            let mut preparation = fsl_package_read::input_preparation::InputPreparation::new(
                &bounds,
                &storage,
                filament_contract_model::NativeJoinLocus {
                    source: filament_contract_model::NativeJoinLocusSource::Package,
                    form: "timed-model-input",
                },
            );
            let graph = bare.package().resolved_graph();
            let keys = fsl_package_base::wire_id::WireGraph::try_with_operand_rows_native(
                graph.nodes.iter().map(|node| &node.node_id),
                &graph.operand_rows,
                &mut preparation,
            )
            .expect("the original graph prepares");
            let timed = fsl_package_read::TimedModelNodes::from_admitted_funded(
                bare.package(),
                &mut preparation,
            )
            .expect("the original timed tables prepare");
            bare.direct_dense_tables(&original, &operations, &timed, &keys, &mut preparation)
        }
        .expect("the actual admitted dense tables");
        assert!(
            clock_sizes.is_empty(),
            "the dense source selects no clock size reads"
        );
        let timed: Vec<_> = timed.into_iter().map(|(model, _facts)| model).collect();
        assert_eq!(timed.len(), 1);
        assert_eq!(
            sources.len(),
            1,
            "the cold dense restoration has an actual time source"
        );
        let declared = bare
            .supply()
            .expect("native supply")
            .equality
            .expect("equality")
            .source_units();
        let units = world.types().units();
        let names = units
            .ids()
            .filter(|id| declared.iter().any(|row| row.unit_id == *id))
            .filter_map(|id| {
                let filament_semantic_value::quantity::QuantityUnit::Declared(unit) =
                    units.get(id.clone())?
                else {
                    return None;
                };
                match units
                    .nominal_node(&unit.key())?
                    .declaration
                    .qualified_declaration
                    .as_slice()
                {
                    [name] => Some((name.clone(), id)),
                    _ => None,
                }
            })
            .collect();
        assert!(
            world
                .types()
                .object_types()
                .all(|declaration| declaration.key()
                    != original
                        .type_identity(&filament_checked::key::DeclarationKey {
                            package: MODEL.to_owned(),
                            node: OBJECT.to_owned()
                        })
                        .expect("the actual selected object identity")),
            "the cold world has not restored dense data"
        );
        world
            .read_dense_model_data_bounded(&mut original, &sources, &names, &bounds, &storage)
            .expect("the model input restores its dense DATA once");
        let empty = ClockDeclarationTable::default();
        let prepared = bare
            .prepare_protocol_model(
                &world,
                ModelSelections::new(&selected, &[]).with_clock_declaration_table(&empty),
                &packages,
                ModelNormalizationLimits::default(),
                &bounds,
                &storage,
            )
            .expect("factory borrows the actual restored world and authentic package clock table");
        let place = declared_place(prepared.clock_declarations());
        let state = admit_state(&prepared, Some(&place));
        assert!(state
            .populations
            .values()
            .flat_map(|objects| objects.values())
            .flat_map(|object| object.fields.values())
            .any(|value| matches!(value.as_ref(), Value::ClockReference(actual) if actual.text() == place)));
        {
            use filament_exact::{ClockPlaceReference, FieldValue};
            use fsl_package_read::{
                NativeSnapshotCandidate, NativeSnapshotField, NativeSnapshotObject,
                NativeSnapshotPopulation,
            };
            use fsl_semantics::model::observation::admit_native_snapshot;

            let admitted = bare
                .admit_prepared_protocol_state(
                    &prepared, &selection(), &state, identity(), &bounds, &storage,
                )
                .unwrap();
            let original = admitted.authority().unwrap();
            let proof = bare.proof_observation(&prepared, original).unwrap();
            let key = PopulationKey::decode(POPULATION.to_owned());
            let owner = &original.environment().population_members(&key).unwrap()[0];
            let clock_target = fsl_semantics::model::clock_reference::clock_reference_target(
                &bounds, &storage,
            ).unwrap();
            assert!(prepared.model().type_environment().object_type_ref(&clock_target).is_some());
            assert!(prepared.model().declaration_key_with_work(
                &clock_target, &mut |_| bounds.poll(),
            ).unwrap().is_none());
            let domain = proof.reference(&key, owner.object_type(), &bounds, &storage)
                .unwrap().unwrap();
            let mut ranks = Vec::new();
            assert!(domain.visit_concrete_members(&bounds, &storage, |ty, universe| {
                ranks.push((ty, universe));
                Ok(())
            }).unwrap());
            assert_eq!(ranks, [(owner.object_type(), owner.universe())]);
            assert_eq!(domain.admits(owner, &bounds, &storage).unwrap(), Some(true));
            let foreign = ObjectReference::construct(
                owner.universe().clone(), clock_target, owner.object().clone(), &bounds, &storage,
            ).unwrap();
            assert_eq!(domain.admits(&foreign, &bounds, &storage).unwrap(), Some(false));
            let no_provenance = ReferenceDomain::project(domain.target(), domain.population());
            assert!(!no_provenance.visit_concrete_members(&bounds, &storage, |_, _| {
                panic!("a population name alone lends no concrete ranks")
            }).unwrap());

            let unselected_world = bare.world_with_source_objects(&bounds, &storage).unwrap();
            let unselected = unselected_world.types().object_types()
                .find(|declaration| declaration.name().ends_with("Unselected")).unwrap();
            let omitted = bare.prepare_protocol_model(
                &unselected_world, ModelSelections::new(&selected, &[]), &packages,
                ModelNormalizationLimits::default(), &bounds, &storage,
            ).unwrap();
            assert!(omitted.model().declaration_key_with_work(
                unselected.key_ref(), &mut |_| bounds.poll(),
            ).unwrap().is_none());
            assert!(!omitted.visit_concrete_types(&bounds, &storage, &mut |_| Ok(())).unwrap());
            let members = [owner];
            let population = [NativeSnapshotPopulation {
                population: proof.population(&key).unwrap().population_id(),
                complete: true,
                members: &members,
            }];
            let concrete = filament_checked::key::DeclarationKey {
                package: MODEL.to_owned(),
                node: OBJECT.to_owned(),
            };
            let fields = prepared.model().fields_shared(&concrete, &bounds, &storage)
                .unwrap().unwrap();
            let held = original.environment().objects().object(owner).unwrap();
            let mut attributes = fields.iter().zip(held.iter()).map(|(field, (name, value))| {
                assert_eq!(field.name, name);
                NativeSnapshotField { declaration: &field.key, value }
            }).collect::<Vec<_>>();
            let restore = |attributes: &[NativeSnapshotField<'_>]| {
                let objects = [NativeSnapshotObject { reference: owner, attributes }];
                admit_native_snapshot(
                    prepared.model(), original.observation(),
                    NativeSnapshotCandidate { objects: &objects, populations: &population, relationships: &[] },
                    &[], &bounds, &storage,
                )
            };
            let reified = restore(&attributes).expect("the declared place re-admits");
            assert!(reified.environment.objects().object(owner).unwrap().iter().any(
                |(name, value)| name == "r" && matches!(value,
                    FieldValue::Present(Value::ClockReference(clock))
                        if clock.text() == place && clock.universe() == owner.universe()
                ),
            ));
            let mut foreign = PlaceIdentity::decode(&place, filament_canonical::Limits::new(1 << 16))
                .unwrap();
            foreign.owner = "missing".to_owned();
            let foreign = foreign.encode(filament_canonical::Limits::new(1 << 16)).unwrap();
            let foreign = FieldValue::Present(Value::ClockReference(
                ClockPlaceReference::new(owner.universe().clone(), &foreign, &bounds, &storage)
                    .unwrap(),
            ));
            let clock_field = fields.iter().position(|field| field.name == "r").unwrap();
            attributes[clock_field].value = &foreign;
            assert!(matches!(restore(&attributes), Err(AdmissionFailure::Refused(_))));

            use fsl_package_read::ProofSnapshotCandidate;
            use fsl_semantics::model::observation::{
                EnvironmentObject, EnvironmentPopulation, SelectedObject, SnapshotValue,
            };
            let FieldValue::Present(Value::ClockReference(unlisted)) = &foreign else { unreachable!() };
            let document_rows = [EnvironmentPopulation {
                population: key.clone(),
                complete: false,
                objects: vec![EnvironmentObject {
                    key: owner.object().as_str().to_owned(),
                    type_identity: concrete.clone(),
                    fields: vec![
                        ("versionNumber".to_owned(), SnapshotValue::integer("1")),
                        ("parent".to_owned(), SnapshotValue::absent()),
                        ("r".to_owned(), SnapshotValue::reference(SelectedObject {
                            population: key.clone(),
                            key: unlisted.text().to_owned(),
                        })),
                    ],
                }],
            }];
            let document = bare.admit_proof_snapshot(
                proof, ProofSnapshotCandidate { populations: &document_rows, relationships: &[] },
                ObservationLimits::default(), &bounds, &storage,
            ).unwrap();
            let admitted = document.authority().expect("FR-106 admits an unlisted clock owner");
            let held = admitted.environment().objects().object(owner).unwrap();
            let (_, clock) = held.iter().find(|(name, _)| *name == "r").unwrap();
            let same_place = |field: &FieldValue| matches!(
                field,
                FieldValue::Present(Value::ClockReference(actual))
                    if actual.text() == unlisted.text() && actual.universe() == unlisted.universe()
            );
            assert!(same_place(clock));
            attributes[clock_field].value = clock;
            let objects = [NativeSnapshotObject { reference: owner, attributes: &attributes }];
            for complete in [false, true] {
                let populations = [NativeSnapshotPopulation { complete, ..population[0] }];
                let outcome = admit_native_snapshot(
                    prepared.model(), admitted.observation(),
                    NativeSnapshotCandidate { objects: &objects, populations: &populations, relationships: &[] },
                    &[], &bounds, &storage,
                );
                if complete {
                    assert!(matches!(outcome, Err(AdmissionFailure::Refused(record))
                        if record.catalog.cause() == "absent-target-in-complete-population"));
                } else {
                    let observation = outcome.expect("native replay retains the admitted unlisted clock owner");
                    let object = observation.environment.objects().object(owner).unwrap();
                    assert!(object.iter().any(|(name, field)| name == "r" && same_place(field)));
                }
            }
        }
        let original_model = std::ptr::from_ref(prepared.model());
        for _ in 0..2 {
            let admitted =
                bare.admit_prepared_protocol_state(&prepared, &selection(), &state, identity(), &bounds, &storage);
            let admission = admitted.expect("the generous fixture allowance admits");
            let authority = admission
                .authority()
                .expect("original dense state reuses its clock authority");
            assert!(authority.is_for_bare_package(bare));
            assert!(authority
                .environment()
                .population_complete(&PopulationKey::decode(POPULATION.to_owned())));
            let owner = &authority
                .environment()
                .population_members(&PopulationKey::decode(POPULATION.to_owned()))
                .expect("members")[0];
            let attribute = world
                .types()
                .attributes(owner.object_type().clone())
                .expect("restored data attributes")
                .iter()
                .find(|attribute| attribute.field().name() == "r")
                .expect("actual stored Clock DATA")
                .identity();
            assert!(
                matches!(authority.environment().attribute(world.types(), owner, &attribute),
                Some(filament_exact::FieldValue::Present(Value::ClockReference(actual))) if actual.text() == place)
            );
            assert_eq!(original_model, std::ptr::from_ref(prepared.model()));
        }
        let foreign_document = clock_document("y");
        let foreign_packages = crate::emit::tests::model_input([foreign_document.as_slice()])
            .expect("foreign clock input");
        with_bare(
            "prepared-foreign-clock",
            &text,
            &foreign_packages,
            |foreign| {
                let table = foreign
                    .clock_declaration_table(&bounds, &storage)
                    .expect("another actual admitted clock table");
                assert!(table.entries().any(|(template, _)| matches!(template.path.last(), Some(PathEntry::Field { member, .. }) if member.ends_with("/y"))));
                let foreign_place = declared_place(&table);
                let failure = prepared.model().admit_initial(&snapshot(Some(&foreign_place)), &identity(), ObservationLimits::default(), &bounds, &storage)
                .expect_err("another admitted package's undeclared clock place cannot enter this native run");
                assert!(matches!(failure, AdmissionFailure::Refused(record)
                if record.catalog.code() == "dangling_reference" && record.catalog.cause() == "absent-target-in-complete-population"));
            },
        );
    });
}
