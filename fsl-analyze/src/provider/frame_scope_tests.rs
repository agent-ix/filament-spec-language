// SPDX-License-Identifier: AGPL-3.0-or-later
//! Linked frame proofs over source and admitted package operation anchors.

use super::{
    analyze_items, AnalyzeLimits, BackendTool, DeadlineSupply, Engine, Engines, SubjectBinding,
};
use crate::provider::{
    contract_provider_item_over, package_contract_provider_item, routed_contract_item,
    routed_package_contract_item, AdmittedProviderPackage, ProviderRequest, ProviderTarget,
};
use filament_checked::model::capability::Capability;
use filament_contract_model::CheckedNodeId;
use filament_exact::Cancel;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::model::{ModelCheckInput, PackageModelInput};
use fsl_foundation::bound::{DomainKind, FiniteBound};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
use fsl_foundation::{BackendId, RequestIndex};
use fsl_package::{CheckedPackage, EmitLimits};
use fsl_package_base::wire_id::WireGraph;
use fsl_replay::contract_check::ContractSubject;
use fsl_replay::ToolFailure;
use fsl_route::request::ExtentClassification;
use fsl_route::{BackendDescriptor, Candidate, Mode, ProviderOrigin, ProviderParty};
use fsl_semantics::model::observation::DocumentProvision;
use ix_trace_rs::trace;
use serde_json::{json, Value as JsonValue};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex};

const SOURCE: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile m = "filament.model.complete/v1";
profile p = "filament.protocol.finite-global/v1";
object Lamp {
  level: Int[0, 3];
  spare: Int[0, 7];
  population lamps;
  operation setLevel(n: Int[0, 5]): Boolean modifies self.level;
}
body SetLevel using m on Lamp::setLevel(n) { n >= 0 }
protocol Update using p over (input: Lamp) on origin {
  role Worker on Lamp;
  run sequence Main {
    attempt Change by Worker on Lamp::setLevel contracts [] as (tried: Boolean) { true };
  }
  finish End as (outcome: Boolean) { true };
}
"#;

#[derive(Debug)]
struct FrameStage {
    wrong_parameter: bool,
    missing_formal: bool,
    sent: Arc<Mutex<Option<JsonValue>>>,
}

impl crate::analyze::LinkedResultProvider for FrameStage {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        _cancel: &Cancel,
        _output: &mut OutputAdmission,
    ) -> Result<JsonValue, ToolFailure> {
        let [item] = request.items() else {
            panic!("one frame request")
        };
        let [ProviderTarget::Contract(claim)] = request.targets() else {
            panic!("one contract target")
        };
        assert_eq!(claim.claim(), item.occurrence());
        assert_eq!(item.extent(), ExtentClassification::Bounded);
        assert!(matches!(claim.subject(), ContractSubject::Frame));
        use fsl_package::{EntryDeclarationRefusal, EntryValue, EntryValueSlot, ProofInputError};
        let admitted = request.admitted_package().unwrap();
        let graph = WireGraph::read_package_bytes(request.package().bytes()).unwrap();
        if self.missing_formal {
            assert!(request.entry_values(0).is_none());
            assert!(
                matches!(request.proof_input_error(0), Some(ProofInputError::MissingDeclaration {
                owner, members
            }) if owner == &graph.wire_id(claim.claim().node()).unwrap() && members == &["n"])
            );
        } else {
            let parameter = request
                .entry_values(0)
                .unwrap_or_else(|| {
                    panic!(
                        "frame entries unavailable: {:?}",
                        request.proof_input_error(0)
                    )
                })
                .values()
                .iter()
                .find(|value| matches!(value.slot(), EntryValueSlot::Parameter { .. }))
                .unwrap();
            assert!(request
                .rule_premises(0)
                .is_some_and(|premises| premises.is_empty()));
            assert_eq!(
                parameter.declaration(admitted).unwrap().package.name(),
                admitted.name()
            );
            let wrong_owner = EntryValue::new(
                parameter.slot().clone(),
                parameter.members().to_vec(),
                parameter.domain().clone(),
                parameter.read(),
                "unrelated-package",
                parameter.occurrence().clone(),
            );
            assert_eq!(
                wrong_owner.declaration(admitted).err(),
                Some(EntryDeclarationRefusal::WrongOwner)
            );
        }

        let document: JsonValue = serde_json::from_slice(request.package().bytes()).unwrap();
        let object = document["semantic_graph"]["nodes"]
            .as_array()
            .unwrap()
            .iter()
            .find(|node| node["declaration"]["qualified_name"] == json!(["Lamp"]))
            .unwrap();
        let occurrence = object["occurrences"]
            .as_array()
            .unwrap()
            .iter()
            .find(|occurrence| occurrence["role"] == "declaration")
            .unwrap();
        let wire = |id: &JsonValue| {
            let id: CheckedNodeId = serde_json::from_value(id.clone()).unwrap();
            graph.wire_value(&graph.key(&id).unwrap()).unwrap()
        };
        let range = |locus, upper| {
            json!({"kind":"effective-range", "locus":locus,
                                           "lower":"0", "upper":upper})
        };
        let field = |name, upper| {
            range(
                json!({"node":wire(&object["node_id"]),
            "occurrence":occurrence, "members":[name]}),
                upper,
            )
        };
        let needle = if self.wrong_parameter {
            "n >= 0"
        } else {
            "n) {"
        };
        let position = SOURCE.find(needle).unwrap();
        let binder =
            document["source_map"]
                .as_array()
                .unwrap()
                .iter()
                .filter(|row| {
                    row["role"] == "expression"
                        && row["regions"].as_array().unwrap().iter().any(|region| {
                            region["start"] == position && region["end"] == position + 1
                        })
                        && row["node_id"]["path"].get(1) == Some(&json!("parameter"))
                })
                .max_by_key(|row| row["ordinal"].as_u64().unwrap())
                .unwrap_or_else(|| panic!("no parameter occurrence at {position}"));
        let parameter = range(
            json!({"node":wire(&binder["node_id"]),
            "occurrence":{"role":"expression", "ordinal":binder["ordinal"]}}),
            "5",
        );
        let mut scope = vec![field("level", "3"), field("spare", "7"), parameter];
        scope.sort_by_cached_key(|row| row["locus"].to_string());
        *self.sent.lock().unwrap() = Some(json!(scope));
        Ok(json!({
            "contract_version":"filament.backend-provider/v1",
            "capability_vocabulary":"filament.capability-kind/v1",
            "dispositions":[], "artifacts":[], "counterexamples":[],
            "results":[{"request_index":0, "backend":"kani", "kind":"operation-contract",
                "result":"proved", "basis":{"type":"bounded-proof", "checks":3},
                "certification":"uncertified", "scope":scope}],
            "accounting":[{"request_index":0, "settled_by":"result",
                "tool":{"name":"cargo-kani", "version":"1"}}]
        }))
    }
}

fn checked_source(
    name: &str,
    source: &str,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: &AnalyzeLimits,
) -> CheckedPackage {
    checked_source_with_import(name, source, packages, limits, None)
}

#[trace("FSpec-FR-331-AC-95")]
fn checked_source_with_import(
    name: &str,
    source: &str,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: &AnalyzeLimits,
    import: Option<(fsl_semantics::check::AdmittedImport, fsl_package::Import)>,
) -> CheckedPackage {
    let path = format!("{name}.native");
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("test", name),
        &path,
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .unwrap();
    let unit = fsl_forms::build_unit(&parsed).unwrap();
    let models = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        packages,
        limits.subject.normalization,
    )
    .unwrap();
    let mut declarations = fsl_semantics::check::PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        name.to_owned(),
        unit,
        models,
        import
            .iter()
            .map(|(admitted, _)| admitted.clone())
            .collect(),
    )
    .unwrap();
    let pending = declarations
        .link_dispatch(limits.subject.normalization)
        .unwrap();
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{:?}", pending.report(refusals)));
    if let Some((_, import)) = import {
        fsl_package::link_with(graph, vec![import], EmitLimits::fixture()).unwrap()
    } else {
        CheckedPackage::link(graph)
    }
}

fn contract<'a>(
    source: Option<&'a CheckedPackage>,
    claim: fsl_replay::contract_check::ContractClaim,
    input: ModelCheckInput<'a>,
    binding: &SubjectBinding<'a>,
    limits: &AnalyzeLimits,
) -> crate::contract_check::ContractRequest<'a> {
    crate::contract_check::ContractRequest {
        package: source,
        input: None,
        claim,
        subject: crate::analyze::request::simulation(&input, binding, limits),
        abstract_subject: None,
        max_cases: None,
    }
}

#[test]
#[trace("FSpec-FR-331-AC-95")]
fn prove_linked_bound_frame_settles_with_its_source_and_package_entry_loci() {
    let packages = fsl_model_intake::package_input(std::iter::empty::<&[u8]>()).unwrap();
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let package = checked_source("linked-frame", SOURCE, &packages, &limits);
    assert!(package.checked().state_clauses().is_empty());
    use fsl_semantics::check::{
        AbstractionRefusal, AuthoredBinding, MalformedEntry, ObjectBinding, RustPath,
    };
    let lamp = package
        .checked()
        .object_nodes()
        .keys()
        .next()
        .unwrap()
        .clone();
    let binding_refusal = package
        .checker_record()
        .check_abstraction(&[AuthoredBinding::Object {
            key: lamp,
            value: ObjectBinding {
                rust_type: RustPath::new("implementation::Lamp"),
                fields: BTreeMap::new(),
            },
        }])
        .unwrap_err();
    assert!(matches!(
        binding_refusal.as_slice(),
        [AbstractionRefusal::MalformedDeclaration {
            entry: MalformedEntry::NotAnObjectType,
            ..
        }]
    ));
    let [frame] = package.checked().operation_frames() else {
        panic!("one frame for the attempted source operation")
    };
    let claim = OccurrenceKey::new(
        frame.anchor().clone(),
        filament_exact::Origin::new(filament_exact::Role::new("anchor"), 0),
    );
    let read_limits = fsl_package::V2ReadLimits::fixture();
    let emit_limits = EmitLimits::fixture();
    let emission =
        fsl_package::emit(&package, &fsl_package::EmitRequest::new(emit_limits)).unwrap();
    let bytes = emission.package().bytes();
    let admitted = fsl_package::admit_checked_package(bytes, &packages, read_limits).unwrap();
    let mut duplicate: JsonValue = serde_json::from_slice(bytes).unwrap();
    let source_map = duplicate["source_map"].as_array_mut().unwrap();
    source_map.push(source_map[0].clone());
    assert!(fsl_package::admit_checked_package(
        &serde_json::to_vec(&duplicate).unwrap(),
        &packages,
        read_limits
    )
    .is_err());
    let mut budget = read_limits.native_join_budget();
    let identities = fsl_package::identity_rows(&emission, &admitted, &mut budget).unwrap();
    let equality = fsl_package::equality_witness(&emission, &admitted, &mut budget).unwrap();
    let bare = fsl_package::BarePackage::new(&admitted)
        .with_supply(
            fsl_package::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut budget,
        )
        .unwrap();
    let owner = PackageModelInput::of(&bare, &packages, Default::default()).unwrap();
    assert!(owner.input().state_clauses.is_empty());
    let admitted = Arc::new(AdmittedProviderPackage {
        name: emission.package().name().to_owned(),
        bytes: bytes.to_vec(),
        dependencies: Vec::new(),
        checked: &admitted,
    });
    // Older body lowers could give the formal the body expression's region.
    // Keep both occurrence identities and the actual read as package evidence.
    let mut legacy: JsonValue = serde_json::from_slice(bytes).unwrap();
    let source_map = legacy["source_map"].as_array_mut().unwrap();
    let formal_start = SOURCE.find("n) {").unwrap();
    let read_start = SOURCE.find("n >= 0").unwrap();
    let parameter_start = |row: &JsonValue, start: usize| {
        row["role"] == "expression"
            && row["node_id"]["path"].get(1) == Some(&json!("parameter"))
            && row["regions"][0]["start"] == start
    };
    let read = source_map
        .iter()
        .find(|row| parameter_start(row, read_start))
        .unwrap()["regions"]
        .clone();
    source_map
        .iter_mut()
        .find(|row| parameter_start(row, formal_start))
        .unwrap()["regions"] = read;
    let legacy_bytes = serde_json::to_vec(&legacy).unwrap();
    let legacy_checked =
        fsl_package::admit_checked_package(&legacy_bytes, &packages, read_limits).unwrap();
    let legacy_admitted = Arc::new(AdmittedProviderPackage {
        name: admitted.name.clone(),
        bytes: legacy_bytes,
        dependencies: Vec::new(),
        checked: &legacy_checked,
    });
    let snapshots = DocumentProvision::default();
    let binding = SubjectBinding {
        universe_selectors: Vec::new(),
        packages: &packages,
        snapshots: &snapshots,
        initial: Vec::new(),
        universes: Vec::new(),
    };
    let backend = BackendId::new("kani");
    let index = RequestIndex::new(0);
    for package_route in [false, true] {
        let cases: &[_] = if package_route {
            &[(false, false), (true, false), (true, true)]
        } else {
            &[(false, false), (true, false)]
        };
        for &(wrong_parameter, missing_formal) in cases {
            let sent = Arc::new(Mutex::new(None));
            let descriptor = BackendDescriptor::new(
                Candidate::new(backend.clone()),
                ProviderOrigin::Linked,
                ProviderParty::FirstParty,
                [(Capability::OperationContract, Mode::Bounded)],
                Some(BTreeSet::from([
                    fsl_foundation::bound::DomainKind::Integer,
                    fsl_foundation::bound::DomainKind::Population,
                ])),
                None,
            )
            .unwrap();
            let mut engines = Engines::fsl().unwrap();
            engines
                .with(
                    Engine::linked_results(
                        descriptor,
                        BackendTool::new("cargo-kani", "1").unwrap(),
                        Box::new(FrameStage {
                            wrong_parameter,
                            missing_formal,
                            sent: Arc::clone(&sent),
                        }),
                    )
                    .unwrap(),
                )
                .unwrap();
            let routed = if package_route {
                routed_package_contract_item(
                    &bare,
                    engines.registrations(),
                    index,
                    &claim,
                    Some(&backend),
                )
            } else {
                routed_contract_item(
                    &package,
                    engines.registrations(),
                    index,
                    &claim,
                    Some(&backend),
                )
            };
            let routed =
                routed.expect("the frame requirement supplies the anchor claim's proof extent");
            let routed = if routed.extent() == ExtentClassification::Bounded {
                routed
            } else {
                let bounds = routed
                    .unbounded()
                    .iter()
                    .map(|(key, kind)| {
                        assert_eq!(*kind, DomainKind::Population);
                        (key.clone(), FiniteBound::Cardinality { maximum: 1 })
                    })
                    .collect();
                routed.bounded(&bounds).unwrap()
            };
            let mut item = if package_route {
                let selection =
                    fsl_engine_arms::contract_check::select_package_contract(&owner, &claim)
                        .map(|claim| contract(None, claim, owner.input(), &binding, &limits));
                package_contract_provider_item(
                    index,
                    &backend,
                    Arc::clone(if missing_formal {
                        &legacy_admitted
                    } else {
                        &admitted
                    }),
                    Arc::new(Mutex::new(filament_contract_model::NativeJoinBudget::new(
                        u64::MAX,
                        u64::MAX,
                    ))),
                    (Some(routed), emit_limits, read_limits),
                    &packages,
                    selection,
                    &[],
                )
            } else {
                let selection = fsl_engine_kernel::contract_selection::select_contract(
                    &package, &claim,
                )
                .map(|claim| {
                    contract(
                        Some(&package),
                        claim,
                        ModelCheckInput::source(&package),
                        &binding,
                        &limits,
                    )
                });
                contract_provider_item_over(
                    index,
                    &backend,
                    &package,
                    Arc::new(Mutex::new(filament_contract_model::NativeJoinBudget::new(
                        u64::MAX,
                        u64::MAX,
                    ))),
                    &packages,
                    Some(routed),
                    (emit_limits, read_limits),
                    selection,
                    None,
                    &claim,
                    &[],
                )
            };
            // Both route adapters feed this item's checked frame to the bounded provider.
            item.mode = Mode::Bounded;
            assert!(item.provider_route(&engines).is_some());
            let mut output = OutputAdmission::new(OutputAdmissionLimits {
                work_units: u64::MAX,
                output_bytes: u64::MAX,
            });
            let mut records = analyze_items(
                &engines,
                vec![item],
                &Cancel::new(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output,
            )
            .unwrap();
            let analyzed = records.pop().unwrap();
            if missing_formal {
                let diagnostic = analyzed
                    .provider_diagnostic
                    .as_deref()
                    .expect("the named declaration refusal carries its provider diagnostic");
                assert_eq!(diagnostic.code(), "invalid_result");
                assert_eq!(diagnostic.cause(), Some("invalid-value"));
                assert!(
                    diagnostic.message().contains("`/scope`")
                        && diagnostic.message().contains("missing declaration")
                        && diagnostic.message().contains("setLevel"),
                    "{}",
                    diagnostic.message()
                );
            }
            let record = analyzed
                .outcome_item(&package, &mut output)
                .unwrap()
                .unwrap();
            let expected = sent
                .lock()
                .unwrap()
                .take()
                .expect("the linked provider ran");
            if wrong_parameter {
                assert_eq!(
                    record.result(),
                    fsl_replay::ItemLabel::Failed,
                    "{}",
                    serde_json::to_value(&record).unwrap()
                );
                assert!(record.scope().is_none());
            } else {
                assert_eq!(
                    record.result(),
                    fsl_replay::ItemLabel::Proved,
                    "{}",
                    serde_json::to_value(&record).unwrap()
                );
                assert_eq!(record.scope(), Some(&expected));
            }
        }
    }
}

#[derive(Debug)]
struct IncompletePreservationStage;

const IMPLEMENTATION_PACKAGE: &str = "test/preservation-implementation";

#[derive(Debug)]
struct DependencyPreservationStage {
    anchor: CheckedNodeId,
}

impl crate::analyze::LinkedResultProvider for DependencyPreservationStage {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        _cancel: &Cancel,
        _output: &mut OutputAdmission,
    ) -> Result<JsonValue, ToolFailure> {
        use crate::provider::ProviderBoundItemView;
        use fsl_package::{EntryValueSlot, ProviderBoundItem};

        let entries = request.entry_values(0).unwrap_or_else(|| {
            panic!(
                "checked preservation entry values: {:?}",
                request.proof_input_error(0)
            )
        });
        let [operation] = entries.preservation() else {
            panic!("one bound operation in the admitted dependency");
        };
        assert!(
            matches!(request.bound_item(0), Some(Ok(ProviderBoundItemView::InvariantOperations(
                ProviderBoundItem::InvariantOperations(groups)
            )))
            if std::ptr::eq(groups, entries.preservation()))
        );
        assert_eq!(operation.identity(), "ix://test/counter/Counter/inc");
        assert_eq!(operation.package.as_ref(), IMPLEMENTATION_PACKAGE);
        assert_eq!(operation.anchor, self.anchor);
        assert_eq!(
            entries.unbound_operations(),
            [Box::<str>::from("ix://test/counter/Counter/reset")]
        );
        let admitted = request.admitted_package().unwrap();
        let [parameter] = operation.parameters() else {
            panic!("the operation draws the unused argument");
        };
        let [field] = entries.values() else {
            panic!("one receiver field");
        };
        assert!(field.read() && parameter.read());
        assert!(
            matches!(parameter.slot(), EntryValueSlot::Parameter { name, position: 0, anchor: Some(anchor), .. }
            if name == "n" && anchor == &self.anchor)
        );
        let parameter = parameter.declaration(admitted).unwrap();
        let field = field.declaration(admitted).unwrap();
        assert_eq!(parameter.package.name(), IMPLEMENTATION_PACKAGE);
        assert_eq!(field.package.name(), admitted.name());
        let range = |node, role, ordinal| {
            json!({"kind":"effective-range",
                "locus":{"node":node, "occurrence":{"role":role,"ordinal":ordinal}},
                "lower":"0", "upper":"3"})
        };
        let mut scope = vec![
            range(
                &parameter.node.node_id,
                parameter.source.role.as_wire(),
                parameter.source.ordinal,
            ),
            range(&field.node.node_id, "generated", 0),
        ];
        scope[1]["locus"]["members"] = json!(["value"]);
        scope.sort_by_cached_key(|row| row["locus"].to_string());
        Ok(json!({
            "contract_version":"filament.backend-provider/v1",
            "capability_vocabulary":"filament.capability-kind/v1",
            "dispositions":[], "artifacts":[], "counterexamples":[],
            "results":[{"request_index":0, "backend":"kani", "kind":"operation-contract",
                "result":"proved", "basis":{"type":"bounded-proof", "checks":1},
                "certification":"uncertified", "scope":scope}],
            "accounting":[{"request_index":0, "settled_by":"result",
                "tool":{"name":"cargo-kani", "version":"1"}}]
        }))
    }
}

#[test]
#[trace("FSpec-FR-331-AC-95", "FSpec-FR-196-AC-7")]
fn prove_linked_invariant_preservation_joins_a_dependency_bound_operation() {
    const DEPENDENCY: &str = r#"language "ix:native" edition "1-draft";
profile m = "filament.model.complete/v1";
model Queue = "test/counter";
body Increment using m on Queue::Counter::inc(n) { n >= 0 }
abstraction CounterImpl using m {
  type Queue::Counter to "implementation::Counter" { value to "value" means Int[0, 3]; };
  operation Queue::Counter::inc to "implementation::Counter::inc" receiver "self" (n to "n" means Int[0, 3]);
}
"#;
    const ROOT: &str = r#"language "ix:native" edition "1-draft";
profile m = "filament.model.complete/v1";
import "test/preservation-implementation" as Implementation;
model Queue = "test/counter";
bound Scope on Queue::counters [1]
invariant Held using m on Queue::Counter at current { true }
"#;
    let mut model: JsonValue = serde_json::from_slice(include_bytes!(
        "../../../fsl-command/tests/fixtures/cli-contract/counter.semantic-ir.json"
    ))
    .unwrap();
    let mut parameter = model["types"][1]["fields"][0].clone();
    parameter["identity"] = json!("ix://test/counter/Counter/inc/n");
    parameter["name"] = json!("n");
    parameter["origin"] = json!({"generated":{
        "generatorIdentity":"ix://test/counter/Counter/inc/n", "generatorVersion":"1.0.0",
        "inputIdentities":["ix://test/counter/Counter/inc/n"]
    }});
    let multiplicity = parameter["multiplicity"].clone();
    let operations = model["types"][1]["operations"].as_array_mut().unwrap();
    let mut reset: JsonValue =
        serde_json::from_str(&operations[0].to_string().replace("/inc", "/reset")).unwrap();
    reset["name"] = json!("reset");
    operations[0]["params"] = json!([parameter]);
    operations[0]["returns"] = json!({"typeRef":"ix://filament/native/Boolean",
        "multiplicity":multiplicity, "nullable":false});
    operations.push(reset);
    let model = serde_json::to_vec(&model).unwrap();
    let packages = fsl_model_intake::package_input([model.as_slice()]).unwrap();
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let emit = EmitLimits::fixture();
    let read = fsl_package::V2ReadLimits::fixture();
    let dependency = Arc::new(checked_source(
        IMPLEMENTATION_PACKAGE,
        DEPENDENCY,
        &packages,
        &limits,
    ));
    let dependency_emission =
        fsl_package::emit(&dependency, &fsl_package::EmitRequest::new(emit)).unwrap();
    let identity = fsl_semantics::library::LibraryName::new(IMPLEMENTATION_PACKAGE).unwrap();
    let view = fsl_package::read_import_view(
        &dependency,
        &dependency_emission,
        identity.clone(),
        &packages,
        &mut fsl_package::AdmittedPackages::default(),
        read,
        emit,
    )
    .unwrap();
    let root = checked_source_with_import(
        "linked-dependency-preservation",
        ROOT,
        &packages,
        &limits,
        Some((
            fsl_semantics::check::AdmittedImport {
                identity: identity.clone(),
                view,
                graph: dependency.shared_graph(),
            },
            fsl_package::Import {
                identity,
                package: Arc::clone(&dependency),
            },
        )),
    );
    let input = ModelCheckInput::source(&root);
    let [clause] = input.state_clauses.as_slice() else {
        panic!("one invariant in the root");
    };
    let claim = OccurrenceKey::new(clause.identity.clone(), clause.claim.clone());
    let (anchor, true, IMPLEMENTATION_PACKAGE) = input
        .contract_operation_owner(&clause.context, "inc")
        .unwrap()
        .unwrap()
    else {
        panic!("the dependency supplied the operation binding");
    };
    let dependency_bytes = dependency_emission.package().bytes();
    let graph = WireGraph::read_package_bytes(dependency_bytes).unwrap();
    let anchor = graph.wire_id(&anchor).unwrap();
    let dependency =
        Arc::new(fsl_package::admit_checked_package(dependency_bytes, &packages, read).unwrap());
    let emission = fsl_package::emit(&root, &fsl_package::EmitRequest::new(emit)).unwrap();
    let bytes = emission.package().bytes();
    let checked = fsl_package::admit_checked_package_with_dependencies(
        bytes,
        &packages,
        &BTreeMap::from([(IMPLEMENTATION_PACKAGE.to_owned(), Arc::clone(&dependency))]),
        read,
    )
    .unwrap();
    let mut budget = read.native_join_budget();
    let identities = fsl_package::identity_rows(&emission, &checked, &mut budget).unwrap();
    let equality = fsl_package::equality_witness(&emission, &checked, &mut budget).unwrap();
    let dep_ids =
        fsl_package::identity_rows(&dependency_emission, &dependency, &mut budget).unwrap();
    let dep_equality =
        fsl_package::equality_witness(&dependency_emission, &dependency, &mut budget).unwrap();
    let artifacts = [fsl_package::DependencyArtifact::from_transport(
        IMPLEMENTATION_PACKAGE.to_owned(),
        dependency,
        Arc::from(dependency_bytes),
        (Arc::from([]), dep_ids),
        (Arc::from([]), dep_equality),
    )];
    let bare = fsl_package::BarePackage::new(&checked)
        .with_supply(
            fsl_package::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut budget,
        )
        .unwrap()
        .with_dependency_artifacts(&artifacts, &mut budget)
        .unwrap();
    let native_join = Arc::new(Mutex::new(budget));
    let owner = PackageModelInput::of(&bare, &packages, Default::default()).unwrap();
    let admitted = Arc::new(AdmittedProviderPackage {
        name: emission.package().name().to_owned(),
        bytes: bytes.to_vec(),
        dependencies: crate::analyze::dependency_packages(&root, emit).unwrap(),
        checked: &checked,
    });
    let backend = BackendId::new("kani");
    let descriptor = BackendDescriptor::new(
        Candidate::new(backend.clone()),
        ProviderOrigin::Linked,
        ProviderParty::FirstParty,
        [(Capability::OperationContract, Mode::Bounded)],
        Some(BTreeSet::from([
            DomainKind::Integer,
            DomainKind::Population,
        ])),
        None,
    )
    .unwrap();
    let mut engines = Engines::fsl().unwrap();
    engines
        .with(
            Engine::linked_results(
                descriptor,
                BackendTool::new("cargo-kani", "1").unwrap(),
                Box::new(DependencyPreservationStage { anchor }),
            )
            .unwrap(),
        )
        .unwrap();
    let snapshots = DocumentProvision::default();
    let binding = SubjectBinding {
        universe_selectors: Vec::new(),
        packages: &packages,
        snapshots: &snapshots,
        initial: Vec::new(),
        universes: Vec::new(),
    };
    let index = RequestIndex::new(0);
    for package_route in [false, true] {
        let mut item = if package_route {
            let routed = routed_package_contract_item(
                &bare,
                engines.registrations(),
                index,
                &claim,
                Some(&backend),
            );
            let selection =
                fsl_engine_arms::contract_check::select_package_contract(&owner, &claim)
                    .map(|claim| contract(None, claim, owner.input(), &binding, &limits));
            package_contract_provider_item(
                index,
                &backend,
                Arc::clone(&admitted),
                Arc::clone(&native_join),
                (routed, emit, read),
                &packages,
                selection,
                &[],
            )
        } else {
            let routed = routed_contract_item(
                &root,
                engines.registrations(),
                index,
                &claim,
                Some(&backend),
            );
            let selection = fsl_engine_kernel::contract_selection::select_contract(&root, &claim)
                .map(|claim| contract(Some(&root), claim, input.clone(), &binding, &limits));
            contract_provider_item_over(
                index,
                &backend,
                &root,
                Arc::clone(&native_join),
                &packages,
                routed,
                (emit, read),
                selection,
                None,
                &claim,
                &[],
            )
        };
        item.mode = Mode::Bounded;
        let mut output = OutputAdmission::new(OutputAdmissionLimits {
            work_units: u64::MAX,
            output_bytes: u64::MAX,
        });
        let mut records = analyze_items(
            &engines,
            vec![item],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output,
        )
        .unwrap();
        let record = records.pop().unwrap();
        assert!(
            record.provider_diagnostic.is_none(),
            "{:?}",
            record.provider_diagnostic
        );
        let outcome = record.outcome_item(&root, &mut output).unwrap().unwrap();
        assert_eq!(outcome.result(), fsl_replay::ItemLabel::Proved);
        assert_eq!(outcome.scope().unwrap().as_array().unwrap().len(), 2);
    }
}

impl crate::analyze::LinkedResultProvider for IncompletePreservationStage {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        _cancel: &Cancel,
        _output: &mut OutputAdmission,
    ) -> Result<JsonValue, ToolFailure> {
        let [_] = request.items() else {
            panic!("one invariant request");
        };
        assert!(request.entry_values(0).is_none());
        assert!(matches!(
            request.proof_input_error(0),
            Some(fsl_package::ProofInputError::PreservationOperation { operation, package })
                if operation == "ix://test/counter/Counter/reset" && package == request.package().name()
        ));

        // This is the scope the surviving operation alone would justify.
        let bytes = request.package().bytes();
        let graph = WireGraph::read_package_bytes(bytes).unwrap();
        let document: JsonValue = serde_json::from_slice(bytes).unwrap();
        let owner = document["semantic_graph"]["nodes"]
            .as_array()
            .unwrap()
            .iter()
            .find(|node| node["owner"]["node"] == "ix://test/counter/Counter")
            .unwrap();
        let id: CheckedNodeId = serde_json::from_value(owner["node_id"].clone()).unwrap();
        let node = graph.wire_value(&graph.key(&id).unwrap()).unwrap();
        Ok(json!({
            "contract_version":"filament.backend-provider/v1",
            "capability_vocabulary":"filament.capability-kind/v1",
            "dispositions":[], "artifacts":[], "counterexamples":[],
            "results":[{"request_index":0, "backend":"kani", "kind":"operation-contract",
                "result":"proved", "basis":{"type":"bounded-proof", "checks":1},
                "certification":"uncertified", "scope":[{"kind":"effective-range",
                    "locus":{"node":node, "occurrence":{"role":"generated","ordinal":0},
                        "members":["value"]}, "lower":"0", "upper":"3"}]}],
            "accounting":[{"request_index":0, "settled_by":"result",
                "tool":{"name":"cargo-kani", "version":"1"}}]
        }))
    }
}

#[test]
#[trace("FSpec-FR-331-AC-95", "FSpec-FR-196-AC-7")]
fn prove_linked_invariant_preservation_refuses_a_missing_bound_frame() {
    const SOURCE: &str = r#"language "ix:native" edition "1-draft";
profile m = "filament.model.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model Queue = "test/counter";
bound Scope on Queue::counters [1]
invariant Held using m on Queue::Counter at current { self.value <= 3 }
protocol Update using p over (input: Queue::Counter) on origin {
  role Worker on Queue::Counter;
  run sequence Main {
    attempt Advance by Worker on Queue::Counter::inc contracts [] as (advanced: Boolean) { true };
    attempt Clear by Worker on Queue::Counter::reset contracts [] as (cleared: Boolean) { true };
  }
  finish End as (outcome: Boolean) { true };
}
abstraction CounterImpl using m {
  type Queue::Counter to "implementation::Counter" { value to "value" means Int[0, 3]; };
  operation Queue::Counter::inc to "implementation::Counter::inc" receiver "self" ();
  operation Queue::Counter::reset to "implementation::Counter::reset" receiver "self" ();
}
"#;
    let mut model: JsonValue = serde_json::from_slice(include_bytes!(
        "../../../fsl-command/tests/fixtures/cli-contract/counter.semantic-ir.json"
    ))
    .unwrap();
    let operations = model["types"][1]["operations"].as_array_mut().unwrap();
    let mut reset: JsonValue =
        serde_json::from_str(&operations[0].to_string().replace("/inc", "/reset")).unwrap();
    reset["name"] = json!("reset");
    operations.push(reset);
    let model = serde_json::to_vec(&model).unwrap();
    let packages = fsl_model_intake::package_input([model.as_slice()]).unwrap();
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let source = checked_source("linked-preservation-frame", SOURCE, &packages, &limits);
    let partial = checked_source(
        "linked-preservation-frame",
        &SOURCE.replace(
            "  operation Queue::Counter::reset to \"implementation::Counter::reset\" receiver \"self\" ();\n",
            "",
        ),
        &packages,
        &limits,
    );
    let input = ModelCheckInput::source(&source);
    let [clause] = input.state_clauses.as_slice() else {
        panic!("the invariant is the only state clause");
    };
    let claim = OccurrenceKey::new(clause.identity.clone(), clause.claim.clone());
    let (anchor, true) = input
        .contract_operation(&clause.context, "reset")
        .unwrap()
        .unwrap()
    else {
        panic!("the selected source declares a bound reset");
    };

    let emit = EmitLimits::fixture();
    let read = fsl_package::V2ReadLimits::fixture();
    let emission = fsl_package::emit(&partial, &fsl_package::EmitRequest::new(emit)).unwrap();
    let bytes = emission.package().bytes();
    let checked = fsl_package::admit_checked_package(bytes, &packages, read).unwrap();
    let graph = WireGraph::read_package_bytes(bytes).unwrap();
    let bare = fsl_package::BarePackage::new(&checked);
    let id = graph.wire_id(&anchor).unwrap();
    let (context, operation) = bare.operation_anchor(&id).unwrap();
    assert_eq!(operation, "reset");
    let frames = fsl_package::AnalysisView::abstraction_bindings(&bare).unwrap();
    assert!(frames.binds_frame(context, "inc"));
    assert!(!frames.binds_frame(context, "reset"));
    let admitted = Arc::new(AdmittedProviderPackage {
        name: emission.package().name().to_owned(),
        bytes: bytes.to_vec(),
        dependencies: Vec::new(),
        checked: &checked,
    });
    let backend = BackendId::new("kani");
    let descriptor = BackendDescriptor::new(
        Candidate::new(backend.clone()),
        ProviderOrigin::Linked,
        ProviderParty::FirstParty,
        [(Capability::OperationContract, Mode::Bounded)],
        Some(BTreeSet::from([
            DomainKind::Integer,
            DomainKind::Population,
        ])),
        None,
    )
    .unwrap();
    let mut engines = Engines::fsl().unwrap();
    engines
        .with(
            Engine::linked_results(
                descriptor,
                BackendTool::new("cargo-kani", "1").unwrap(),
                Box::new(IncompletePreservationStage),
            )
            .unwrap(),
        )
        .unwrap();
    let index = RequestIndex::new(0);
    let routed = routed_contract_item(
        &source,
        engines.registrations(),
        index,
        &claim,
        Some(&backend),
    );
    let snapshots = DocumentProvision::default();
    let binding = SubjectBinding {
        universe_selectors: Vec::new(),
        packages: &packages,
        snapshots: &snapshots,
        initial: Vec::new(),
        universes: Vec::new(),
    };
    let selection = fsl_engine_kernel::contract_selection::select_contract(&source, &claim)
        .map(|claim| contract(Some(&source), claim, input, &binding, &limits));
    let native_join = Arc::new(Mutex::new(read.native_join_budget()));
    // Exercise a divergence across the checked-selection and admitted-provider-package seam.
    let mut item = package_contract_provider_item(
        index,
        &backend,
        admitted,
        native_join,
        (routed, emit, read),
        &packages,
        selection,
        &[],
    );
    item.mode = Mode::Bounded;
    let mut output = OutputAdmission::new(OutputAdmissionLimits {
        work_units: u64::MAX,
        output_bytes: u64::MAX,
    });
    let mut records = analyze_items(
        &engines,
        vec![item],
        &Cancel::new(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output,
    )
    .unwrap();
    let record = records.pop().unwrap();
    let diagnostic = record.provider_diagnostic.as_deref().unwrap();
    assert_eq!(diagnostic.code(), "invalid_result");
    assert_eq!(diagnostic.cause(), Some("invalid-value"));
    assert!(diagnostic.message().contains("`/scope`"));
    let item = record.outcome_item(&source, &mut output).unwrap().unwrap();
    assert_eq!(item.result(), fsl_replay::ItemLabel::Failed);
    assert!(item.scope().is_none());
}
