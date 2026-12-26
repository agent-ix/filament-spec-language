// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compile real Producer and Consumer packages, settle their composition,
//! and write the QSL-owned planner result envelope to stdout. The `--verify`
//! mode admits one such envelope from stdin against that same real context.

use std::io::{Read, Write};
use std::sync::Arc;

use filament_exact::{NodeKey, Stop};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::fairness::FairnessConstraint;
use fsl_foundation::{exec::Exec, node_wire::node_key_to_json};
use fsl_package::{
    emit, read_import_view, AdmittedPackages, CheckedPackage, EmitLimits, EmitRequest, Import,
    V2ReadLimits,
};
use fsl_replay::planner::{
    dependency_graphs, read_settlement_request_with_budget, settle, Budget, PlannerResultPair,
    PlannerResultPairError, ReadLimits, RequestRefusal, SettleRefusal, FORMAT,
};
use fsl_replay::CertificationPolicy;
use fsl_replay_base::test_support::FixtureContext;
use fsl_route::declaration::ItemPremise;
use fsl_route::request::{RequestItem, RequestWriter};
use fsl_semantics::check::{
    capability_wire, AdmittedImport, CompositionSlotKey, PackageDeclarations, SlotRole,
};
use fsl_semantics::library::LibraryName;
use ix_trace_rs::implements;
use serde_json::{json, Value};

const MAX_VERIFY_INPUT_BYTES: u64 = fsl_replay_base::bounds::DEFAULT_REPLAY_INPUT_BYTES;

#[path = "../fsl-semantics/tests/support/composition.rs"]
mod fixture;

const MODEL_HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.model.complete/v1\";\n\
    profile t = \"filament.temporal.infinite-trace/v1\";\n\
    model M = \"test/orders\";\n";

const PRODUCER: &str = "temporal Sends using t over (p: M::Producer) clock \"model-steps\" \
    on origin { fair weak each M::Producer::send; always eventually holds(p.sent) }\n\
    temporal Counted using t over (p: M::Producer) clock \"model-steps\" \
    on origin { always holds(p.sent_count >= 0) }\n";

const CONSUMER: &str = "temporal Done using t over (c: M::Consumer) clock \"model-steps\" \
    on origin { always (holds(c.received) implies eventually holds(c.done)) }\n";

const COMPONENTS: &str = "component Producer from P using M; component Consumer from Q using M; ";
const MEMBERS: &str = "guarantee Producer::Sends; guarantee Consumer::Done; \
    guarantee Producer::Counted; rely Consumer::Done on Producer::Counted; \
    depends Consumer::Done on Producer::Sends; supplies fair weak each M::Producer::send; ";
const ABSENT_MEMBERS: &str = "guarantee Producer::Sends; guarantee Consumer::Done; \
    rely Consumer::Done on Producer::Counted; supplies fair weak each M::Producer::send; ";

struct Dependency {
    package: Arc<CheckedPackage>,
    import: AdmittedImport,
    identity: LibraryName,
}

#[derive(Debug, thiserror::Error)]
#[error("{0:?}")]
struct ExampleFailure<T: std::fmt::Debug>(T);

fn dependency(
    identity: &str,
    clauses: &str,
    exec: &Exec<'_>,
) -> Result<Dependency, Box<dyn std::error::Error>> {
    let bounds = exec.bounds();
    let storage = exec.storage().budget();
    let unit = format!("{MODEL_HEADER}{clauses}");
    let model_bytes = serde_json::to_vec(&fixture::document()).expect("model fixture serializes");
    let models = fsl_model_intake::package_input([model_bytes.as_slice()], bounds, storage)
        .map_err(ExampleFailure)?;
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("agent-ix", identity),
        "dependency.native",
        unit.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the component source parses");
    assert!(
        parsed.is_admissible(),
        "component diagnostics: {:?}",
        parsed.diagnostics()
    );
    let raw = parsed.source().reference().clone();
    let built = fsl_forms::build_unit(&parsed).expect("the component forms build");
    let selected = fsl_semantics::model::intake::admit_unit(
        &built.selections().models,
        &models,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        bounds,
        storage,
    )
    .map_err(ExampleFailure)?;
    let declarations = PackageDeclarations::assemble(
        raw,
        identity.to_owned(),
        built,
        selected,
        Vec::new(),
        bounds,
        storage,
    )
    .map_err(ExampleFailure)?;
    let package = Arc::new(CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .map_err(ExampleFailure)?,
    ));
    let emission =
        emit(&package, &EmitRequest::new(EmitLimits::fixture())).map_err(ExampleFailure)?;
    let identity = LibraryName::new(identity).expect("the component identity is valid");
    let view = read_import_view(
        &package,
        &emission,
        identity.clone(),
        &models,
        &mut AdmittedPackages::default(),
        V2ReadLimits::fixture(),
        EmitLimits::fixture(),
        bounds,
        storage,
    )
    .map_err(ExampleFailure)?;
    Ok(Dependency {
        import: AdmittedImport {
            identity: identity.clone(),
            view,
            graph: package.shared_graph(),
        },
        package,
        identity,
    })
}

fn composition(
    producer: &Dependency,
    consumer: &Dependency,
    members: &str,
    exec: &Exec<'_>,
) -> Result<CheckedPackage, Box<dyn std::error::Error>> {
    let bounds = exec.bounds();
    let storage = exec.storage().budget();
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile q = \"filament.value.complete/v1\";\n\
         import \"test/producer\" as P; import \"test/consumer\" as Q;\n\
         function marker using q(): Boolean pure {{ true }}\n\
         compose Sys rule assume-guarantee {{ {COMPONENTS}{members}}}\n"
    );
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("agent-ix", "example:composition"),
        "composition.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the composition source parses");
    assert!(
        parsed.is_admissible(),
        "composition diagnostics: {:?}",
        parsed.diagnostics()
    );
    let raw = parsed.source().reference().clone();
    let built = fsl_forms::build_unit(&parsed).expect("composition forms build");
    let imports = vec![producer.import.clone(), consumer.import.clone()];
    let no_models = fsl_semantics::model::intake::ModelPackageInput::new();
    let models = fsl_semantics::model::intake::admit_unit(
        &built.selections().models,
        &no_models,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        bounds,
        storage,
    )
    .map_err(ExampleFailure)?;
    let declarations = PackageDeclarations::assemble(
        raw,
        "pkg".to_owned(),
        built,
        models,
        imports,
        bounds,
        storage,
    )
    .map_err(ExampleFailure)?;
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .map_err(ExampleFailure)?;
    Ok(fsl_package::link_with(
        graph,
        [producer, consumer]
            .into_iter()
            .map(|dependency| Import {
                identity: dependency.identity.clone(),
                package: Arc::clone(&dependency.package),
            })
            .collect(),
        EmitLimits::fixture(),
    )
    .map_err(ExampleFailure)?)
}

fn node_wire(node: &NodeKey, exec: &Exec<'_>) -> Result<Value, Stop> {
    node_key_to_json(node, exec.bounds(), exec.storage().budget())
}

fn fairness_wire(constraints: &[FairnessConstraint]) -> Vec<Value> {
    let mut values: Vec<Value> = constraints
        .iter()
        .map(|constraint| {
            let bytes =
                filament_canonical::to_vec(constraint, filament_canonical::Limits::new(u64::MAX))
                    .expect("fairness constraint serializes");
            serde_json::from_slice(&bytes).expect("fairness constraint is JSON")
        })
        .collect();
    values.sort_by_key(ToString::to_string);
    values
}

fn assumption_indices(
    peers: &[fsl_semantics::check::ClauseRef],
    slots: &[fsl_semantics::check::CompositionSlot],
) -> Vec<u64> {
    let mut indices: Vec<u64> = peers
        .iter()
        .map(|peer| {
            let slot = slots
                .iter()
                .find(|slot| {
                    slot.role == SlotRole::ComponentGuarantee
                        && slot.guarantee.as_ref() == Some(peer)
                })
                .expect("peer guarantee has a composition slot");
            u64::try_from(slot.index).expect("slot index fits wire integer")
        })
        .collect();
    indices.sort_unstable();
    indices
}

fn component_key_wire(
    key: &fsl_semantics::check::ComponentGuaranteeKey,
    slots: &[fsl_semantics::check::CompositionSlot],
    exec: &Exec<'_>,
) -> Result<Value, Stop> {
    let subject = fsl_replay::planner::subject_text(&key.key.subject).expect("subject serializes");
    let mut temporal = json!({
        "subject": serde_json::from_str::<Value>(&subject).expect("subject is JSON"),
        "item_kind": "formula",
        "fairness": fairness_wire(&key.key.fairness),
    });
    if key.key.stutter_closure {
        temporal["stutter_closure"] = json!(true);
    }
    Ok(json!({
        "kind": capability_wire(key.key.kind),
        "claim": {"node": node_wire(&key.key.claim, exec)?, "occurrence": {"role": "claim", "ordinal": key.key.ordinal}},
        "extent": {"classification": "unbounded"},
        "component_package": key.key.claim.package(),
        "assumptions": assumption_indices(&key.peers, slots),
        "temporal": temporal,
    }))
}

fn premise_key_wire(
    premise: &ItemPremise,
    slots: &[fsl_semantics::check::CompositionSlot],
    exec: &Exec<'_>,
) -> Result<Value, Stop> {
    match premise {
        ItemPremise::ComponentGuarantee(key) => component_key_wire(key, slots, exec),
        ItemPremise::Slot(slot) => Ok(json!({"role": slot.role.as_str()})),
    }
}

fn request_item_wire(
    item: &RequestItem,
    key: Option<&CompositionSlotKey>,
    slots: &[fsl_semantics::check::CompositionSlot],
    exec: &Exec<'_>,
) -> Result<Value, Stop> {
    let mut value = json!({
        "request_index": item.index().get(),
        "kind": capability_wire(item.kind()),
        "claim": {"node": node_wire(item.node(), exec)?, "occurrence": {"role": item.occurrence().origin().role().as_str(), "ordinal": item.occurrence().origin().ordinal()}},
        "extent": {"classification": item.extent().to_wire()},
        "candidates": {"type": "set", "backends": ["verus"]},
        "options": {},
    });
    if let (Some(kind), Some(CompositionSlotKey::ComponentGuarantee(component))) =
        (item.item_kind(), key)
    {
        let subject =
            fsl_replay::planner::subject_text(&component.key.subject).expect("subject serializes");
        let mut temporal = json!({
            "subject": serde_json::from_str::<Value>(&subject).expect("subject is JSON"),
            "item_kind": kind.to_wire(),
            "fairness": fairness_wire(&component.key.fairness),
        });
        if item.stutter_closure() {
            temporal["stutter_closure"] = json!(true);
        }
        value["temporal"] = temporal;
    }
    if !item.premises().is_empty() {
        let premises = item.premises().iter().map(|premise| {
            Ok(json!({"role": premise.role().as_str(), "key": premise_key_wire(premise, slots, exec)?}))
        }).collect::<Result<Vec<_>, Stop>>()?;
        value["premises"] = Value::Array(premises);
    }
    Ok(value)
}

fn unsupported_entry(item: &RequestItem) -> Value {
    json!({
        "request_index": item.index().get(),
        "backend": "verus",
        "kind": capability_wire(item.kind()),
        "result": "unsupported",
        "diagnostic": {
            "code": "unsupported_projection",
            "cause": "tool-unavailable",
            "detail": {"kind": capability_wire(item.kind()), "backend": "verus"},
        },
    })
}

fn proved_entry(item: &RequestItem) -> Value {
    json!({
        "request_index": item.index().get(),
        "backend": "verus",
        "kind": capability_wire(item.kind()),
        "result": "proved",
        "basis": {"type": "inductive", "depth": 1},
        "certification": "certified",
    })
}

fn request(
    package: &CheckedPackage,
    include_proved_pool: bool,
    exec: &Exec<'_>,
) -> Result<(Vec<u8>, fsl_replay::planner::DependencyGraphs), Box<dyn std::error::Error>> {
    let composition = &package.checker_record().compositions()[0];
    let declaration =
        fsl_replay::planner::PlannerDeclaration::from_package(package, composition.node())
            .expect("planner declaration derives from the checked composition");
    let mut writer = RequestWriter::new();
    let items = writer
        .declaration_items(
            package.checker_record(),
            exec.bounds(),
            exec.storage().budget(),
        )
        .map_err(ExampleFailure)?;
    let slots = composition.slots();
    let slot_values = declaration
        .slots()
        .iter()
        .enumerate()
        .map(|(index, derived)| {
            let mut slot = json!({"role": derived.role.as_str(), "identity": derived.key.to_wire().expect("slot identity serializes")});
            if let (fsl_replay::planner::SlotBacking::Item, Some(key)) =
                (&derived.backing, slots.get(index).and_then(|slot| slot.key.as_ref()))
            {
                let CompositionSlotKey::ComponentGuarantee(_) = key;
                let route = items.iter().find(|item| item.declaration == *composition.node() && item.slot == Some(index)).expect("route writes each guarantee item");
                let item_wire = request_item_wire(&route.item, Some(key), &slots, exec)?;
                let result = if include_proved_pool {
                    proved_entry(&route.item)
                } else {
                    unsupported_entry(&route.item)
                };
                slot["result"] = json!({"request": item_wire, "result": result});
            }
            Ok(slot)
        })
        .collect::<Result<Vec<_>, Stop>>()
        .map_err(ExampleFailure)?;
    let declaration_node = node_wire(declaration.node(), exec).map_err(ExampleFailure)?;
    let mut wire = json!({
        "format": FORMAT,
        "package": package.checked().package_name(),
        "item": {"role": declaration.role().as_str(), "node": declaration_node},
        "slots": slot_values,
        "documents": [],
    });
    if include_proved_pool {
        let guarantees = [2_usize, 0]
            .into_iter()
            .map(|index| {
                let route = items
                    .iter()
                    .find(|item| {
                        item.declaration == *composition.node() && item.slot == Some(index)
                    })
                    .expect("the component guarantee has a route item");
                let key = slots
                    .get(index)
                    .and_then(|slot| slot.key.as_ref())
                    .expect("the component guarantee has a slot key");
                Ok(json!({
                    "request": request_item_wire(&route.item, Some(key), &slots, exec)?,
                    "result": proved_entry(&route.item),
                }))
            })
            .collect::<Result<Vec<_>, Stop>>()
            .map_err(ExampleFailure)?;
        wire["guarantees"] = Value::Array(guarantees);
        wire["discharges"] = json!([
            {"slot": 3, "guarantee": 0},
            {"slot": 4, "guarantee": 1}
        ]);
    }
    let emit = EmitLimits::new(1 << 26);
    let dependencies = dependency_graphs(
        package,
        emit,
        exec.bounds(),
        exec.storage().budget(),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    )?;
    Ok((serde_json::to_vec(&wire)?, dependencies))
}

#[implements("FR-530-AC-14")]
pub fn produce() -> Result<Value, Box<dyn std::error::Error>> {
    Ok(produce_with_reference()?.0)
}

/// Emit a supported producer result and an independently settled FR-492
/// result for integration assertions.
pub fn produce_with_reference() -> Result<(Value, Value), Box<dyn std::error::Error>> {
    let context = FixtureContext::new();
    let exec = context.exec();
    let (package, request_bytes, dependencies) = producer_input(true, MEMBERS, &exec)?;
    let admitted = read_settlement_request_with_budget(
        &package,
        &dependencies,
        &request_bytes,
        &ReadLimits::default(),
        Budget::default(),
        &exec,
    )?;
    let reference = settle(
        &package,
        &admitted,
        Budget::default(),
        CertificationPolicy::AdmitAny,
    )?
    .to_wire()?;
    let pair = PlannerResultPair::settle_pair(
        &package,
        &dependencies,
        &request_bytes,
        &ReadLimits::default(),
        Budget::default(),
        CertificationPolicy::AdmitAny,
        &exec,
    )?;
    Ok((pair.to_wire(), reference))
}

/// Keep an unsupported-premise composition path available alongside the
/// supported pool-backed example.
pub fn produce_unsupported() -> Result<Value, Box<dyn std::error::Error>> {
    let context = FixtureContext::new();
    let exec = context.exec();
    let (package, request_bytes, dependencies) = producer_input(false, MEMBERS, &exec)?;
    let pair = PlannerResultPair::settle_pair(
        &package,
        &dependencies,
        &request_bytes,
        &ReadLimits::default(),
        Budget::default(),
        CertificationPolicy::AdmitAny,
        &exec,
    )?;
    Ok(pair.to_wire())
}

/// Emit a genuine `planner.max_steps`-limited result with a visited-slot prefix.
pub fn produce_step_limited_prefix() -> Result<Value, Box<dyn std::error::Error>> {
    let context = FixtureContext::new();
    let exec = context.exec();
    let (package, request_bytes, dependencies) = producer_input(true, MEMBERS, &exec)?;
    let original: Value = serde_json::from_slice(&request_bytes)?;
    let request_slot_count = original["slots"]
        .as_array()
        .map(Vec::len)
        .ok_or("planner request has no slots array")?;
    for max_steps in 1..=64 {
        let mut request = original.clone();
        request["limits"] = json!({"max_steps": max_steps});
        let request_bytes = serde_json::to_vec(&request)?;
        let pair = match PlannerResultPair::settle_pair(
            &package,
            &dependencies,
            &request_bytes,
            &ReadLimits::default(),
            Budget::default(),
            CertificationPolicy::AdmitAny,
            &exec,
        ) {
            Ok(pair) => pair,
            Err(error) => {
                let refusal = match &error {
                    PlannerResultPairError::Request(refusal) => Some(refusal.as_ref()),
                    PlannerResultPairError::Settlement(settlement) => match settlement.as_ref() {
                        SettleRefusal::Contextual(refusal) => Some(refusal.as_ref()),
                        _ => None,
                    },
                    _ => None,
                };
                if matches!(
                    refusal,
                    Some(RequestRefusal::Cancelled(_) | RequestRefusal::Stopped { .. })
                ) {
                    return Err(error.into());
                }
                continue;
            }
        };
        let document = pair.to_wire();
        let slots = document["result"]["slots"]
            .as_array()
            .map(Vec::len)
            .unwrap_or_default();
        let has_discharge_rows = document["result"]["discharge"]["discharges"]
            .as_array()
            .is_some_and(|rows| !rows.is_empty());
        if document["result"]["value"] == "incomplete"
            && slots < request_slot_count
            && has_discharge_rows
        {
            return Ok(document);
        }
    }
    Err("no planner.max_steps bound produced an incomplete prefix with discharges".into())
}

/// Emit a real proof result downgraded by the `RequireCertified` policy.
pub fn produce_require_certified_pair() -> Result<Value, Box<dyn std::error::Error>> {
    let context = FixtureContext::new();
    let exec = context.exec();
    let (package, request_bytes, dependencies) = producer_input(true, MEMBERS, &exec)?;
    let mut request: Value = serde_json::from_slice(&request_bytes)?;
    let guarantees = request["guarantees"]
        .as_array_mut()
        .ok_or("planner request has no guarantee pool")?;
    for guarantee in guarantees {
        guarantee["result"]["certification"] = json!("trusted");
    }
    // A pool entry equals the own slot result it stands for.
    for slot in request["slots"].as_array_mut().into_iter().flatten() {
        if let Some(result) = slot.get_mut("result") {
            result["result"]["certification"] = json!("trusted");
        }
    }
    let request_bytes = serde_json::to_vec(&request)?;
    let pair = PlannerResultPair::settle_pair(
        &package,
        &dependencies,
        &request_bytes,
        &ReadLimits::default(),
        Budget::default(),
        CertificationPolicy::RequireCertified,
        &exec,
    )?;
    Ok(pair.to_wire())
}

/// Emit a refuted composition with its real interface counterexample and an
/// independently settled FR-492 result for preservation assertions.
pub fn produce_refuted_with_reference() -> Result<(Value, Value), Box<dyn std::error::Error>> {
    let context = FixtureContext::new();
    let exec = context.exec();
    let (package, request_bytes, dependencies) = producer_input(false, ABSENT_MEMBERS, &exec)?;
    let admitted = read_settlement_request_with_budget(
        &package,
        &dependencies,
        &request_bytes,
        &ReadLimits::default(),
        Budget::default(),
        &exec,
    )?;
    let reference = settle(
        &package,
        &admitted,
        Budget::default(),
        CertificationPolicy::AdmitAny,
    )?
    .to_wire()?;
    let pair = PlannerResultPair::settle_pair(
        &package,
        &dependencies,
        &request_bytes,
        &ReadLimits::default(),
        Budget::default(),
        CertificationPolicy::AdmitAny,
        &exec,
    )?;
    Ok((pair.to_wire(), reference))
}

/// Settle the same request written twice: members in the producer's order
/// and members in reverse order. Returns both byte strings and both pairs.
pub fn produce_with_reordered_members(
) -> Result<(Vec<u8>, Vec<u8>, PlannerResultPair, PlannerResultPair), Box<dyn std::error::Error>> {
    fn reversed(value: &Value) -> String {
        match value {
            Value::Object(members) => {
                let members: Vec<String> = members
                    .iter()
                    .rev()
                    .map(|(name, member)| {
                        format!("{}:{}", Value::from(name.as_str()), reversed(member))
                    })
                    .collect();
                format!("{{{}}}", members.join(","))
            }
            Value::Array(items) => {
                let items: Vec<String> = items.iter().map(reversed).collect();
                format!("[{}]", items.join(","))
            }
            other => other.to_string(),
        }
    }
    let context = FixtureContext::new();
    let exec = context.exec();
    let (package, request_bytes, dependencies) = producer_input(true, MEMBERS, &exec)?;
    let reordered = reversed(&serde_json::from_slice::<Value>(&request_bytes)?).into_bytes();
    let settle_bytes = |bytes: &[u8]| {
        PlannerResultPair::settle_pair(
            &package,
            &dependencies,
            bytes,
            &ReadLimits::default(),
            Budget::default(),
            CertificationPolicy::AdmitAny,
            &exec,
        )
    };
    let (first, second) = (settle_bytes(&request_bytes)?, settle_bytes(&reordered)?);
    Ok((request_bytes, reordered, first, second))
}

/// Emit a pair whose first pool entry has a bounded extent with bounds. No
/// discharge selects it: under AG-1 the rely slot is discharged by its peer's
/// own slot result, which a pool entry must equal.
pub fn produce_bounded_pool_entry() -> Result<Value, Box<dyn std::error::Error>> {
    let context = FixtureContext::new();
    let exec = context.exec();
    let (package, request_bytes, dependencies) = producer_input(true, MEMBERS, &exec)?;
    let mut request: Value = serde_json::from_slice(&request_bytes)?;
    request["guarantees"][0]["request"]["extent"] =
        json!({"classification": "bounded", "bounds": [{"max_depth": 3}]});
    request["discharges"] = json!([{"slot": 4, "guarantee": 1}]);
    let pair = PlannerResultPair::settle_pair(
        &package,
        &dependencies,
        &serde_json::to_vec(&request)?,
        &ReadLimits::default(),
        Budget::default(),
        CertificationPolicy::AdmitAny,
        &exec,
    )?;
    Ok(pair.to_wire())
}

/// Admit a consumer-supplied pair against the producer package and the
/// planner's selected FR-489 guarantee evidence.
pub fn validate_pair(document: Value) -> Result<(), Box<dyn std::error::Error>> {
    let context = FixtureContext::new();
    let exec = context.exec();
    let (package, _, dependencies) = producer_input(true, MEMBERS, &exec)?;
    let pair = PlannerResultPair::read(document, &exec)?;
    pair.admit_request(
        &package,
        &dependencies,
        &ReadLimits::default(),
        Budget::default(),
        &exec,
    )?;
    Ok(())
}

fn producer_input(
    include_proved_pool: bool,
    members: &str,
    exec: &Exec<'_>,
) -> Result<
    (
        CheckedPackage,
        Vec<u8>,
        fsl_replay::planner::DependencyGraphs,
    ),
    Box<dyn std::error::Error>,
> {
    let producer = dependency("test/producer", PRODUCER, exec)?;
    let consumer = dependency("test/consumer", CONSUMER, exec)?;
    let package = composition(&producer, &consumer, members, exec)?;
    let (request_bytes, dependencies) = request(&package, include_proved_pool, exec)?;
    Ok((package, request_bytes, dependencies))
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args_os();
    let _program = args.next();
    match (args.next(), args.next()) {
        (None, None) => {
            println!("{}", serde_json::to_string_pretty(&produce()?)?);
            Ok(())
        }
        (Some(mode), None) if mode == "--verify" => verify_stdin(),
        _ => Err("usage: planner_result_v1 [--verify]".into()),
    }
}

fn verify_stdin() -> Result<(), Box<dyn std::error::Error>> {
    let mut bytes = Vec::new();
    std::io::stdin()
        .take(MAX_VERIFY_INPUT_BYTES + 1)
        .read_to_end(&mut bytes)?;
    if bytes.len() as u64 > MAX_VERIFY_INPUT_BYTES {
        return Err("planner result envelope exceeds the input byte limit".into());
    }
    let document = fsl_foundation::unique_json::read(&bytes)?.into_inner();
    validate_pair(document.clone())?;
    let receipt = json!({
        "format": "quire.planner-admission/v1",
        "pair": document,
    });
    serde_json::to_writer(std::io::stdout().lock(), &receipt)?;
    std::io::stdout().lock().write_all(b"\n")?;
    Ok(())
}
