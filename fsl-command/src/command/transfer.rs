// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1030: the native-run refinement-transfer route.

use filament_checked::model::temporal::CheckedTemporalClauseNode;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use filament_checked::model::refinement::{CheckedRefinement, CheckedStepClass, CheckedStepTarget};
use filament_checked::model::temporal::TemporalProfile;
use filament_exact::ValueType;
use filament_semantic_value::fairness::{FairnessConstraint, PropertyForm};
use fsl_analyze::analyze::document::{
    analyze_document, resolve_items, AnalyzeRun, DocumentSelection, ItemSelection, ResolvedItem,
    SubjectSelection,
};
use fsl_analyze::analyze::{AnalyzeLimits, DeadlineSupply, SourceProvision};
use fsl_foundation::Code;
use fsl_replay::planner::{
    read_premise_item, read_result_entry, strength_implies, EntryOrigin, ItemKey, PlannerValue,
    StepArm, StepForStep, StepRow, TransferFacts, TransferPremiseValue, TransferSettlement,
};
use fsl_replay::spine::CheckedUnit;
use fsl_replay::{CallerLimits, Certification, CertificationPolicy, ItemLabel};
use fsl_semantics::check::AbstractSide;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{
    document_reference, AdmissionFailure, DocumentProvision, DocumentRef,
};
use fsl_semantics::source::{is_step_for_step, RefinementFacts};
use ix_trace_rs::implements;
use serde_json::{json, Map, Value};

use super::{
    check_sources, intake_with_bytes, package_name, wire, FileCounts, FormalSource, NativeResult,
    Result, RunCause, RunResult, Settle,
};

/// The request and its program source, admitted without compiling or
/// evaluating. Execution compiles the checked package before resolving names.
pub struct PreparedTransfer {
    pub(super) directory: PathBuf,
    pub(super) dependent_bytes: usize,
    pub(super) request: wire::Request,
    pub(super) source: FormalSource,
    pub(super) integer_division: Option<fsl_replay::AdmittedIntegerDivision>,
    /// The run's effective limits.
    pub(super) limits: Box<CallerLimits>,
}

pub(super) fn execute(prepared: PreparedTransfer, settle: &Settle<'_>) -> Result<RunResult> {
    let PreparedTransfer {
        directory,
        dependent_bytes,
        request,
        source,
        integer_division,
        limits,
    } = prepared;
    let limits = *limits;
    let wire::Request {
        models,
        program,
        libraries,
        extensions,
        clocks,
        refinement_transfer,
        require_certified,
        ..
    } = request;
    let certification_override = super::analyze::read_certification_override(require_certified)?;
    let Some(member) = refinement_transfer else {
        return Err(invalid("refinement_transfer", "missing transfer member"));
    };
    let files = member.observations.values().collect::<BTreeSet<_>>();
    let mut intake = intake_with_bytes(
        &directory,
        FileCounts {
            programs: libraries.len().saturating_add(1),
            models: models.len(),
            observations: files.len(),
            extensions: extensions.len(),
        },
        dependent_bytes,
    )?;
    let mut observation_bytes = BTreeMap::new();
    for file in files {
        let bytes = intake.file(
            file,
            usize::try_from(limits.observation.document_bytes).unwrap_or(usize::MAX),
        )?;
        observation_bytes.insert(file.clone(), bytes);
    }
    let libraries = libraries
        .into_iter()
        .map(|library| wire::Library {
            identity: library.identity,
            refinement_internals: library.refinement_internals,
            integer_division: library.integer_division,
            source: library.source,
        })
        .collect::<Vec<_>>();
    let program = program.ok_or_else(|| invalid("program", "missing program source"))?;
    let compile = wire::CompileRequest {
        models: Some(models),
        program: wire::CompileProgram {
            sources: vec![program.source],
            extraction: false,
        },
        refinement_internals: None,
        libraries: Some(libraries),
        extensions,
        clocks: Some(clocks),
        output: None,
        handoff: None,
        integer_division: None,
        call_site: None,
        check_mode: filament_semantic_value::checking::CheckMode::Linked,
    };
    let sources = [source];
    check_sources(
        &compile,
        None,
        &mut intake,
        &sources,
        false,
        limits.spine,
        integer_division,
        None,
        super::SourceClockSelections::Complete,
        |_, checked, _, _, packages, _libraries, _, _, _, _, _| {
            Transfer {
                member: &member,
                checked: &checked,
                packages: &packages,
                settle,
                certification_override,
                limits,
                observation_bytes: &observation_bytes,
            }
            .run()
        },
    )
}

/// One transfer request over its compiled package.
struct Transfer<'a> {
    member: &'a wire::RefinementTransfer,
    checked: &'a CheckedUnit,
    packages: &'a ModelPackageInput,
    settle: &'a Settle<'a>,
    certification_override: Option<CertificationPolicy>,
    limits: CallerLimits,
    observation_bytes: &'a BTreeMap<String, Vec<u8>>,
}

/// The declarations FR-1031's selection rows resolve.
struct Selected<'g> {
    refinement: &'g CheckedRefinement,
    facts: &'g RefinementFacts,
    clauses: Vec<&'g CheckedTemporalClauseNode>,
}

/// One subject's selection and the snapshots it reads.
struct Subjects {
    documents: DocumentProvision,
    abstract_subject: SubjectSelection,
    concrete: SubjectSelection,
}

/// An item resolved for settlement: its slot identity and request item wire.
struct Premise {
    resolved: ResolvedItem,
    key: ItemKey,
    identity: Value,
    wire: Value,
}

impl Transfer<'_> {
    #[implements("FR-1052-AC-17")]
    #[ix_trace_rs::string_edge]
    fn run(&self) -> Result<RunResult> {
        let package = self.checked.package();
        let graph = package.checker_record();
        let selected = self.select(graph)?;
        let refinement = selected.refinement;
        let facts = selected.facts;
        let subjects = self.subjects()?;
        self.admit_snapshots(facts, &subjects)?;

        let mut registry = fsl_route::Registry::new();
        for descriptor in self.settle.engines.registrations() {
            registry
                .register(descriptor.clone())
                .map_err(|_| RunCause::AnalyzeFault)?;
        }
        let limits = self.analyze_limits();
        let abstract_binding = subjects
            .abstract_subject
            .binding_with_source_packages(
                self.packages,
                &subjects.documents,
                package.checker_record().source_packages(),
            )
            .expect("admit_snapshots validated abstract source population names");
        let concrete_binding = subjects
            .concrete
            .binding_with_source_packages(
                self.packages,
                &subjects.documents,
                package.checker_record().source_packages(),
            )
            .expect("admit_snapshots validated concrete source population names");
        let units = [self.checked.source().reference().clone()];
        let resolve = |subject: &SubjectSelection,
                       binding: &fsl_analyze::analyze::SubjectBinding<'_>,
                       selections: &[ItemSelection]| {
            resolve_items(
                package,
                subject,
                Some(selections),
                &registry,
                &units,
                binding,
                &limits,
            )
            .into_iter()
            .map(|resolved| self.premise(resolved, subject))
            .collect::<Result<Vec<_>>>()
        };

        let refinement_selection = self.refinement_selection(refinement, facts, &subjects)?;
        let [refinement_premise] = <[Premise; 1]>::try_from(resolve(
            &subjects.concrete,
            &concrete_binding,
            &refinement_selection,
        )?)
        .map_err(|_| RunCause::AnalyzeFault)?;
        let claim_selections = self.claim_selections(&selected, &subjects)?;
        let claim_premises = resolve(
            &subjects.abstract_subject,
            &abstract_binding,
            &claim_selections,
        )?;

        let supplied_refinement = self
            .member
            .premises
            .as_ref()
            .and_then(|premises| premises.refinement.as_ref())
            .map(|supplied| {
                supplied_premise(
                    supplied,
                    &refinement_premise,
                    "/refinement_transfer/premises/refinement",
                )
            })
            .transpose()?;
        let mut supplied_claims = Vec::new();
        for (node, premise) in selected.clauses.iter().zip(&claim_premises) {
            let name = node.clause().name();
            supplied_claims.push(
                self.member
                    .premises
                    .as_ref()
                    .and_then(|premises| premises.claims.get(name))
                    .map(|supplied| {
                        supplied_premise(
                            supplied,
                            premise,
                            &format!("/refinement_transfer/premises/claims/{name}"),
                        )
                    })
                    .transpose()?,
            );
        }

        let settled_refinement = match supplied_refinement {
            Some(supplied) => supplied.value,
            None => {
                let analyzed = self.analyze(
                    package,
                    concrete_binding,
                    vec![clone_claim(&refinement_premise.resolved)?],
                    limits,
                )?;
                analyze_record(analyzed.first().ok_or(RunCause::AnalyzeFault)?)?
            }
        };
        let in_process: Vec<usize> = supplied_claims
            .iter()
            .enumerate()
            .filter_map(|(index, supplied)| supplied.is_none().then_some(index))
            .collect();
        let analyzed = if in_process.is_empty() {
            Vec::new()
        } else {
            let items = in_process
                .iter()
                .map(|index| clone_claim(&claim_premises[*index].resolved))
                .collect::<Result<Vec<_>>>()?;
            self.analyze(package, abstract_binding, items, limits)?
        };
        let mut analyzed = analyzed.iter();

        let dense = graph.time_sources().iter().any(|time| {
            time.model == self.member.concrete.model
                && matches!(
                    time.source,
                    filament_checked::model::temporal::TimeSourceKind::Dense
                )
        });
        let step_for_step = step_for_step_fact(refinement, facts, dense);
        let concrete_subject = json!({
            "model": self.member.concrete.model,
            "initial": self.member.concrete.initial,
        });
        let refinement_node = facts
            .v2_emission()
            .map_err(|_| RunCause::AnalyzeFault)?
            .identity
            .clone();
        let budget = fsl_replay::planner::Budget {
            max_work: self
                .member
                .limits
                .max_work
                .unwrap_or(fsl_replay::planner::DEFAULT_MAX_WORK),
        };
        let mut transfers = Vec::new();
        let mut values = Vec::new();
        for ((node, premise), supplied) in selected
            .clauses
            .iter()
            .zip(claim_premises)
            .zip(supplied_claims)
        {
            let (claim, stutter_closure) = match supplied {
                Some(supplied) => (supplied.value, supplied.stutter_closure),
                None => {
                    let record = analyzed.next().ok_or(RunCause::AnalyzeFault)?;
                    (analyze_record(record)?, true)
                }
            };
            let graph = self.checked.package().checker_record();
            let clause_facts = graph
                .checked()
                .temporal_clauses()
                .iter()
                .zip(graph.temporal_clause_facts())
                .find(|(candidate, _)| candidate.identity() == node.identity())
                .map(|(_, facts)| facts)
                .ok_or(RunCause::AnalyzeFault)?;
            let liveness = matches!(node.clause().property_form(), Some(PropertyForm::Liveness));
            let unimplied = node
                .clause()
                .fairness()
                .iter()
                .find(|needed| !fairness_implies(facts, needed))
                .cloned();
            let facts = TransferFacts {
                package: package_name(self.checked.source().identity()),
                refinement: refinement_node.clone(),
                clause: node.identity().clone(),
                subject: concrete_subject.clone(),
                refinement_identity: refinement_premise.identity.clone(),
                abstract_claim_identity: premise.identity,
                step_for_step: step_for_step.clone(),
                fragment_operator: fsl_semantics::source::position_counting_operator(clause_facts),
                fairness_implied: unimplied.is_none(),
                unimplied_constraint: unimplied,
                liveness,
            };
            let settlement = TransferSettlement::from_settled_facts(
                &facts,
                stutter_closure,
                [
                    (facts.refinement_identity.clone(), settled_refinement),
                    (facts.abstract_claim_identity.clone(), claim),
                ],
            );
            let result = fsl_replay::planner::settle_transfer(
                &settlement,
                budget,
                super::analyze::certification_for_profile(
                    self.certification_override,
                    graph.assurance_profile_selected(),
                ),
            )
            .map_err(|_| RunCause::AnalyzeFault)?;
            values.push(result.value);
            transfers.push(wire::refinement_transfer_result::Transfer {
                clause: node.clause().name().to_owned(),
                result: wire::refinement_transfer_result::PlannerResultValue::new(&result.wire)
                    .map_err(|_| RunCause::AnalyzeFault)?,
            });
        }
        let exit_code = transfer_exit_code(values.into_iter());
        let document = wire::RefinementTransferDocument {
            format: fsl_replay::spine::Label::new(),
            refinement_transfer: wire::RefinementTransferRecord {
                refinement: wire::refinement_transfer_result::RefinementFact {
                    name: refinement.name().to_owned(),
                    node: refinement_node.clone(),
                    step_for_step,
                },
                transfers,
            },
        };
        Ok(RunResult {
            exit_code,
            value: NativeResult::transfer_document(&document).map_err(RunCause::Output)?,
            outcome: None,
            requirements: None,
            sources: super::super::Sources::default(),
        })
    }

    /// FR-1031's `select` rows in table order: the model aliases, the
    /// refinement and the clause names, then the declared subjects, then each
    /// clause's family and `over` subject.
    fn select<'g>(&self, graph: &'g SourceCheckedGraph) -> Result<Selected<'g>> {
        let member = self.member;
        require_selected_model(graph, &member.abstract_subject.model, "abstract")?;
        require_selected_model(graph, &member.concrete.model, "concrete")?;
        let (refinement, facts) = graph
            .checked()
            .refinements()
            .iter()
            .zip(graph.refinement_facts())
            .find(|(refinement, _)| refinement.name() == member.refinement)
            .ok_or_else(|| missing_name("/refinement_transfer/refinement", &member.refinement))?;
        let named = member
            .clauses
            .iter()
            .enumerate()
            .map(|(index, name)| {
                let pointer = format!("/refinement_transfer/clauses/{index}");
                match graph
                    .checked()
                    .temporal_clauses()
                    .iter()
                    .find(|node| node.clause().name() == name)
                {
                    Some(node) => Ok(Some(node)),
                    None if declaration_kind(graph, name).is_some() => Ok(None),
                    None => Err(missing_name(&pointer, name)),
                }
            })
            .collect::<Result<Vec<_>>>()?;
        // A protocol abstract subject is spelled `<alias>::<protocol>`, which
        // no model alias is, so the premise is never settled as an ordinary
        // model subject.
        let abstract_declared = match facts.abstract_side() {
            AbstractSide::Model => refinement.abstract_model().to_owned(),
            AbstractSide::Protocol { clause, .. } => {
                format!("{}::{clause}", refinement.abstract_model())
            }
        };
        for (side, selected, declared) in [
            (
                "abstract",
                &member.abstract_subject.model,
                abstract_declared.as_str(),
            ),
            (
                "concrete",
                &member.concrete.model,
                refinement.concrete_model(),
            ),
        ] {
            if selected != declared {
                return Err(model_mismatch(
                    &format!("/refinement_transfer/{side}/model"),
                    declared,
                    selected,
                ));
            }
        }
        let mut clauses = Vec::with_capacity(named.len());
        for (index, (name, node)) in member.clauses.iter().zip(named).enumerate() {
            let pointer = format!("/refinement_transfer/clauses/{index}");
            let Some(node) = node else {
                let kind = declaration_kind(graph, name).unwrap_or("declaration");
                return Err(type_mismatch(&pointer, kind, None));
            };
            let profile = node.clause().profile();
            if profile != TemporalProfile::InfiniteTrace {
                return Err(type_mismatch(
                    &pointer,
                    "temporal clause",
                    Some(profile.identity()),
                ));
            }
            clauses.push(node);
        }
        let abstract_package = &facts.abstract_model_selection().identity;
        for (index, node) in clauses.iter().enumerate() {
            let over_abstract = matches!(
                &node.clause().over().1,
                ValueType::Reference(object) if object.original().package() == abstract_package
            );
            if !over_abstract {
                return Err(RunCause::TransferSelection {
                    stage: "select",
                    member: format!("/refinement_transfer/clauses/{index}"),
                    cause: "invalid-value",
                    code: fsl_foundation::Code::InvalidRuntimeInput,
                    message: format!(
                        "clause {} is not over the abstract model {abstract_package}",
                        node.clause().name()
                    ),
                    details: Map::new(),
                });
            }
        }
        Ok(Selected {
            refinement,
            facts,
            clauses,
        })
    }

    /// The observations' provisioned documents and both subjects.
    fn subjects(&self) -> Result<Subjects> {
        let member = self.member;
        let mut documents = DocumentProvision::new();
        let mut refs = BTreeMap::new();
        let mut by_file = BTreeMap::<&String, DocumentRef>::new();
        for (key, file) in &member.observations {
            let reference = match by_file.get(file) {
                Some(reference) => reference.clone(),
                None => {
                    let bytes = self.observation_bytes.get(file).ok_or_else(|| {
                        invalid(
                            "/refinement_transfer/observations",
                            "missing observation bytes",
                        )
                    })?;
                    let reference = document_reference(bytes).ok_or_else(|| {
                        invalid(
                            format!("/refinement_transfer/observations/{key}"),
                            "the observation has no document identity",
                        )
                    })?;
                    if documents.insert(reference.clone(), bytes.clone()).is_some() {
                        return Err(invalid(
                            format!("/refinement_transfer/observations/{key}"),
                            "the observation identity is provisioned more than once",
                        ));
                    }
                    by_file.insert(file, reference.clone());
                    reference
                }
            };
            refs.insert(
                key.clone(),
                DocumentSelection {
                    authority: reference.authority,
                    identity: reference.identity,
                },
            );
        }
        let abstract_subject = subject(&member.abstract_subject.initial, &refs, "abstract")?;
        let concrete = subject(&member.concrete.initial, &refs, "concrete")?;
        for subject in [&abstract_subject, &concrete] {
            subject
                .check_universes(&documents)
                .map_err(RunCause::AnalyzeUniverse)?;
        }
        Ok(Subjects {
            documents,
            abstract_subject,
            concrete,
        })
    }

    /// The published analysis limits under the run's effective limits.
    #[implements("FR-255-AC-32")]
    fn analyze_limits(&self) -> AnalyzeLimits {
        AnalyzeLimits {
            observation: self.limits.observation,
            normalization: self.limits.spine.model,
            accounting: self.limits.accounting.0,
            emit: self
                .limits
                .spine
                .package
                .emit()
                .with_read(self.limits.spine.imports),
            read: self.limits.spine.imports,
            ..AnalyzeLimits::published(DeadlineSupply::Unbounded)
        }
    }

    /// FR-1031's `initial` row: FR-106 admits each initial snapshot of each
    /// subject for its model before any premise or transfer settles.
    #[implements("FR-480-AC-2")]
    fn admit_snapshots(&self, facts: &RefinementFacts, subjects: &Subjects) -> Result<()> {
        let package = self.checked.package();
        let published = self.analyze_limits();
        for (side, subject, model) in [
            (
                "abstract",
                &subjects.abstract_subject,
                &facts.abstract_model_selection().identity,
            ),
            (
                "concrete",
                &subjects.concrete,
                &facts.concrete_model_selection().identity,
            ),
        ] {
            let binding = subject
                .binding_with_source_packages(
                    self.packages,
                    &subjects.documents,
                    package.checker_record().source_packages(),
                )
                .map_err(|ambiguity| {
                    let record = ambiguity.admission_record();
                    RunCause::TransferSelection {
                        stage: "admit",
                        member: format!("/refinement_transfer/{side}/initial"),
                        cause: record.catalog.cause(),
                        code: Code::AmbiguousDeclaration,
                        message: ambiguity.to_string(),
                        details: record
                            .fields
                            .into_iter()
                            .map(|(name, value)| (name.to_owned(), json!(value)))
                            .collect(),
                    }
                })?;
            for (index, initial) in binding.initial.iter().enumerate() {
                let request = fsl_eval::simulation::model::ModelSimulationRequest {
                    input: fsl_eval::simulation::model::ModelCheckInput::source(package),
                    packages: self.packages,
                    normalization: published.normalization,
                    snapshots: &subjects.documents,
                    initial: vec![initial.clone()],
                    universes: binding.universes.clone(),
                    observation: published.observation,
                    expansion: published.expansion,
                    meter: published.accounting,
                    emit: published.emit,
                };
                // Admitted over the subject's own model, so a snapshot of another
                // selected model is refused here and not read as a premise.
                match fsl_eval::simulation::model::ModelSystem::over_model(request, model) {
                    Ok(_) => {}
                    Err(
                        AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record),
                    ) => {
                        let code = Code::from_code(record.catalog.code())
                            .unwrap_or(Code::InvalidRuntimeInput);
                        return Err(RunCause::TransferSelection {
                            stage: "admit",
                            member: format!("/refinement_transfer/{side}/initial/{index}"),
                            cause: record.catalog.cause(),
                            code,
                            message: format!(
                                "snapshot admission refused: {}/{}",
                                record.catalog.code(),
                                record.catalog.cause()
                            ),
                            details: Map::new(),
                        });
                    }
                    Err(AdmissionFailure::Fault(_)) => return Err(RunCause::AnalyzeFault),
                }
            }
        }
        Ok(())
    }

    /// The FR-144 refinement item, over the concrete subject, with the
    /// abstract subject's initial states.
    fn refinement_selection(
        &self,
        refinement: &CheckedRefinement,
        facts: &RefinementFacts,
        subjects: &Subjects,
    ) -> Result<Vec<ItemSelection>> {
        selections(json!([{
            "claim": refinement.name(),
            "kind": "refinement",
            "temporal": {
                "item_kind": "refinement",
                "subject": subject_wire(&subjects.concrete),
                "abstract_subject": {
                    "identity": facts.abstract_model_selection().identity,
                    "initial_states": subjects
                        .abstract_subject
                        .initial_states
                        .iter()
                        .map(selection_wire)
                        .collect::<Vec<_>>(),
                },
            },
        }]))
    }

    /// One abstract claim item per clause, over the abstract subject; a
    /// liveness clause is checked over its stutter closure (FR-529).
    fn claim_selections(
        &self,
        selected: &Selected<'_>,
        subjects: &Subjects,
    ) -> Result<Vec<ItemSelection>> {
        let items = selected
            .clauses
            .iter()
            .map(|node| {
                let mut temporal = json!({"subject": subject_wire(&subjects.abstract_subject)});
                if matches!(node.clause().property_form(), Some(PropertyForm::Liveness)) {
                    temporal["stutter_closure"] = json!(true);
                }
                json!({
                    "claim": node.clause().name(),
                    "kind": "temporal-satisfaction",
                    "temporal": temporal,
                })
            })
            .collect();
        selections(Value::Array(items))
    }

    /// `resolved`'s slot identity and request item wire over `subject`.
    fn premise(&self, resolved: ResolvedItem, subject: &SubjectSelection) -> Result<Premise> {
        let ResolvedItem::Claim(claim) = &resolved else {
            return Err(RunCause::AnalyzeFault);
        };
        let wire = claim
            .item
            .request_item_wire(subject)
            .map_err(|_| RunCause::AnalyzeFault)?;
        let item = read_premise_item(&wire).map_err(|_| RunCause::AnalyzeFault)?;
        let identity = item.key.to_wire().map_err(|_| RunCause::AnalyzeFault)?;
        Ok(Premise {
            resolved,
            key: item.key,
            identity,
            wire,
        })
    }

    /// The item records `items` settle to, in order.
    #[implements("FR-531-AC-69")]
    fn analyze(
        &self,
        package: &fsl_package::CheckedPackage,
        binding: fsl_analyze::analyze::SubjectBinding<'_>,
        items: Vec<ResolvedItem>,
        limits: AnalyzeLimits,
    ) -> Result<Vec<Value>> {
        let mut provision = SourceProvision::default();
        for source in std::iter::once(self.checked.source()).chain(self.checked.libraries()) {
            provision.insert(source.reference(), source.text().as_bytes().to_vec());
        }
        let analyzed = analyze_document(
            AnalyzeRun {
                source_observation: None,
                selections: &[],
                package,
                binding,
                provision,
                items,
                engines: self.settle.engines,
                limits,
                certification: super::analyze::certification_for_profile(
                    self.certification_override,
                    package.checker_record().assurance_profile_selected(),
                ),
                invocation: None,
            },
            self.settle.negotiate,
            self.settle.cancel,
        )
        .map_err(super::analyze::analyze_document_cause)?;
        analyzed
            .0
            .get("items")
            .and_then(Value::as_array)
            .cloned()
            .ok_or(RunCause::AnalyzeFault)
    }
}

fn clone_claim(item: &ResolvedItem) -> Result<ResolvedItem> {
    match item {
        ResolvedItem::Claim(claim) => Ok(ResolvedItem::Claim(Box::new((**claim).clone()))),
        _ => Err(RunCause::AnalyzeFault),
    }
}

fn selections(items: Value) -> Result<Vec<ItemSelection>> {
    serde_json::from_value(items).map_err(|error| invalid("refinement_transfer", error.to_string()))
}

fn subject(
    initial: &[String],
    references: &std::collections::BTreeMap<String, DocumentSelection>,
    side: &str,
) -> Result<fsl_analyze::analyze::document::SubjectSelection> {
    let initial_states = initial
        .iter()
        .enumerate()
        .map(|(index, key)| {
            references.get(key).cloned().ok_or_else(|| {
                invalid(
                    format!("/refinement_transfer/{side}/initial/{index}"),
                    "initial snapshot key is absent from observations",
                )
            })
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(fsl_analyze::analyze::document::SubjectSelection {
        universes: initial_states.clone(),
        initial_states,
        proof_bounds: Vec::new(),
        protocol: None,
        memory: Vec::new(),
    })
}

fn subject_wire(subject: &fsl_analyze::analyze::document::SubjectSelection) -> Value {
    json!({
        "initial_states": subject.initial_states.iter().map(selection_wire).collect::<Vec<_>>(),
        "universes": subject.universes.iter().map(selection_wire).collect::<Vec<_>>(),
        "proof_bounds": subject.proof_bounds,
    })
}

fn selection_wire(selection: &DocumentSelection) -> Value {
    json!({
        "authority": selection.authority,
        "identity": selection.identity,
    })
}

fn require_selected_model(
    graph: &fsl_semantics::check::SourceCheckedGraph,
    model: &str,
    side: &str,
) -> Result<()> {
    if graph.checked().model_package_identity(model).is_none() {
        return Err(missing_name(
            &format!("/refinement_transfer/{side}/model"),
            model,
        ));
    }
    Ok(())
}

fn step_for_step_fact(
    refinement: &CheckedRefinement,
    facts: &RefinementFacts,
    dense: bool,
) -> StepForStep {
    step_for_step_value(is_step_for_step(refinement, dense), dense, || {
        let (index, row) = refinement.steps().iter().enumerate().find(|(_, row)| {
            !matches!(row.class(), CheckedStepClass::Operation(_))
                || !matches!(row.target(), CheckedStepTarget::Abstract { .. })
        })?;
        let operation = facts
            .step(index)
            .and_then(|step| step.concrete_operation())
            .map(|(ty, name)| {
                let node = ty.original().node();
                format!(
                    "{}::{}::{name}",
                    refinement.concrete_model(),
                    node.rsplit('/').next().unwrap_or(node)
                )
            });
        let arm = match row.target() {
            CheckedStepTarget::Stutter => StepArm::Stutter,
            CheckedStepTarget::Any => StepArm::Any,
            CheckedStepTarget::Node { .. } => StepArm::Node,
            CheckedStepTarget::Abstract { .. } => StepArm::Abstract,
        };
        Some(StepRow { operation, arm })
    })
}

/// FSpec FR-820's `step_for_step` fact: `holds`, and when it does not, the
/// dense `time` reason before any row is read, else the first offending
/// `row`.
fn step_for_step_value(
    holds: bool,
    dense: bool,
    row: impl FnOnce() -> Option<StepRow>,
) -> StepForStep {
    if holds {
        return StepForStep::Holds;
    }
    if dense {
        return StepForStep::Dense;
    }
    match row() {
        Some(row) => StepForStep::Row(row),
        None => StepForStep::Unexplained,
    }
}

/// FR-1030-AC-1: the exit code of a transfer run is 0 when every clause's
/// transfer settled `proved`, and 22 otherwise.
#[implements("FR-1030-AC-1")]
fn transfer_exit_code(mut values: impl Iterator<Item = PlannerValue>) -> u8 {
    if values.all(|value| value == PlannerValue::Proved) {
        0
    } else {
        22
    }
}

/// FSpec FR-380 "Fairness implication": the refinement's abstract fairness
/// supplies a constraint on the same operation that implies `needed`.
fn fairness_implies(facts: &RefinementFacts, needed: &FairnessConstraint) -> bool {
    facts.abstract_operation_fairness().any(|supplied| {
        supplied.operation() == needed.operation()
            && strength_implies(
                (supplied.kind(), supplied.granularity()),
                (needed.kind(), needed.granularity()),
            )
    })
}

/// The slot value an analyze item `record` settled: its result label, and
/// for `proved` its certification.
fn analyze_record(value: &Value) -> Result<TransferPremiseValue> {
    let label: ItemLabel = value
        .pointer("/record/result")
        .cloned()
        .and_then(|result| serde_json::from_value(result).ok())
        .ok_or(RunCause::AnalyzeFault)?;
    if label != ItemLabel::Proved {
        return Ok(TransferPremiseValue::Other(label));
    }
    let certification = value
        .pointer("/record/certification")
        .cloned()
        .and_then(|certification| serde_json::from_value(certification).ok())
        .unwrap_or(Certification::Uncertified);
    Ok(TransferPremiseValue::Proved(certification))
}

/// A supplied premise, admitted: its slot value and whether its item was
/// checked over the stutter closure, which FSpec FR-820 reads from the
/// supplied result.
struct Supplied {
    value: TransferPremiseValue,
    stutter_closure: bool,
}

/// Admit the supplied premise result `value` for `expected`'s slot under
/// FSpec FR-820 "Admission": its item is the slot's, over the slot's subject.
/// The slot key does not fix `stutter_closure`, which the planner reads from
/// the result.
fn supplied_premise(value: &Value, expected: &Premise, pointer: &str) -> Result<Supplied> {
    let refused = |member: String, message: &str| {
        admission(member, "invalid_runtime_input", "invalid-value", message)
    };
    let request = value.get("request").ok_or_else(|| {
        refused(
            pointer.to_owned(),
            "premise result is missing its request item",
        )
    })?;
    let item = read_premise_item(request).map_err(|fault| {
        admission(
            format!("{pointer}/request{}", fault.pointer),
            fault.cause.code(),
            fault.cause.as_str(),
            &fault.to_string(),
        )
    })?;
    let stutter_closure = item
        .key
        .temporal
        .as_ref()
        .is_some_and(|temporal| temporal.stutter_closure);
    let slot_key = |mut key: ItemKey| {
        if let Some(temporal) = key.temporal.as_mut() {
            temporal.stutter_closure = false;
        }
        key
    };
    if slot_key(item.key) != slot_key(expected.key.clone()) {
        return Err(refused(
            pointer.to_owned(),
            "premise item identity does not match its slot",
        ));
    }
    if request.pointer("/temporal/subject") != expected.wire.pointer("/temporal/subject") {
        return Err(refused(
            pointer.to_owned(),
            "premise item subject does not match the selected subject",
        ));
    }
    let result = value.get("result").ok_or_else(|| {
        refused(
            pointer.to_owned(),
            "premise result is missing its result entry",
        )
    })?;
    let entry = read_result_entry(result, 0, EntryOrigin::FirstParty)
        .map_err(|fault| {
            admission(
                format!("{pointer}/result{}", fault.pointer),
                fault.cause.code(),
                fault.cause.as_str(),
                &fault.to_string(),
            )
        })?
        .read_from_bytes();
    Ok(Supplied {
        value: TransferPremiseValue::of(entry.record.value()),
        stutter_closure,
    })
}

fn invalid(member: impl Into<String>, reason: impl Into<String>) -> RunCause {
    RunCause::ClauseRequest {
        member: member.into(),
        reason: reason.into(),
    }
}

/// An `admit`-stage refusal at `member` with FR-272's or FR-106's `code`.
fn admission(member: String, code: &str, cause: &'static str, message: &str) -> RunCause {
    RunCause::TransferSelection {
        stage: "admit",
        member,
        cause,
        code: Code::from_code(code).unwrap_or(Code::InvalidRuntimeInput),
        message: message.to_owned(),
        details: Map::new(),
    }
}

/// The kind of declaration `name` names in `graph` when it is no temporal
/// clause, for FR-1031's family refusal.
fn declaration_kind(graph: &SourceCheckedGraph, name: &str) -> Option<&'static str> {
    if graph.checked().state_clause(name).is_some() {
        Some("state clause")
    } else if graph.checked().protocol(name).is_some() {
        Some("protocol clause")
    } else if graph
        .checked()
        .hyper_clauses()
        .iter()
        .any(|clause| clause.name() == name)
        || graph
            .finite_hyper_clauses()
            .iter()
            .any(|clause| clause.name() == name)
    {
        Some("hyper clause")
    } else {
        graph
            .checked()
            .temporal_clauses()
            .iter()
            .any(|node| node.clause().name() == name)
            .then_some("temporal clause")
    }
}

fn missing_name(member: &str, name: &str) -> RunCause {
    RunCause::TransferSelection {
        stage: "select",
        member: member.to_owned(),
        cause: "missing-name",
        code: Code::MissingDeclaration,
        message: format!("no declaration named {name}"),
        details: Map::new(),
    }
}

fn model_mismatch(member: &str, declared: &str, given: &str) -> RunCause {
    RunCause::TransferSelection {
        stage: "select",
        member: member.to_owned(),
        cause: "invalid-value",
        code: Code::InvalidRuntimeInput,
        message: format!("selected model is {given}, but refinement declares {declared}"),
        details: Map::from_iter([
            ("declared".to_owned(), json!(declared)),
            ("given".to_owned(), json!(given)),
        ]),
    }
}

fn type_mismatch(member: &str, kind: &str, profile: Option<&str>) -> RunCause {
    let message = match profile {
        Some(profile) => format!("{kind} with profile {profile} is not an infinite-trace clause"),
        None => format!("{kind} is not an infinite-trace temporal clause"),
    };
    RunCause::TransferSelection {
        stage: "select",
        member: member.to_owned(),
        cause: "type-mismatch",
        code: Code::IllTyped,
        message,
        details: Map::new(),
    }
}

#[cfg(test)]
mod tests {
    use fsl_replay::planner::{PlannerValue, StepArm, StepForStep, StepRow};
    use ix_trace_rs::trace;

    use super::{step_for_step_value, transfer_exit_code};

    /// FSpec FR-820-AC-2: a dense concrete subject is not step-for-step
    /// before any row is read, so the command writes the `time` reason and
    /// never consults the step rows.
    #[trace("FSpec-TC-2000", "FSpec-FR-820-AC-2")]
    #[test]
    fn a_dense_subject_writes_the_time_reason_before_any_row() {
        let fact = step_for_step_value(false, true, || panic!("no row is read"));
        assert_eq!(fact, StepForStep::Dense);
    }

    /// FSpec FR-820-AC-2: a decided fact names the row only when it fails.
    #[trace("FSpec-TC-2000", "FSpec-FR-820-AC-2")]
    #[test]
    fn a_step_for_step_fact_names_the_offending_row_only_when_it_fails() {
        let row = StepRow {
            operation: Some("Third::Counter::inc".to_owned()),
            arm: StepArm::Any,
        };
        assert_eq!(
            step_for_step_value(true, false, || panic!("no row is read")),
            StepForStep::Holds
        );
        assert_eq!(
            step_for_step_value(false, false, || Some(row.clone())),
            StepForStep::Row(row)
        );
        assert_eq!(
            step_for_step_value(false, false, || None),
            StepForStep::Unexplained
        );
    }

    /// FR-1030-AC-1: the run exits 0 only when every transfer is proved; an
    /// inconclusive or incomplete transfer exits 22.
    #[trace("TC-2920", "FR-1030-AC-1")]
    #[test]
    fn the_transfer_exit_code_is_zero_only_when_every_transfer_is_proved() {
        let proved = [PlannerValue::Proved, PlannerValue::Proved];
        assert_eq!(transfer_exit_code(proved.into_iter()), 0);
        let inconclusive = [PlannerValue::Proved, PlannerValue::Inconclusive];
        assert_eq!(transfer_exit_code(inconclusive.into_iter()), 22);
        let incomplete = [PlannerValue::Incomplete, PlannerValue::Proved];
        assert_eq!(transfer_exit_code(incomplete.into_iter()), 22);
    }
}
