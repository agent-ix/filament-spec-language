// SPDX-License-Identifier: AGPL-3.0-or-later
//! The Functions stage of the checking pass: every function body, typed
//! through the checked-family contract, and the enum type nodes.

use super::super::*;
use super::environment::{Declarations, Environment, FunctionInputs, Remaining};
use super::{Budget, CheckRun};
use filament_exact::NodeKey;

/// What the function bodies typed to.
pub(in crate::check) struct Functions {
    /// Each function that typed, in declaration order.
    pub(in crate::check) drafts: Vec<(
        Signature,
        family::CheckedDeclarationBody,
        fsl_forms::DeclarationKind,
    )>,
    /// Each function's name and keyword.
    pub(in crate::check) function_kinds: Vec<(String, fsl_forms::DeclarationKind)>,
    /// By function index, the mode its body is checked under.
    pub(in crate::check) function_check_modes: BTreeMap<usize, CheckMode>,
    /// The function bodies a hybrid term's calls are validated against;
    /// empty in a unit with no hybrid declaration or claim.
    pub(in crate::check) hybrid_bodies: Vec<fsl_forms::Expression>,
    /// The enum type nodes, unordered.
    pub(in crate::check) type_nodes: Vec<(NodeKey, CheckedTypeNode)>,
    /// The claims of the functions that typed.
    pub(in crate::check) claims: Vec<claims::ValueClaim>,
}

/// The [`Functions`] the graph publishes, without the value claims the Records
/// stage consumes or what only the earlier stages read.
pub(in crate::check) struct PublishedFunctions {
    pub(in crate::check) drafts: Vec<(
        Signature,
        family::CheckedDeclarationBody,
        fsl_forms::DeclarationKind,
    )>,
    pub(in crate::check) function_check_modes: BTreeMap<usize, CheckMode>,
    pub(in crate::check) type_nodes: Vec<(NodeKey, CheckedTypeNode)>,
}

impl Functions {
    pub(in crate::check) fn split_claims(self) -> (Vec<claims::ValueClaim>, PublishedFunctions) {
        let Functions {
            drafts,
            function_kinds: _,
            function_check_modes,
            hybrid_bodies: _,
            type_nodes,
            claims,
        } = self;
        let published = PublishedFunctions {
            drafts,
            function_check_modes,
            type_nodes,
        };
        (claims, published)
    }
}

/// Type every function of `inputs` against `environment`, sealing the unions
/// of its scope first, and open the [`Budget`] on the admission context.
///
/// # Errors
///
/// The refusals of union sealing; else the refusals up to the first function
/// that reaches a limit, is cancelled or faults; else every refused function,
/// followed by what the refinements refuse without their protocol clauses.
#[implements("FR-391-AC-8")]
pub(in crate::check) fn check(
    inputs: FunctionInputs,
    remaining: &Remaining,
    environment: &mut Environment,
    run: &CheckRun<'_>,
) -> Result<(Functions, Budget), Vec<SemanticCheckRefusal>> {
    let FunctionInputs {
        functions,
        function_modes,
        function_selections,
        exec,
    } = inputs;
    let unit = &remaining.declarations;
    let mut refusals = Vec::new();
    // ADR-012 §13.5, ADR-011 E7: every admitted declaration's claims, keyed
    // by occurrence once lowering has recorded every occurrence.
    let mut claims: Vec<claims::ValueClaim> = Vec::new();
    let type_nodes =
        enum_type_nodes(&environment.scope, exec.bounds(), exec.storage()).map_err(|stop| {
            vec![crate::check::stage_exec::stop_refusal(
                &root(Origin::Expression),
                &stop,
            )]
        })?;
    // NFR-011: `node_count` is the ceiling claim classification walks under.
    // The work budget has no field here; the budget's context holds it.
    let contract_limits = crate::family::FamilyContractStageLimits {
        input_bytes: run.limits.input_bytes(),
        node_count: run.limits.nodes(),
    };
    seal_unions(environment, run)?;
    // `nodes_used` runs across every declaration against the package-wide
    // `nodes` bound. The synthesis claim bodies are checked first and count
    // against it too (FR-255-AC-54).
    let mut budget = Budget {
        contract_exec: exec,
        contract_limits,
        contract_diagnostics: crate::family::DiagnosticSink::default(),
        contract_scopes: crate::family::ScopeStack::default(),
        nodes_used: seed_nodes_used(environment.synthesis_nodes),
    };
    // FR-218 "Requirements": each function's name and keyword, which a
    // `requires temporal` name that resolves to it names.
    let function_kinds: Vec<_> = functions
        .iter()
        .map(|function| (function.name.clone(), function.kind()))
        .collect();
    if let Some(query) = &environment.scope.authoring {
        query.with_state(|state| {
            for (index, (_, kind)) in function_kinds.iter().enumerate() {
                if !state.charge(1, 0) {
                    break;
                }
                if *kind == fsl_forms::DeclarationKind::Predicate {
                    if !state.charge(0, std::mem::size_of::<usize>()) {
                        break;
                    }
                    state.predicates.insert(index);
                }
            }
        });
    }
    // FR-447: the bodies a hybrid term's calls are validated against,
    // kept before the function loop consumes the declarations.
    let hybrid_bodies: Vec<fsl_forms::Expression> =
        if unit.hybrids.is_empty() && unit.hybrid_claims.is_empty() {
            Vec::new()
        } else {
            functions
                .iter()
                .map(|function| function.body.clone())
                .collect()
        };
    // FR-952: a declared clause function is checked under `Linked`
    // whatever the requested mode; a function body, an operation `body`
    // clause function included, under the requested mode.
    let function_check_modes: BTreeMap<usize, CheckMode> = (0..functions.len())
        .map(|index| {
            let declared_clause = environment
                .model_clauses
                .get(&index)
                .is_some_and(|clause| clause.kind != fsl_forms::DeclaredClauseKind::Body);
            (
                index,
                if declared_clause {
                    CheckMode::Linked
                } else {
                    function_modes
                        .get(&functions[index].name)
                        .copied()
                        .unwrap_or(run.mode)
                },
            )
        })
        .collect();
    let Environment {
        scope,
        signatures,
        models,
        dispatch_tables,
        model_function_bodies,
        ..
    } = &*environment;
    let mut drafts = Vec::with_capacity(functions.len());
    // Each declaration's identity and typing verdict come from one call into
    // the checked-family contract's `check`.
    for (index, function) in functions.into_iter().enumerate() {
        // FR-092 "Function nodes": the kind travels with the draft to
        // lowering, which keys a predicate's node `predicate`.
        let kind = function.kind();
        let location = body_location(index, &function.name);
        let measure_location = root(Origin::Measure {
            function: function.name.clone(),
            index,
        });
        let declarations = family::ValueDeclarations {
            scope,
            signatures,
            own_signature: &signatures.as_slice()[index],
            dispatch_tables,
            checking_limits: run.limits,
            complete_value: function_selections
                .get(&index)
                .is_some_and(state_clause::is_complete_value),
            mode: function_check_modes
                .get(&index)
                .copied()
                .unwrap_or(run.mode),
            // FR-391-AC-8: only a model clause's own body is a population
            // position; a declared function reached from one names a
            // population through a `Population<T>[N]` parameter, so no
            // named scope is ambient in it.
            model_scope: environment.model_clauses.contains_key(&index).then(|| {
                check::NamedScope::of(
                    models,
                    scope,
                    unit.function_sources.get(&index).and_then(Option::as_ref),
                )
            }),
            // A model operation in the body selects the model family's
            // typing for that body, whether the function's declared
            // profile is value-complete or model-complete.
            derived_model_family: model_function_bodies.get(index).copied().unwrap_or(false),
            location: &location,
            measure_location: &measure_location,
            nodes_used: budget.nodes_used,
            source_owner: unit.function_sources.get(&index).cloned().flatten(),
            regions: Some(&remaining.regions),
            cancel: Some(&run.cancel),
        };
        let mut contract_cx = crate::family::CheckContext::new(
            &declarations,
            budget.contract_limits,
            &mut budget.contract_exec,
            &mut budget.contract_diagnostics,
            &mut budget.contract_scopes,
        );
        match family::ValueFunctionFamily::check(&function, &mut contract_cx) {
            Ok(staged) => {
                let checked = staged.into_value();
                budget.nodes_used = checked.body.nodes_used;
                let exact = crate::check::exact_ops::Exact::new(
                    contract_cx.exec.bounds(),
                    contract_cx.exec.storage(),
                );
                if let Some(refusal) = layer::typed_equalities(
                    &checked.body.body,
                    function_selections.get(&index),
                    scope.types(),
                    function.spans().map(|spans| &spans.body),
                    exact,
                )
                .or_else(|| {
                    layer::typed_equalities(
                        checked.body.measure.as_ref()?,
                        function_selections.get(&index),
                        scope.types(),
                        function.spans().and_then(|spans| spans.measure.as_ref()),
                        exact,
                    )
                }) {
                    refusals.push(refusal);
                    continue;
                }
                // ADR-012 §13.5: read this declaration's claims before
                // `checked` is unpacked below.
                claims.extend(
                    family::ValueFunctionFamily::requirements(&checked)
                        .into_iter()
                        .map(|claim| claim.owned_by(&function.name)),
                );
                let signature = match signatures.as_slice()[index].checked_copy(
                    budget.contract_exec.bounds(),
                    budget.contract_exec.storage(),
                ) {
                    Ok(signature) => signature,
                    Err(stop) => {
                        refusals.push(crate::check::stage_exec::stop_refusal(&location, &stop));
                        return Err(refusals);
                    }
                };
                drafts.push((signature, checked.body, kind));
            }
            // NFR-011: a reached stage limit stops checking.
            Err(StageFailure::Limit(limit)) => {
                refusals.push(SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(limit_cause(&limit)),
                });
                return Err(refusals);
            }
            Err(StageFailure::LimitWithPayload(limit, _)) => {
                refusals.push(SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(limit_cause(&limit)),
                });
                return Err(refusals);
            }
            Err(StageFailure::Cancelled(_)) => return Err(refusals),
            Err(StageFailure::Stopped(stop)) => {
                refusals.push(SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::Stopped(stop)),
                });
                return Err(refusals);
            }
            Err(StageFailure::Fault(fault)) => {
                refusals.push(SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                        fault,
                    )))),
                });
                return Err(refusals);
            }
            Err(StageFailure::Refused(refusal)) => {
                let exhausted = matches!(refusal.cause.as_ref(), CheckCause::ResourceExhausted(_));
                refusals.push(refusal);
                if exhausted {
                    return Err(refusals);
                }
            }
            Err(StageFailure::RefusedWithPayload(refusal, _)) => {
                let exhausted = matches!(refusal.cause.as_ref(), CheckCause::ResourceExhausted(_));
                refusals.push(*refusal);
                if exhausted {
                    return Err(refusals);
                }
            }
        }
    }
    if !refusals.is_empty() {
        refinement_refusals(unit, environment, &mut budget, run, &mut refusals);
        return Err(refusals);
    }
    let functions = Functions {
        drafts,
        function_kinds,
        function_check_modes,
        hybrid_bodies,
        type_nodes,
        claims,
    };
    Ok((functions, budget))
}

/// ADR-013 O-14/C-26: the `Sum` type node of every admitted enum
/// declaration, identified by the declaration's key. They are unordered;
/// assembly ranks them, so no insertion compares node keys.
fn enum_type_nodes(
    scope: &Scope,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Vec<(NodeKey, CheckedTypeNode)>, filament_exact::Stop> {
    let mut type_nodes = Vec::new();
    for enum_binding in scope.enums() {
        let node = enum_binding.declaration.key();
        // Every case name here was already validated as
        // `^[A-Za-z_][A-Za-z0-9_]*$` and checked distinct from its
        // siblings when this `EnumBinding`'s own `AdmittedEnumDeclaration`/
        // `EnumMemberPreimage` were admitted (`value/enumeration.rs`'s
        // `EnumDeclarationPreimage::from_json`/`AdmittedEnumDeclaration::
        // admit_member`) -- an `EnumBinding` reaching `check` at all
        // already carries that guarantee, so re-deriving an
        // `Identifier` here stops only on the bounds, never on the name.
        let variants: Vec<filament_checked::model::type_node::SumVariant> = enum_binding
            .members
            .iter()
            .map(|member| {
                Identifier::construct(member.case().to_owned(), bounds, storage)
                    .map(identity::sum_variant)
            })
            .collect::<Result<_, _>>()?;
        let variants = identity::admit_sum_variants(
            variants,
            enum_binding.declaration.declaration().is_ordered(),
        )
        .expect(
            "an EnumBinding's own AdmittedEnumDeclaration admission already refuses two \
                 members sharing one declared case name, and already refuses an \
                 unordered declaration whose members are not sorted by case, before \
                 this declaration ever reaches `check`",
        );
        type_nodes.push((
            node.clone(),
            filament_checked::construct::checked_type_node_sum(node, variants),
        ));
    }
    Ok(type_nodes)
}

/// FR-319: a body's equality over a union is typed against the sealed
/// declaration, so each union is sealed under the node id of its type
/// node before any body is typed. A union's type closure needs no
/// body: a throwaway lowering over the declarations keys it. The
/// Lowering stage keys the same content, so it reaches the same ids.
fn seal_unions(
    environment: &mut Environment,
    run: &CheckRun<'_>,
) -> Result<(), Vec<SemanticCheckRefusal>> {
    let mut sealing_exec = run.stage_exec();
    let units = environment
        .scope
        .types()
        .units()
        .checked_copy(sealing_exec.bounds(), sealing_exec.storage())
        .map_err(|stop| {
            vec![crate::check::stage_exec::stop_refusal(
                &root(Origin::Expression),
                &stop,
            )]
        })?;
    let mut sealing_occurrences = family::DeclarationOccurrences::default();
    let mut sealing = lowering::Lowering::new_with_source_owners(
        &environment.scope,
        &environment.owner,
        &environment.source_owners,
        &environment.models,
        &environment.dispatch_tables,
        units,
        environment.protocol_profile.as_ref(),
        0,
        &mut sealing_occurrences,
        &mut sealing_exec,
        &environment.package_name,
    );
    let mut sealed_refusals = Vec::new();
    for declaration in environment.scope.types().composites() {
        if matches!(
            declaration.shape(),
            filament_semantic_value::declaration::CompositeShape::Union(_)
        ) {
            if let Err(refusal) = sealing.composite_node(declaration.key()) {
                sealed_refusals.push(refusal);
            }
        }
    }
    let nodes = sealing
        .finish(&lowering::generated_location())
        .map_err(|refusal| vec![refusal])?
        .composites;
    if !sealed_refusals.is_empty() {
        return Err(sealed_refusals);
    }
    if let Err(refusal) = environment.scope.seal_unions(&nodes, &sealing_exec) {
        return Err(vec![refusal]);
    }
    if let Some(query) = &environment.scope.authoring {
        query.seal_unions(&nodes);
    }
    Ok(())
}

/// FR-136-AC-11: the function gate stops the unit before its
/// protocol clauses, but it does not suppress model-only
/// refinement refusals. Check every refinement in source order
/// without clause views; abstract protocol resolution and
/// protocol coverage remain deferred.
#[implements("FR-136-AC-11")]
fn refinement_refusals(
    unit: &Declarations,
    environment: &Environment,
    budget: &mut Budget,
    run: &CheckRun<'_>,
    refusals: &mut Vec<SemanticCheckRefusal>,
) {
    let declared_refinements: std::collections::BTreeSet<&str> = unit
        .refinements
        .iter()
        .map(|refinement| refinement.form.name.name.as_str())
        .collect();
    let internal_lists =
        refinement::ParsedLists::parse(unit.refinement_internals.as_ref(), &declared_refinements);
    for (owner, defect) in &internal_lists.defects {
        refusals.push(SemanticCheckRefusal {
            location: Location::root(Origin::Expression),
            cause: Box::new(CheckCause::Refinement(Edge::new(RefinementRefusal {
                refinement: owner.clone().unwrap_or_default(),
                span: fsl_foundation::Span { start: 0, end: 0 },
                cause: RefinementCause::InternalList(defect.clone()),
            }))),
        });
    }
    for refinement in &unit.refinements {
        let location = Location::root(Origin::Expression);
        let declarations = state_clause::ClauseDeclarations {
            unit: None,
            scope: &environment.scope,
            signatures: &environment.signatures,
            dispatch_tables: &environment.dispatch_tables,
            models: &environment.models,
            checking_limits: run.limits,
            location: &location,
            nodes_used: budget.nodes_used,
            cancel: Some(&run.cancel),
            staged: None,
            preconditions: &[],
        };
        let mut contract_cx = crate::family::CheckContext::new(
            &declarations,
            budget.contract_limits,
            &mut budget.contract_exec,
            &mut budget.contract_diagnostics,
            &mut budget.contract_scopes,
        )
        .with_source_owner(unit.source_owners.get(&refinement.form.name.name).cloned());
        let env = refinement::RefinementEnv {
            support: unit.refinement_support,
            lists: &internal_lists,
            protocols: &[],
            defer_abstract_protocol_resolution: true,
            clock_reading: &unit.clock_reading,
        };
        let (checked, used) = refinement::check_refinement(
            refinement,
            &unit.protocols,
            &declarations,
            &mut contract_cx,
            &env,
        );
        budget.nodes_used = used;
        let found = match checked {
            refinement::RefinementCheck::Checked(_) => Vec::new(),
            refinement::RefinementCheck::Protocol(pending) => pending.into_refusals(),
            refinement::RefinementCheck::Refused(found) => found,
        };
        let stop = run.cancel.tripped().is_some()
            || found.iter().any(|refusal| {
                matches!(refusal.cause.unwrapped(), CheckCause::ResourceExhausted(_))
            });
        refusals.extend(found);
        if stop {
            break;
        }
    }
}
