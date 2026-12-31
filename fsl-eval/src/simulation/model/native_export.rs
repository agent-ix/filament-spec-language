// SPDX-License-Identifier: AGPL-3.0-or-later
//! Current-main native checked-model lowering, ported from the pre-rebase exporter.
use super::native_ir::{
    NativeClause, NativeIrExportError, NativeIrNodeIdentity, NativeIrUnsupported,
    NativeObservation, NativeParameter, NativeSourceLocus, NativeStateLayout, NativeValueDomain,
};
use super::*;

pub(super) type ResultDomains = BTreeMap<DeclarationKey, NativeValueDomain>;

impl<'a> super::ModelSystem<'a> {
    fn fixed_specialization(&self) -> bool {
        self.single_initial_membership()
            && self.native_fixed_population_preflight()
            && self.applications.values().flatten().all(|application| {
                let effect = application.declaration.effect();
                effect.creates.is_empty()
                    && effect.deletes.is_empty()
                    && !effect.deletes_receiver
                    && effect.deletes_arguments.is_empty()
            })
    }

    pub(crate) fn native_state_clause<E>(
        &self,
        entry: &StateClauseEntry,
        fixed: bool,
        guards: &[NativeClause],
        layout: &NativeStateLayout,
        ctx: &EvalContext<'_>,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<NativeClause, NativeIrExportError<E>> {
        let declaration = self
            .model
            .type_key(entry.context.clone())
            .cloned()
            .ok_or(NativeIrExportError::UnrepresentableLayout)?;
        let observation = match entry.observation {
            Observation::Current => NativeObservation::Current,
            Observation::Pre => NativeObservation::Pre,
            Observation::Post => NativeObservation::Post,
        };
        let source = if let Some(owner) = self.original_package_owner {
            let clause = owner
                .package()
                .project_state_clause_with_types(
                    &entry.identity,
                    &entry.name,
                    self.types,
                    ctx.bounds(),
                    ctx.builder(),
                )
                .map_err(|failure| {
                    if let Some(stop) = crate::value::selection_stop(&failure) {
                        NativeIrExportError::Model(ExpansionFailure::from_stop(stop))
                    } else {
                        NativeIrExportError::Unsupported {
                            kind: NativeIrUnsupported::Expression,
                            locus: NativeSourceLocus {
                                declaration: declaration.clone(),
                                node: NativeIrNodeIdentity::Clause(entry.identity.clone()),
                                artifact_id: None,
                                coordinates: None,
                            },
                        }
                    }
                })?;
            native_ir::NativeClauseSource::Package(clause)
        } else {
            let checked = self
                .input
                .evaluator
                .state_clause(&entry.name)
                .filter(|clause| clause.identity() == &entry.identity)
                .ok_or_else(|| NativeIrExportError::Unsupported {
                    kind: NativeIrUnsupported::Expression,
                    locus: NativeSourceLocus {
                        declaration: declaration.clone(),
                        node: NativeIrNodeIdentity::Clause(entry.identity.clone()),
                        artifact_id: None,
                        coordinates: None,
                    },
                })?;
            native_ir::NativeClauseSource::Checked(checked.body())
        };
        let mut parameters = Vec::new();
        match &source {
            native_ir::NativeClauseSource::Checked(_) => {
                let checked = self
                    .input
                    .evaluator
                    .state_clause(&entry.name)
                    .filter(|clause| clause.identity() == &entry.identity)
                    .ok_or_else(|| NativeIrExportError::Unsupported {
                        kind: NativeIrUnsupported::Expression,
                        locus: NativeSourceLocus {
                            declaration: declaration.clone(),
                            node: NativeIrNodeIdentity::Declaration(declaration.clone()),
                            artifact_id: None,
                            coordinates: None,
                        },
                    })?;
                for (slot, (name, value_type)) in checked.parameters().iter().enumerate() {
                    meter().map_err(NativeIrExportError::Meter)?;
                    let slot = u32::try_from(slot)
                        .map_err(|_| NativeIrExportError::UnrepresentableLayout)?;
                    let domain = native_domain_at(
                        value_type,
                        layout,
                        ctx,
                        NativeSourceLocus {
                            declaration: declaration.clone(),
                            node: NativeIrNodeIdentity::Declaration(declaration.clone()),
                            artifact_id: None,
                            coordinates: None,
                        },
                        meter,
                    )?;
                    parameters.push(NativeParameter {
                        name: Some(name.clone()),
                        declaration: None,
                        slot,
                        domain,
                    });
                }
            }
            native_ir::NativeClauseSource::Package(clause) => {
                let mut declared_types = BTreeMap::<String, filament_exact::ValueType>::new();
                declared_types.insert(
                    "self".to_owned(),
                    filament_exact::ValueType::Reference(entry.context.clone()),
                );
                if let Some((declaring, operation)) = &entry.operation {
                    let lookup = self
                        .operations
                        .resolve(
                            self.types,
                            declaring.clone(),
                            operation,
                            ctx.bounds(),
                            ctx.builder(),
                        )
                        .map_err(|stop| {
                            NativeIrExportError::Model(ExpansionFailure::from_stop(stop))
                        })?;
                    let filament_checked::model::operation::OperationLookup::Declared {
                        operation: checked,
                        ..
                    } = lookup
                    else {
                        return Err(NativeIrExportError::Unsupported {
                            kind: NativeIrUnsupported::Operation,
                            locus: NativeSourceLocus {
                                declaration: declaration.clone(),
                                node: NativeIrNodeIdentity::Clause(entry.identity.clone()),
                                artifact_id: None,
                                coordinates: None,
                            },
                        });
                    };
                    if let Some(result) = checked.result() {
                        let copied =
                            result
                                .checked_copy(ctx.bounds(), ctx.builder())
                                .map_err(|stop| {
                                    NativeIrExportError::Model(ExpansionFailure::from_stop(stop))
                                })?;
                        declared_types.insert("result".to_owned(), copied);
                    }
                    for (name, value_type) in checked.parameters() {
                        meter().map_err(NativeIrExportError::Meter)?;
                        let copied = value_type
                            .checked_copy(ctx.bounds(), ctx.builder())
                            .map_err(|stop| {
                                NativeIrExportError::Model(ExpansionFailure::from_stop(stop))
                            })?;
                        declared_types.insert(name.clone(), copied);
                    }
                }
                for (name, slot) in clause.parameters() {
                    meter().map_err(NativeIrExportError::Meter)?;
                    let value_type = declared_types.get(name).ok_or_else(|| {
                        NativeIrExportError::Unsupported {
                            kind: NativeIrUnsupported::Operation,
                            locus: NativeSourceLocus {
                                declaration: declaration.clone(),
                                node: NativeIrNodeIdentity::Declaration(declaration.clone()),
                                artifact_id: None,
                                coordinates: None,
                            },
                        }
                    })?;
                    let slot = u32::try_from(*slot)
                        .map_err(|_| NativeIrExportError::UnrepresentableLayout)?;
                    let domain = native_domain_at(
                        value_type,
                        layout,
                        ctx,
                        NativeSourceLocus {
                            declaration: declaration.clone(),
                            node: NativeIrNodeIdentity::Declaration(declaration.clone()),
                            artifact_id: None,
                            coordinates: None,
                        },
                        meter,
                    )?;
                    parameters.push(NativeParameter {
                        name: Some(name.clone()),
                        declaration: None,
                        slot,
                        domain,
                    });
                }
            }
        }

        native_clause_body(
            source,
            self.input
                .source_package()
                .filter(|_| fixed)
                .map(|p| p.checked().as_ref()),
            (entry.name.clone(), entry.identity.clone(), declaration),
            parameters,
            observation,
            guards,
            layout,
            ctx,
            meter,
        )
    }

    /// Export a source Possible target using the same finite scalar lowering
    /// as the checked transition clauses. Its sole local is the over object.
    #[implements("FR-628-AC-6")]
    pub fn native_possible_target<E>(
        &self,
        claim: &filament_checked::model::state_graph::CheckedStateGraphClaim,
        layout: &NativeStateLayout,
        ctx: &EvalContext<'_>,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<Option<NativeClause>, NativeIrExportError<E>> {
        use filament_checked::model::state_graph::StateGraphFormView;

        let StateGraphFormView::Possible { target } = claim.form().view() else {
            return Ok(None);
        };
        let (Some(body), Some(occurrence), Some(over)) =
            (target.predicate_body(), claim.occurrence(), claim.over())
        else {
            return Ok(None);
        };
        let [(name, value_type)] = body.parameters() else {
            return Ok(None);
        };
        let Some(declaration) = self.model.type_key(over.object().clone()).cloned() else {
            return Ok(None);
        };
        let identity = occurrence.node().clone();
        let locus = NativeSourceLocus {
            declaration: declaration.clone(),
            node: NativeIrNodeIdentity::Clause(identity.clone()),
            artifact_id: None,
            coordinates: None,
        };
        let parameter = NativeParameter {
            name: Some(name.clone()),
            declaration: None,
            slot: 0,
            domain: native_domain_at(value_type, layout, ctx, locus, meter)?,
        };
        native_clause_body(
            native_ir::NativeClauseSource::Checked(body.body().body()),
            None,
            (claim.name().to_owned(), identity, declaration),
            vec![parameter],
            NativeObservation::Current,
            &[],
            layout,
            ctx,
            meter,
        )
        .map(Some)
    }
}

fn native_clause_body<E>(
    source: native_ir::NativeClauseSource<'_>,
    fixed: Option<&filament_checked::CheckedGraph>,
    (name, identity, declaration): (String, NodeKey, DeclarationKey),
    parameters: Vec<NativeParameter>,
    observation: NativeObservation,
    guards: &[NativeClause],
    layout: &NativeStateLayout,
    ctx: &EvalContext<'_>,
    meter: &mut impl FnMut() -> Result<(), E>,
) -> Result<NativeClause, NativeIrExportError<E>> {
    let mut field_index = |field: &filament_semantic_value::declaration::FieldRef| {
        layout
            .objects
            .iter()
            .flat_map(|object| &object.variants)
            .flat_map(|variant| &variant.fields)
            .find(|candidate| {
                candidate.owner.as_ref() == Some(&field.owner) && candidate.name == field.name
            })
            .map(|candidate| candidate.index)
    };
    let mut field_domain = |field: &filament_semantic_value::declaration::FieldRef,
                            meter: &mut dyn FnMut() -> Result<(), E>| {
        let Some(candidate) = layout
            .objects
            .iter()
            .flat_map(|object| &object.variants)
            .flat_map(|variant| &variant.fields)
            .find(|candidate| {
                candidate.owner.as_ref() == Some(&field.owner) && candidate.name == field.name
            })
        else {
            return Ok(None);
        };
        native_ir::clone_value_domain_metered(&candidate.domain, meter).map(Some)
    };
    let mut reference_index = |object_type: &EffectiveId, key: &[u8]| {
        let mut found = None;
        for (index, candidate) in layout.references.iter().enumerate() {
            if candidate.reference.object_type() == object_type
                && candidate.reference.object().as_str().as_bytes() == key
            {
                if found.is_some() {
                    return None;
                }
                found = u32::try_from(index).ok();
            }
        }
        found
    };
    let mut reference_value_index = |reference: &ObjectReference| {
        layout
            .references
            .iter()
            .position(|candidate| candidate.reference == *reference)
            .and_then(|index| u32::try_from(index).ok())
    };
    let value_domain = |value_type: &filament_exact::ValueType,
                        meter: &mut dyn FnMut() -> Result<(), E>| {
        native_ir::native_value_domain_metered(
            value_type,
            layout,
            &mut |integer| native_integer_bound(integer, ctx),
            meter,
        )
    };
    let mut integer_ordinal = |value: &Integer, lower: &Integer, upper: &Integer| {
        if value < lower || value > upper {
            return Ok(None);
        }
        let offset = integer_arithmetic(IntegerArithmetic::Subtract(value, lower), ctx)
            .map_err(|stop| NativeIrExportError::Model(ExpansionFailure::from_stop(stop)))?;
        Ok(offset.to_u64())
    };
    match source {
        native_ir::NativeClauseSource::Checked(body) => NativeClause::from_checked_body(
            body,
            fixed.map(|graph| (graph, layout)),
            name,
            identity,
            declaration,
            parameters,
            observation,
            guards,
            None,
            None,
            &mut field_index,
            &mut field_domain,
            &mut reference_index,
            &mut reference_value_index,
            value_domain,
            &mut |value| native_integer_bound(value, ctx),
            &mut integer_ordinal,
            meter,
        ),
        native_ir::NativeClauseSource::Package(clause) => NativeClause::from_projection(
            clause.projection(),
            name,
            identity,
            declaration,
            parameters,
            observation,
            guards,
            None,
            None,
            &mut field_index,
            &mut field_domain,
            &mut reference_index,
            &mut reference_value_index,
            value_domain,
            &mut |value| native_integer_bound(value, ctx),
            &mut integer_ordinal,
            meter,
        ),
    }
}

impl<'a> super::ModelSystem<'a> {
    /// Export one checked operation, its ordered clauses, and its complete
    /// finite-universe frame description for the native transition compiler.
    #[implements("FR-1070-AC-5")]
    fn native_operation<E>(
        &self,
        application: &Application<'a>,
        results: Option<&mut ResultDomains>,
        invariant_count: usize,
        layout: &NativeStateLayout,
        ctx: &EvalContext<'_>,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<native_ir::NativeOperation, NativeIrExportError<E>> {
        meter().map_err(NativeIrExportError::Meter)?;
        let locus = NativeSourceLocus {
            declaration: application.key.clone(),
            node: NativeIrNodeIdentity::Declaration(application.key.clone()),
            artifact_id: None,
            coordinates: None,
        };
        let fixed = results.is_some() && self.fixed_specialization();
        if let Some(result) = application.declaration.result() {
            let domains = results.ok_or_else(|| NativeIrExportError::Unsupported {
                kind: NativeIrUnsupported::OperationResult,
                locus: locus.clone(),
            })?;
            let domain = native_domain_at(result, layout, ctx, locus.clone(), meter)?;
            domains.insert(application.key.clone(), domain);
        }
        for position in 0..application.declaration.parameters().len() {
            meter().map_err(NativeIrExportError::Meter)?;
            if self
                .probabilistic
                .support(application.declaring.clone(), &application.name, position)
                .is_some()
            {
                return Err(NativeIrExportError::Unsupported {
                    kind: NativeIrUnsupported::ProbabilisticEffect,
                    locus,
                });
            }
        }
        let receiver_variant = self
            .model
            .type_key(application.declaring.clone())
            .cloned()
            .ok_or(NativeIrExportError::UnrepresentableLayout)?;
        meter().map_err(NativeIrExportError::Meter)?;
        let mut parameters = Vec::new();
        for (slot, (name, value_type)) in application.declaration.parameters().iter().enumerate() {
            meter().map_err(NativeIrExportError::Meter)?;
            // The fixed codebook contains references of the declared target
            // type. EN-1 also binds conforming subtypes, so refuse an
            // incomplete codebook before compiling the operation.
            let mut payload: &ValueType = value_type;
            while let ValueType::Option(option) = payload {
                payload = option.payload();
            }
            if let ValueType::Reference(target) = payload {
                for reference in &layout.references {
                    let actual = reference.reference.object_type();
                    meter().map_err(NativeIrExportError::Meter)?;
                    if actual != target
                        && self
                            .types
                            .conforms(actual, target, ctx.bounds(), ctx.builder())
                            .map_err(|stop| {
                                NativeIrExportError::Model(ExpansionFailure::from_stop(stop))
                            })?
                    {
                        let parameter = self
                            .model
                            .operation_by_key(&application.key)
                            .and_then(|operation| {
                                operation.parameters.iter().find(|parameter| {
                                    fsl_semantics::model::intake::member_identity_name(
                                        &application.key.node,
                                        &parameter.key.node,
                                    ) == Some(name.as_str())
                                })
                            })
                            .ok_or(NativeIrExportError::UnrepresentableLayout)?;
                        return Err(NativeIrExportError::Unsupported {
                            kind: NativeIrUnsupported::ValueShape,
                            locus: NativeSourceLocus {
                                node: NativeIrNodeIdentity::Declaration(parameter.key.clone()),
                                ..locus
                            },
                        });
                    }
                }
            }
            let slot =
                u32::try_from(slot).map_err(|_| NativeIrExportError::UnrepresentableLayout)?;
            let domain = native_domain_at(value_type, layout, ctx, locus.clone(), meter)?;
            parameters.push(NativeParameter {
                name: Some(name.clone()),
                declaration: None,
                slot,
                domain,
            });
        }

        let mut pre_entries = Vec::new();
        let mut post_entries = Vec::new();
        for entry in &self.input.state_clauses {
            meter().map_err(NativeIrExportError::Meter)?;
            if entry.operation.as_ref().is_some_and(|(declaring, name)| {
                declaring == &application.declaring && name == &application.name
            }) {
                match entry.observation {
                    Observation::Pre => pre_entries.push(entry),
                    Observation::Post => post_entries.push(entry),
                    Observation::Current => {
                        return Err(NativeIrExportError::Unsupported {
                            kind: NativeIrUnsupported::Operation,
                            locus: NativeSourceLocus {
                                declaration: application.key.clone(),
                                node: NativeIrNodeIdentity::Declaration(application.key.clone()),
                                artifact_id: None,
                                coordinates: None,
                            },
                        });
                    }
                }
            }
        }
        pre_entries.sort_by(|left, right| left.name.as_bytes().cmp(right.name.as_bytes()));
        post_entries.sort_by(|left, right| left.name.as_bytes().cmp(right.name.as_bytes()));
        let mut preconditions = Vec::new();
        for entry in pre_entries {
            meter().map_err(NativeIrExportError::Meter)?;
            preconditions.push(self.native_state_clause(entry, fixed, &[], layout, ctx, meter)?);
        }
        let mut postconditions = Vec::new();
        for entry in post_entries {
            meter().map_err(NativeIrExportError::Meter)?;
            postconditions.push(self.native_state_clause(
                entry,
                false,
                &preconditions,
                layout,
                ctx,
                meter,
            )?);
        }

        let frame = native_operation_frame(application, layout, meter)?;
        if frame.iter().any(|action| {
            matches!(
                action,
                native_ir::NativeFrameAction::DeleteMatchingType { .. }
            )
        }) {
            for clause in &postconditions {
                for node in &clause.nodes {
                    meter().map_err(NativeIrExportError::Meter)?;
                    if matches!(
                        node.expression,
                        native_ir::NativeExpression::Field {
                            observation: NativeObservation::Post,
                            ..
                        }
                    ) {
                        return Err(NativeIrExportError::Unsupported {
                            kind: NativeIrUnsupported::Expression,
                            locus: node.locus.clone(),
                        });
                    }
                }
            }
        }
        let mut candidate_order = Vec::new();
        for parameter in 0..parameters.len() {
            meter().map_err(NativeIrExportError::Meter)?;
            let parameter =
                u32::try_from(parameter).map_err(|_| NativeIrExportError::UnrepresentableLayout)?;
            candidate_order.push(native_ir::NativeCandidateStep::Parameter(parameter));
        }
        for index in 0..preconditions.len() {
            meter().map_err(NativeIrExportError::Meter)?;
            candidate_order.push(native_ir::NativeCandidateStep::Clause {
                phase: native_ir::NativeClausePhase::Precondition,
                index: u32::try_from(index)
                    .map_err(|_| NativeIrExportError::UnrepresentableLayout)?,
            });
        }
        for (index, action) in frame.iter().enumerate() {
            meter().map_err(NativeIrExportError::Meter)?;
            if matches!(action, native_ir::NativeFrameAction::WriteField { .. }) {
                continue;
            }
            candidate_order.push(native_ir::NativeCandidateStep::Frame(
                u32::try_from(index).map_err(|_| NativeIrExportError::UnrepresentableLayout)?,
            ));
        }
        let mut has_field_dimensions = false;
        for action in &frame {
            meter().map_err(NativeIrExportError::Meter)?;
            match action {
                native_ir::NativeFrameAction::WriteField { .. } => has_field_dimensions = true,
                native_ir::NativeFrameAction::Create { variants, .. } => {
                    for variant in variants {
                        meter().map_err(NativeIrExportError::Meter)?;
                        if !variant.fields.is_empty() {
                            has_field_dimensions = true;
                        }
                    }
                }
                _ => {}
            }
        }
        if has_field_dimensions {
            meter().map_err(NativeIrExportError::Meter)?;
            candidate_order.push(native_ir::NativeCandidateStep::FieldValues);
        }
        for index in 0..postconditions.len() {
            meter().map_err(NativeIrExportError::Meter)?;
            candidate_order.push(native_ir::NativeCandidateStep::Clause {
                phase: native_ir::NativeClausePhase::Postcondition,
                index: u32::try_from(index)
                    .map_err(|_| NativeIrExportError::UnrepresentableLayout)?,
            });
        }
        for index in 0..invariant_count {
            meter().map_err(NativeIrExportError::Meter)?;
            candidate_order.push(native_ir::NativeCandidateStep::Clause {
                phase: native_ir::NativeClausePhase::Invariant,
                index: u32::try_from(index)
                    .map_err(|_| NativeIrExportError::UnrepresentableLayout)?,
            });
        }
        meter().map_err(NativeIrExportError::Meter)?;
        meter().map_err(NativeIrExportError::Meter)?;
        Ok(native_ir::NativeOperation {
            declaration: application.key.clone(),
            operation_text: application.text.clone(),
            receiver_variant,
            parameters,
            preconditions,
            postconditions,
            frame,
            candidate_order,
            locus,
        })
    }

    /// Export every model invariant and operation for one complete native
    /// model profile. `None` means the identity/value layout is not finite.
    #[implements("FR-1070-AC-1", "FR-1070-AC-2", "FR-1070-AC-5")]
    pub fn native_model_ir<E>(
        &self,
        ctx: &EvalContext<'_>,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<Option<native_ir::NativeModelIr>, NativeIrExportError<E>> {
        self.export_relation(ctx, meter, None)
    }

    // Only the borrowed interpreter implements first-satisfying results. Keep
    // the provider's original admission boundary when no domain map is supplied.
    pub(super) fn export_relation<E>(
        &self,
        ctx: &EvalContext<'_>,
        meter: &mut impl FnMut() -> Result<(), E>,
        mut results: Option<&mut ResultDomains>,
    ) -> Result<Option<native_ir::NativeModelIr>, NativeIrExportError<E>> {
        // Check the caller's preparation/cancellation meter before asking the
        // ordinary model path to materialize its packed projection. This is
        // the first potentially allocating step in complete-profile export.
        meter().map_err(NativeIrExportError::Meter)?;
        for entry in &self.input.state_clauses {
            meter().map_err(NativeIrExportError::Meter)?;
            if results.is_none() && !entry.invariant && entry.operation.is_none() {
                let declaration = self
                    .model
                    .type_key(entry.context.clone())
                    .cloned()
                    .ok_or(NativeIrExportError::UnrepresentableLayout)?;
                return Err(NativeIrExportError::Unsupported {
                    kind: NativeIrUnsupported::ConstraintClause,
                    locus: NativeSourceLocus {
                        declaration,
                        node: NativeIrNodeIdentity::Clause(entry.identity.clone()),
                        artifact_id: None,
                        coordinates: None,
                    },
                });
            }
        }
        let layout = self.native_state_layout(ctx, meter)?;

        let mut invariant_entries = Vec::new();
        for entry in &self.input.state_clauses {
            meter().map_err(NativeIrExportError::Meter)?;
            // The borrowed relation binds the same current-state table as
            // clauses_of, including constraints. Standalone native export
            // retains its invariant-only capability check above.
            if entry.invariant || (results.is_some() && entry.observation == Observation::Current) {
                invariant_entries.push(entry);
            }
        }
        invariant_entries.sort_by(|left, right| left.name.as_bytes().cmp(right.name.as_bytes()));
        let mut invariants = Vec::new();
        for entry in invariant_entries {
            meter().map_err(NativeIrExportError::Meter)?;
            match self.native_state_clause(
                entry,
                results.is_some() && self.fixed_specialization(),
                &[],
                &layout,
                ctx,
                meter,
            ) {
                Ok(invariant) => invariants.push(invariant),
                Err(NativeIrExportError::Unsupported { .. }) if results.is_some() => {}
                Err(error) => return Err(error),
            }
        }

        let mut operations = Vec::new();
        for application in self.applications.values().flatten() {
            meter().map_err(NativeIrExportError::Meter)?;
            operations.push(application);
        }
        operations.sort_by(|left, right| {
            (&left.declaring, left.name.as_bytes()).cmp(&(&right.declaring, right.name.as_bytes()))
        });
        operations
            .dedup_by(|next, kept| next.declaring == kept.declaring && next.name == kept.name);
        let mut native_operations = Vec::new();
        for application in operations {
            meter().map_err(NativeIrExportError::Meter)?;
            native_operations.push(self.native_operation(
                application,
                results.as_deref_mut(),
                invariants.len(),
                &layout,
                ctx,
                meter,
            )?);
        }

        Ok(Some(native_ir::NativeModelIr {
            layout,
            initial: native_ir::NativeInitialStates::ReferenceGenerator,
            operations: native_operations,
            invariants,
        }))
    }
}

fn native_clone_domain<E>(
    domain: &NativeValueDomain,
    meter: &mut impl FnMut() -> Result<(), E>,
) -> Result<NativeValueDomain, NativeIrExportError<E>> {
    use native_ir::NativeValueDomain as Domain;
    Ok(match domain {
        Domain::Boolean => Domain::Boolean,
        Domain::Binary64 => Domain::Binary64,
        Domain::Integer {
            lower,
            upper,
            lower_value,
            upper_value,
        } => {
            meter().map_err(NativeIrExportError::Meter)?;
            Domain::Integer {
                lower: lower.clone(),
                upper: upper.clone(),
                lower_value: lower_value.clone(),
                upper_value: upper_value.clone(),
            }
        }
        Domain::Enumeration {
            declaration,
            variants,
            ordered,
        } => {
            let mut copied = Vec::with_capacity(variants.len());
            for variant in variants {
                meter().map_err(NativeIrExportError::Meter)?;
                copied.push(variant.clone());
            }
            Domain::Enumeration {
                declaration: declaration.clone(),
                variants: copied,
                ordered: *ordered,
            }
        }
        Domain::Reference { target, identities } => {
            let mut copied = Vec::with_capacity(identities.len());
            for identity in identities {
                meter().map_err(NativeIrExportError::Meter)?;
                copied.push(identity.clone());
            }
            Domain::Reference {
                target: target.clone(),
                identities: copied,
            }
        }
        Domain::Optional { inner, depth } => {
            meter().map_err(NativeIrExportError::Meter)?;
            Domain::Optional {
                inner: Box::new(native_clone_domain(inner, meter)?),
                depth: *depth,
            }
        }
    })
}

fn native_integer_bound<E>(
    value: &Integer,
    ctx: &EvalContext<'_>,
) -> Result<(String, Arc<Integer>), NativeIrExportError<E>> {
    let text = value
        .to_decimal_text(ctx.bounds(), ctx.builder())
        .map_err(|stop| NativeIrExportError::Model(ExpansionFailure::from_stop(stop)))?;
    let copy = value
        .checked_copy(ctx.bounds())
        .map_err(|stop| NativeIrExportError::Model(ExpansionFailure::from_stop(stop)))?;
    Ok((text.as_str().to_owned(), Arc::new(copy)))
}

fn native_domain_at<E>(
    value_type: &ValueType,
    layout: &NativeStateLayout,
    ctx: &EvalContext<'_>,
    locus: NativeSourceLocus,
    meter: &mut impl FnMut() -> Result<(), E>,
) -> Result<NativeValueDomain, NativeIrExportError<E>> {
    match native_ir::native_value_domain_metered(
        value_type,
        layout,
        &mut |integer| native_integer_bound(integer, ctx),
        meter,
    ) {
        Ok(domain) => Ok(domain),
        Err(native_ir::NativeDomainFailure::Unsupported(kind)) => {
            Err(NativeIrExportError::Unsupported { kind, locus })
        }
        Err(native_ir::NativeDomainFailure::Export(error)) => Err(error),
    }
}

pub(super) fn native_operation_frame<E>(
    application: &Application<'_>,
    layout: &NativeStateLayout,
    meter: &mut impl FnMut() -> Result<(), E>,
) -> Result<Vec<native_ir::NativeFrameAction>, NativeIrExportError<E>> {
    use native_ir::{NativeFrameAction as Action, NativeFrameObject as Object};

    let effect = application.declaration.effect();
    let mut frame = Vec::new();
    let mut next_candidate_slot = u32::try_from(application.declaration.parameters().len())
        .map_err(|_| NativeIrExportError::UnrepresentableLayout)?;

    // Reference frame enumeration visits deletions before creation and field
    // dimensions. Keep one binary choice for every fixed identity that can
    // match a type-wide delete; membership is still evaluated by the kernel.
    let mut delete_arguments = Vec::new();
    for name in &effect.deletes_arguments {
        meter().map_err(NativeIrExportError::Meter)?;
        let Some(index) = application
            .declaration
            .parameters()
            .iter()
            .position(|(parameter, _)| parameter == name)
        else {
            return Err(NativeIrExportError::Unsupported {
                kind: NativeIrUnsupported::Frame,
                locus: NativeSourceLocus {
                    declaration: application.key.clone(),
                    node: NativeIrNodeIdentity::Declaration(application.key.clone()),
                    artifact_id: None,
                    coordinates: None,
                },
            });
        };
        delete_arguments
            .push(u32::try_from(index).map_err(|_| NativeIrExportError::UnrepresentableLayout)?);
    }
    for (object_index, object) in layout.objects.iter().enumerate() {
        meter().map_err(NativeIrExportError::Meter)?;
        let mut by_type = false;
        for variant in &object.variants {
            meter().map_err(NativeIrExportError::Meter)?;
            for target in &effect.deletes {
                meter().map_err(NativeIrExportError::Meter)?;
                if variant.conforms_to.contains(target) {
                    by_type = true;
                }
            }
        }
        if !by_type && !effect.deletes_receiver && delete_arguments.is_empty() {
            continue;
        }
        let mut types = Vec::with_capacity(effect.deletes.len());
        for target in &effect.deletes {
            meter().map_err(NativeIrExportError::Meter)?;
            types.push(target.clone());
        }
        let mut arguments = Vec::with_capacity(delete_arguments.len());
        for argument in &delete_arguments {
            meter().map_err(NativeIrExportError::Meter)?;
            arguments.push(*argument);
        }
        frame.push(Action::DeleteMatchingType {
            object: Object::Fixed(
                u32::try_from(object_index)
                    .map_err(|_| NativeIrExportError::UnrepresentableLayout)?,
            ),
            types,
            receiver: effect.deletes_receiver,
            arguments,
            selection_slot: next_candidate_slot,
        });
        next_candidate_slot = next_candidate_slot
            .checked_add(1)
            .ok_or(NativeIrExportError::UnrepresentableLayout)?;
    }

    // A create choice belongs to one identity slot. Zero leaves it absent;
    // each positive digit selects one checked concrete variant. Its field
    // value dimensions remain attached to that variant and are enumerated
    // only when the corresponding create digit is selected.
    if !effect.creates.is_empty() {
        for (object_index, object) in layout.objects.iter().enumerate() {
            meter().map_err(NativeIrExportError::Meter)?;
            let mut variants = Vec::new();
            for variant in &object.variants {
                meter().map_err(NativeIrExportError::Meter)?;
                let mut created_type = false;
                for target in &effect.creates {
                    meter().map_err(NativeIrExportError::Meter)?;
                    if variant.conforms_to.contains(target) {
                        created_type = true;
                    }
                }
                if !created_type {
                    continue;
                }
                let mut fields = Vec::new();
                for field in &variant.fields {
                    meter().map_err(NativeIrExportError::Meter)?;
                    let domain = native_clone_domain(&field.domain, meter)?;
                    fields.push(native_ir::NativeCreateField {
                        field: field.index,
                        value_slot: next_candidate_slot,
                        domain,
                        optional: field.optional,
                    });
                    next_candidate_slot = next_candidate_slot
                        .checked_add(1)
                        .ok_or(NativeIrExportError::UnrepresentableLayout)?;
                }
                meter().map_err(NativeIrExportError::Meter)?;
                variants.push(native_ir::NativeCreateVariant {
                    declaration: variant.declaration.clone(),
                    fields,
                });
            }
            if !variants.is_empty() {
                meter().map_err(NativeIrExportError::Meter)?;
                frame.push(Action::Create {
                    population: object.identity.population.clone(),
                    object: u32::try_from(object_index)
                        .map_err(|_| NativeIrExportError::UnrepresentableLayout)?,
                    choice_slot: next_candidate_slot,
                    variants,
                });
                next_candidate_slot = next_candidate_slot
                    .checked_add(1)
                    .ok_or(NativeIrExportError::UnrepresentableLayout)?;
            }
        }
    }

    // Existing-object writes follow membership choices. Every action keeps a
    // distinct value dimension so equal writes and frame order are retained.
    for (object_index, object) in layout.objects.iter().enumerate() {
        meter().map_err(NativeIrExportError::Meter)?;
        let mut fields = BTreeSet::new();
        for variant in &object.variants {
            meter().map_err(NativeIrExportError::Meter)?;
            for field in &variant.fields {
                meter().map_err(NativeIrExportError::Meter)?;
                if effect.modifies.contains(&field.declaration) {
                    fields.insert(field.index);
                }
            }
        }
        for field in fields {
            meter().map_err(NativeIrExportError::Meter)?;
            frame.push(Action::WriteField {
                object: Object::Fixed(
                    u32::try_from(object_index)
                        .map_err(|_| NativeIrExportError::UnrepresentableLayout)?,
                ),
                field,
                value_slot: next_candidate_slot,
            });
            next_candidate_slot = next_candidate_slot
                .checked_add(1)
                .ok_or(NativeIrExportError::UnrepresentableLayout)?;
        }
    }

    let mut receiver_fields = BTreeSet::new();
    for declaration in &effect.receiver_modifies {
        meter().map_err(NativeIrExportError::Meter)?;
        for object in &layout.objects {
            meter().map_err(NativeIrExportError::Meter)?;
            for variant in &object.variants {
                meter().map_err(NativeIrExportError::Meter)?;
                for field in &variant.fields {
                    meter().map_err(NativeIrExportError::Meter)?;
                    if &field.declaration == declaration {
                        receiver_fields.insert(field.index);
                    }
                }
            }
        }
    }
    for field in receiver_fields {
        meter().map_err(NativeIrExportError::Meter)?;
        frame.push(Action::WriteField {
            object: Object::Receiver(0),
            field,
            value_slot: next_candidate_slot,
        });
        next_candidate_slot = next_candidate_slot
            .checked_add(1)
            .ok_or(NativeIrExportError::UnrepresentableLayout)?;
    }

    Ok(frame)
}
