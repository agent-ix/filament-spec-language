// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bind one checked clause to one physical receiver and observation phase.

use std::sync::Arc;

use fsl_eval_kernel::row_view::{RowField, RowRef, ValueRef};
use ix_trace_rs::implements;

use super::super::super::{
    native_ir::{
        NativeClause, NativeExpression, NativeFieldLayout, NativeInitialStates,
        NativeIrExportError, NativeIrNodeIdentity, NativeIrUnsupported, NativeLiteral,
        NativeModelIr, NativeObservation, NativeSourceLocus, NativeStateLayout, NativeValueDomain,
        NativeVariantLayout,
    },
    predicate_kernel::{
        CompiledPredicateKernel, NativeCompiledPredicates, NativePredicateBatch,
        NativePredicateSite, PredicateCapability, PredicateDecline,
    },
    ClauseInfo, NativeKernelCompileError, NativeKernelCompiler, NativeKernelPreparationMeter,
};
use super::super::{
    observation::read_failure, stop, EvalContext, ExpansionFailure, ModelSystem, PackedLayout,
    BROKEN,
};
use super::current::Receiver;
use crate::simulation::runtime_contract::{PreparedPredicate, RowLayout};

pub(super) enum Direct {
    Constant(bool),
    Field(RowField, NativeObservation),
}

pub(super) struct Compiled {
    entry: usize,
    integer_bits: u64,
}

#[derive(Clone)]
pub(super) enum Evaluated {
    Export(ExportDecline),
    InvocationBindings,
    AwaitingCompiler { site: usize, integer_bits: u64 },
    ProviderDeclined,
}

pub(super) fn invocation_bindings() -> Selection {
    PreparedPredicate::Evaluated(Evaluated::InvocationBindings)
}

pub(super) type Selection = PreparedPredicate<Direct, Compiled, Evaluated>;

pub(super) struct PredicateBuilder {
    model: NativeModelIr,
    sites: Vec<NativePredicateSite>,
}

pub(super) struct PendingClause {
    native: Result<usize, ExportDecline>,
    phase: NativeObservation,
}

#[derive(Clone)]
pub(super) enum ExportDecline {
    Unsupported(NativeIrUnsupported, NativeSourceLocus),
    ValueLimits(NativeSourceLocus),
}

impl PredicateBuilder {
    pub(super) fn new(layout: NativeStateLayout) -> Self {
        Self {
            model: NativeModelIr {
                layout,
                initial: NativeInitialStates::ReferenceGenerator,
                operations: Vec::new(),
                invariants: Vec::new(),
            },
            sites: Vec::new(),
        }
    }

    /// Export only this expression. A profile decline leaves that exact
    /// occurrence available to the ordinary evaluator.
    #[implements("FR-1097-AC-10")]
    pub(super) fn clause(
        &mut self,
        system: &ModelSystem<'_>,
        clause: &ClauseInfo,
        phase: NativeObservation,
        ctx: &EvalContext<'_>,
    ) -> Result<PendingClause, NativeIrExportError<ExpansionFailure>> {
        let entry = &system.input().state_clauses[clause.source_index];
        let mut meter = || ctx.bounds().poll().map_err(ExpansionFailure::from_stop);
        let native = match system.native_state_clause(
            entry,
            false,
            &[],
            &self.model.layout,
            ctx,
            &mut meter,
        ) {
            Ok(native) => {
                super::current::reserve(&mut self.model.invariants, 1)
                    .map_err(NativeIrExportError::Model)?;
                let index = self.model.invariants.len();
                self.model.invariants.push(native);
                Ok(index)
            }
            Err(NativeIrExportError::Unsupported { kind, locus }) => {
                Err(ExportDecline::Unsupported(kind, locus))
            }
            Err(NativeIrExportError::Model(ExpansionFailure::Stopped(record)))
                if record.cause == fsl_foundation::stop_record::StopCause::ValueLimit =>
            {
                let declaration = system
                    .model
                    .type_key(entry.context.clone())
                    .ok_or(NativeIrExportError::UnrepresentableLayout)?;
                Err(ExportDecline::ValueLimits(NativeSourceLocus {
                    declaration: declaration.clone(),
                    node: NativeIrNodeIdentity::Clause(entry.identity.clone()),
                    artifact_id: None,
                    coordinates: None,
                }))
            }
            Err(error) => return Err(error),
        };
        Ok(PendingClause { native, phase })
    }

    #[implements("FR-1097-AC-10")]
    pub(super) fn bind(
        &mut self,
        clause: &PendingClause,
        receiver: &Receiver,
        layout: &PackedLayout,
    ) -> Result<Selection, ExpansionFailure> {
        let clause_index = match &clause.native {
            Ok(clause) => *clause,
            Err(decline) => {
                return Ok(PreparedPredicate::Evaluated(Evaluated::Export(
                    decline.clone(),
                )));
            }
        };
        let body = &self.model.invariants[clause_index];
        let object = receiver.object.id().ordinal() as usize;
        let Some((variant, variant_layout)) =
            self.model.layout.objects.get(object).and_then(|object| {
                object
                    .variants
                    .iter()
                    .enumerate()
                    .find(|(_, variant)| variant.declaration == receiver.declaration)
            })
        else {
            return Err(stop(BROKEN));
        };
        let root = body.nodes.get(body.root).ok_or_else(|| stop(BROKEN))?;
        let direct = match root.expression {
            // The native IR also folds integer comparisons into Boolean
            // literals. Their original operands still require totality
            // and value-limit checks.
            NativeExpression::Literal(NativeLiteral::Boolean(value)) if body.nodes.len() == 1 => {
                Some(Direct::Constant(value))
            }
            NativeExpression::Field {
                object,
                field,
                observation,
            } if is_self(body, object) && root.domain == NativeValueDomain::Boolean => {
                if let Some(field) = total_field(variant_layout, field, &root.domain) {
                    let id = layout
                        .field_id(
                            &receiver.population,
                            &receiver.reference,
                            &field.declaration,
                        )
                        .map_err(read_failure)?;
                    Some(Direct::Field(
                        layout.field(id).map_err(read_failure)?,
                        observation,
                    ))
                } else {
                    None
                }
            }
            _ => None,
        };
        if let Some(direct) = direct {
            return Ok(PreparedPredicate::Direct(direct));
        }
        let integer_bits = match total_limits(body, variant_layout, clause.phase) {
            Ok(bits) => bits,
            Err(node) => {
                return Ok(PreparedPredicate::Evaluated(Evaluated::Export(
                    ExportDecline::Unsupported(NativeIrUnsupported::Expression, node.locus.clone()),
                )));
            }
        };
        super::current::reserve(&mut self.sites, 1)?;
        let site = self.sites.len();
        self.sites.push(NativePredicateSite {
            clause: clause_index,
            receiver: object,
            variant,
            phase: clause.phase,
        });
        Ok(PreparedPredicate::Evaluated(Evaluated::AwaitingCompiler {
            site,
            integer_bits,
        }))
    }

    pub(super) fn finish(self) -> Option<Arc<NativePredicateBatch>> {
        (!self.sites.is_empty()).then(|| {
            Arc::new(NativePredicateBatch {
                model: self.model,
                sites: self.sites,
            })
        })
    }
}

pub(super) fn checked_entries(
    batch: &Arc<NativePredicateBatch>,
    compiler: &dyn NativeKernelCompiler,
    meter: &mut dyn NativeKernelPreparationMeter,
) -> Result<Option<NativeCompiledPredicates>, NativeKernelCompileError> {
    let check = |meter: &mut dyn NativeKernelPreparationMeter| {
        meter
            .check_reuse()
            .map_err(|_| NativeKernelCompileError::PreparationStopped)
    };
    check(meter)?;
    let compiled = compiler.compile_predicates(Arc::clone(batch), meter);
    check(meter)?;
    let Some(rows) = compiled? else {
        return Ok(None);
    };
    if !Arc::ptr_eq(batch, &rows.batch)
        || rows.entries.len() != batch.sites.len()
        || rows.entries.iter().enumerate().any(|(site, entry)| {
            entry.is_some_and(|entry| !rows.predicates.binds(batch, entry, site))
        })
    {
        return Err(NativeKernelCompileError::MalformedIr);
    }
    Ok(Some(rows))
}

pub(super) fn install(selection: &mut Selection, entries: &[Option<usize>]) -> bool {
    let PreparedPredicate::Evaluated(Evaluated::AwaitingCompiler { site, integer_bits }) =
        *selection
    else {
        return false;
    };
    *selection = match entries.get(site).copied().flatten() {
        Some(entry) => PreparedPredicate::Compiled(Compiled {
            entry,
            integer_bits,
        }),
        None => PreparedPredicate::Evaluated(Evaluated::ProviderDeclined),
    };
    matches!(selection, PreparedPredicate::Compiled(_))
}

pub(super) fn capability(selection: &Selection) -> PredicateCapability<'_> {
    match selection {
        PreparedPredicate::Direct(_) => PredicateCapability::Direct,
        PreparedPredicate::Compiled(_) => PredicateCapability::Compiled,
        PreparedPredicate::Evaluated(evaluated) => {
            PredicateCapability::Evaluated(match evaluated {
                Evaluated::Export(ExportDecline::Unsupported(kind, locus)) => {
                    PredicateDecline::Unsupported(*kind, locus)
                }
                Evaluated::Export(ExportDecline::ValueLimits(locus)) => {
                    PredicateDecline::ValueLimits(locus)
                }
                Evaluated::InvocationBindings => PredicateDecline::InvocationBindings,
                Evaluated::AwaitingCompiler { .. } => PredicateDecline::CompilerUnavailable,
                Evaluated::ProviderDeclined => PredicateDecline::ProviderDeclined,
            })
        }
    }
}

#[implements("FR-1097-AC-10")]
pub(super) fn read(
    selection: &Selection,
    kernel: Option<&dyn CompiledPredicateKernel>,
    layout: &PackedLayout,
    parent: RowRef<'_>,
    current: RowRef<'_>,
    ctx: &EvalContext<'_>,
) -> Result<Option<bool>, ExpansionFailure> {
    // Every scalar read must admit one value occurrence in the exact
    // evaluator. Let it report the original limit and source location.
    if ctx.bounds().limits().value_occurrences == 0 {
        return Ok(None);
    }
    match selection {
        PreparedPredicate::Direct(Direct::Constant(value)) => Ok(Some(*value)),
        PreparedPredicate::Direct(Direct::Field(field, phase)) => {
            let row = match phase {
                NativeObservation::Pre => parent,
                NativeObservation::Current | NativeObservation::Post => current,
            };
            match layout.read(row, field).map_err(read_failure)? {
                ValueRef::Bool(value) => Ok(Some(value)),
                _ => Err(stop(BROKEN)),
            }
        }
        PreparedPredicate::Compiled(code) => {
            if ctx.bounds().limits().integer_bits < code.integer_bits {
                return Ok(None);
            }
            kernel
                .ok_or_else(|| stop(BROKEN))?
                .evaluate(code.entry, parent.bytes(), current.bytes())
                .map(Some)
                .map_err(ExpansionFailure::NativePredicateProvider)
        }
        PreparedPredicate::Evaluated(_) => Ok(None),
    }
}

fn is_self(clause: &NativeClause, object: Option<usize>) -> bool {
    object.is_none_or(|index| {
        matches!(
            clause.nodes.get(index).map(|node| &node.expression),
            Some(NativeExpression::Local(slot)) if clause.parameters.iter().any(|parameter| {
                parameter.slot == *slot && parameter.name.as_deref() == Some("self")
            })
        )
    })
}

fn total_field<'a>(
    variant: &'a NativeVariantLayout,
    field: u32,
    domain: &NativeValueDomain,
) -> Option<&'a NativeFieldLayout> {
    variant.fields.iter().find(|candidate| {
        candidate.index == field && !candidate.optional && &candidate.domain == domain
    })
}

fn total_limits<'a>(
    clause: &'a NativeClause,
    variant: &NativeVariantLayout,
    phase: NativeObservation,
) -> Result<u64, &'a super::super::super::native_ir::NativeExpressionNode> {
    let mut integer_bits = 0;
    for node in &clause.nodes {
        match &node.domain {
            NativeValueDomain::Boolean | NativeValueDomain::Enumeration { .. } => {}
            NativeValueDomain::Integer {
                lower_value,
                upper_value,
                ..
            } => {
                integer_bits = integer_bits.max(
                    lower_value
                        .magnitude_bits()
                        .max(upper_value.magnitude_bits()),
                );
            }
            NativeValueDomain::Reference { .. }
                if matches!(node.expression, NativeExpression::Local(_)) => {}
            _ => return Err(node),
        }
        if let NativeExpression::Field {
            object,
            field,
            observation,
        } = node.expression
        {
            if !is_self(clause, object)
                || (observation != phase
                    && !(phase == NativeObservation::Post && observation == NativeObservation::Pre))
                || total_field(variant, field, &node.domain).is_none()
            {
                return Err(node);
            }
        }
    }
    // The emitted scalar arithmetic uses 128-bit registers. Use exact
    // evaluation under narrower integer limits even if the final truth is Boolean.
    Ok(if integer_bits == 0 { 0 } else { 128 })
}
