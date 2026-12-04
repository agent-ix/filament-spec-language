// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stage functions of `PackageDeclarations::check_retaining_protocols`, split at
//! the function's own stage comments (QSL-4184).

use super::*;

impl PackageDeclarations {
    /// The timed facet gate (FR-230): refuses incomplete timed declarations and
    /// records each admitted `time` source on `self.time_sources`.
    pub(super) fn admit_timed_declarations(
        &mut self,
        limits: &CheckingLimits,
    ) -> Result<(), Vec<SemanticCheckRefusal>> {
        // FR-230: S2 retains every timed declaration independent of header
        // selection. S3 owns the facet gate and keeps incomplete timed
        // constructs from silently entering the checked package.
        if !self.timed_forms.is_empty() {
            let required = crate::value::layer::HeaderLayer::TemporalComplete;
            let selected = self.header_layers.clone();
            let admitted = crate::value::layer::HeaderLayer::closure(&selected).contains(&required);
            let units = time_units::TimeUnits::new(
                &self.units,
                &self.nominal_spans,
                &self.models,
                &self.dimension_equivalences,
                &self.source,
                &self.package_name,
            )
            .owned_by(&self.source_owners, &self.package_name);
            // The model a `time invariant` or `urgent` declaration belongs
            // to (FR-230 "Timed facet gate"): the one model the unit's
            // `time` members name, else the unit's one selected model.
            let timed_model: Option<&str> = {
                let named: std::collections::BTreeSet<&str> = self
                    .timed_forms
                    .iter()
                    .filter_map(|form| match form {
                        TimedDeclaration::TimeSource { form, .. } => Some(form.model.name.as_str()),
                        TimedDeclaration::TimeInvariant(_)
                        | TimedDeclaration::Urgent(_)
                        | TimedDeclaration::ClockType(_) => None,
                    })
                    .collect();
                match (named.len(), self.models.as_slice()) {
                    (1, _) => named.into_iter().next(),
                    (0, [model]) => model.alias(),
                    _ => None,
                }
            };
            let mut seen_time_sources = BTreeMap::new();
            let refusals = self
                .timed_forms
                .iter()
                .filter_map(|form| {
                    if admitted {
                        if let TimedDeclaration::TimeSource {
                            form: source,
                            owner,
                        } = form
                        {
                            // FR-480 "Selections and imports": the model the
                            // time source's own unit binds its alias to.
                            let alias = source.model.name.as_str();
                            let timed = self
                                .model_spellings
                                .model(&self.models, self.source_owners.get(owner), alias)
                                .or_else(|| {
                                    self.models.iter().find(|model| {
                                        model.visible_in(self.source_owners.get(owner))
                                            && model.source_object_time_node(alias).is_some()
                                    })
                                });
                            // FR-230: at most one `time` member per state model, so
                            // two aliases of one package are one key; an alias
                            // that did not resolve keys by its spelling.
                            let identity = timed.map(|model| &model.selection().identity);
                            let key = (identity, if identity.is_some() { "" } else { alias });
                            if let Some(&first) = seen_time_sources.get(&key) {
                                return Some(SemanticCheckRefusal {
                                    location: root(Origin::Expression),
                                    cause: Box::new(CheckCause::Temporal(Edge::new(
                                        TemporalCause::DuplicateTimeSource {
                                            model: source.model.name.clone(),
                                            first,
                                            span: source.span,
                                        },
                                    ))),
                                });
                            }
                            seen_time_sources.insert(key, source.span);
                            if let Some(model) = timed {
                                let model_nodes = model.source_object_time_node(alias).map_or_else(
                                    || model.object_type_model_node_keys(),
                                    |node| vec![node],
                                );
                                let [model_node] = model_nodes.as_slice() else {
                                    let cause = if model_nodes.is_empty() {
                                        TemporalCause::MissingTimedModel {
                                            name: source.model.name.clone(),
                                            span: source.model.span,
                                        }
                                    } else {
                                        TemporalCause::AmbiguousTimedModel {
                                            name: source.model.name.clone(),
                                            span: source.model.span,
                                        }
                                    };
                                    return Some(SemanticCheckRefusal {
                                        location: root(Origin::Expression),
                                        cause: Box::new(CheckCause::Temporal(Edge::new(cause))),
                                    });
                                };
                                let target = match units.target(&source.unit.name) {
                                    Ok(Some(target)) => target,
                                    Ok(None) => {
                                        return Some(SemanticCheckRefusal {
                                            location: root(Origin::Expression),
                                            cause: Box::new(CheckCause::Temporal(Edge::new(
                                                TemporalCause::MalformedTimeUnit {
                                                    name: source.unit.name.clone(),
                                                    span: source.unit.span,
                                                },
                                            ))),
                                        });
                                    }
                                    Err(cause) => {
                                        return Some(SemanticCheckRefusal {
                                            location: root(Origin::Expression),
                                            cause: Box::new(CheckCause::Temporal(Edge::new(
                                                TemporalCause::TimeQuantity {
                                                    cause: Box::new(cause),
                                                    span: source.unit.span,
                                                },
                                            ))),
                                        });
                                    }
                                };
                                let mut tick_operation_key = None;
                                let mut tick_operation_span = None;
                                let source_kind = match &source.source {
                                    fsl_forms::TimeSourceSyntax::Dense => TimeSourceKind::Dense,
                                    fsl_forms::TimeSourceSyntax::Tick { operation, period } => {
                                        let operations = model.tick_operation_keys(operation);
                                        let [resolved] = operations.as_slice() else {
                                            let cause = if operations.is_empty() {
                                                TemporalCause::MissingTickOperation {
                                                    name: operation.name.clone(),
                                                    span: operation.span,
                                                }
                                            } else {
                                                TemporalCause::AmbiguousTickOperation {
                                                    name: operation.name.clone(),
                                                    span: operation.span,
                                                }
                                            };
                                            return Some(SemanticCheckRefusal {
                                                location: root(Origin::Expression),
                                                cause: Box::new(CheckCause::Temporal(Edge::new(
                                                    cause,
                                                ))),
                                            });
                                        };
                                        tick_operation_key = Some((*resolved).clone());
                                        tick_operation_span = Some(operation.span);
                                        let magnitude = match probabilistic::exact_value(
                                            &period.magnitude,
                                            limits.rational_bits(),
                                        ) {
                                            Ok(value) => value,
                                            Err(probabilistic::ExactFault::ZeroDenominator) => {
                                                return Some(SemanticCheckRefusal {
                                                    location: root(Origin::Expression),
                                                    cause: Box::new(CheckCause::Temporal(
                                                        Edge::new(TemporalCause::ZeroDenominator {
                                                            span: period.magnitude.span,
                                                        }),
                                                    )),
                                                });
                                            }
                                            Err(probabilistic::ExactFault::AboveCeiling {
                                                bits,
                                            }) => {
                                                return Some(SemanticCheckRefusal {
                                                    location: root(Origin::Expression),
                                                    cause: Box::new(CheckCause::ResourceExhausted(
                                                        Box::new(StageLimitCause {
                                                            stage: CheckingStage::Typing,
                                                            kind: CheckingLimitKind::RationalBits,
                                                            limit: limits.rational_bits(),
                                                            actual: u128::from(bits),
                                                            region: region::region(
                                                                &self.source,
                                                                self.embedding.as_deref(),
                                                                period.magnitude.span,
                                                            ),
                                                        }),
                                                    )),
                                                });
                                            }
                                        };
                                        let converted = match units.convert(
                                            &magnitude,
                                            &period.unit.name,
                                            &target,
                                        ) {
                                            Ok(value) => value,
                                            Err(cause) => {
                                                // A period of another time
                                                // dimension refuses at the
                                                // period; one that is no time
                                                // unit, at the unit.
                                                let span = if matches!(
                                                    cause,
                                                    TimeUnitCause::OtherTimeDimension { .. }
                                                ) {
                                                    period.span
                                                } else {
                                                    period.unit.span
                                                };
                                                return Some(SemanticCheckRefusal {
                                                    location: root(Origin::Expression),
                                                    cause: Box::new(CheckCause::Temporal(
                                                        Edge::new(TemporalCause::TimeQuantity {
                                                            cause: Box::new(cause),
                                                            span,
                                                        }),
                                                    )),
                                                });
                                            }
                                        };
                                        if converted.is_zero()
                                            || converted.numerator().is_negative()
                                        {
                                            return Some(SemanticCheckRefusal {
                                                location: root(Origin::Expression),
                                                cause: Box::new(CheckCause::Temporal(Edge::new(
                                                    TemporalCause::InvalidTickPeriod {
                                                        span: period.span,
                                                    },
                                                ))),
                                            });
                                        }
                                        TimeSourceKind::Tick {
                                            operation: resolved.node.clone(),
                                            period: converted,
                                        }
                                    }
                                };
                                self.time_sources.push(ModelTimeSource {
                                    model: source.model.name.clone(),
                                    span: source.span,
                                    declared_in: self.source_owners.get(owner).cloned(),
                                    model_node: model_node.clone(),
                                    tick_operation_key,
                                    tick_operation_span,
                                    tick_operation_anchor: None,
                                    source: source_kind,
                                    unit: source.unit.name.clone(),
                                    unit_node: target.unit(),
                                    time_dimension: target.dimension(),
                                    nominal_nodes: target.nominal_nodes().to_vec(),
                                });
                                return None;
                            }
                            return Some(SemanticCheckRefusal {
                                location: root(Origin::Expression),
                                cause: Box::new(CheckCause::Temporal(Edge::new(
                                    TemporalCause::MissingTimedModel {
                                        name: source.model.name.clone(),
                                        span: source.model.span,
                                    },
                                ))),
                            });
                        }
                        // FR-230 "Clock-typed positions": a `Clock` in a
                        // declared type position is admitted (the assembler
                        // kept its declaration out of the value world); one
                        // inside an expression has no checked form.
                        if let TimedDeclaration::ClockType(position) = form {
                            return match position.site {
                                ClockSite::Declaration => None,
                                // FR-230 "Records, tuples and unions": a
                                // clock-bearing value read whole, or a
                                // literal with a clock component outside a
                                // reset.
                                ClockSite::Expression(used) => Some(SemanticCheckRefusal {
                                    location: root(Origin::Expression),
                                    cause: Box::new(CheckCause::Temporal(Edge::new(match used {
                                        ClockUse::Literal => TemporalCause::ClockWrite {
                                            span: position.span,
                                        },
                                        ClockUse::Conversion
                                        | ClockUse::Instances
                                        | ClockUse::Accumulation => {
                                            TemporalCause::ClockReadOutsideConstraint {
                                                span: position.span,
                                            }
                                        }
                                    }))),
                                }),
                            };
                        }
                        // A time invariant and an `urgent` declaration are
                        // checked with the clauses they read (`timed_model`).
                        return None;
                    }
                    let cause =
                        CheckCause::Temporal(Edge::new(TemporalCause::TimedFacetRequired {
                            construct: form.construct(),
                            owner: form.owner(timed_model).to_owned(),
                            selected: selected.clone(),
                            required,
                            span: form.span(),
                        }));
                    Some(SemanticCheckRefusal {
                        location: root(Origin::Expression),
                        cause: Box::new(cause),
                    })
                })
                .collect::<Vec<_>>();
            if !refusals.is_empty() {
                return Err(refusals);
            }
        }
        Ok(())
    }
}
