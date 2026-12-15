// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-640, FSpec FR-540: a compile or run request's `clocks` member, keyed by
//! clock name, turned into [`TemporalClockSelection`]s for clock-bearing
//! declarations (one selection per quantified trace for hyper clauses).
//!
//! A clock name is the role a declaration writes; every declaration that
//! writes the same name reads the same clock, so one configuration per name
//! binds them all. A declaration over a model subject, and a hyper clause over
//! a model's behaviours, take their binding from the model and no member:
//! each configuration is derived from that trace's binding and the
//! declaration's profile.

use fsl_replay_base::shared_wire::request_clocks::RequestClocksExt as _;
use std::collections::BTreeSet;
#[cfg(test)]
use std::collections::BTreeMap;

use filament_checked::key::DeclarationKey;
use filament_checked::model::temporal::TemporalProfile;
use filament_contract_model::{ClockConfiguration, ClockExactNumber};
use filament_exact::ValueType;
use fsl_foundation::source::provenance::{RawSourceRef, SourceRegion};
use fsl_foundation::Span;
use fsl_package_base as pkg;
use fsl_package_base::{clock_kind, is_model_binding_name, profile_clock_kind};
use fsl_package_base::{ClockSelectionRefusal, EmitRefusal, TemporalClockSelection};
use fsl_package_base::ClockSelectionCause;
use ix_trace_rs::implements;

use crate::shared_wire::request_clocks::RequestClocks;
use super::{region, CheckedUnit, CompileRefusal, ParsedUnitSource};

#[derive(Clone, Copy)]
enum MissingSelections {
    Refuse,
    Defer,
}

#[implements("FR-640-AC-11")]
fn get_for_source<'a>(
    clocks: &'a RequestClocks,
    source: &fsl_foundation::source::provenance::RawSourceRef,
    name: &str,
) -> Option<&'a ClockConfiguration> {
    if clocks
        .program_source()
        .is_some_and(|(authority, identity)| {
            source.authority() == authority && source.identity() == identity
        })
    {
        clocks.members().get(name)
    } else {
        clocks.dependency_members().get(name)
    }
}

#[implements("FR-640-AC-11")]
fn is_program_source(
    clocks: &RequestClocks,
    source: &fsl_foundation::source::provenance::RawSourceRef,
) -> bool {
    clocks
        .program_source()
        .is_none_or(|(authority, identity)| {
            source.authority() == authority && source.identity() == identity
        })
}

/// The selections S3 reads before the checked graph exists: each
/// `temporal` clause of `parsed` whose clock name has a timestamped-event
/// or `timed` member, so S3 converts its `duration` windows to the
/// timestamped-event clock's unit (FR-337 "Aggregate formula emission")
/// and reads a role-clock timed clause's bounds in its `timed` unit
/// (FR-933). Whether the selection fits is decided after the check, by
/// [`request_package_selections`].
#[implements("FR-337-AC-15", "FR-933-AC-2")]
pub fn request_check_selections<W: super::SourceWriter>(
    clocks: &RequestClocks,
    parsed: &ParsedUnitSource,
) -> Vec<TemporalClockSelection> {
    let source = parsed.source().reference();
    parsed
        .unit()
        .forms()
        .iter()
        .filter_map(|form| {
            let fsl_forms::DeclarationForm::Temporal(clause) = form.form() else {
                return None;
            };
            // FR-610 "Unwritten clock": a clause with no `clock` reads the
            // role `default`.
            let role = clause
                .clock
                .as_ref()
                .map_or(fsl_semantics::check::DEFAULT_CLOCK_ROLE, |clock| {
                    clock.text.as_str()
                });
            let clock = get_for_source(clocks, source, role)?;
            matches!(
                clock,
                ClockConfiguration::TimestampedEvent { .. } | ClockConfiguration::Timed { .. }
            )
            .then(|| {
                W::selection(source.clone(), form.span(), clock.clone())
            })
        })
        .collect()
}

/// The selection of every clock-bearing temporal clause, hyper clause,
/// finite trace-set hyper clause, protocol `await` and `compensate`
/// template of `checked`, in source order, or the FR-640 refusal at stage
/// `emit`. `parsed` are the program's parsed units, which locate a refusal
/// at the declaration's clock argument or finite hyper domain binder. A
/// member is unused when no declaration of the program or of any library
/// unit it compiles with (FR-099) takes its configuration from `clocks`.
#[implements("FR-640-AC-3")]
pub fn request_package_selections<W: super::SourceWriter>(
    clocks: &RequestClocks,
    checked: &CheckedUnit,
    parsed: &[&ParsedUnitSource],
) -> Result<Vec<TemporalClockSelection>, Box<CompileRefusal>> {
    package_selections_with::<W>(clocks, checked, parsed, MissingSelections::Refuse)
}

/// The available selections for FR-621 item settlement. An absent
/// configured selection is deferred to the item or artifact that needs
/// it; supplied configurations retain the ordinary validation.
///
/// # Errors
///
/// Retains the ordinary reserved-name, wrong-kind and unused-member
/// refusals, and failures deriving a model subject's configuration.
#[implements("FR-621-AC-31")]
pub fn request_available_package_selections<W: super::SourceWriter>(
    clocks: &RequestClocks,
    checked: &CheckedUnit,
    parsed: &[&ParsedUnitSource],
) -> Result<Vec<TemporalClockSelection>, Box<CompileRefusal>> {
    package_selections_with::<W>(clocks, checked, parsed, MissingSelections::Defer)
}

#[implements("FR-621-AC-31", "FR-640-AC-3")]
fn package_selections_with<W: super::SourceWriter>(
    clocks: &RequestClocks,
    checked: &CheckedUnit,
    parsed: &[&ParsedUnitSource],
    missing: MissingSelections,
) -> Result<Vec<TemporalClockSelection>, Box<CompileRefusal>> {
    let package = checked.package();
    let mut used = BTreeSet::new();
    let selections = selections::<W>(
        clocks,
        package,
        &ClockLocator::new(parsed.iter().copied()),
        &mut used,
        missing,
    )?;
    let mut pending: Vec<&pkg::CheckedPackage> =
        package.dependencies().values().map(AsRef::as_ref).collect();
    while let Some(library) = pending.pop() {
        for declaration in declarations(library).map_err(canonical_identity_refusal)? {
            if declaration.model.is_none()
                && configured_kind(declaration.profile).is_some()
                && get_for_source(clocks, &declaration.source, declaration.clock).is_some()
            {
                used.insert((
                    is_program_source(clocks, &declaration.source),
                    declaration.clock.to_owned(),
                ));
            }
        }
        pending.extend(library.dependencies().values().map(AsRef::as_ref));
    }
    if let Some(name) = clocks
        .members()
        .keys()
        .find(|name| !used.contains(&(true, (*name).clone())))
    {
        return Err(emit_refusal(
            fsl_package_base::internal::clock_selection_refusal(
                ClockSelectionCause::UnusedClockSelection,
                name.clone(),
                None,
                None,
                None,
            ),
            None,
        ));
    }
    if clocks.program_source().is_some() {
        if let Some(name) = clocks
            .dependency_members()
            .keys()
            .find(|name| !used.contains(&(false, (*name).clone())))
        {
            return Err(emit_refusal(
                fsl_package_base::internal::clock_selection_refusal(
                    ClockSelectionCause::UnusedClockSelection,
                    name.clone(),
                    None,
                    None,
                    None,
                ),
                None,
            ));
        }
    }
    Ok(selections)
}

/// The selections of the declarations of `package` that read their
/// binding from a model subject (FR-640 "Behavior"): the configuration is
/// derived from the model's binding and the declaration's profile, so no
/// `clocks` member serves them. A declaration that reads a named role
/// clock takes no selection here.
///
/// # Errors
///
/// The FR-763 refusal of an event-position model trace whose parameters
/// do not identify one sequence authority.
#[implements("FR-640-AC-7", "FR-640-AC-12")]
pub fn request_model_selections<W: super::SourceWriter>(
    package: &pkg::CheckedPackage,
) -> Result<Vec<TemporalClockSelection>, Box<CompileRefusal>> {
    let mut selections = Vec::new();
    for declaration in declarations(package).map_err(canonical_identity_refusal)? {
        if configured_kind(declaration.profile).is_none() {
            continue;
        }
        let Some(traces) = &declaration.model else {
            continue;
        };
        for (trace, clock) in derived_configurations(&declaration, traces)?.unwrap_or_default() {
            let selection = W::selection(
                declaration.source.clone(),
                declaration.span,
                clock,
            );
            selections.push(
                fsl_package_base::internal::temporal_clock_selection_with_trace(
                    selection,
                    trace.map(Into::into),
                ),
            );
        }
    }
    Ok(selections)
}

/// The selections of one library unit's checked `package` (FR-640, FR-099):
/// its declarations read the same `clocks` members as the program's.
/// Whether a member is unused is decided over the whole request, by
/// [`request_package_selections`].
#[implements("FR-640-AC-9")]
pub(crate) fn request_library_selections<W: super::SourceWriter>(
    clocks: &RequestClocks,
    package: &pkg::CheckedPackage,
    locator: &ClockLocator,
) -> Result<Vec<TemporalClockSelection>, Box<CompileRefusal>> {
    selections::<W>(
        clocks,
        package,
        locator,
        &mut BTreeSet::new(),
        MissingSelections::Refuse,
    )
}

/// The selections of `package`'s own declarations, recording in `used`
/// each clock name a member served.
#[implements("FR-621-AC-31", "FR-640-AC-3")]
fn selections<W: super::SourceWriter>(
    clocks: &RequestClocks,
    package: &pkg::CheckedPackage,
    locator: &ClockLocator,
    used: &mut BTreeSet<(bool, String)>,
    missing: MissingSelections,
) -> Result<Vec<TemporalClockSelection>, Box<CompileRefusal>> {
    if let Some(name) = clocks
        .members()
        .keys()
        .chain(clocks.dependency_members().keys())
        .find(|name| is_model_binding_name(name))
    {
        return Err(emit_refusal(
            fsl_package_base::internal::clock_selection_refusal(
                ClockSelectionCause::ReservedClockName,
                name.clone(),
                None,
                None,
                None,
            ),
            None,
        ));
    }
    let mut selections = Vec::new();
    for declaration in declarations(package).map_err(canonical_identity_refusal)? {
        let Some(expected) = configured_kind(declaration.profile) else {
            continue;
        };
        let clocks = if let Some(traces) = &declaration.model {
            // A model subject: the model supplies the binding, and the
            // configuration is derived from it and the profile.
            let Some(clocks) = derived_configurations(&declaration, traces)? else {
                continue;
            };
            clocks
        } else if is_model_binding_name(declaration.clock) {
            continue;
        } else {
            let at_fault = || {
                fsl_package_base::internal::clock_selection_declaration(
                    declaration.name.to_owned(),
                    declaration.profile,
                )
            };
            let locus = region(
                &declaration.source,
                locator.clock_span(&declaration.source, declaration.span),
            );
            let Some(clock) = get_for_source(clocks, &declaration.source, declaration.clock) else {
                if matches!(missing, MissingSelections::Defer) {
                    continue;
                }
                return Err(emit_refusal(
                    fsl_package_base::internal::clock_selection_refusal(
                        ClockSelectionCause::MissingClockSelection,
                        declaration.clock.to_owned(),
                        Some(at_fault()),
                        None,
                        None,
                    ),
                    locus,
                ));
            };
            if clock_kind(clock) != expected {
                return Err(emit_refusal(
                    fsl_package_base::internal::clock_selection_refusal(
                        ClockSelectionCause::ClockKindMismatch,
                        declaration.clock.to_owned(),
                        Some(at_fault()),
                        Some(clock_kind(clock)),
                        None,
                    ),
                    locus,
                ));
            }
            used.insert((
                is_program_source(clocks, &declaration.source),
                declaration.clock.to_owned(),
            ));
            vec![(None, clock.clone())]
        };
        for (trace, clock) in clocks {
            let selection = W::selection(
                declaration.source.clone(),
                declaration.span,
                clock,
            );
            selections.push(
                fsl_package_base::internal::temporal_clock_selection_with_trace(
                    selection,
                    trace.map(Into::into),
                ),
            );
        }
    }
    Ok(selections)
}

/// What the parsed units of one checked package tell a clock selection that
/// its checked graph does not: where each `temporal` clause's or protocol
/// `await`'s clock argument, or a finite hyper clause's domain binder, is,
/// which locates a refusal. Built before the check consumes the parsed units.
#[derive(Clone, Debug, Default)]
pub(crate) struct ClockLocator {
    /// Each clock-bearing declaration's source, declaration span and role span.
    clocks: Vec<(RawSourceRef, Span, Span)>,
}

impl ClockLocator {
    pub(crate) fn new<'a>(parsed: impl IntoIterator<Item = &'a ParsedUnitSource>) -> Self {
        let mut locator = Self::default();
        for unit in parsed {
            let source = unit.source().reference();
            for form in unit.unit().forms() {
                match form.form() {
                    fsl_forms::DeclarationForm::Temporal(clause) => {
                        if let Some(clock) = &clause.clock {
                            locator
                                .clocks
                                .push((source.clone(), form.span(), clock.span));
                        }
                    }
                    fsl_forms::DeclarationForm::Protocol(protocol) => {
                        for await_form in &protocol.awaits {
                            locator.clocks.push((
                                source.clone(),
                                await_form.span,
                                await_form.clock.span,
                            ));
                        }
                    }
                    fsl_forms::DeclarationForm::HyperFinite(hyper) => locator.clocks.push((
                        source.clone(),
                        form.span(),
                        hyper.domain.variable.span,
                    )),
                    _ => {}
                }
            }
        }
        locator
    }

    /// The span of a declaration's clock role at `span` in `source`, or
    /// `span` itself when no parsed declaration matches.
    fn clock_span(&self, source: &RawSourceRef, span: Span) -> Span {
        self.clocks
            .iter()
            .find(|(at, declaration, _)| at == source && *declaration == span)
            .map_or(span, |(_, _, clock)| *clock)
    }
}

/// A clock-selection refusal at stage `emit`, located at `region`.
fn emit_refusal(
    refusal: ClockSelectionRefusal,
    region: Option<SourceRegion>,
) -> Box<CompileRefusal> {
    Box::new(CompileRefusal::Emit(
        EmitRefusal::ClockSelection(Box::new(refusal)),
        region,
    ))
}

/// Every clock-bearing declaration of `package`'s own graph, in source
/// order: its temporal clauses, hyper clauses, finite trace-set hyper
/// clauses, protocol `await`s and `compensate` templates.
fn declarations(
    package: &pkg::CheckedPackage,
) -> Result<Vec<Declaration<'_>>, filament_canonical::Error> {
    let graph = package.checker_record();
    let mut declarations = Vec::new();
    for (node, facts) in graph
        .checked()
        .temporal_clauses()
        .iter()
        .zip(graph.temporal_clause_facts())
    {
        let clause = node.clause();
        let Some(source) = graph
            .checked()
            .occurrences()
            .resolve(&node.identity().clone(), node.claim())
            .and_then(|location| graph.region(location))
            .map(|region| region.source().clone())
        else {
            continue;
        };
        declarations.push(Declaration {
            name: clause.name(),
            profile: clause.profile(),
            clock: clause.clock(),
            model: match &clause.over().1 {
                ValueType::Reference(object) => {
                    Some(vec![Some(subject_authority(object.original())?)])
                }
                _ => None,
            },
            trace_aliases: None,
            source,
            span: facts.span(),
        });
    }
    // FR-640: a hyper clause ranges over its models' behaviours, so each
    // quantified trace takes its binding from its own quantifier's model.
    // That trace's sequence authority is the declaration identity text of
    // the object type the clause's parameters bind for that model, the same
    // text a single-trace clause over that type uses; `None` when the
    // parameters bind no one type of it.
    for (hyper, hyper_facts) in graph
        .checked()
        .hyper_clauses()
        .iter()
        .zip(graph.hyper_clause_facts())
    {
        let Some(source) = hyper
            .occurrence()
            .and_then(|occurrence| {
                graph
                    .checked()
                    .occurrences()
                    .resolve(&occurrence.node().clone(), occurrence.origin())
            })
            .and_then(|location| graph.region(location))
            .map(|region| region.source().clone())
        else {
            continue;
        };
        let traces = hyper
            .quantifiers()
            .iter()
            .map(|quantifier| -> Result<_, filament_canonical::Error> {
                let mut types = hyper
                    .parameters()
                    .iter()
                    .filter(|parameter| parameter.alias() == quantifier.model_alias())
                    .map(|parameter| subject_authority(parameter.object().original()))
                    .collect::<Result<Vec<_>, _>>()?;
                types.sort();
                types.dedup();
                Ok(match types.as_slice() {
                    [only] => Some(only.clone()),
                    _ => None,
                })
            })
            .collect::<Result<Vec<_>, filament_canonical::Error>>()?;
        declarations.push(Declaration {
            name: hyper.name(),
            profile: hyper.profile(),
            clock: "model-steps",
            model: Some(traces),
            trace_aliases: Some(
                hyper
                    .quantifiers()
                    .iter()
                    .map(|quantifier| quantifier.variable().to_owned())
                    .collect(),
            ),
            source,
            span: hyper_facts.span(),
        });
    }
    for hyper in graph.finite_hyper_clauses() {
        let source = hyper
            .occurrence()
            .and_then(|occurrence| {
                graph
                    .checked()
                    .occurrences()
                    .resolve(&occurrence.node().clone(), occurrence.origin())
            })
            .and_then(|location| graph.region(location))
            .map(|region| region.source().clone())
            .unwrap_or_else(|| graph.source().clone());
        declarations.push(Declaration {
            name: hyper.name(),
            profile: hyper.profile(),
            clock: hyper.domain_clock(),
            model: None,
            trace_aliases: None,
            source,
            span: hyper.span(),
        });
    }
    for (protocol, facts) in graph
        .checked()
        .protocols()
        .iter()
        .zip(graph.protocol_facts())
    {
        for (index, await_form) in protocol.awaits().iter().enumerate() {
            let Some(profile) = await_form.profile() else {
                continue;
            };
            let Some(span) = facts.await_span(index) else {
                continue;
            };
            declarations.push(Declaration {
                name: await_form.name(),
                profile,
                clock: await_form.clock(),
                model: None,
                trace_aliases: None,
                source: graph.source().clone(),
                span,
            });
        }
        for (index, template) in protocol.obligations().compensations().iter().enumerate() {
            let Some(profile) = template.temporal_profile() else {
                continue;
            };
            let Some(span) = facts.compensation_span(index) else {
                continue;
            };
            declarations.push(Declaration {
                name: template.name(),
                profile,
                clock: template.clock(),
                model: None,
                trace_aliases: None,
                source: graph.source().clone(),
                span,
            });
        }
    }
    declarations.sort_by(|left, right| {
        (&left.source, left.span.start).cmp(&(&right.source, right.span.start))
    });
    Ok(declarations)
}

/// One clock-bearing declaration of the checked graph.
struct Declaration<'a> {
    name: &'a str,
    profile: TemporalProfile,
    clock: &'a str,
    /// For a declaration that reads its binding from a model, the sequence
    /// authority of each trace it quantifies: one for a single-trace clause,
    /// one per quantifier for a hyper clause, `None` where it is not
    /// determined. `None` over a trace subject and for a `compensate`
    /// template.
    model: Option<Vec<Option<String>>>,
    trace_aliases: Option<Vec<String>>,
    source: RawSourceRef,
    span: Span,
}

/// FR-640: each configured model trace's derived clock and, for hyper
/// clauses, its quantifier alias. `None` means the profile and binding do not
/// configure any trace. An event-position trace with no determined sequence
/// authority refuses as `unsupported_construct`/`not-yet-implemented`.
type DerivedConfigurations = Vec<(Option<String>, ClockConfiguration)>;

fn derived_configurations(
    declaration: &Declaration<'_>,
    traces: &[Option<String>],
) -> Result<Option<DerivedConfigurations>, Box<CompileRefusal>> {
    let mut derived = Vec::with_capacity(traces.len());
    for (index, authority) in traces.iter().enumerate() {
        let clock = match authority {
            Some(authority) => {
                model_configuration(declaration.profile, declaration.clock, authority)
            }
            None if declaration.profile == TemporalProfile::EventPositionFalseExtension => {
                return Err(per_trace_clocks(declaration));
            }
            None => model_configuration(declaration.profile, declaration.clock, ""),
        };
        if let Some(clock) = clock {
            let trace = declaration
                .trace_aliases
                .as_ref()
                .and_then(|aliases| aliases.get(index))
                .cloned();
            derived.push((trace, clock));
        }
    }
    Ok((!derived.is_empty()).then_some(derived))
}

/// Refuse an event-position model trace whose parameters do not identify one
/// sequence authority for that trace.
fn per_trace_clocks(declaration: &Declaration<'_>) -> Box<CompileRefusal> {
    Box::new(CompileRefusal::Emit(
        EmitRefusal::PerTraceClockConfigurations {
            declaration: declaration.name.to_owned(),
        },
        region(&declaration.source, declaration.span),
    ))
}

/// The `kind` of the configuration a declaration under `profile` takes a
/// selection for: a timed declaration over a record trace subject takes a
/// `timed` one (FR-640, FR-933); over a model it binds `model-time` and
/// derives none.
fn configured_kind(profile: TemporalProfile) -> Option<&'static str> {
    profile_clock_kind(profile)
}

/// The sequence authority of a temporal clause over the model object type
/// `subject`: the type's declaration identity text.
fn subject_authority(
    subject: &filament_exact::OriginalDeclarationKey,
) -> Result<String, filament_canonical::Error> {
    fsl_semantics::model::key::declaration_identity_text(&DeclarationKey {
        package: subject.package().to_owned(),
        node: subject.node().to_owned(),
    })
}

fn canonical_identity_refusal(error: filament_canonical::Error) -> Box<CompileRefusal> {
    Box::new(CompileRefusal::CanonicalIdentity(error))
}

/// FR-640 "Behavior": the configuration a declaration over a model subject
/// derives from the model's binding `clock` under `profile`. The model's step
/// sequence is the authoritative sequence, so each step is one event, one
/// sample of period one step, or one time stamp one step after the last.
/// `None` for a binding the table does not configure: infinite-trace reads
/// the trace's own positions, a `model-time` binding outside the timed
/// profile is FR-233's refusal, and the timed configuration waits on the
/// contract's `timed` clock kind.
fn model_configuration(
    profile: TemporalProfile,
    clock: &str,
    authority: &str,
) -> Option<ClockConfiguration> {
    let step = || Box::<str>::from("step");
    match (profile, clock) {
        (TemporalProfile::EventPositionFalseExtension, "model-steps") => {
            Some(ClockConfiguration::EventPosition {
                sequence_authority: authority.into(),
            })
        }
        (TemporalProfile::FixedSampleFalseExtension, "model-steps") => {
            Some(ClockConfiguration::FixedSample {
                epoch: ClockExactNumber::Integer {
                    decimal: "0".into(),
                },
                period: ClockExactNumber::Integer {
                    decimal: "1".into(),
                },
                unit: step(),
            })
        }
        (TemporalProfile::TimestampedEventFiniteWindow, "model-steps") => {
            Some(ClockConfiguration::TimestampedEvent {
                timestamp_unit: step(),
            })
        }
        _ => None,
    }
}

/// Resolve a missing S3 clock against the by-name request: a supplied member
/// of another kind is a kind mismatch, including in a later refusal.
#[implements("FR-503-AC-8", "FR-640-AC-3")]
pub(crate) fn normalize_check_clock_refusals(
    clocks: &RequestClocks,
    refusals: &mut [fsl_semantics::check::SemanticCheckRefusal],
) {
    use fsl_semantics::check::{CheckCause, ClockSelectionFault, TemporalCause};

    for refusal in refusals {
        let CheckCause::Temporal(cause) = &mut *refusal.cause else {
            continue;
        };
        let TemporalCause::ClockSelection { fault, clock, .. } = &mut **cause else {
            continue;
        };
        if matches!(fault, ClockSelectionFault::MissingClockSelection) {
            if let Some(member) = clocks.get(clock) {
                *fault = ClockSelectionFault::ClockKindMismatch {
                    supplied: clock_kind(member),
                };
            }
        }
    }
}

/// FR-640, FR-933: the stage-`emit` clock-selection refusal of a check
/// refusal `refusal` that S3 gave a role-clock timed clause for want of a
/// fitting `timed` configuration, when the request's `clocks` member is the
/// configuration's source; `None` for any other refusal. A member S3 did not
/// read (of another kind) is normalized before this projection.
#[implements("FR-503-AC-8", "FR-640-AC-3")]
pub(crate) fn check_clock_refusal(
    refusal: &fsl_semantics::check::SemanticCheckRefusal,
    regions: &fsl_semantics::check::DeclarationRegions,
) -> Option<Box<CompileRefusal>> {
    use fsl_semantics::check::{CheckCause, ClockSelectionFault, TemporalCause};

    let CheckCause::Temporal(cause) = &*refusal.cause else {
        return None;
    };
    let TemporalCause::ClockSelection {
        fault,
        clock,
        declaration,
        profile,
        ..
    } = &**cause
    else {
        return None;
    };
    let (cause, supplied, unit) = match fault {
        ClockSelectionFault::MissingClockSelection => {
            (ClockSelectionCause::MissingClockSelection, None, None)
        }
        ClockSelectionFault::ClockKindMismatch { supplied } => (
            ClockSelectionCause::ClockKindMismatch,
            Some(*supplied),
            None,
        ),
        ClockSelectionFault::UnknownClockUnit { unit } => (
            ClockSelectionCause::UnknownClockUnit,
            None,
            Some(unit.clone()),
        ),
        ClockSelectionFault::ClockUnitDimension { unit } => (
            ClockSelectionCause::ClockUnitDimension,
            None,
            Some(unit.clone()),
        ),
    };
    Some(emit_refusal(
        fsl_package_base::internal::clock_selection_refusal(
            cause,
            clock.clone(),
            Some(fsl_package_base::internal::clock_selection_declaration(
                declaration.clone(),
                *profile,
            )),
            supplied,
            unit,
        ),
        regions.refusal_region(refusal),
    ))
}

#[cfg(test)]
mod replay_clock_tests {
    use super::*;
    use filament_contract_model::ClockConfiguration;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-640-AC-11")]
    fn replay_clock_names_are_scoped_to_program_and_dependency_sources() {
        let program =
            fsl_foundation::source::provenance::RawSourceRef::new("test", "program").unwrap();
        let library =
            fsl_foundation::source::provenance::RawSourceRef::new("test", "library").unwrap();
        let program_clock = ClockConfiguration::TimestampedEvent {
            timestamp_unit: "ms".into(),
        };
        let dependency_clock = ClockConfiguration::TimestampedEvent {
            timestamp_unit: "s".into(),
        };
        let clocks = RequestClocks::for_replay(
            ("test".into(), "program".into()),
            BTreeMap::from([("shared".into(), program_clock.clone())]),
            BTreeMap::from([("shared".into(), dependency_clock.clone())]),
        )
        .unwrap();

        assert_eq!(
            get_for_source(&clocks, &program, "shared"),
            Some(&program_clock)
        );
        assert_eq!(
            get_for_source(&clocks, &library, "shared"),
            Some(&dependency_clock)
        );
        assert_eq!(get_for_source(&clocks, &library, "program-only"), None);
    }
}
