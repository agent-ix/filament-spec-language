// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked association between a bounded exact query and its native decoder.

use std::collections::BTreeMap;

use filament_exact::{length_amount, Integer, Rational, Stop, Value};
use fsl_eval::smt::{
    encode_exact_model_candidate, ExactModelFailure, ExactModelQuery, ExactModelUndefined,
    ExactModelValue,
};
use fsl_replay::{
    CheckItem, CounterexampleKind, ModelStep, SmtProofBasis, SubjectPackage,
    TemporalCounterexample, UndefinedEvaluation, UndefinedLocus, UndefinedSite,
};
use ix_trace_rs::implements;

use super::super::{parse_scalar_value, read_smt_model, ScalarSexp, SCALAR_MODEL_MAX_DIGITS};
use super::{
    model_symbol, BoundSmtProofRequest, EvalContext, TemporalSmtFailure, TemporalSmtSelection,
};
use crate::model_check::smt::certificate_model_subject;

/// One qualification-only exact temporal attempt made from the checked selection.
pub struct ExactTemporalModelInvocation<'a> {
    bound: BoundSmtProofRequest<'a>,
    basis: SmtProofBasis,
    query: ExactModelQuery<'a>,
}

/// Why a selected exact attempt could not supply a model candidate.
#[derive(Debug)]
pub enum ExactTemporalModelFailure {
    /// Original subject, basis or encoding refusal from the temporal owner.
    Selection(TemporalSmtFailure),
    /// Solver output is unavailable, malformed, duplicated or improperly sorted.
    MalformedModel,
    /// Original native parse or storage stop.
    DecodeStopped(Stop),
    /// Original native recovery refusal or incomplete result.
    Recovery(Box<ExactModelFailure>),
    /// The attempt used different submitted bytes or a different request item.
    #[cfg(feature = "test-support")]
    AttemptAssociation,
    /// The original provider answer association or accounting refusal.
    #[cfg(feature = "test-support")]
    Answer(super::TemporalSmtAnswerRefusal),
}

impl TemporalSmtSelection<'_> {
    /// Prepare the model-only route for exact-family qualification. The attempt
    /// owns the checked request association and cannot settle a production proof.
    /// # Errors
    /// The provider lacks the host grant, the selection is outside the exact
    /// bounded fragment, or preparation refused or stopped under the original
    /// request.
    #[implements("FR-315-AC-68")]
    pub fn exact_model_qualification(
        &self,
        exec: &mut EvalContext<'_>,
    ) -> Result<ExactTemporalModelInvocation<'_>, ExactTemporalModelFailure> {
        let selection = ExactTemporalModelFailure::Selection;
        if !self.trusted_linked_smt_grant {
            return Err(selection(TemporalSmtFailure::ExactModelRegistration));
        }
        let basis = self.proof_basis();
        let SmtProofBasis::BoundedComplete { depth } = basis else {
            return Err(selection(TemporalSmtFailure::Encoding(
                fsl_eval::smt::Refusal::ItemForm {
                    form: "an exact model item without the bounded-complete proof basis",
                }
                .into(),
            )));
        };
        let bound = self
            .bind(exec)
            .map_err(|cause| selection(TemporalSmtFailure::Subject(cause)))?
            .ok_or_else(|| selection(TemporalSmtFailure::NoSubject))?;
        let request = bound.certificate_request();
        let (SubjectPackage::Source { package, .. }, CheckItem::Clause { claim }) =
            (request.subject.package, request.item)
        else {
            return Err(selection(TemporalSmtFailure::NoSubject));
        };
        let node = package
            .checked()
            .temporal_clauses()
            .iter()
            .find(|node| node.identity() == claim.node() && node.claim() == claim.origin())
            .ok_or_else(|| selection(TemporalSmtFailure::NoSubject))?;
        if !event_position_selection(package, node, request.temporal_clock_selections) {
            return Err(selection(TemporalSmtFailure::Encoding(
                fsl_eval::smt::Refusal::Profile.into(),
            )));
        }
        let subject = certificate_model_subject(&request.subject, exec)
            .map_err(|cause| selection(TemporalSmtFailure::Subject(cause)))?;
        let query = encode_exact_model_candidate(
            &subject,
            node.clause(),
            depth,
            &request.smt_encoding,
            exec,
        )
        .map_err(|cause| selection(TemporalSmtFailure::Encoding(cause)))?;
        Ok(ExactTemporalModelInvocation {
            bound,
            basis,
            query,
        })
    }
}

fn event_position_selection(
    package: &fsl_package::CheckedPackage,
    node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
    selections: &[fsl_package_base::TemporalClockSelection],
) -> bool {
    let record = package.checker_record();
    let Some(facts) = record.temporal_clause_facts_of(node) else {
        return false;
    };
    let Some(region) = record
        .checked()
        .occurrences()
        .resolve(node.identity(), node.claim())
        .and_then(|location| record.region(location))
    else {
        return false;
    };
    let mut selected = selections
        .iter()
        .filter(|row| row.declaration_span == facts.span() && &row.source == region.source());
    let Some(row) = selected.next() else {
        return false;
    };
    selected.next().is_none()
        && row.trace.is_none()
        && exact_event_clock(&row.clock)
        && row.definition
            == fsl_package::temporal_clock_selection(
                row.source.clone(),
                row.declaration_span,
                row.clock.clone(),
            )
            .definition
}

fn exact_event_clock(clock: &filament_contract_model::ClockConfiguration) -> bool {
    matches!(
        clock,
        filament_contract_model::ClockConfiguration::EventPosition { .. }
    ) && fsl_package_base::clock_configuration_invalid_field(clock).is_none()
}

#[cfg(test)]
mod tests {
    use filament_contract_model::ClockConfiguration;
    use filament_semantic_value::selection::MAX_SELECTION_IDENTITY_BYTES;
    use ix_trace_rs::trace;

    use super::exact_event_clock;

    #[trace("FR-315-AC-67")]
    #[test]
    fn exact_model_clock_refuses_a_nonempty_oversized_authority() {
        let authority =
            |sequence_authority| ClockConfiguration::EventPosition { sequence_authority };
        assert!(exact_event_clock(&authority("order-events".into())));
        assert!(!exact_event_clock(&authority(
            "a".repeat(MAX_SELECTION_IDENTITY_BYTES + 1).into(),
        )));
    }
}

impl ExactTemporalModelInvocation<'_> {
    /// Canonical bytes for this model-only solver attempt.
    pub fn query(&self) -> &[u8] {
        self.query.bytes()
    }

    /// The checked proof basis of the attempt, including its original bound.
    pub fn basis(&self) -> SmtProofBasis {
        self.basis
    }

    /// The exact checked item associated with the query and decoder.
    pub fn item(&self) -> CheckItem<'_> {
        self.bound.certificate_request().item
    }

    /// Decode only this invocation's exact layout. A candidate still needs
    /// ordinary native replay before a verdict can be recorded.
    /// # Errors
    /// Invalid model evidence, a caller stop, or a native refusal.
    pub fn counterexample(
        &self,
        raw: &[u8],
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<Box<TemporalCounterexample>>, ExactTemporalModelFailure> {
        decode_candidate(&self.query, raw, exec)
    }

    /// Exercise the same decoder for a qualification query with an independent
    /// native verdict and no linked registration or settlement authority.
    #[cfg(feature = "test-support")]
    pub fn decode_qualification_model(
        query: &ExactModelQuery<'_>,
        raw: &[u8],
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<Box<TemporalCounterexample>>, ExactTemporalModelFailure> {
        decode_candidate(query, raw, exec)
    }

    /// Attach this checked model attempt to its original provider item for
    /// qualification through ordinary counterexample replay. The invocation
    /// is consumed. The submitted bytes must match the invocation and the
    /// captured solver output must identify itself as SAT.
    /// # Errors
    /// The association differs, the solver model refused, or the ordinary
    /// answer owner could not admit the recovered candidate.
    #[cfg(feature = "test-support")]
    #[implements("FR-315-AC-68")]
    pub fn qualification_counterexample_answer(
        self,
        request: &super::ProviderRequest<'_>,
        index: super::RequestIndex,
        submitted: &[u8],
        captured: &[u8],
        cross_check: super::CrossCheckRun,
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<super::ProviderAnswer>, ExactTemporalModelFailure> {
        use ExactTemporalModelFailure::{Answer, AttemptAssociation, MalformedModel};
        let Some(super::ProviderTarget::Temporal(selected)) = request.targets().get(index.get())
        else {
            return Err(AttemptAssociation);
        };
        if !self
            .bound
            .belongs_to_provider_selection(&selected.selected.binding)
            || self.query() != submitted
        {
            return Err(AttemptAssociation);
        }
        let SmtProofBasis::BoundedComplete { depth } = self.basis else {
            return Err(AttemptAssociation);
        };
        if std::str::from_utf8(captured)
            .ok()
            .and_then(|text| text.split_ascii_whitespace().next())
            != Some("sat")
        {
            return Err(MalformedModel);
        }
        self.counterexample(captured, exec)?
            .map(|candidate| {
                request
                    .attach_temporal_smt_counterexample(
                        index,
                        &self.bound,
                        super::SmtQueryKind::Unrolling { depth },
                        candidate,
                        cross_check,
                        super::CounterexampleAuthorization::ExactQualification,
                    )
                    .map_err(Answer)
            })
            .transpose()
    }
}

fn decode_candidate(
    query: &ExactModelQuery<'_>,
    raw: &[u8],
    exec: &mut EvalContext<'_>,
) -> Result<Option<Box<TemporalCounterexample>>, ExactTemporalModelFailure> {
    use ExactTemporalModelFailure::{DecodeStopped, MalformedModel, Recovery};
    let (entries, _tree) = read_smt_model(raw, exec)
        .map_err(DecodeStopped)?
        .map_err(|_| MalformedModel)?;
    let _rows = exec
        .builder()
        .reserve(length_amount(entries.len()).saturating_mul(128))
        .map_err(DecodeStopped)?;
    let mut model = BTreeMap::new();
    for entry in &entries {
        exec.bounds().poll().map_err(DecodeStopped)?;
        let (name, value) = model_constant(entry, exec)?.ok_or(MalformedModel)?;
        if model.insert(name, value).is_some() {
            return Err(MalformedModel);
        }
    }
    let Some(mut prefix) = query
        .recover(|name| model.get(model_symbol(name)), exec)
        .map_err(|cause| Recovery(Box::new(cause)))?
    else {
        return Ok(None);
    };
    let kind = match prefix.undefined.take() {
        Some(ExactModelUndefined::Atom {
            position,
            state,
            atom,
            cause,
        }) => CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation {
            site: UndefinedSite {
                position,
                state_key: state,
                locus: UndefinedLocus::Atom(atom),
                transition: None,
                time: None,
            },
            cause,
        }),
        Some(ExactModelUndefined::Contract {
            position,
            state,
            contract,
        }) => CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation::of_contract(
            position, state, contract,
        )),
        None => CounterexampleKind::Formula,
    };
    let mut steps = Vec::new();
    fsl_eval::automaton::grow_policy_storage(&mut steps, prefix.steps.len(), exec).map_err(
        |cause| ExactTemporalModelFailure::Selection(TemporalSmtFailure::Subject(cause)),
    )?;
    steps.extend(prefix.steps.into_iter().map(|step| ModelStep {
        transition: step.transition,
        post_state: step.post_state,
        delay: None,
    }));
    Ok(Some(Box::new(TemporalCounterexample {
        initial_state: prefix.initial_state,
        prefix: steps,
        over_binding: Some(prefix.instance),
        fairness: Vec::new(),
        kind,
        lasso: None,
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: Vec::new(),
    })))
}

fn model_constant<'a>(
    entry: &ScalarSexp<'a>,
    exec: &EvalContext<'_>,
) -> Result<Option<(&'a str, ExactModelValue)>, ExactTemporalModelFailure> {
    use ExactTemporalModelFailure::DecodeStopped;
    let ScalarSexp::List(parts) = entry else {
        return Ok(None);
    };
    let [ScalarSexp::Atom("define-fun"), ScalarSexp::Atom(name), ScalarSexp::List(args), ScalarSexp::Atom(sort), value] =
        parts.as_slice()
    else {
        return Ok(None);
    };
    if !args.is_empty() {
        return Ok(None);
    }
    let value = match *sort {
        "Int" => {
            match parse_scalar_value(value, SCALAR_MODEL_MAX_DIGITS, exec).map_err(DecodeStopped)? {
                Ok(Value::Integer(value)) => Some(ExactModelValue::Int(value)),
                _ => None,
            }
        }
        "Bool" => match value {
            ScalarSexp::Atom("true") => Some(ExactModelValue::Bool(true)),
            ScalarSexp::Atom("false") => Some(ExactModelValue::Bool(false)),
            _ => None,
        },
        "Real" => real_value(value, exec)
            .map_err(DecodeStopped)?
            .map(ExactModelValue::Real),
        _ => None,
    };
    Ok(value.map(|value| (model_symbol(name), value)))
}

fn real_value(sexp: &ScalarSexp<'_>, exec: &EvalContext<'_>) -> Result<Option<Rational>, Stop> {
    let (sexp, negative) = read_sign(sexp);
    let (numerator, denominator) = match sexp {
        ScalarSexp::Atom(text) => {
            let Some((value, places)) = decimal_numeral(text, negative, exec)? else {
                return Ok(None);
            };
            (
                value,
                Integer::power_of_ten(length_amount(places), exec.bounds(), exec.builder())?,
            )
        }
        ScalarSexp::List(parts) => {
            let [ScalarSexp::Atom("/"), left, right] = parts.as_slice() else {
                return Ok(None);
            };
            let Some(numerator) = integral_real(left, negative, exec)? else {
                return Ok(None);
            };
            let Some(denominator) = integral_real(right, false, exec)? else {
                return Ok(None);
            };
            (numerator, denominator)
        }
    };
    if denominator.is_zero() {
        return Ok(None);
    }
    Rational::from_parts(&numerator, &denominator, exec.bounds(), exec.builder()).map(Some)
}

fn read_sign<'s, 'a>(sexp: &'s ScalarSexp<'a>) -> (&'s ScalarSexp<'a>, bool) {
    if let ScalarSexp::List(parts) = sexp {
        if let [ScalarSexp::Atom("-"), inner] = parts.as_slice() {
            return (inner, true);
        }
    }
    (sexp, false)
}

fn integral_real(
    sexp: &ScalarSexp<'_>,
    negative: bool,
    exec: &EvalContext<'_>,
) -> Result<Option<Integer>, Stop> {
    let (sexp, negated) = read_sign(sexp);
    let ScalarSexp::Atom(text) = sexp else {
        return Ok(None);
    };
    let integer = if let Some((integer, decimal)) = text.split_once('.') {
        if decimal.is_empty()
            || !decimal.bytes().all(|byte| byte == b'0')
            || text.len() > SCALAR_MODEL_MAX_DIGITS
        {
            return Ok(None);
        }
        integer
    } else {
        text
    };
    Ok(decimal_numeral(integer, negative ^ negated, exec)?.map(|(value, _)| value))
}

fn decimal_numeral(
    text: &str,
    negative: bool,
    exec: &EvalContext<'_>,
) -> Result<Option<(Integer, usize)>, Stop> {
    if text.len() > SCALAR_MODEL_MAX_DIGITS {
        return Ok(None);
    }
    let (whole, fraction) = match text.split_once('.') {
        Some((whole, fraction)) if !fraction.is_empty() => (whole, fraction),
        Some(_) => return Ok(None),
        None => (text, ""),
    };
    if whole.is_empty()
        || (whole.len() > 1 && whole.starts_with('0'))
        || !whole
            .bytes()
            .chain(fraction.bytes())
            .all(|byte| byte.is_ascii_digit())
    {
        return Ok(None);
    }
    let _spelling = exec
        .builder()
        .reserve(length_amount(text.len()).saturating_add(1))?;
    let significant_whole = whole.trim_start_matches('0');
    let significant_fraction = if significant_whole.is_empty() {
        fraction.trim_start_matches('0')
    } else {
        fraction
    };
    if significant_whole.is_empty() && significant_fraction.is_empty() {
        return Ok(Some((Integer::zero(), fraction.len())));
    }
    let sign = if negative { "-" } else { "" };
    let digits = format!("{sign}{significant_whole}{significant_fraction}");
    let numerator = Integer::parse_canonical(&digits, exec.bounds(), exec.builder())?;
    Ok(Some((numerator, fraction.len())))
}
