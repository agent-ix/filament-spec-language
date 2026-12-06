// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original record ownership; no H-production or wire-projection oracle.

use super::*;
use filament_exact::{Cancel, CancelCause, ScalarLimits};
use fsl_foundation::budget::{
    BudgetStop, DiagnosticGrant, DiagnosticStop, DiagnosticWarningStream,
};
use fsl_foundation::diagnostic::DiagnosticEvaluation;
use fsl_semantics::model::object_environment::ReferenceOrigins;
use ix_trace_rs::trace;

// The native evaluation deliberately has no Clone / Eq / Serialize capability.
// Record transfer must not add any of those bounds to the original value.
type OriginalStream =
    DiagnosticWarningStream<ModelTransition, DiagnosticEvaluation<ReferenceOrigins>>;

fn settled() -> ModelCheckRecord {
    settle(
        &ModelCheckOutcome::<ModelTransition>::BoundReached {
            depth: 0,
            stats: RunStats::default(),
        },
        &ModelCheckLimits::default(),
        |_| panic!("a bound-reached record checks no certificate"),
        |_| panic!("a bound-reached record replays no counterexample"),
    )
}

fn zero_grant() -> DiagnosticGrant {
    DiagnosticGrant {
        retained_bytes: 0,
        scalar_limits: ScalarLimits {
            integer_bits: 0,
            decimal_digits: 0,
            scale_expansion: 0,
            text_input_bytes: 0,
            text_scalars: 0,
            normalized_scalars: 0,
            unit_edges: 0,
            value_occurrences: 0,
            work_units: 0,
            result_units: 0,
        },
        max_candidates: 0,
    }
}

fn assert_original_denial(stream: &OriginalStream) {
    let DiagnosticWarningStream::Incomplete {
        warnings,
        cause:
            DiagnosticEvaluation::Stopped {
                cause: DiagnosticStop::Budget(BudgetStop::Limit(original)),
                location: None,
                locus: None,
            },
        usage,
    } = stream
    else {
        panic!("the original unlocated retained-byte denial stays native and incomplete");
    };
    assert_eq!(warnings.len(), 1, "preserve the supplied transport prefix");
    assert_eq!(
        original.setting(),
        fsl_foundation::Setting::AnalysisRetainedBytes
    );
    assert_eq!(original.configured_bound(), 0);
    assert_eq!(usage.retained_bytes, 0);
    assert_eq!(usage.work_units, 0);
}

#[trace("FR-226-AC-6", "FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn original_nonclone_incomplete_moves_through_records_and_survives_conversion_denial() {
    let expected_model = settled();
    let expected_terminal = expected_model
        .into_terminal(RequestIndex::new(0), BackendId::new("en-1"))
        .expect("ordinary bound settlement");
    let expected_item = crate::OutcomeItem::from_terminal(&expected_terminal);

    // These are supplied transport inputs, prepared before the denial. This
    // control does not claim that H validated this pair or that its production
    // cost was zero. Each actual native transition is created by its owner.
    let limits = filament_canonical::Limits::new(1024);
    let load = ModelTransition::new(r#""Cell::load""#.to_owned(), None, vec![], limits)
        .expect("canonical supplied native load");
    let store = ModelTransition::new(r#""Cell::store""#.to_owned(), None, vec![], limits)
        .expect("canonical supplied native store");
    let warnings = vec![RecordWarning::LoadBufferingShape { load, store }];
    let original_prefix_storage = warnings.as_ptr();

    let cancel = Cancel::new();
    let grant = zero_grant();
    let owner = grant.budget(&cancel);
    let original = owner.retain(1).expect_err("actual original owner denial");
    let stream: OriginalStream = DiagnosticWarningStream::Incomplete {
        warnings,
        cause: DiagnosticEvaluation::Stopped {
            cause: DiagnosticStop::Budget(original),
            location: None,
            locus: None,
        },
        usage: owner.usage(),
    };
    let mut model = settled()
        .try_map_load_buffering_diagnostics(|previous| {
            assert!(previous.is_none());
            Ok::<
                _,
                (
                    Option<crate::RecordedDiagnosticStream>,
                    core::convert::Infallible,
                ),
            >(Some(stream))
        })
        .expect("move original native stream without a shared allocation");
    assert_original_denial(model.load_buffering_diagnostics.as_ref().unwrap());

    owner.cancel(CancelCause::Deadline);
    model = match model.try_map_load_buffering_diagnostics::<crate::RecordedDiagnosticStream, _>(
        |original| {
            let projection = owner.retain(1).expect_err("real later projection denial");
            Err((original, projection))
        },
    ) {
        Err((model, BudgetStop::Cancelled(CancelCause::Deadline))) => model,
        _ => panic!("the separate projection refusal returns the same original native record"),
    };
    assert_original_denial(model.load_buffering_diagnostics.as_ref().unwrap());

    let mut native = None;
    let model = model
        .try_map_load_buffering_diagnostics(|original| {
            native = original;
            Ok::<_, (Option<OriginalStream>, core::convert::Infallible)>(
                None::<crate::RecordedDiagnosticStream>,
            )
        })
        .expect("move the field out; keep all original model verdict and evidence fields");
    assert_eq!(model, expected_model);

    let terminal = model
        .into_terminal(RequestIndex::new(0), BackendId::new("en-1"))
        .expect("same main verdict conversion")
        .try_map_load_buffering_diagnostics(|previous| {
            assert!(previous.is_none());
            Ok::<
                _,
                (
                    Option<crate::RecordedDiagnosticStream>,
                    core::convert::Infallible,
                ),
            >(native.take())
        })
        .expect("move the same native input into the original terminal holder");
    assert_original_denial(terminal.load_buffering_diagnostics().unwrap());
    let terminal = terminal
        .try_map_load_buffering_diagnostics(|original| {
            native = original;
            Ok::<_, (Option<OriginalStream>, core::convert::Infallible)>(
                None::<crate::RecordedDiagnosticStream>,
            )
        })
        .expect("move the native field back out without copying it");
    assert_eq!(terminal, expected_terminal);

    let item = crate::OutcomeItem::from_terminal(&terminal)
        .try_map_load_buffering_diagnostics(|previous| {
            assert!(previous.is_none());
            Ok::<
                _,
                (
                    Option<crate::RecordedDiagnosticStream>,
                    core::convert::Infallible,
                ),
            >(native.take())
        })
        .expect("the same OutcomeItem owns a native diagnostic field");
    let stream = item.load_buffering_diagnostics().unwrap();
    assert_original_denial(stream);
    let DiagnosticWarningStream::Incomplete { warnings, .. } = stream else {
        unreachable!("assert_original_denial checked the discriminant");
    };
    assert_eq!(
        warnings.as_ptr(),
        original_prefix_storage,
        "storage proof only: no prefix copy"
    );
    let item = item
        .try_map_load_buffering_diagnostics(|original| {
            native = original;
            Ok::<_, (Option<OriginalStream>, core::convert::Infallible)>(
                None::<crate::RecordedDiagnosticStream>,
            )
        })
        .expect("preserve all original outcome fields");
    assert_eq!(item, expected_item);
    assert_original_denial(native.as_ref().unwrap());
    assert_eq!(
        owner.usage().retained_bytes,
        0,
        "record moves allocate no diagnostic envelope"
    );
}

#[trace("FR-226-AC-6", "FSpec-FR-331-AC-79")]
#[test]
fn projected_record_capabilities_and_absence_are_preserved() {
    fn serializable<T: serde::Serialize>() {}
    serializable::<crate::OutcomeItem>();
    fn projected_encoding<T: crate::outcome::ProjectedDiagnosticEncoding>() {}
    projected_encoding::<crate::RecordedDiagnosticStream>();
    let _default_getter: fn(&crate::TerminalRecord) -> Option<&crate::RecordedDiagnosticStream> =
        crate::TerminalRecord::load_buffering_diagnostics;

    let expected = settled();
    assert!(expected.load_buffering_diagnostics.is_none());
    let recovered = settled()
        .try_map_load_buffering_diagnostics(|original| {
            assert!(original.is_none());
            Ok::<
                _,
                (
                    Option<crate::RecordedDiagnosticStream>,
                    core::convert::Infallible,
                ),
            >(original)
        })
        .expect("absence remains absence with the same projected type");
    assert!(recovered.load_buffering_diagnostics.is_none());
    assert_eq!(recovered.label, expected.label);
    assert_eq!(recovered.basis, expected.basis);
    assert_eq!(recovered.execution, expected.execution);
    assert_eq!(recovered.truth, expected.truth);
    assert_eq!(recovered.method, expected.method);
    assert_eq!(recovered.depth, expected.depth);
    assert_eq!(recovered.limits, expected.limits);
    assert_eq!(recovered.limit_reached, expected.limit_reached);
    let bound_depth = |value: &crate::TerminalValue| match value {
        crate::TerminalValue::Inconclusive(crate::InconclusiveCause::BoundReached { depth }) => {
            Some(*depth)
        }
        _ => None,
    };
    assert_eq!(bound_depth(&recovered.value), Some(0));
    assert_eq!(bound_depth(&recovered.value), bound_depth(&expected.value));
}

#[trace("FR-226-AC-6", "FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn prepared_original_targets_receive_the_native_stop_without_late_construction() {
    // All ordinary target construction and expected-value clones precede the
    // native denial. The transfer below only moves existing fields.
    let model = settled();
    let terminal = model
        .into_terminal(RequestIndex::new(0), BackendId::new("en-1"))
        .expect("original terminal prepared before diagnostics");
    let item = crate::OutcomeItem::from_terminal(&terminal);
    let expected_model = model.clone();
    let expected_terminal = terminal.clone();
    let expected_item = item.clone();
    let previous_stream = || {
        crate::RecordedDiagnosticStream::from_inline(DiagnosticWarningStream::Complete {
            warnings: Vec::new(),
            usage: fsl_foundation::budget::DiagnosticUsage {
                retained_bytes: 0,
                work_units: 0,
            },
        })
        .expect("genuine empty projected completion needs no shared allocation")
    };
    let terminal = terminal
        .try_map_load_buffering_diagnostics(|previous| {
            assert!(previous.is_none());
            Ok::<
                _,
                (
                    Option<crate::RecordedDiagnosticStream>,
                    core::convert::Infallible,
                ),
            >(Some(previous_stream()))
        })
        .expect("target's previous diagnostic is prepared before production");
    let item = item
        .try_map_load_buffering_diagnostics(|previous| {
            assert!(previous.is_none());
            Ok::<
                _,
                (
                    Option<crate::RecordedDiagnosticStream>,
                    core::convert::Infallible,
                ),
            >(Some(previous_stream()))
        })
        .expect("outcome's previous diagnostic is prepared before production");
    let limits = filament_canonical::Limits::new(1024);
    let load = ModelTransition::new(r#""Cell::load""#.to_owned(), None, vec![], limits)
        .expect("canonical supplied transport load");
    let store = ModelTransition::new(r#""Cell::store""#.to_owned(), None, vec![], limits)
        .expect("canonical supplied transport store");
    let warnings = vec![RecordWarning::LoadBufferingShape { load, store }];
    let original_storage = warnings.as_ptr();
    let cancel = Cancel::new();
    let owner = zero_grant().budget(&cancel);
    let original = owner.retain(1).expect_err("actual original owner denial");
    let stream: OriginalStream = DiagnosticWarningStream::Incomplete {
        warnings,
        cause: DiagnosticEvaluation::Stopped {
            cause: DiagnosticStop::Budget(original),
            location: None,
            locus: None,
        },
        usage: owner.usage(),
    };
    owner.cancel(CancelCause::Deadline);
    let model = match model.try_map_load_buffering_diagnostics(|previous| {
        assert!(previous.is_none());
        Ok::<
            _,
            (
                Option<crate::RecordedDiagnosticStream>,
                core::convert::Infallible,
            ),
        >(Some(stream))
    }) {
        Ok(model) => model,
        Err((_, never)) => match never {},
    };
    let (model, terminal, previous) = model.move_load_buffering_diagnostics_to_terminal(terminal);
    assert!(matches!(
        previous.expect("return the terminal's previous stream").native(),
        DiagnosticWarningStream::Complete { warnings, .. } if warnings.is_empty()
    ));
    assert_eq!(model, expected_model);
    assert_original_denial(terminal.load_buffering_diagnostics().unwrap());
    let (terminal, item, previous) = terminal.move_load_buffering_diagnostics_to_outcome(item);
    assert!(matches!(
        previous.expect("return the outcome's previous stream").native(),
        DiagnosticWarningStream::Complete { warnings, .. } if warnings.is_empty()
    ));
    assert_eq!(terminal, expected_terminal);
    let stream = item.load_buffering_diagnostics().unwrap();
    assert_original_denial(stream);
    let DiagnosticWarningStream::Incomplete { warnings, .. } = stream else {
        panic!("the moved native diagnostic stays incomplete");
    };
    assert_eq!(warnings.as_ptr(), original_storage, "same prefix backing");
    let item = match item.try_map_load_buffering_diagnostics(|original| {
        assert_original_denial(original.as_ref().unwrap());
        Ok::<_, (Option<OriginalStream>, core::convert::Infallible)>(
            None::<crate::RecordedDiagnosticStream>,
        )
    }) {
        Ok(item) => item,
        Err((_, never)) => match never {},
    };
    assert_eq!(item, expected_item);
    assert_eq!(owner.usage().retained_bytes, 0);
    assert_eq!(owner.usage().work_units, 0);
    assert!(matches!(
        owner.retain(1),
        Err(BudgetStop::Cancelled(CancelCause::Deadline))
    ));
}
