    enum Overlay {
        Accounting(
            Box<
                Result<
                    fsl_replay::outcome::accounting::ItemAccounting,
                    fsl_replay::outcome::accounting::AccountingError,
                >,
            >,
        ),
        RecordingIdentity(fsl_replay::ConformanceRecordingIdentity),
        Clause(
            Option<ObjectReference>,
            Option<fsl_replay::NonZeno>,
            Option<fsl_replay::ReferenceOutput>,
        ),
        ConsumingUse(
            Box<fsl_package::occurrence_source::UseSourceRefusal>,
            OccurrenceKey,
        ),
        Refinement(
            Option<serde_json::Value>,
            Option<fsl_replay::ReferenceOutput>,
            Option<fsl_replay::RetainedRefinementTraceSettlement>,
        ),
    }

