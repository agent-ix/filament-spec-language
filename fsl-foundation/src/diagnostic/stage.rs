// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-013 T-4: a stage's structured outcome, `Result<Staged<T>,
//! StageFailure<C>>`, and the stage limit a `StageFailure::Limit` names.
//! These live in the foundation `diagnostic` module (T-4). They are
//! distinct from the kernel `Outcome<T>`/`Incomplete`, which only
//! evaluation (S6a) returns.
//!
//! `LimitExceeded`'s catalog code is `stage_limit_exceeded` with the kind's
//! own `<kind>-exceeded` cause ([`LimitKind::catalog_cause`]), under
//! `filament.native.diagnostics/v1`. It carries the T-5 [`Locus`] where the limit was reached, absent
//! only where FR-096 says no producer can know one.

use alloc::{borrow::ToOwned, boxed::Box, collections::BTreeMap, string::String, string::ToString};
use ix_trace_rs::implements;

use filament_exact::{CancelCause, Stop};

use super::{Code, Locus};
use crate::budget::OutputAdmissionFailure;
use crate::setting::Setting;
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded, Category, InternalFault};

impl OutputAdmissionFailure {
    /// The request gives this owner its own cumulative counter. The refused
    /// total can exceed u64 even though each admitted charge fits.
    #[implements("FR-255-AC-68")]
    fn reached(&self) -> (&'static str, u64, u128) {
        let (setting, limit, consumed, requested) = match *self {
            Self::ProjectedNodes {
                limit,
                consumed,
                requested,
            } => (
                Setting::OutputProjectedNodes.name(),
                limit,
                consumed,
                requested,
            ),
        };
        (setting, limit, u128::from(consumed) + u128::from(requested))
    }
}

impl CatalogCoded for OutputAdmissionFailure {
    #[implements("FR-255-AC-68")]
    fn catalog_code(&self) -> CatalogCode {
        CatalogCode::new(
            Code::StageLimitExceeded.as_str(),
            LimitKind::NodeCount.catalog_cause(),
        )
    }

    #[implements("FR-255-AC-68")]
    fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
        let (setting, bound, actual) = self.reached();
        Some(BTreeMap::from([
            ("kind", self.catalog_code().cause().to_owned()),
            ("setting", setting.to_owned()),
            ("bound", bound.to_string()),
            ("actual", actual.to_string()),
        ]))
    }
}

impl core::fmt::Display for OutputAdmissionFailure {
    #[implements("FR-255-AC-1")]
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let (setting, bound, actual) = self.reached();
        write!(
            formatter,
            "{setting} limit {bound} reached ({actual}). Raise it with --limit {setting}=<n>."
        )
    }
}

/// ADR-013 T-4's closed limit kind: one variant per
/// `stage_limit_exceeded` cause of `filament.native.diagnostics/v1`, plus the
/// extraction line-count kind used by the `intake-limit-exceeded` size cause.
/// Nesting depth is not a kind: no stage refuses on depth (ADR-030).
///
/// Distinct from `filament_exact::LimitKind`, which names the evaluation
/// meter's counters.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum LimitKind {
    /// Input bytes, such as a declaration's preimage byte length or the I2
    /// reader's wire bytes.
    InputBytes,
    /// Token count: S1's token ceiling (a retained CST leaf under complete
    /// V1).
    TokenCount,
    /// Node count, such as a declaration's expression node count or the I2
    /// reader's semantic graph nodes.
    NodeCount,
    /// Edge count: the I2 reader's graph dependency edges.
    EdgeCount,
    /// Occurrence count: the I2 reader's combined semantic occurrences and
    /// source-map entries.
    OccurrenceCount,
    /// Diagnostic count: the I2 reader's diagnostic entries.
    DiagnosticCount,
    /// Work budget: a stage's cumulative work units.
    WorkBudget,
    /// Logical storage units owned during native identity joins.
    LogicalStorage,
    /// Rational bits: the bit length of an exact rational's numerator or
    /// denominator.
    RationalBits,
    /// Line count, used by whole-document extraction size ceilings under
    /// `resource_exhausted`/`intake-limit-exceeded`, not a stage limit.
    LineCount,
    /// Tick count: a temporal evidence call's history span, in ticks of the
    /// clause's clock (FR-523). It has no `stage_limit_exceeded` cause: the
    /// temporal evidence call reports it as `Incomplete`, never as a stage
    /// limit, so it is outside [`Self::ALL`].
    TickCount,
    /// Elapsed time: a wall-clock bound in whole seconds (FR-255). It has no
    /// `stage_limit_exceeded` cause: the bounded run reports its own typed
    /// timeout outcome, or the route's deadline stop when the deadline was
    /// the earlier bound (see [`crate::timeout::Timeout`]), so it is outside
    /// [`Self::ALL`].
    ElapsedTime,
}

impl LimitKind {
    /// Every kind a stage limit reports, in the catalog row's order.
    pub const ALL: [Self; 9] = [
        Self::InputBytes,
        Self::TokenCount,
        Self::NodeCount,
        Self::EdgeCount,
        Self::OccurrenceCount,
        Self::DiagnosticCount,
        Self::WorkBudget,
        Self::LogicalStorage,
        Self::RationalBits,
    ];

    /// The catalog spelling for this kind. `LineCount` is used only under
    /// `resource_exhausted`/`intake-limit-exceeded`; all other variants are
    /// `stage_limit_exceeded` kinds.
    #[implements("FR-255-AC-1")]
    pub const fn catalog_cause(self) -> &'static str {
        match self {
            Self::InputBytes => "input-bytes-exceeded",
            Self::TokenCount => "token-count-exceeded",
            Self::NodeCount => "node-count-exceeded",
            Self::EdgeCount => "edge-count-exceeded",
            Self::OccurrenceCount => "occurrence-count-exceeded",
            Self::DiagnosticCount => "diagnostic-count-exceeded",
            Self::WorkBudget => "work-budget-exceeded",
            Self::LogicalStorage => "logical-storage-exceeded",
            Self::RationalBits => "rational-bits-exceeded",
            Self::LineCount => "line-count-exceeded",
            Self::TickCount => "tick-count-exceeded",
            Self::ElapsedTime => "elapsed-time-exceeded",
        }
    }

    /// The counter's name in a rendered limit diagnostic, such as `node` in
    /// "S3 node limit 4 reached (5)".
    pub const fn noun(self) -> &'static str {
        match self {
            Self::InputBytes => "input byte",
            Self::TokenCount => "token",
            Self::NodeCount => "node",
            Self::EdgeCount => "edge",
            Self::OccurrenceCount => "occurrence",
            Self::DiagnosticCount => "diagnostic",
            Self::WorkBudget => "work",
            Self::LogicalStorage => "logical storage",
            Self::RationalBits => "rational bit",
            Self::LineCount => "line",
            Self::TickCount => "tick",
            Self::ElapsedTime => "second",
        }
    }
}

/// ADR-013 T-4: a stage limit was reached. It is a stage outcome of its
/// own, never a refusal of the input, a checked result or `Incomplete`.
///
/// It names the limit kind, the configured bound, the actual counter and
/// the [`Locus`] where the charge failed (FR-096). The locus is absent only
/// where no producer can know one: a position in a tree not read from a
/// source unit, the I2 reader's own artifact byte ceiling, and an IR limit
/// IR reports no position for.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct LimitExceeded {
    setting: Setting,
    configured_bound: u64,
    actual: u128,
    /// Boxed: a `Locus` names a source reference or a digest and pointer,
    /// far larger than the rest, and every stage's `Result` carries this.
    locus: Option<Box<Locus>>,
}

impl LimitExceeded {
    /// A reached limit set by `setting` (FR-255), configured at
    /// `configured_bound`, where the stage's counter reached `actual`, with
    /// no locus yet. The limit kind is the setting's.
    ///
    /// `actual` is the value the refused step would have taken the counter
    /// to: the measured size for input bytes and node count, the edge count
    /// the refused step would have reached for edge count, and the
    /// cumulative total the refused charge would have reached for the work
    /// budget. It is wider than the bound because a cumulative total of two
    /// `u64` counters can exceed `u64::MAX`.
    pub const fn new(setting: Setting, configured_bound: u64, actual: u128) -> Self {
        Self {
            setting,
            configured_bound,
            actual,
            locus: None,
        }
    }

    /// The setting that raises this limit (FR-255), at every entry point.
    pub const fn setting(&self) -> Setting {
        self.setting
    }

    /// This limit, reached at `locus` (`None` where FR-096 says no
    /// producer can know one).
    #[must_use]
    pub fn at(mut self, locus: Option<Locus>) -> Self {
        self.locus = locus.map(Box::new);
        self
    }

    /// The limit that was reached.
    pub const fn kind(&self) -> LimitKind {
        self.setting.kind()
    }

    /// The configured bound of that limit.
    pub const fn configured_bound(&self) -> u64 {
        self.configured_bound
    }

    /// The counter value the refused step would have reached.
    pub const fn actual(&self) -> u128 {
        self.actual
    }

    /// Where the charge failed, when a producer can know it.
    pub fn locus(&self) -> Option<&Locus> {
        self.locus.as_deref()
    }
}

impl CatalogCoded for LimitExceeded {
    /// `stage_limit_exceeded/<kind>-exceeded`: the kind alone decides the
    /// cause; `configured_bound`/`actual` are carried by this value itself,
    /// not folded into the tag.
    fn catalog_code(&self) -> CatalogCode {
        CatalogCode::new("stage_limit_exceeded", self.kind().catalog_cause())
    }

    /// The catalog row's payload: the exceeded limit kind (its cause tag),
    /// the configured bound, the actual counter and the setting that raises
    /// the limit (FR-096, FR-255). Its position is its locus.
    fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
        Some(BTreeMap::from([
            ("kind", self.kind().catalog_cause().to_owned()),
            ("bound", self.configured_bound.to_string()),
            ("actual", self.actual.to_string()),
            ("setting", self.setting.name().to_owned()),
        ]))
    }

    /// Borrow the original typed counters; native formatting owns its grants.
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-80")]
    fn project_catalog_fields(
        &self,
        output: &mut filament_semantic_value::catalog::projection::FieldFormatter<'_>,
    ) -> Result<Option<()>, filament_semantic_value::catalog::projection::ProjectionFailure> {
        output.text("kind", self.kind().catalog_cause())?;
        output.field("bound", &mut |out| {
            out.unsigned(u128::from(self.configured_bound))
        })?;
        output.field("actual", &mut |out| out.unsigned(self.actual))?;
        output.text("setting", self.setting.name())?;
        Ok(Some(()))
    }
}

/// The request schema a limit message is rendered for (ADR-030 D-3,
/// FR-255-AC-2). The recovery advice names a request member only when the
/// active request schema defines it.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum RequestKind {
    /// A native-run/1 request, a closed schema with no `stage_limits` member:
    /// the advice names only the CLI `--limit` option.
    NativeRun,
    /// A replay request, whose `stage_limits` entry carries every stage
    /// limit: the advice also names that entry.
    Replay,
}

/// A [`LimitExceeded`] rendered for one [`RequestKind`] by
/// [`LimitExceeded::render`].
#[derive(Clone, Copy, Debug)]
pub struct RenderedLimit<'a> {
    limit: &'a LimitExceeded,
    request: RequestKind,
}

impl LimitExceeded {
    /// This limit rendered for `request`: the facts of its `Display`, then
    /// the `--limit` advice, then the request-entry advice only where
    /// `request`'s schema defines the entry (FR-255-AC-2).
    #[must_use]
    pub const fn render(&self, request: RequestKind) -> RenderedLimit<'_> {
        RenderedLimit {
            limit: self,
            request,
        }
    }
}

impl core::fmt::Display for RenderedLimit<'_> {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        self.limit.write_facts(formatter)?;
        let name = self.limit.setting.name();
        write!(formatter, "; raise it with `--limit {name}=<n>`")?;
        if self.request == RequestKind::Replay {
            write!(
                formatter,
                " or the replay request's `stage_limits` entry `{name}`"
            )?;
        }
        Ok(())
    }
}

impl LimitExceeded {
    /// The stage and counter, the bound, the count reached and the locus.
    fn write_facts(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        // `emit.output_bytes` names bytes the E4 emitter writes. Keep its
        // catalog kind as input bytes (FR-264 Behavior 5), but render the
        // caller-facing counter using the output setting's name.
        let noun = match self.setting {
            Setting::EmitOutputBytes => "output byte",
            _ => self.kind().noun(),
        };
        write!(
            formatter,
            "{} {} limit {} reached ({})",
            self.setting.stage(),
            noun,
            self.configured_bound,
            self.actual
        )?;
        if let Some(locus) = &self.locus {
            write!(formatter, " at {locus}")?;
        }
        Ok(())
    }
}

/// FR-255 Behavior 3, FSpec FR-461's rendering for a caller that has no
/// request: the stage and counter, the configured bound, the count reached,
/// the locus where known, and the `--limit` option that raises the limit.
/// It names no request entry; use [`LimitExceeded::render`] where the active
/// request schema is known.
impl core::fmt::Display for LimitExceeded {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.render(RequestKind::NativeRun), formatter)
    }
}

#[cfg(test)]
mod tests {
    use alloc::{
        borrow::ToOwned, boxed::Box, collections::BTreeMap, string::String, string::ToString, vec,
        vec::Vec,
    };
    use ix_trace_rs::trace;

    use filament_exact::{CancelCause, Needed, PhysicalStop, Stop};

    use super::{LimitExceeded, LimitKind, RequestKind, StageFailure};
    use crate::diagnostic::category_of;
    use crate::setting::Setting;
    use filament_semantic_value::catalog::CatalogCoded;
    use filament_semantic_value::catalog::{CatalogCode, Category};

    /// A stage cause with one fixed catalog code.
    #[derive(Debug)]
    struct Cause(&'static str);

    impl CatalogCoded for Cause {
        fn catalog_code(&self) -> CatalogCode {
            CatalogCode::new(self.0, "cause")
        }

        fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
            None
        }
    }

    /// FR-285-AC-3 (TC-769 step 3): a profile-gated refusal exits 21, an
    /// `ill_typed` one 20, and a reached limit 22.
    #[trace("TC-769", "FR-285-AC-3")]
    #[test]
    fn tc_769_stage_failures_exit_by_their_category() {
        let exit = |failure: StageFailure<Cause>| failure.category().exit_code();
        assert_eq!(
            exit(StageFailure::Refused(Cause("unsupported_construct"))),
            21
        );
        assert_eq!(exit(StageFailure::Refused(Cause("ill_typed"))), 20);
        assert_eq!(
            exit(StageFailure::Limit(LimitExceeded::new(
                Setting::S1Tokens,
                10,
                11
            ))),
            22
        );
    }

    /// FR-285-AC-8 (TC-769 step 7): retained stage results do not affect the
    /// category or exit selected by the primary cause or limit.
    #[trace("TC-769", "FR-285-AC-8")]
    #[test]
    fn a_stage_failure_payload_does_not_change_its_category_or_exit() {
        let refusal = Cause("ill_typed");
        let plain: StageFailure<Cause> = StageFailure::Refused(refusal);
        let with_payload: StageFailure<Cause, Vec<&str>> = StageFailure::RefusedWithPayload(
            Box::new(Cause("ill_typed")),
            vec!["emitted", "refused"],
        );
        assert_eq!(plain.category(), with_payload.category());
        assert_eq!(
            plain.category().exit_code(),
            with_payload.category().exit_code()
        );
        assert_eq!(with_payload.payload(), Some(&vec!["emitted", "refused"]));

        let limit = LimitExceeded::new(Setting::S3WorkUnits, 10, 11);
        let plain: StageFailure<Cause> = StageFailure::Limit(limit.clone());
        let with_payload: StageFailure<Cause, Vec<&str>> =
            StageFailure::LimitWithPayload(limit, vec!["emitted", "incomplete"]);
        assert_eq!(plain.category(), with_payload.category());
        assert_eq!(
            plain.category().exit_code(),
            with_payload.category().exit_code()
        );
    }

    /// FR-275: an internal fault is an internal failure, whatever the stage.
    #[trace("TC-769", "FR-285-AC-3")]
    #[test]
    fn a_stage_fault_is_an_internal_failure() {
        let failure: StageFailure<Cause> = StageFailure::Fault(
            filament_semantic_value::catalog::InternalFault::new("S3", "x"),
        );
        assert_eq!(failure.category(), Category::InternalFailure);
    }

    /// FR-276-AC-5 (TC-757 step 5): a cancelled stage is incomplete and exits
    /// 22, whichever cause cancelled it.
    #[trace("TC-757", "FR-276-AC-5", "TC-769", "FR-285-AC-3")]
    #[test]
    fn a_cancelled_stage_failure_is_incomplete_and_exits_22() {
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let failure: StageFailure<Cause> = StageFailure::Cancelled(cause);
            assert_eq!(failure.category(), Category::Incomplete);
            assert_eq!(failure.category().exit_code(), 22);
        }
    }

    /// FR-285: a raw bounded-kernel stop stays intact and remains incomplete
    /// when projected through a stage failure.
    #[trace("TC-769", "FR-285-AC-3")]
    #[test]
    fn a_kernel_stop_is_incomplete_and_survives_refusal_projection() {
        let stop = Stop::Physical(PhysicalStop::Capacity {
            requested: Needed::Exact(37),
        });
        let failure: StageFailure<Cause> = StageFailure::Stopped(stop);

        assert_eq!(failure.category(), Category::Incomplete);
        assert_eq!(failure.category().exit_code(), 22);
        assert!(matches!(
            failure.into_refused(),
            Err(super::Stopped::Kernel(Stop::Physical(
                PhysicalStop::Capacity {
                    requested: Needed::Exact(37),
                }
            )))
        ));
    }

    /// FR-096-AC-2: a `LimitExceeded` reports
    /// `stage_limit_exceeded` with its setting's kind as the cause, and its
    /// record carries `kind`, `bound`, `actual` and `setting` (FR-255 Behavior 1).
    #[trace("TC-427", "FR-096-AC-2", "TC-428", "FR-096-AC-7")]
    #[test]
    fn limit_exceeded_reports_stage_limit_exceeded_per_setting() {
        for setting in Setting::ALL
            .iter()
            .copied()
            .filter(|setting| LimitKind::ALL.contains(&setting.kind()))
        {
            let exceeded = LimitExceeded::new(setting, 10, 11);
            let cause = setting.kind().catalog_cause();
            let code = exceeded.catalog_code();
            assert_eq!(code, CatalogCode::new("stage_limit_exceeded", cause));
            assert_eq!(category_of(&code), Some(Category::Incomplete));
            assert_eq!(exceeded.configured_bound(), 10);
            assert_eq!(exceeded.actual(), 11);
            assert_eq!(exceeded.setting(), setting);
            assert_eq!(exceeded.locus(), None);
            let fields = exceeded.catalog_fields().expect("a key-table row");
            assert_eq!(
                fields.into_iter().collect::<Vec<_>>(),
                [
                    ("actual", "11".to_owned()),
                    ("bound", "10".to_owned()),
                    ("kind", cause.to_owned()),
                    ("setting", setting.name().to_owned()),
                ]
            );
        }
    }

    /// FR-255-AC-2's native-run/1 rendering: the facts and the CLI advice,
    /// and no request entry, because the native-run/1 schema has none.
    #[trace("TC-720", "FR-255-AC-2")]
    #[test]
    fn a_native_run_limit_names_the_cli_option_and_no_request_entry() {
        let limit = LimitExceeded::new(Setting::S3Nodes, 4, 5);
        let rendered = limit.render(RequestKind::NativeRun).to_string();
        assert_eq!(
            rendered,
            "S3 node limit 4 reached (5); raise it with `--limit s3.nodes=<n>`"
        );
        assert!(!rendered.contains("stage_limits"), "{rendered}");
        assert_eq!(limit.to_string(), rendered);
    }

    /// FR-255-AC-2's replay rendering: the CLI advice, then the replay
    /// request's `stage_limits` entry, which the replay schema defines.
    #[trace("TC-720", "FR-255-AC-2")]
    #[test]
    fn a_replay_limit_also_names_the_stage_limits_entry() {
        let rendered = LimitExceeded::new(Setting::S3Nodes, 4, 5)
            .render(RequestKind::Replay)
            .to_string();
        assert_eq!(
            rendered,
            "S3 node limit 4 reached (5); raise it with `--limit s3.nodes=<n>` or the replay \
             request's `stage_limits` entry `s3.nodes`"
        );
    }
}

/// The work each stage did for one operation, as the number of meter
/// charges it made (FR-275-AC-5). S2 and S4 charge no meter, so their
/// counters stay zero.
///
/// The counts are exact only when one operation counts at a time on a
/// `Cancel` handle. Operations that run at once on a shared handle get an
/// unspecified split of the shared count; use one handle per concurrent
/// operation for exact counts.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct StageWork {
    /// S1, reading source bytes into syntax.
    pub s1: u64,
    /// S2, building forms.
    pub s2: u64,
    /// I1, admitting domain packages.
    pub i1: u64,
    /// S3, assembling and checking.
    pub s3: u64,
    /// S4, linking.
    pub s4: u64,
    /// E4, emitting the package.
    pub e4: u64,
}

/// ADR-013 T-4: a stage's successful output.
///
/// T-4 also gives `Staged<T>` the warnings the stage raised. No stage
/// raises one yet, so the field waits for its first producer.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Staged<T> {
    value: T,
    work: StageWork,
}

impl<T> Staged<T> {
    /// A stage's output, with no work counted.
    pub const fn new(value: T) -> Self {
        Self {
            value,
            work: StageWork {
                s1: 0,
                s2: 0,
                i1: 0,
                s3: 0,
                s4: 0,
                e4: 0,
            },
        }
    }

    /// This output, with the work the operation did (FR-275-AC-5).
    #[must_use]
    pub fn with_work(mut self, work: StageWork) -> Self {
        self.work = work;
        self
    }

    /// The work the operation did, by stage.
    pub const fn work(&self) -> StageWork {
        self.work
    }

    /// The stage's output, borrowed.
    pub const fn value(&self) -> &T {
        &self.value
    }

    /// The stage's output.
    pub fn into_value(self) -> T {
        self.value
    }
}

/// ADR-013 T-4: how a stage fails without producing output.
///
/// T-4 gives `Refused` a list of causes plus diagnostics. That is not here:
/// T-4 does not define the diagnostics' type, and a family `check` refuses
/// one form with one cause.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StageFailure<C, P = ()> {
    /// A configured stage limit was reached first.
    Limit(LimitExceeded),
    /// A configured stage limit with caller-defined retained stage results.
    /// The payload does not change the limit's incomplete category.
    LimitWithPayload(LimitExceeded, P),
    /// The stage refused its input with its own typed cause.
    Refused(C),
    /// A stage refusal with caller-defined retained stage results. The
    /// payload does not change the refusal cause or category. The cause is
    /// boxed so this variant does not keep `Refused(C)` from sharing its
    /// layout niche, which would grow every `StageFailure<C>`.
    RefusedWithPayload(Box<C>, P),
    /// The caller's [`filament_exact::Cancel`] handle was cancelled, and the
    /// stage stopped at its next charge (ADR-029 LC-3, FR-276).
    Cancelled(CancelCause),
    /// A bounded kernel operation stopped. The kernel stop remains intact so
    /// callers can distinguish limits, cancellation, semantic stops and
    /// physical resource stops.
    Stopped(Stop),
    /// An internal invariant failed (FR-275): never a refusal of the input,
    /// and never a panic across the public boundary.
    Fault(InternalFault),
}

impl<C, P> StageFailure<C, P> {
    /// The stage results retained with this refusal or limit, when present.
    pub fn payload(&self) -> Option<&P> {
        match self {
            Self::LimitWithPayload(_, payload) | Self::RefusedWithPayload(_, payload) => {
                Some(payload)
            }
            Self::Limit(_)
            | Self::Refused(_)
            | Self::Cancelled(_)
            | Self::Stopped(_)
            | Self::Fault(_) => None,
        }
    }

    /// The stage's refusal cause, or what stopped it instead.
    #[implements("FR-276-AC-5", "FR-285-AC-3")]
    pub fn into_refused(self) -> Result<C, Stopped> {
        match self {
            Self::Refused(cause) => Ok(cause),
            Self::RefusedWithPayload(cause, _) => Ok(*cause),
            Self::Limit(limit) => Err(Stopped::Limit(limit)),
            Self::LimitWithPayload(limit, _) => Err(Stopped::Limit(limit)),
            Self::Cancelled(cause) => Err(Stopped::Cancelled(cause)),
            Self::Stopped(stop) => Err(Stopped::Kernel(stop)),
            Self::Fault(fault) => Err(Stopped::Fault(fault)),
        }
    }
}

/// A [`StageFailure`] that is not a refusal of the input: what stopped the
/// stage.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Stopped {
    /// A configured stage limit was reached.
    Limit(LimitExceeded),
    /// The caller cancelled the stage.
    Cancelled(CancelCause),
    /// A bounded kernel operation stopped.
    Kernel(Stop),
    /// An internal invariant failed.
    Fault(InternalFault),
}

impl<C: CatalogCoded, P> StageFailure<C, P> {
    /// FR-285: this failure's ADR-013 O-16 category. `Refused` takes its
    /// cause's: a profile-gated construct (`unsupported_construct`) is
    /// unsupported, any other refusal is a refusal. `Limit` and `Cancelled`
    /// are incomplete, and a `Fault` is the fault's own internal failure.
    #[implements("FR-276-AC-5", "FR-285-AC-3")]
    pub fn category(&self) -> Category {
        match self {
            Self::Limit(_)
            | Self::LimitWithPayload(_, _)
            | Self::Cancelled(_)
            | Self::Stopped(_) => {
                Category::Incomplete
            }
            Self::Fault(fault) => fault.category(),
            Self::Refused(cause) => match Code::from_code(cause.catalog_code().code()) {
                Some(code) if code.is_unsupported() => Category::Unsupported,
                Some(_) | None => Category::Refusal,
            },
            Self::RefusedWithPayload(cause, _) => {
                match Code::from_code(cause.catalog_code().code()) {
                    Some(code) if code.is_unsupported() => Category::Unsupported,
                    Some(_) | None => Category::Refusal,
                }
            }
        }
    }
}

#[cfg(test)]
mod native_projection_tests;
