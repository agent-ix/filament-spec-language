// SPDX-License-Identifier: AGPL-3.0-or-later
//! The emission request, its purposes and the one [`emit`] entry (FR-322).

use super::*;
use ix_trace_rs::implements;

// The concrete type stays private to the operations that perform emission.
// A different writer, even of the same library name, has no access to this slot.
#[derive(Default)]
struct RememberedEmissions(RwLock<EmissionHistory>);

#[derive(Default)]
struct EmissionHistory {
    by_policy: [Option<RememberedEmission>; 2],
    latest: Option<AccountingPolicy>,
}

struct RememberedEmission {
    emission: Arc<Emission>,
    selections: Option<Arc<[TemporalClockSelection]>>,
}

fn policy_index(policy: AccountingPolicy) -> usize {
    match policy {
        AccountingPolicy::V1 => 0,
        AccountingPolicy::V2 => 1,
    }
}

#[implements("FR-640-AC-16")]
fn remember_emission(
    package: &CheckedPackage,
    emission: &Emission,
    selections: Option<&[TemporalClockSelection]>,
) {
    let cache = checked_data::writer_state::<RememberedEmissions>(package);
    let mut history = cache
        .0
        .write()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let policy = emission.package().accounting_policy();
    history.by_policy[policy_index(policy)] = Some(RememberedEmission {
        emission: Arc::new(emission.clone()),
        selections: selections.map(Arc::from),
    });
    history.latest = Some(policy);
}

/// The last emission the writer recorded for this graph's bound or default policy.
#[implements("FR-640-AC-16", "FR-640-AC-17")]
pub fn remembered_emission(package: &CheckedPackage) -> Option<Arc<Emission>> {
    let policy =
        bound_accounting_policy(package).map_or(AccountingPolicy::V1, |(_, policy)| policy);
    remembered_for_policy(package, policy)
}

fn remembered_for_policy(
    package: &CheckedPackage,
    policy: AccountingPolicy,
) -> Option<Arc<Emission>> {
    let cache = checked_data::writer_state::<RememberedEmissions>(package);
    let history = cache
        .0
        .read()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    history.by_policy[policy_index(policy)]
        .as_ref()
        .map(|saved| Arc::clone(&saved.emission))
}

pub(super) enum DependencyEmissionPlan {
    Reuse(Arc<Emission>),
    Emit(Option<Arc<[TemporalClockSelection]>>),
}

/// Use only the requested policy's artifact. A fresh emission can reuse
/// independent source clock selections without reusing the other artifact.
pub(super) fn dependency_emission_plan(
    package: &CheckedPackage,
    policy: AccountingPolicy,
) -> DependencyEmissionPlan {
    let cache = checked_data::writer_state::<RememberedEmissions>(package);
    let history = cache
        .0
        .read()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    if let Some(saved) = &history.by_policy[policy_index(policy)] {
        return DependencyEmissionPlan::Reuse(Arc::clone(&saved.emission));
    }
    let selections = history
        .latest
        .and_then(|latest| history.by_policy[policy_index(latest)].as_ref())
        .and_then(|saved| saved.selections.as_ref())
        .map(Arc::clone);
    DependencyEmissionPlan::Emit(selections)
}

/// The declared package name when this graph has a remembered emission.
#[implements("FR-640-AC-16")]
pub fn emitted_package_name(package: &CheckedPackage) -> Option<&str> {
    let cache = checked_data::writer_state::<RememberedEmissions>(package);
    let history = cache
        .0
        .read()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    history.latest.map(|_| package.checked().package_name())
}

// Constructed only by link_with after unifying the selected graphs. An
// arbitrary map supplied to base lacks this type, even with identical keys.
pub(super) struct LinkSnapshot {
    pub(super) emissions: BTreeMap<LibraryName, Arc<Emission>>,
    pub(super) accounting_policy: Option<AccountingPolicy>,
}

pub(super) fn bound_accounting_policy(
    package: &CheckedPackage,
) -> Option<(&str, AccountingPolicy)> {
    checked_data::link_snapshot::<LinkSnapshot>(package).and_then(|snapshot| {
        snapshot
            .emissions
            .values()
            .next()
            .map(|emission| {
                (
                    emission.package().name(),
                    emission.package().accounting_policy(),
                )
            })
            .or_else(|| {
                snapshot
                    .accounting_policy
                    .map(|policy| (package.checked().package_name(), policy))
            })
    })
}

/// The exact emission selected by this importer, independent of later emits.
#[implements("FR-640-AC-17")]
pub fn dependency_emission<'a>(
    package: &'a CheckedPackage,
    identity: &LibraryName,
) -> Option<&'a Emission> {
    checked_data::link_snapshot::<LinkSnapshot>(package)?
        .emissions
        .get(identity)
        .map(AsRef::as_ref)
}

/// Places each occurrence `check` recorded at a source region.
pub type RegionResolver<'a> = dyn Fn(&Location) -> Option<SourceRegion> + 'a;

/// Forces the node it names to fail in place of being written, in graph order
/// (FR-105-AC-6): the proof that node emission is all-or-nothing.
#[cfg(any(test, feature = "test-support"))]
pub(crate) type NodeFault<'a> = dyn Fn(&CheckedNodeId) -> Option<EmitRefusal> + 'a;

/// What one [`emit`] of a checked package asks for (FR-322). The purpose `P`
/// fixes what the emission returns.
#[derive(Clone, Copy)]
pub struct EmitRequest<'a, P = Package<'a>> {
    /// The caller's ceiling on the package's canonical bytes
    /// (`emit.output_bytes`).
    pub limits: EmitLimits,
    /// An explicit accounting policy, or the policy of the selected
    /// dependency inputs when one is present. A fresh, unselected source
    /// defaults to v1.
    pub accounting_policy: Option<AccountingPolicy>,
    /// Explicit clock configurations for every temporal declaration whose
    /// selected profile requires one (FR-050, FR-322-AC-294). Each selection
    /// is joined to the checked graph by its exact source document and
    /// declaration byte span. The checked clause supplies the clock name, and
    /// the emitter supplies its final structural declaration ID.
    ///
    /// In a [`Package`] emission `Some`, even of an empty table, makes the
    /// selections part of this emission's identity: it neither reads nor
    /// populates the package's remembered emission. Other purposes read an
    /// absent table as the empty one.
    pub temporal_selections: Option<&'a [TemporalClockSelection]>,
    /// The caller's cancellation handle, polled once at entry and at every
    /// node written (FR-276). `None` leaves the emission uncancelled; within a
    /// [`SourceEmissionOperation`] it is the operation's own handle, and a
    /// supplied one must be that exact handle.
    pub cancel: Option<&'a Cancel>,
    /// What the emission is for.
    pub purpose: P,
    /// Test support: a node-write failure to inject into a [`Package`] or
    /// [`Dependency`] emission.
    #[cfg(any(test, feature = "test-support"))]
    pub fault: Option<&'a NodeFault<'a>>,
    /// Test support: the observer of a [`Package`], [`Dependency`] or
    /// [`ProtocolResults`] emission.
    #[cfg(any(test, feature = "test-support"))]
    pub probe: Option<&'a std::cell::RefCell<dyn EmitProbe + 'a>>,
    /// Test support: emit through the package's retained original source
    /// operation when it has one. A package that carries a source-use owner
    /// otherwise refuses (FSpec FR-322-AC-666).
    #[cfg(any(test, feature = "test-support"))]
    pub through_original_operation: bool,
}

/// The package's canonical checked-package bytes. [`emit`] returns
/// `Result<Emission, EmitRefusal>`.
#[derive(Clone, Copy, Default)]
pub struct Package<'a> {
    /// Places each occurrence, for a package built from forms that carry no
    /// spans. `None` places them at the regions of the checked unit
    /// (`SourceCheckedGraph::region`, FR-096).
    pub(crate) regions: Option<&'a RegionResolver<'a>>,
}

/// A library unit a request compiles with its program (FR-099): emitted under
/// the request's selections and remembered. The request's clock selections
/// (FR-640) serve its library units too, so the emission under them is the
/// library's one package: its importers link these bytes. [`emit`] returns
/// `Result<Emission, EmitRefusal>`.
#[derive(Clone, Copy, Debug, Default)]
pub struct Dependency;

/// The emission of the library `identity` that the package linked
/// ([`CheckedPackage::dependency_emission`]), held to the request's ceiling
/// as a remembered one is; it reads no other member. [`emit`] returns
/// `Option<Result<Emission, EmitRefusal>>`, `None` when `identity` is not in
/// the closure the package linked.
#[derive(Clone, Copy, Debug)]
pub struct Linked<'a> {
    /// The linked library's name.
    pub(crate) identity: &'a fsl_semantics::library::LibraryName,
}

/// An analysis emission, which retains a complete canonical node graph when
/// only configured temporal clock selections are missing (FR-621). The
/// retained graph supports identity conversion and supplies no byte facts.
/// [`emit`] returns [`fsl_package_base::AnalysisEmission`].
#[derive(Clone, Copy, Debug, Default)]
pub struct Analysis;

/// Each checked protocol's own result, retained when another protocol was
/// refused by S3 (FR-383 AC-18, AC-28, AC-29). [`emit`] returns
/// `Result<ProtocolEmission, EmitRefusal>`.
#[derive(Clone, Copy, Debug, Default)]
pub struct ProtocolResults;

impl std::fmt::Debug for Package<'_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("Package")
            .field("regions", &self.regions.is_some())
            .finish()
    }
}

impl<P: std::fmt::Debug> std::fmt::Debug for EmitRequest<'_, P> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("EmitRequest")
            .field("limits", &self.limits)
            .field("accounting_policy", &self.accounting_policy)
            .field("temporal_selections", &self.temporal_selections)
            .field("cancel", &self.cancel)
            .field("purpose", &self.purpose)
            .finish_non_exhaustive()
    }
}

impl<'a> EmitRequest<'a> {
    /// A [`Package`] request for `limits` with no clock selections and no
    /// cancel handle.
    pub fn new(limits: EmitLimits) -> Self {
        Self {
            limits,
            accounting_policy: None,
            temporal_selections: None,
            cancel: None,
            purpose: Package::default(),
            #[cfg(any(test, feature = "test-support"))]
            fault: None,
            #[cfg(any(test, feature = "test-support"))]
            probe: None,
            #[cfg(any(test, feature = "test-support"))]
            through_original_operation: false,
        }
    }

    /// Test support: [`EmitRequest::new`] with the fixture limits.
    #[cfg(any(test, feature = "test-support"))]
    #[must_use]
    pub fn fixture() -> Self {
        Self::new(EmitLimits::fixture())
    }

    /// Test support: [`EmitRequest::new`] through the package's original
    /// source operation.
    #[cfg(any(test, feature = "test-support"))]
    #[must_use]
    pub fn original(limits: EmitLimits) -> Self {
        Self::new(limits).through_original_operation()
    }

    /// With caller-placed occurrences.
    #[must_use]
    pub fn regions(mut self, regions: &'a RegionResolver<'a>) -> Self {
        self.purpose.regions = Some(regions);
        self
    }
}

impl<'a, P> EmitRequest<'a, P> {
    /// Select the immutable accounting identity of fresh source emission.
    #[must_use]
    pub fn accounting_policy(mut self, policy: AccountingPolicy) -> Self {
        self.accounting_policy = Some(policy);
        self
    }

    /// With explicit clock selections.
    #[must_use]
    pub fn selections(mut self, selections: &'a [TemporalClockSelection]) -> Self {
        self.temporal_selections = Some(selections);
        self
    }

    /// With the caller's cancellation handle.
    #[must_use]
    pub fn cancel(mut self, cancel: &'a Cancel) -> Self {
        self.cancel = Some(cancel);
        self
    }

    /// The same request for another purpose.
    fn for_purpose<Q>(self, purpose: Q) -> EmitRequest<'a, Q> {
        EmitRequest {
            limits: self.limits,
            accounting_policy: self.accounting_policy,
            temporal_selections: self.temporal_selections,
            cancel: self.cancel,
            purpose,
            #[cfg(any(test, feature = "test-support"))]
            fault: self.fault,
            #[cfg(any(test, feature = "test-support"))]
            probe: self.probe,
            #[cfg(any(test, feature = "test-support"))]
            through_original_operation: self.through_original_operation,
        }
    }

    /// Resolve package-origin policy before starting any writer work.
    pub(super) fn selected_for(&self, package: &CheckedPackage) -> Result<Self, EmitRefusal>
    where
        P: Copy,
    {
        let bound = bound_accounting_policy(package);
        if let (Some((name, bound)), Some(requested)) = (bound, self.accounting_policy) {
            require_accounting_policy(name, bound, requested)?;
        }
        let policy = bound
            .map(|(_, policy)| policy)
            .or(self.accounting_policy)
            .unwrap_or(AccountingPolicy::V1);
        Ok(self.accounting_policy(policy))
    }

    pub(super) fn selected_policy(&self) -> AccountingPolicy {
        self.accounting_policy.unwrap_or(AccountingPolicy::V1)
    }

    /// The same request as a [`Dependency`] emission.
    #[must_use]
    pub fn dependency(self) -> EmitRequest<'a, Dependency> {
        self.for_purpose(Dependency)
    }

    /// The same request for the [`Linked`] library `identity`.
    #[must_use]
    pub fn linked(
        self,
        identity: &'a fsl_semantics::library::LibraryName,
    ) -> EmitRequest<'a, Linked<'a>> {
        self.for_purpose(Linked { identity })
    }

    /// The same request as an [`Analysis`] emission.
    #[must_use]
    pub fn analysis(self) -> EmitRequest<'a, Analysis> {
        self.for_purpose(Analysis)
    }

    /// The same request for [`ProtocolResults`].
    #[must_use]
    pub fn protocol_results(self) -> EmitRequest<'a, ProtocolResults> {
        self.for_purpose(ProtocolResults)
    }

    /// Test support: with an injected node-write failure.
    #[cfg(any(test, feature = "test-support"))]
    #[must_use]
    pub fn fault(mut self, fault: &'a NodeFault<'a>) -> Self {
        self.fault = Some(fault);
        self
    }

    /// Test support: with an emission observer.
    #[cfg(any(test, feature = "test-support"))]
    #[must_use]
    pub fn probe(mut self, probe: &'a std::cell::RefCell<dyn EmitProbe + 'a>) -> Self {
        self.probe = Some(probe);
        self
    }

    /// Test support: emit through the package's original source operation when
    /// it has one.
    #[cfg(any(test, feature = "test-support"))]
    #[must_use]
    pub fn through_original_operation(mut self) -> Self {
        self.through_original_operation = true;
        self
    }

    /// Whether the request replaces or observes the node writes, so a
    /// remembered emission cannot answer it.
    fn overrides_writes(&self) -> bool {
        #[cfg(any(test, feature = "test-support"))]
        {
            self.fault.is_some() || self.probe.is_some()
        }
        #[cfg(not(any(test, feature = "test-support")))]
        {
            false
        }
    }
}

pub(super) mod purpose {
    use super::EmitRefusal;
    use super::{CheckedPackage, EmitRequest, SourceEmissionOperation};

    /// How one purpose emits. Private, so the purposes are the ones declared
    /// beside [`super::emit`].
    pub trait Run: Sized {
        type Output<'p>;
        /// The emission of `package` itself.
        fn over<'p>(
            request: &EmitRequest<'_, Self>,
            package: &'p CheckedPackage,
        ) -> Self::Output<'p>;
        /// The emission within an explicit source operation.
        fn within<'p>(
            request: &EmitRequest<'_, Self>,
            operation: &mut SourceEmissionOperation<'p>,
        ) -> Self::Output<'p>;
        /// `refusal` as this purpose reports it.
        fn refused<'p>(refusal: EmitRefusal) -> Self::Output<'p>;
    }
}

/// A purpose of an [`EmitRequest`]: [`Package`], [`Dependency`], [`Linked`],
/// [`Analysis`] or [`ProtocolResults`].
pub trait EmitPurpose: purpose::Run + Copy {}

impl EmitPurpose for Package<'_> {}
impl EmitPurpose for Dependency {}
impl EmitPurpose for Linked<'_> {}
impl EmitPurpose for Analysis {}
impl EmitPurpose for ProtocolResults {}

/// Emit `package` for the request's purpose. The one emission entry point;
/// a package that carries a source-use owner emits within a
/// [`SourceEmissionOperation`] instead.
pub fn emit<'p, P: EmitPurpose>(
    package: &'p CheckedPackage,
    request: &EmitRequest<'_, P>,
) -> P::Output<'p> {
    let request = match request.selected_for(package) {
        Ok(request) => request,
        Err(refusal) => return <P as purpose::Run>::refused(refusal),
    };
    #[cfg(any(test, feature = "test-support"))]
    if request.through_original_operation && crate::has_original_source_operation(package) {
        return match crate::original_source_operation(package) {
            Ok(mut operation) => <P as purpose::Run>::within(&request, &mut operation),
            Err(refusal) => <P as purpose::Run>::refused(refusal),
        };
    }
    <P as purpose::Run>::over(&request, package)
}

/// One pass over `package` as `request` places and observes it, charging
/// `source_owner` when an explicit operation runs it.
pub(super) fn emit_placed<P>(
    package: &CheckedPackage,
    request: &EmitRequest<'_, P>,
    regions: Option<&RegionResolver<'_>>,
    cancel: &Cancel,
    source_owner: Option<&mut UseEmissionBudget>,
) -> Result<Emission, EmitRefusal> {
    let graph = package.checker_record();
    let own_regions = |location: &Location| graph.region(location);
    let regions = regions.unwrap_or(&own_regions);
    let mut noop = NoopEmitProbe;
    #[cfg(any(test, feature = "test-support"))]
    let mut observer = request.probe.map(std::cell::RefCell::borrow_mut);
    #[cfg(any(test, feature = "test-support"))]
    let probe: &mut dyn EmitProbe = match observer.as_mut() {
        Some(observer) => &mut **observer,
        None => &mut noop,
    };
    #[cfg(not(any(test, feature = "test-support")))]
    let probe: &mut dyn EmitProbe = &mut noop;
    #[cfg(any(test, feature = "test-support"))]
    let fault = |node: &CheckedNodeId| request.fault.and_then(|fault| fault(node));
    #[cfg(not(any(test, feature = "test-support")))]
    let fault = |_: &CheckedNodeId| None;
    // An injected failure outside a source operation is returned as the fault
    // wrote it; every other refusal over the output ceiling gets a locus.
    #[cfg(any(test, feature = "test-support"))]
    let unlocated = request.fault.is_some() && source_owner.is_none();
    #[cfg(not(any(test, feature = "test-support")))]
    let unlocated = false;
    emit_package_inner_with_probe(
        package,
        regions,
        fault,
        cancel,
        EmitPackagePlan {
            decodes: &ir_decodes,
            temporal_selections: request.temporal_selections.unwrap_or_default(),
            limits: request.limits,
            accounting_policy: request.selected_policy(),
        },
        probe,
        source_owner,
    )
    .map_err(|refusal| {
        if unlocated {
            refusal
        } else {
            locate_output_limit(refusal, graph)
        }
    })
}

/// With neither clock selections nor a cancel handle, a package emitted
/// before returns its remembered emission, so a dependency reached again, or
/// a caller that emits what the lifecycle already emitted, does not emit it
/// twice. A successful abstraction binding changes the package and drops that
/// emission ([`CheckedPackage::bind_abstraction`]). A remembered emission
/// longer than the request's ceiling is refused with
/// [`fsl_package_base::EmitRefusal::OutputLimit`] in place of being returned.
///
/// With a cancel handle and no selections it always emits, so every node is
/// polled, and remembers the emission. A cancelled handle stops the emitter
/// with [`fsl_package_base::EmitRefusal::Cancelled`] and writes no bytes.
///
/// With selections or caller-placed regions it emits under them and neither
/// reads nor populates the remembered emission.
///
/// Within a source operation it never reads a remembered emission; a complete
/// emission without selections or caller-placed regions is remembered for the
/// package's importers.
impl purpose::Run for Package<'_> {
    type Output<'p> = Result<Emission, EmitRefusal>;

    #[implements("FR-640-AC-16")]
    fn over<'p>(request: &EmitRequest<'_, Self>, package: &'p CheckedPackage) -> Self::Output<'p> {
        let limits = request.limits;
        let regions = request.purpose.regions;
        let placed = regions.is_some() || request.overrides_writes();
        let remembers = !placed && request.temporal_selections.is_none();
        if placed {
            require_protocol_results_for_refusals(package)?;
        }
        let own;
        let cancel = match request.cancel {
            Some(cancel) => cancel,
            None => {
                if remembers {
                    require_protocol_results_for_refusals(package)?;
                    if let Some(emission) =
                        remembered_for_policy(package, request.selected_policy())
                    {
                        return remembered_within(&emission, limits, package.checker_record());
                    }
                }
                own = source_emission_cancel(package, limits)?;
                &own
            }
        };
        require_protocol_results_for_refusals(package)?;
        let emission = emit_placed(package, request, regions, cancel, None)?;
        if remembers {
            remember_emission(package, &emission, None);
        }
        Ok(emission)
    }

    #[implements("FSpec-FR-322-AC-665", "FSpec-FR-322-AC-666")]
    #[implements("FR-640-AC-16")]
    fn within<'p>(
        request: &EmitRequest<'_, Self>,
        operation: &mut SourceEmissionOperation<'p>,
    ) -> Self::Output<'p> {
        let regions = request.purpose.regions;
        let emission = operation.pass(request, regions)?;
        if regions.is_none()
            && !request.overrides_writes()
            && request.temporal_selections.is_none()
            && emission.omitted().is_empty()
        {
            remember_emission(operation.package, &emission, None);
        }
        Ok(emission)
    }

    fn refused<'p>(refusal: EmitRefusal) -> Self::Output<'p> {
        Err(refusal)
    }
}

impl purpose::Run for Dependency {
    type Output<'p> = Result<Emission, EmitRefusal>;

    #[implements("FR-640-AC-16")]
    fn over<'p>(request: &EmitRequest<'_, Self>, package: &'p CheckedPackage) -> Self::Output<'p> {
        let mut selected = request.for_purpose(Package::default());
        selected.temporal_selections = Some(request.temporal_selections.unwrap_or_default());
        let emission = <Package<'_> as purpose::Run>::over(&selected, package)?;
        remember_emission(package, &emission, request.temporal_selections);
        Ok(emission)
    }

    #[implements("FR-640-AC-17", "FSpec-FR-322-AC-666")]
    #[implements("FR-640-AC-16")]
    fn within<'p>(
        request: &EmitRequest<'_, Self>,
        operation: &mut SourceEmissionOperation<'p>,
    ) -> Self::Output<'p> {
        let emission = operation.pass(request, None)?;
        if emission.omitted().is_empty() {
            remember_emission(operation.package, &emission, request.temporal_selections);
        }
        Ok(emission)
    }

    fn refused<'p>(refusal: EmitRefusal) -> Self::Output<'p> {
        Err(refusal)
    }
}

impl purpose::Run for Linked<'_> {
    type Output<'p> = Option<Result<Emission, EmitRefusal>>;

    #[implements("FR-640-AC-17")]
    fn over<'p>(request: &EmitRequest<'_, Self>, package: &'p CheckedPackage) -> Self::Output<'p> {
        let identity = request.purpose.identity;
        let selected = checked_data::selections(package).get(identity)?;
        let graph = checked_data::selected_package(selected).checker_record();
        let emission = dependency_emission(package, identity)?;
        let offered = emission.package();
        Some(
            require_accounting_policy(
                offered.name(),
                offered.accounting_policy(),
                request.selected_policy(),
            )
            .and_then(|()| remembered_within(emission, request.limits, graph)),
        )
    }

    fn within<'p>(
        request: &EmitRequest<'_, Self>,
        operation: &mut SourceEmissionOperation<'p>,
    ) -> Self::Output<'p> {
        Self::over(request, operation.package)
    }

    fn refused<'p>(refusal: EmitRefusal) -> Self::Output<'p> {
        Some(Err(refusal))
    }
}

impl purpose::Run for Analysis {
    type Output<'p> = fsl_package_base::AnalysisEmission;

    #[implements("FR-621-AC-31", "FR-277-AC-16")]
    fn over<'p>(request: &EmitRequest<'_, Self>, package: &'p CheckedPackage) -> Self::Output<'p> {
        let own;
        let cancel = match request.cancel {
            Some(cancel) => cancel,
            None => match source_emission_cancel(package, request.limits) {
                Ok(created) => {
                    own = created;
                    &own
                }
                Err(refusal) => return fsl_package_base::AnalysisEmission::Refused(refusal),
            },
        };
        emit_checked_for_analysis_impl(
            package,
            request.temporal_selections.unwrap_or_default(),
            cancel,
            request.limits,
            request.selected_policy(),
            None,
        )
    }

    #[implements("FR-621-AC-31", "FSpec-FR-322-AC-666")]
    fn within<'p>(
        request: &EmitRequest<'_, Self>,
        operation: &mut SourceEmissionOperation<'p>,
    ) -> Self::Output<'p> {
        let cancel = operation.cancel_for(request.cancel);
        let package = operation.package;
        emit_checked_for_analysis_impl(
            package,
            request.temporal_selections.unwrap_or_default(),
            &cancel,
            request.limits,
            request.selected_policy(),
            Some(operation.budget()),
        )
    }

    fn refused<'p>(refusal: EmitRefusal) -> Self::Output<'p> {
        fsl_package_base::AnalysisEmission::Refused(refusal)
    }
}

/// The protocol results of `package` as `request` selects and observes them.
fn emit_protocol_pass<'p>(
    package: &'p CheckedPackage,
    request: &EmitRequest<'_, ProtocolResults>,
    cancel: &Cancel,
    source_owner: Option<&mut UseEmissionBudget>,
) -> Result<ProtocolEmission<'p>, EmitRefusal> {
    let mut noop = NoopEmitProbe;
    #[cfg(any(test, feature = "test-support"))]
    let mut observer = request.probe.map(std::cell::RefCell::borrow_mut);
    #[cfg(any(test, feature = "test-support"))]
    let probe: &mut dyn EmitProbe = match observer.as_mut() {
        Some(observer) => &mut **observer,
        None => &mut noop,
    };
    #[cfg(not(any(test, feature = "test-support")))]
    let probe: &mut dyn EmitProbe = &mut noop;
    emit_checked_protocol_results_impl(
        package,
        request.temporal_selections.unwrap_or_default(),
        cancel,
        request.limits,
        request.selected_policy(),
        probe,
        source_owner,
    )
}

impl purpose::Run for ProtocolResults {
    type Output<'p> = Result<ProtocolEmission<'p>, EmitRefusal>;

    fn over<'p>(request: &EmitRequest<'_, Self>, package: &'p CheckedPackage) -> Self::Output<'p> {
        let own;
        let cancel = match request.cancel {
            Some(cancel) => cancel,
            None => {
                own = source_emission_cancel(package, request.limits)?;
                &own
            }
        };
        emit_protocol_pass(package, request, cancel, None)
    }

    #[implements("FR-869-AC-10", "FSpec-FR-322-AC-666")]
    fn within<'p>(
        request: &EmitRequest<'_, Self>,
        operation: &mut SourceEmissionOperation<'p>,
    ) -> Self::Output<'p> {
        let cancel = operation.cancel_for(request.cancel);
        let package = operation.package;
        emit_protocol_pass(package, request, &cancel, Some(operation.budget()))
    }

    fn refused<'p>(refusal: EmitRefusal) -> Self::Output<'p> {
        Err(refusal)
    }
}
