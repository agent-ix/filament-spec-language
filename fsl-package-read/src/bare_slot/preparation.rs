// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original causes of caller-funded bytes-route protocol preparation.

use ix_trace_rs::implements;

use super::BareSelectionFailure;
use crate::wire_id::WireGraphPreparationError;
use fsl_foundation::budget::DiagnosticStop;

/// A native prepared slot could not be constructed. This records original
/// owner data; it supplies no wire representation or diagnostic allowance.
#[derive(Debug)]
pub enum BareProtocolPreparationError {
    /// The unchanged selector/projection refusal and its actual locus.
    Selection(BareSelectionFailure),
    /// Original structural identity, reservation or caller-admission failure.
    /// A Denied marker leaves the first actual stop in the caller adapter.
    Identity(WireGraphPreparationError),
    /// The original literal/kernel stop under the actual invocation meter.
    Native(Box<DiagnosticStop>),
    /// The supplied original world belongs to a different BarePackage owner.
    ForeignWorld,
}

impl From<BareSelectionFailure> for BareProtocolPreparationError {
    #[implements("FR-226-AC-13")]
    fn from(failure: BareSelectionFailure) -> Self {
        Self::Selection(failure)
    }
}
impl From<super::SlotSelectionFailure> for BareProtocolPreparationError {
    #[implements("FR-226-AC-13")]
    fn from(failure: super::SlotSelectionFailure) -> Self {
        Self::Selection(failure.into())
    }
}
impl From<WireGraphPreparationError> for BareProtocolPreparationError {
    #[implements("FR-226-AC-13")]
    fn from(failure: WireGraphPreparationError) -> Self {
        Self::Identity(failure)
    }
}
impl From<DiagnosticStop> for BareProtocolPreparationError {
    #[implements("FR-226-AC-13")]
    fn from(failure: DiagnosticStop) -> Self {
        Self::Native(Box::new(failure))
    }
}

use crate::reader_protocol_projection::{AdmissionStopped, ReaderProvision};

pub(crate) enum SlotFailure {
    Selection(BareSelectionFailure),
    Admission(AdmissionStopped),
}
impl From<super::SlotSelectionFailure> for SlotFailure {
    #[implements("FR-226-AC-13")]
    fn from(original: super::SlotSelectionFailure) -> Self {
        Self::Selection(original.into())
    }
}
impl From<BareSelectionFailure> for SlotFailure {
    #[implements("FR-226-AC-13")]
    fn from(original: BareSelectionFailure) -> Self {
        Self::Selection(original)
    }
}
impl From<AdmissionStopped> for SlotFailure {
    #[implements("FR-226-AC-13")]
    fn from(original: AdmissionStopped) -> Self {
        Self::Admission(original)
    }
}

/// How a slot read is admitted: through the caller's preparation provision,
/// or on the plain route under the caller's own bounds and storage owner.
#[derive(Clone, Copy)]
pub(crate) enum SlotAdmission<'a> {
    /// The caller's preparation provision admits every step.
    Provision(&'a dyn ReaderProvision),
    /// The plain route reads under the caller's bounds and storage owner.
    Plain(
        &'a filament_exact::Bounds,
        &'a filament_exact::StorageBudget,
    ),
}
impl<'p> SlotAdmission<'p> {
    /// The caller's preparation provision, absent on the plain route.
    pub(crate) fn provision(&self) -> Option<&'p dyn ReaderProvision> {
        match *self {
            Self::Provision(caller) => Some(caller),
            Self::Plain(..) => None,
        }
    }
    /// The caller's bounds and storage owner on either route.
    pub(crate) fn exact(
        &self,
    ) -> (
        &'p filament_exact::Bounds,
        &'p filament_exact::StorageBudget,
    ) {
        match *self {
            Self::Provision(caller) => (caller.bounds(), caller.storage_budget()),
            Self::Plain(bounds, storage) => (bounds, storage),
        }
    }
    /// A plain-route stop at `form`, carried as a stop.
    pub(crate) fn stopped(
        &self,
        form: &'static str,
    ) -> impl Fn(filament_exact::Stop) -> SlotFailure + 'p {
        let admission = *self;
        move |stop| match admission {
            Self::Provision(caller) => SlotFailure::Admission(caller.stop(stop)),
            Self::Plain(..) => SlotFailure::Selection(BareSelectionFailure::stopped(form)(stop)),
        }
    }
    #[implements("FR-226-AC-13")]
    pub(crate) fn work(&self, units: usize) -> Result<(), SlotFailure> {
        if let Some(caller) = self.provision() {
            caller.work(units)?;
        } else {
            self.exact().0.poll().map_err(self.stopped("slot-work"))?;
        }
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    pub(crate) fn push<T>(&self, values: &mut Vec<T>, value: T) -> Result<(), SlotFailure> {
        self.work(1)?;
        if let Some(caller) = self.provision() {
            caller.storage(std::mem::size_of::<T>())?;
            caller.allocation(values.try_reserve_exact(1))?;
        }
        values.push(value);
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    pub(crate) fn text(&self, original: &str) -> Result<String, SlotFailure> {
        self.work(original.len())?;
        if let Some(caller) = self.provision() {
            caller.storage(original.len())?;
            let mut copied = String::new();
            caller.allocation(copied.try_reserve_exact(original.len()))?;
            copied.push_str(original);
            Ok(copied)
        } else {
            Ok(original.to_owned())
        }
    }
    #[implements("FR-226-AC-13")]
    pub(crate) fn same_text(&self, left: &str, right: &str) -> Result<bool, SlotFailure> {
        self.work(left.len())?;
        self.work(right.len())?;
        Ok(left == right)
    }
    #[implements("FR-226-AC-13")]
    pub(crate) fn key_copy(
        &self,
        key: &filament_exact::NodeKey,
    ) -> Result<filament_exact::NodeKey, SlotFailure> {
        match self.provision() {
            Some(caller) => Ok(caller.copy_key(key)?),
            None => Ok(key.clone()),
        }
    }
    #[implements("FR-226-AC-13")]
    pub(crate) fn lookup<'a>(
        &self,
        package: &'a filament_contract_model::CheckedPackageV2,
        id: &filament_contract_model::CheckedNodeId,
    ) -> Result<Option<&'a filament_contract_model::CheckedSemanticNodeV2>, SlotFailure> {
        for node in &package.resolved_graph().nodes {
            self.work(1)?;
            let same = match self.provision() {
                Some(caller) => caller.compare_ids(&node.node_id, id)?.is_eq(),
                None => node.node_id == *id,
            };
            if same {
                return Ok(Some(node));
            }
        }
        Ok(None)
    }
    #[implements("FR-226-AC-13")]
    pub(crate) fn descriptor(
        &self,
        key: &filament_exact::NodeKey,
        member: &str,
        index: Option<usize>,
    ) -> Result<crate::ProtocolSlotDescriptor, SlotFailure> {
        Ok(crate::ProtocolSlotDescriptor::new(
            self.key_copy(key)?,
            self.text(member)?,
            index,
        ))
    }
    #[implements("FR-226-AC-13")]
    pub(crate) fn error(&self, original: SlotFailure) -> BareProtocolPreparationError {
        match original {
            SlotFailure::Selection(original) => BareProtocolPreparationError::Selection(original),
            SlotFailure::Admission(_) => self
                .provision()
                .expect("the paid unwind retains its caller")
                .stopped(),
        }
    }
    #[implements("FR-226-AC-13")]
    pub(crate) fn map_projection_result<T>(
        &self,
        result: Result<T, BareProtocolPreparationError>,
    ) -> Result<T, SlotFailure> {
        match result {
            Ok(value) => Ok(value),
            Err(BareProtocolPreparationError::Selection(original)) => {
                Err(SlotFailure::Selection(original))
            }
            Err(original) => Err(SlotFailure::Admission(
                self.provision()
                    .expect("paid projection retains its caller")
                    .fail(original),
            )),
        }
    }
    #[implements("FR-226-AC-13")]
    pub(crate) fn literal<'a>(
        &self,
        term: &'a filament_contract_model::CheckedTerm,
    ) -> Result<Option<filament_contract_model::CheckedLiteralRead<'a>>, SlotFailure> {
        match self.provision() {
            Some(caller) => Ok(caller.literal_read(term)?),
            None => {
                let (bounds, storage) = self.exact();
                term.literal_read(bounds, storage)
                    .map_err(self.stopped("slot-literal"))
            }
        }
    }
    #[implements("FR-226-AC-13")]
    pub(crate) fn format(
        &self,
        arguments: core::fmt::Arguments<'_>,
    ) -> Result<String, SlotFailure> {
        use core::fmt::Write;
        if self.provision().is_none() {
            return Ok(arguments.to_string());
        }
        let mut output = SiteWriter {
            admission: self,
            text: String::new(),
            failed: None,
        };
        let result = output.write_fmt(arguments);
        match output.failed {
            Some(original) => Err(original.into()),
            None => {
                result.expect("native site formatting writes only admitted fragments");
                Ok(output.text)
            }
        }
    }
    #[implements("FR-226-AC-13")]
    pub(crate) fn missing_type(
        &self,
        package: &str,
        key: filament_exact::NodeKey,
    ) -> Result<SlotFailure, SlotFailure> {
        self.work(package.len())?;
        if let Some(caller) = self.provision() {
            caller.storage(package.len())?;
            caller.storage(256)?;
        }
        Ok(SlotFailure::Selection(BareSelectionFailure::Unsupported(
            Box::new(crate::UnsupportedView::missing_type(package, key)),
        )))
    }
    #[implements("FR-226-AC-13")]
    pub(crate) fn absent(
        &self,
        descriptor: &crate::protocol_selection::ProtocolSlotDescriptor,
    ) -> SlotFailure {
        match self.text(descriptor.member()) {
            Ok(name) => super::SlotSelectionFailure::MissingMember {
                name,
                index: descriptor.index(),
            }
            .into(),
            Err(original) => original,
        }
    }
    #[implements("FR-226-AC-13")]
    pub(crate) fn malformed(
        &self,
        descriptor: &crate::protocol_selection::ProtocolSlotDescriptor,
    ) -> SlotFailure {
        match self.key_copy(descriptor.node()) {
            Ok(key) => super::SlotSelectionFailure::MalformedNode(key).into(),
            Err(original) => original,
        }
    }
    #[implements("FR-226-AC-13")]
    pub(crate) fn binding<'a>(
        &self,
        terms: &'a [filament_contract_model::CheckedTerm],
        name: &str,
    ) -> Result<Option<&'a filament_contract_model::CheckedTerm>, SlotFailure> {
        crate::protocol_view::binding_member_with(terms, name, &mut |units| self.work(units))
    }

    #[implements("FR-226-AC-13")]
    pub(crate) fn argument<'a>(
        &self,
        node: &'a filament_contract_model::CheckedSemanticNodeV2,
        name: &str,
    ) -> Result<Option<&'a filament_contract_model::CheckedTerm>, SlotFailure> {
        match &node.body {
            filament_contract_model::CheckedTerm::Application { arguments, .. } => {
                self.binding(arguments, name)
            }
            _ => Ok(None),
        }
    }
    #[implements("FR-226-AC-13")]
    pub(crate) fn group<'a>(
        &self,
        term: &'a filament_contract_model::CheckedTerm,
        name: &str,
    ) -> Result<Option<&'a filament_contract_model::CheckedTerm>, SlotFailure> {
        match term {
            filament_contract_model::CheckedTerm::Aggregate { members, .. } => {
                self.binding(members, name)
            }
            _ => Ok(None),
        }
    }
    #[implements("FR-226-AC-13")]
    pub(crate) fn names<'a>(
        &self,
        node: &'a filament_contract_model::CheckedSemanticNodeV2,
    ) -> Result<Vec<&'a str>, SlotFailure> {
        let mut names = Vec::new();
        if let Some(declaration) = &node.declaration {
            for name in &declaration.qualified_name {
                self.push(&mut names, name.as_ref())?;
            }
        }
        Ok(names)
    }
    #[implements("FR-226-AC-13")]
    pub(crate) fn path<'a>(
        &self,
        parts: impl Iterator<Item = &'a str>,
    ) -> Result<Vec<String>, SlotFailure> {
        let mut path = Vec::new();
        for part in parts {
            let text = self.text(part)?;
            self.push(&mut path, text)?;
        }
        Ok(path)
    }
    #[implements("FR-226-AC-13")]
    pub(crate) fn control_path(
        &self,
        package: &filament_contract_model::CheckedPackageV2,
        protocol: &str,
        id: &filament_contract_model::CheckedNodeId,
        descriptor: &crate::protocol_selection::ProtocolSlotDescriptor,
    ) -> Result<Vec<String>, SlotFailure> {
        use crate::protocol_view::{ControlSiteFailure, ViewRefusal};
        let result = match self.provision() {
            Some(caller) => {
                crate::protocol_view::control_site_path_with(package, protocol, id, caller)
            }
            None => crate::protocol_view::control_site_path(package, protocol, id)
                .map_err(ControlSiteFailure::View),
        };
        match result {
            Ok(path) => Ok(path),
            Err(ControlSiteFailure::Admission(original)) => Err(original.into()),
            Err(ControlSiteFailure::View(ViewRefusal::MissingMember { member, .. })) => {
                Err(super::SlotSelectionFailure::MissingMember {
                    name: self.text(member)?,
                    index: None,
                }
                .into())
            }
            Err(ControlSiteFailure::View(
                ViewRefusal::UnknownProtocol { .. }
                | ViewRefusal::NotAProtocolClause { .. }
                | ViewRefusal::NotACompensation { .. }
                | ViewRefusal::MalformedMember { .. }
                | ViewRefusal::MissingSelection { .. },
            )) => Err(self.malformed(descriptor)),
        }
    }
    #[implements("FR-226-AC-13")]
    pub(crate) fn site(
        &self,
        protocol: &str,
        site: fsl_semantics::check::ProtocolSite<'_>,
    ) -> Result<String, SlotFailure> {
        if self.provision().is_none() {
            return Ok(fsl_semantics::check::protocol_site(protocol, site));
        }
        self.work(1)?;
        let mut output = SiteWriter {
            admission: self,
            text: String::new(),
            failed: None,
        };
        let result = fsl_semantics::check::write_protocol_site(&mut output, protocol, site);
        match output.failed {
            Some(original) => Err(original.into()),
            None => {
                result.expect("the admitted site writer retains every formatting error");
                Ok(output.text)
            }
        }
    }
}

struct SiteWriter<'a, 'caller> {
    admission: &'a SlotAdmission<'caller>,
    text: String,
    failed: Option<AdmissionStopped>,
}
impl core::fmt::Write for SiteWriter<'_, '_> {
    #[implements("FR-226-AC-13")]
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        if self.failed.is_some() {
            return Err(core::fmt::Error);
        }
        let caller = self
            .admission
            .provision()
            .expect("the paid site writer borrows its actual caller");
        let result = (|| {
            caller.work(text.len())?;
            caller.storage(text.len())?;
            caller.allocation(self.text.try_reserve_exact(text.len()))?;
            self.text.push_str(text);
            Ok(())
        })();
        match result {
            Ok(()) => Ok(()),
            Err(original) => {
                self.failed = Some(original);
                Err(core::fmt::Error)
            }
        }
    }
}
