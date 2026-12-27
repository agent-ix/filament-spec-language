// SPDX-License-Identifier: AGPL-3.0-or-later
//! Protocol carriers reached through admitted body and consuming-use visits.

use filament_contract_model::{
    CheckedBodyLocationCursorError, CheckedNodeId, CheckedNodeKind, CheckedOccurrence,
    CheckedOccurrenceRole, CheckedPackageV2, CheckedSemanticNodeV2, CheckedTerm,
    CheckedUseLocationReadError, CheckedUseLocationRoot, ProtocolForm,
};
use filament_exact::{Bounds, Stop, StorageBudget};
use fsl_foundation::{eval_storage::LeasedVec, exec::StorageOwner, Setting};
use ix_trace_rs::implements;

use super::{local_node, Occurrence, ProofJob, ProofSelectionRefusal, ProofSource, ProtocolTarget};

/// The original admitted body or consuming-use coordinate of a reached term.
#[derive(Clone, Copy, Debug)]
pub enum ProtocolVisit<'a> {
    /// A carrier visit in the exact function body.
    Body {
        /// The original function node of the carrier's package.
        function: &'a CheckedSemanticNodeV2,
        /// The admitted term ordinal.
        term_ordinal: u64,
    },
    /// A carrier visit in an authored expression slot.
    Use {
        /// The original consuming declaration, occurrence and slot.
        root: &'a CheckedUseLocationRoot,
        /// The original traversal position in this root.
        visit: u64,
        /// The ordinal of this term occurrence in the root.
        term_ordinal: u64,
    },
}

impl ProtocolVisit<'_> {
    pub(super) fn same(self, other: Self) -> bool {
        match (self, other) {
            (
                Self::Body {
                    function,
                    term_ordinal,
                },
                Self::Body {
                    function: candidate,
                    term_ordinal: rank,
                },
            ) => std::ptr::eq(function, candidate) && term_ordinal == rank,
            (
                Self::Use {
                    root,
                    visit,
                    term_ordinal,
                },
                Self::Use {
                    root: candidate,
                    visit: position,
                    term_ordinal: rank,
                },
            ) => std::ptr::eq(root, candidate) && visit == position && term_ordinal == rank,
            _ => false,
        }
    }
}

/// The reached invocation that selected this callee's exact admitted body.
#[derive(Clone, Copy, Debug)]
pub struct ProtocolCall<'a> {
    occurrence: Occurrence<'a>,
    visit: ProtocolVisit<'a>,
}

impl<'a> ProtocolCall<'a> {
    /// The original call occurrence in the caller's package.
    pub const fn occurrence(self) -> Occurrence<'a> {
        self.occurrence
    }

    /// The call occurrence's exact admitted visit.
    pub const fn visit(self) -> ProtocolVisit<'a> {
        self.visit
    }

    pub(super) fn same(self, other: Self) -> bool {
        super::same_occurrence(self.occurrence, other.occurrence) && self.visit.same(other.visit)
    }
}

#[derive(Clone, Copy)]
struct Body<'a> {
    package: &'a CheckedPackageV2,
    function: &'a CheckedSemanticNodeV2,
    call: Option<ProtocolCall<'a>>,
    parent: Option<usize>,
}

struct Reached<'a, 'budget> {
    bounds: &'budget Bounds,
    storage: &'budget StorageBudget,
    bodies: LeasedVec<Body<'a>>,
    targets: LeasedVec<ProtocolTarget<'a>>,
}

impl<'a> ProofJob<'a> {
    /// Borrow the checked local targets of carriers at this job's original
    /// visits. A call follows the binding in its actual location row to the
    /// selected package instance and then reads that instance's body rows.
    #[implements("FR-531-AC-85", "FR-531-AC-86", "FSpec-FR-322-AC-66")]
    pub fn protocol_targets(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<LeasedVec<ProtocolTarget<'a>>, ProofSelectionRefusal> {
        let owner = StorageOwner::new(storage.clone(), Setting::I2NativeJoinStorage.name());
        let mut reached = Reached {
            bounds,
            storage,
            bodies: LeasedVec::new(&owner).map_err(ProofSelectionRefusal::Stopped)?,
            targets: LeasedVec::new(&owner).map_err(ProofSelectionRefusal::Stopped)?,
        };
        let original = self.original();
        match self.source() {
            ProofSource::Function(function) => {
                reached
                    .bodies
                    .push(Body {
                        package: original.package(),
                        function,
                        call: None,
                        parent: None,
                    })
                    .map_err(ProofSelectionRefusal::Stopped)?;
            }
            ProofSource::Requirement(_) => reached.uses(original)?,
        }
        let mut index = 0;
        while let Some(body) = reached.bodies.as_slice().get(index).copied() {
            reached.body(index, body)?;
            index += 1;
        }
        Ok(reached.targets)
    }
}

impl<'a> Reached<'a, '_> {
    fn uses(&mut self, original: Occurrence<'a>) -> Result<(), ProofSelectionRefusal> {
        let package = original.package();
        if original.site().role != CheckedOccurrenceRole::Claim {
            return Ok(());
        }
        let Some(rows) = package
            .checked_term_data()
            .and_then(|data| data.use_locations.as_deref())
        else {
            return Ok(());
        };
        let mut previous = None;
        for row in rows {
            self.bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
            let root = &row.root;
            if &root.declaration != original.node()
                || root.occurrence != original.site().ordinal
                || previous == Some(root)
            {
                continue;
            }
            previous = Some(root);
            let mut cursor = package
                .use_locations_bounded(root, self.bounds, self.storage)
                .map_err(use_error)?;
            while let Some(location) = cursor.next_location().map_err(use_error)? {
                let row = location.row;
                let visit = ProtocolVisit::Use {
                    root,
                    visit: row.visit,
                    term_ordinal: row.term_ordinal,
                };
                self.term(package, &row.application, &row.occurrence, visit, None)?;
            }
        }
        Ok(())
    }

    fn body(&mut self, index: usize, body: Body<'a>) -> Result<(), ProofSelectionRefusal> {
        let mut cursor = body
            .package
            .body_locations_with_native_budget(&body.function.node_id, self.bounds, self.storage)
            .map_err(body_error)?;
        while let Some(location) = cursor.next_location().map_err(body_error)? {
            let row = location.row;
            let visit = ProtocolVisit::Body {
                function: body.function,
                term_ordinal: row.term_ordinal,
            };
            self.term(
                body.package,
                &row.application,
                &row.occurrence,
                visit,
                Some(index),
            )?;
        }
        Ok(())
    }

    fn term(
        &mut self,
        package: &'a CheckedPackageV2,
        node: &CheckedNodeId,
        site: &CheckedOccurrence,
        visit: ProtocolVisit<'a>,
        parent: Option<usize>,
    ) -> Result<(), ProofSelectionRefusal> {
        if package.node_kind(node)
            == Some(CheckedNodeKind::Protocol(ProtocolForm::ProtocolReference))
        {
            let original = Occurrence::from_checked(package, node, site)
                .ok_or(ProofSelectionRefusal::WrongProtocolOccurrence)?;
            let calls = self.call_path(parent)?;
            return self
                .targets
                .push(ProtocolTarget::select(
                    package,
                    original,
                    visit,
                    calls,
                    self.bounds,
                )?)
                .map_err(ProofSelectionRefusal::Stopped);
        }
        let Some(CheckedTerm::Application {
            operation,
            arguments,
            ..
        }) = package.term(node)
        else {
            return Ok(());
        };
        if operation.identity() != Some("filament.op.function.call") {
            return Ok(());
        }
        let (owner, id) = match arguments.first() {
            Some(CheckedTerm::Reference { target }) => (package, target),
            Some(CheckedTerm::DependencyReference {
                package: selected,
                node,
            }) => {
                let mut found = None;
                for (lock, admitted) in package
                    .lock()
                    .dependency_selections
                    .iter()
                    .zip(package.direct_dependencies())
                {
                    self.bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
                    if &lock.identity == selected {
                        found = Some(admitted);
                        break;
                    }
                }
                (found.ok_or(ProofSelectionRefusal::Target)?, node)
            }
            _ => return Ok(()),
        };
        let function = local_node(owner, id, self.bounds)?.ok_or(ProofSelectionRefusal::Target)?;
        if !matches!(
            owner.node_kind(&function.node_id),
            Some(CheckedNodeKind::Function(_))
        ) {
            return Err(ProofSelectionRefusal::Target);
        }
        let mut ancestor = parent;
        while let Some(index) = ancestor {
            self.bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
            let body = self.bodies.as_slice()[index];
            if std::ptr::eq(body.package, owner) && std::ptr::eq(body.function, function) {
                return Ok(());
            }
            ancestor = body.parent;
        }
        let occurrence =
            Occurrence::from_checked(package, node, site).ok_or(ProofSelectionRefusal::Target)?;
        self.bodies
            .push(Body {
                package: owner,
                function,
                call: Some(ProtocolCall { occurrence, visit }),
                parent,
            })
            .map_err(ProofSelectionRefusal::Stopped)
    }

    #[implements("FR-531-AC-86")]
    fn call_path(
        &self,
        mut ancestor: Option<usize>,
    ) -> Result<LeasedVec<ProtocolCall<'a>>, ProofSelectionRefusal> {
        let owner = StorageOwner::new(self.storage.clone(), Setting::I2NativeJoinStorage.name());
        let mut calls = LeasedVec::new(&owner).map_err(ProofSelectionRefusal::Stopped)?;
        while let Some(index) = ancestor {
            self.bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
            let body = self.bodies.as_slice()[index];
            if let Some(call) = body.call {
                calls.push(call).map_err(ProofSelectionRefusal::Stopped)?;
            }
            ancestor = body.parent;
        }
        calls.as_mut_slice().reverse();
        Ok(calls)
    }
}

#[implements("FR-531-AC-85", "FSpec-FR-322-AC-685")]
pub(super) fn is_exact_body_carrier(
    original: Occurrence<'_>,
    function: &CheckedSemanticNodeV2,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, ProofSelectionRefusal> {
    let mut cursor = original
        .package()
        .body_locations_with_native_budget(&function.node_id, bounds, storage)
        .map_err(body_error)?;
    let Some(first) = cursor.next_location().map_err(body_error)? else {
        return Ok(false);
    };
    Ok(&first.row.application == original.node()
        && &first.row.occurrence == original.site()
        && cursor.next_location().map_err(body_error)?.is_none())
}

fn body_error(error: CheckedBodyLocationCursorError<Stop>) -> ProofSelectionRefusal {
    match error {
        CheckedBodyLocationCursorError::Read(_) => ProofSelectionRefusal::WrongProtocolOccurrence,
        CheckedBodyLocationCursorError::Budget(stop) => ProofSelectionRefusal::Stopped(stop),
        CheckedBodyLocationCursorError::Allocation { source, .. } => {
            ProofSelectionRefusal::Allocation(source)
        }
    }
}

fn use_error(error: CheckedUseLocationReadError) -> ProofSelectionRefusal {
    match error {
        CheckedUseLocationReadError::Stopped(stop) => ProofSelectionRefusal::Stopped(stop),
        CheckedUseLocationReadError::Unavailable
        | CheckedUseLocationReadError::MissingRoot
        | CheckedUseLocationReadError::MissingRow => ProofSelectionRefusal::WrongProtocolOccurrence,
    }
}
