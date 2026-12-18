// SPDX-License-Identifier: AGPL-3.0-or-later

use filament_contract_model::{
    compare_checked_node_ids, CapabilityKind, CheckedNativeTraversalBudget,
    CheckedNodeComparisonError, CheckedNodeId, CheckedOccurrence, CheckedOccurrenceRole,
    CheckedPackageV2, CheckedSemanticNodeV2, CheckedTerm, CheckedTraversalBudget,
    CheckedTraversalCharge, CheckedTraversalFootprint, NativeJoinBudget, NativeJoinLocus,
    NativeJoinLocusSource, RequirementRecord, SelectedExactIdentities, SelectedSourceObjects,
    SelectedSourceOperations, ValueValidityRecord,
};
use filament_exact::Cancel;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_package_base::wire_id::{try_structural_id, StructuralIdMaterializationError};
use ix_trace_rs::implements;

use super::{EntryValue, EntryValueSlot, EntryValues, ProofInputError};
use crate::reader_protocol_projection::function_parts;

mod contract;
mod domains;
mod reads;
use reads::Reads;

const LOCUS: NativeJoinLocus = NativeJoinLocus {
    source: NativeJoinLocusSource::Package,
    form: "proof_entry_values",
};

type ProjectionResult<T> = Result<T, ProofInputError>;

/// Producer witnesses already joined to the admitted package.
#[derive(Default)]
pub struct AdmittedEntryEvidence<'a> {
    /// Exact declaration identities needed by declaration-bearing value types.
    pub identities: Option<&'a SelectedExactIdentities>,
    /// The validated selection of operations authored in FSL source.
    pub source_operations: Option<&'a SelectedSourceOperations<'a>>,
    /// The validated source-object signatures from the same identity rows.
    pub source_objects: Option<&'a SelectedSourceObjects<'a>>,
    /// A complete census already charged to the same caller meter.
    pub source_census: Option<&'a filament_contract_model::CheckedSourceOperations<'a>>,
}

/// Read the entry values of one selected proof item directly from its admitted package.
///
/// The claim must match the retained requirement row by node, role and ordinal.
/// The reader borrows the supplied package and uses the caller's ledger and
/// cancellation handle. It never returns a partial projection.
///
/// # Errors
///
/// Returns the original budget or cancellation stop, or a typed refusal for
/// an item, declaration or input that cannot be read.
#[implements("FR-307-AC-7", "FR-940-AC-28", "FSpec-FR-331-AC-95")]
pub fn admitted_entry_values(
    package: &CheckedPackageV2,
    claim: &OccurrenceKey,
    evidence: AdmittedEntryEvidence<'_>,
    budget: &mut NativeJoinBudget,
    cancel: &Cancel,
) -> Result<EntryValues, ProofInputError> {
    let scalar_identities = SelectedExactIdentities::default();
    let mut reader = Reader {
        package,
        claim,
        identities: evidence.identities.unwrap_or(&scalar_identities),
        source_operations: evidence.source_operations,
        source_objects: evidence.source_objects,
        source_census: evidence.source_census,
        budget,
        cancel,
    };
    reader.work(1)?;
    let claim_id = try_structural_id(claim.node(), reader.budget, LOCUS);
    reader.work(0)?;
    let claim_id = match claim_id {
        Ok(claim_id) => claim_id,
        Err(StructuralIdMaterializationError::Allocation(_)) => return Err(reader.allocation()),
        Err(StructuralIdMaterializationError::Budget(_)) => return Err(reader.unavailable()),
    };
    let mut selected = None;
    for row in package.requirement_items() {
        reader.work(1)?;
        if row.occurrence.role.as_wire() == claim.origin().role().as_str()
            && row.occurrence.ordinal == claim.origin().ordinal()
            && matches!(
                row.kind,
                CapabilityKind::ValueValidity | CapabilityKind::OperationContract
            )
        {
            let structural = package
                .structural_key(&row.claim)
                .ok_or_else(|| reader.unavailable())?;
            if reader.same_id(structural, &claim_id)? && selected.replace(row).is_some() {
                return Err(reader.unavailable());
            }
        }
    }
    let row = selected.ok_or_else(|| reader.unavailable())?;
    let values = match row.record.as_ref().ok_or_else(|| reader.unavailable())? {
        RequirementRecord::ValueValidity(record) => reader.value(record)?,
        RequirementRecord::OperationContract(record) => reader.contract(row, record)?,
    };
    reader.work(0)?;
    Ok(values)
}

struct Reader<'a, 'b> {
    package: &'a CheckedPackageV2,
    claim: &'a OccurrenceKey,
    identities: &'a SelectedExactIdentities,
    source_objects: Option<&'a SelectedSourceObjects<'a>>,
    source_operations: Option<&'a SelectedSourceOperations<'a>>,
    source_census: Option<&'a filament_contract_model::CheckedSourceOperations<'a>>,
    budget: &'b mut NativeJoinBudget,
    cancel: &'a Cancel,
}

impl<'a> Reader<'a, '_> {
    fn unavailable(&self) -> ProofInputError {
        ProofInputError::ProjectionUnavailable(self.claim.clone())
    }

    fn allocation(&self) -> ProofInputError {
        ProofInputError::Fault(filament_semantic_value::catalog::InternalFault::new(
            "proof-entry-values",
            "allocation",
        ))
    }

    fn same_id(&mut self, left: &CheckedNodeId, right: &CheckedNodeId) -> ProjectionResult<bool> {
        compare_checked_node_ids(
            left,
            right,
            &mut CheckedNativeTraversalBudget::new(self.budget, self.cancel),
            LOCUS,
        )
        .map(std::cmp::Ordering::is_eq)
        .map_err(|error| match error {
            CheckedNodeComparisonError::Budget(stop) => ProofInputError::Stopped(stop),
            CheckedNodeComparisonError::Allocation { .. } => self.allocation(),
        })
    }

    fn work(&mut self, units: u128) -> ProjectionResult<()> {
        self.charge(CheckedTraversalCharge::Work {
            units,
            locus: LOCUS,
        })
    }

    fn own(&mut self, units: usize) -> ProjectionResult<()> {
        self.charge(CheckedTraversalCharge::Storage {
            footprint: CheckedTraversalFootprint {
                logical_units: units as u128,
                owned_bytes: 0,
            },
            locus: LOCUS,
        })
    }

    fn charge(&mut self, event: CheckedTraversalCharge) -> ProjectionResult<()> {
        CheckedNativeTraversalBudget::new(self.budget, self.cancel)
            .charge(event)
            .map_err(ProofInputError::Stopped)
    }

    fn node(&mut self, id: &CheckedNodeId) -> ProjectionResult<&'a CheckedSemanticNodeV2> {
        for node in &self.package.resolved_graph().nodes {
            self.work(1)?;
            if self.same_id(&node.node_id, id)? {
                return Ok(node);
            }
        }
        Err(self.unavailable())
    }

    fn term(&mut self, id: &CheckedNodeId) -> ProjectionResult<&'a CheckedTerm> {
        self.work(1)?;
        self.package.term(id).ok_or_else(|| self.unavailable())
    }

    fn value(&mut self, record: &ValueValidityRecord) -> ProjectionResult<EntryValues> {
        let (formals, _) =
            function_parts(self.term(&record.owner)?).ok_or_else(|| self.unavailable())?;
        let mut reads = Reads::default();
        let application = self.term(&record.application)?;
        reads.collect(self, application)?;
        let frames = self.package.path_condition_frames();
        let mut next = record.path_condition_frame;
        while let Some(id) = next {
            self.work(1)?;
            let guard = frames.get(id.0).ok_or_else(|| self.unavailable())?;
            reads.collect_node(self, &guard.guard)?;
            next = guard.parent;
        }
        let mut values = Vec::new();
        for (position, formal) in formals.iter().enumerate() {
            self.work(1)?;
            let node = reference(formal).ok_or_else(|| self.unavailable())?;
            if !reads.parameters.contains_key(node) {
                continue;
            }
            let locus = self.formal_locus(node, &record.owner, FormalOwner::Function)?;
            self.parameter(node, position, None, locus, Some(&reads), &mut values)?;
        }
        Ok(EntryValues::new(values, Vec::new()))
    }

    fn parameter(
        &mut self,
        node: &CheckedNodeId,
        position: usize,
        anchor: Option<&CheckedNodeId>,
        locus: CheckedOccurrence,
        reads: Option<&Reads>,
        values: &mut Vec<EntryValue>,
    ) -> ProjectionResult<()> {
        self.work(1)?;
        let declaration = self
            .package
            .parameter_declaration(node)
            .map_err(|_| self.unavailable())?;
        let checked_type = &self.node(node)?.semantic_type;
        let (domain, record) = self.domain(checked_type, Some(node))?;
        let selected = reads.and_then(|reads| reads.parameters.get(node));
        let read = |path: &[String]| {
            selected.is_none_or(|paths| paths.iter().any(|candidate| path.starts_with(candidate)))
        };
        self.own(1)?;
        let slot = EntryValueSlot::Parameter {
            name: declaration.name.into(),
            position,
            anchor: anchor.cloned(),
            declaration: node.clone(),
        };
        values.push(EntryValue::new(
            slot.clone(),
            Vec::new(),
            domain,
            read(&[]),
            self.package.name(),
            locus.clone(),
        ));
        if let Some(record) = record {
            self.record_leaves(&record, (&slot, &locus), &read, values)?;
        }
        Ok(())
    }

    fn formal_locus(
        &mut self,
        node: &CheckedNodeId,
        owner: &CheckedNodeId,
        form: FormalOwner<'_>,
    ) -> ProjectionResult<CheckedOccurrence> {
        let package = self.package;
        let missing = || ProofInputError::MissingDeclaration {
            owner: owner.clone(),
            members: package
                .parameter_declaration(node)
                .ok()
                .map_or_else(Vec::new, |declaration| vec![declaration.name.into()]),
        };
        let source_map = self.package.source_map();
        let mut owner_row = None;
        for row in source_map {
            self.work(1)?;
            if &row.node_id == owner
                && form.matches(&row.role, row.ordinal)
                && owner_row.replace(row).is_some()
            {
                return Err(missing());
            }
        }
        let owner_row = owner_row.ok_or_else(&missing)?;
        let (lower, upper) = match form {
            FormalOwner::Function => {
                let [body] = owner_row.regions.as_slice() else {
                    return Err(missing());
                };
                let mut previous_end = 0;
                for row in source_map {
                    self.work(1)?;
                    if row.role != CheckedOccurrenceRole::Declaration
                        || !matches!(
                            self.package.node_kind(&row.node_id),
                            Some(filament_contract_model::CheckedNodeKind::Function(_))
                        )
                    {
                        continue;
                    }
                    for region in &row.regions {
                        self.work(1)?;
                        if region.source == body.source && region.end <= body.start {
                            previous_end = previous_end.max(region.end);
                        }
                    }
                }
                (previous_end, body.start)
            }
            FormalOwner::OperationBody(body) => {
                let [declaration] = owner_row.regions.as_slice() else {
                    return Err(missing());
                };
                let bare_parameter = self.package.parameter_declaration(body).is_ok();
                let mut start: Option<u64> = None;
                for row in source_map {
                    self.work(1)?;
                    if &row.node_id != body || row.role != CheckedOccurrenceRole::Expression {
                        continue;
                    }
                    for region in &row.regions {
                        self.work(1)?;
                        if region.source == declaration.source
                            && declaration.start < region.start
                            && region.end <= declaration.end
                        {
                            start = Some(start.map_or(region.start, |prior| {
                                if bare_parameter {
                                    prior.max(region.start)
                                } else {
                                    prior.min(region.start)
                                }
                            }));
                        }
                    }
                }
                (declaration.start, start.ok_or_else(&missing)?)
            }
            FormalOwner::Clause(_) => (0, u64::MAX),
        };
        let mut selected = None;
        for row in source_map {
            self.work(1)?;
            if &row.node_id != node
                || row.role != CheckedOccurrenceRole::Expression
                || row.regions.is_empty()
            {
                continue;
            }
            let mut contained = true;
            for region in &row.regions {
                self.work(1)?;
                let mut found = false;
                for enclosing in &owner_row.regions {
                    self.work(1)?;
                    if enclosing.source == region.source
                        && lower <= region.start
                        && region.end <= upper
                        && match form {
                            FormalOwner::Function => true,
                            _ => enclosing.start <= region.start && region.end <= enclosing.end,
                        }
                    {
                        found = true;
                        break;
                    }
                }
                contained &= found;
            }
            if contained {
                if matches!(form, FormalOwner::Clause(_)) {
                    selected = Some(
                        selected.map_or(row.ordinal, |previous: u64| previous.min(row.ordinal)),
                    );
                } else if selected.replace(row.ordinal).is_some() {
                    return Err(missing());
                }
            }
        }
        Ok(CheckedOccurrence {
            role: CheckedOccurrenceRole::Expression,
            ordinal: selected.ok_or_else(missing)?,
        })
    }
}

#[derive(Clone, Copy)]
enum FormalOwner<'a> {
    Function,
    OperationBody(&'a CheckedNodeId),
    Clause(&'a CheckedOccurrence),
}

impl FormalOwner<'_> {
    fn matches(self, role: &CheckedOccurrenceRole, ordinal: u64) -> bool {
        match self {
            Self::Function => *role == CheckedOccurrenceRole::Declaration && ordinal == 0,
            Self::OperationBody(_) => true,
            Self::Clause(occurrence) => &occurrence.role == role && occurrence.ordinal == ordinal,
        }
    }
}

fn reference(term: &CheckedTerm) -> Option<&CheckedNodeId> {
    match term {
        CheckedTerm::Reference { target } => Some(target),
        _ => None,
    }
}
