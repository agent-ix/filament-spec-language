// SPDX-License-Identifier: AGPL-3.0-or-later
//! Funded admission of one named, call-free hybrid claim.

use std::cell::{OnceCell, RefCell};

use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource, TemporalClauseName};
use ix_trace_rs::implements;

use super::*;
use crate::input_preparation::{InputPreparation, InputPreparationFailure};
use crate::reader_protocol_projection::preparation::native_type::InputLoan;
use crate::BarePackage;

mod locus;
pub use locus::{HybridExpressionLocation, HybridExpressionOccurrence};

const LOCUS: NativeJoinLocus = NativeJoinLocus {
    source: NativeJoinLocusSource::Package,
    form: "hybrid-claim-selection",
};

/// A named package claim and its own model, admitted after walking every term
/// in both bodies and determining that neither body calls a function.
#[derive(Debug)]
pub struct SelectedHybrid {
    name: String,
    declaration: CheckedNodeId,
    model: ReadHybridModel,
    claim: CheckedHybridClaim,
    occurrence: OccurrenceKey,
    locations: locus::Locations,
}

impl SelectedHybrid {
    /// The selected authored clause name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The selected declaration's document-held ID in its admitted bytes.
    pub fn declaration(&self) -> &CheckedNodeId {
        &self.declaration
    }

    /// The model named by the selected clause's typed over parameter.
    pub fn model(&self) -> &ReadHybridModel {
        &self.model
    }

    /// The selected claim.
    pub fn claim(&self) -> &CheckedHybridClaim {
        &self.claim
    }

    /// The exact ordinal and structural identity of the selected name.
    pub fn occurrence(&self) -> &OccurrenceKey {
        &self.occurrence
    }

    /// The admitted place of a selected model or claim term at a child path.
    /// An elided default and an absent slot have no retained expression use.
    pub fn expression_location(
        &self,
        home: fsl_semantics::check::HybridTermHome,
        path: &[usize],
    ) -> Option<&HybridExpressionLocation> {
        self.locations.get(home, path)
    }

    /// Resolve an exact term occurrence owned by this selection. The returned
    /// path is relative to its construct. A foreign or ambiguous occurrence
    /// resolves to no term.
    #[implements("FR-447-AC-21", "FSpec-FR-322-AC-679", "FSpec-FR-322-AC-681")]
    pub fn expression_path(
        &self,
        node: &NodeKey,
        ordinal: u64,
    ) -> Option<(fsl_semantics::check::HybridTermHome, &[usize])> {
        self.locations.resolve(node, ordinal)
    }
}

/// A selected hybrid input could not be projected from the admitted package.
#[derive(Debug, thiserror::Error)]
pub enum SelectedHybridReadError {
    /// The original caller's preparation failure.
    #[error(transparent)]
    Preparation(#[from] InputPreparationFailure),
    /// The selected representation does not have a supported execution form.
    #[error("hybrid claim read: {0:?}")]
    Read(HybridReadError),
}

/// The selected hybrid input reader for one invocation over one bare package.
pub struct PackageHybridReader<'p> {
    package: &'p CheckedPackageV2,
    wire: OnceCell<WireGraph>,
}

impl BarePackage<'_> {
    /// Borrow this admission for the invocation's named hybrid selections.
    pub fn hybrid_reader(&self) -> PackageHybridReader<'_> {
        PackageHybridReader {
            package: self.package(),
            wire: OnceCell::new(),
        }
    }
}

struct Loan<'b, 'input>(RefCell<&'b mut InputPreparation<'input>>);

impl InputLoan for Loan<'_, '_> {
    fn run(
        &self,
        visit: &mut dyn FnMut(&mut InputPreparation<'_>) -> Result<(), InputPreparationFailure>,
    ) -> Result<(), InputPreparationFailure> {
        let mut preparation = self.0.borrow_mut();
        let previous = preparation.replace_locus(LOCUS);
        let result = visit(&mut preparation);
        preparation.replace_locus(previous);
        result
    }
}

impl PackageHybridReader<'_> {
    /// Select one temporal claim by its authored name, and follow its typed
    /// model edge. A known ordinary temporal claim or an absent name returns
    /// `None`. Preparation uses the original invocation's short loan.
    ///
    /// # Errors
    ///
    /// Preserves the original preparation failure or the selected read refusal.
    #[implements("FR-447-AC-20", "FR-447-AC-21", "FR-940-AC-67")]
    pub fn select(
        &self,
        name: &str,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<Option<SelectedHybrid>, SelectedHybridReadError> {
        Self::with_preparation(preparation, |native| self.read(name, native))
    }

    /// Identify a named hybrid claim from its typed model edge. This lets
    /// request validation settle the item without reading the selected body.
    pub fn names_hybrid(
        &self,
        name: &str,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<bool, SelectedHybridReadError> {
        Self::with_preparation(preparation, |native| {
            let Some(row) = self.find_name(name, native)? else {
                return Ok(false);
            };
            self.has_hybrid_model(row, native)
        })
    }

    fn with_preparation<T>(
        preparation: &mut InputPreparation<'_>,
        read: impl FnOnce(&NativeTypePreparation<'_>) -> Result<T, HybridReadError>,
    ) -> Result<T, SelectedHybridReadError> {
        let loan = Loan(RefCell::new(preparation));
        let failure = RefCell::new(None);
        let native = NativeTypePreparation::borrowed(&loan, &failure);
        let outcome = read(&native);
        match native.take_failure() {
            Some(original) => Err(original.into()),
            None => outcome.map_err(SelectedHybridReadError::Read),
        }
    }

    /// The structural graph prepared by this invocation's first hybrid selection.
    pub fn wire(&self) -> Option<&WireGraph> {
        self.wire.get()
    }

    /// Borrow the invocation's funded graph for another input owner of the
    /// same admission.
    pub fn wire_for(&self, package: &BarePackage<'_>) -> Option<&WireGraph> {
        std::ptr::eq(self.package, package.package())
            .then(|| self.wire.get())
            .flatten()
    }

    fn find_name(
        &self,
        name: &str,
        native: &NativeTypePreparation<'_>,
    ) -> Result<Option<&TemporalClauseName>, HybridReadError> {
        native.work(1).map_err(|_| HybridReadError::Preparation)?;
        let mut selected = None;
        for row in self.package.temporal_clause_names().unwrap_or_default() {
            native
                .work(1 + name.len().max(row.name.len()))
                .map_err(|_| HybridReadError::Preparation)?;
            if row.name.as_ref() == name && selected.replace(row).is_some() {
                return Err(HybridReadError::Fault(SHAPE));
            }
        }
        Ok(selected)
    }

    fn has_hybrid_model(
        &self,
        row: &TemporalClauseName,
        native: &NativeTypePreparation<'_>,
    ) -> Result<bool, HybridReadError> {
        let package = self.package;
        let lookup = |id: &CheckedNodeId| {
            native
                .node(package, id)
                .map_err(|_| HybridReadError::Preparation)
                .and_then(shape)
        };
        let node = lookup(&row.declaration)?;
        let (arguments, _) = application(&node.body)?;
        let over = lookup(target(shape(arguments.first())?)?)?;
        let kind = native
            .kind(package, &over.semantic_type)
            .map_err(|_| HybridReadError::Preparation)?;
        Ok(kind == Some(CheckedNodeKind::Hybrid(HybridForm::Model)))
    }

    fn read(
        &self,
        name: &str,
        native: &NativeTypePreparation<'_>,
    ) -> Result<Option<SelectedHybrid>, HybridReadError> {
        let Some(row) = self.find_name(name, native)? else {
            return Ok(None);
        };
        let package = self.package;
        let prepared_wire = if let Some(wire) = self.wire.get() {
            wire
        } else {
            // Use the existing node reader to distinguish ordinary clauses
            // before preparing a structural wire graph for hybrid execution.
            if !self.has_hybrid_model(row, native)? {
                return Ok(None);
            }
            let wire = native
                .apply(|input| {
                    WireGraph::try_of_admitted_package_native(package, input)
                        .map_err(InputPreparationFailure::Graph)
                })
                .map_err(|_| HybridReadError::Preparation)?;
            self.wire.get_or_init(|| wire)
        };
        let reader = Reader {
            package,
            graph: prepared_wire,
            positions: BTreeMap::new(),
            functions: None,
            route: Route::Native(native),
            limit: None,
            used: std::cell::Cell::new(0),
        };
        let claim_node = reader.node(&row.declaration)?;
        let over = reader.over(claim_node)?;
        if reader.kind(&over.semantic_type)? != CheckedNodeKind::Hybrid(HybridForm::Model) {
            return Ok(None);
        }
        let model_node = reader.node(&over.semantic_type)?;
        let (model, facts) = reader.model(model_node)?;
        let claim = reader.claim(claim_node, over, &model, &facts, HybridModelIndex::new(0))?;
        reader.native_result(native.storage(1, std::mem::size_of::<SelectedHybrid>()))?;
        let occurrence = OccurrenceKey::new(
            reader.key(&row.declaration)?,
            reader.exact(|bounds, storage| {
                crate::exact::origin("claim", row.occurrence, bounds, storage)
            })?,
        );
        let model = ReadHybridModel {
            node: reader.key(&model_node.node_id)?,
            model,
        };
        let locations = reader.locations(model_node, claim_node, row)?;
        Ok(Some(SelectedHybrid {
            name: reader.native_result(native.text(&row.name))?,
            declaration: reader.native_result(native.copy_id(&row.declaration))?,
            model,
            claim,
            occurrence,
            locations,
        }))
    }
}
