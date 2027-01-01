// SPDX-License-Identifier: AGPL-3.0-or-later
//! The in-process S4 evaluation view and the FR-106 authority it admits.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;

use filament_checked::model::domain_package::DomainPackageRef;
use filament_exact::NodeKey;
use filament_semantic_value::admission::{AdmissionRecord, ObservationAdmission};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::catalog::InternalFault;
#[cfg(feature = "std")]
use filament_semantic_value::object_closure::ObjectClosure;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::observation::{
    admit_current_snapshot, AdmissionFailure, AdmissionUsage, DocumentRef, ModelSelections,
    Observation, ObservationLimits,
};
use fsl_semantics::model::StopRecord;

use crate::protocol_selection::{self, ProtocolSlotDescriptor, Selected, SlotSelectionFailure};
use crate::CheckedPackage;

/// The in-process evaluation view tied to this linked package.
pub fn evaluation_view(package: &CheckedPackage) -> AdmittedEvaluationView<'_> {
    AdmittedEvaluationView::in_process(package)
}

#[cfg(feature = "std")]
use crate::reader_protocol_projection::{ReaderProtocolSlots, ReaderSlot};
#[cfg(feature = "std")]
use crate::source_read::AdmittedPackageRead;

/// An S4 view tied to one successfully linked in-process package.
pub struct AdmittedEvaluationView<'package> {
    package: &'package CheckedPackage,
    identity: Arc<()>,
    #[cfg(feature = "std")]
    reader: Option<ReaderBacking<'package>>,
}

/// A reader-backed view's successful I2 read and every protocol slot
/// projected from it once, at view creation.
#[cfg(feature = "std")]
#[derive(Clone)]
struct ReaderBacking<'package> {
    read: &'package AdmittedPackageRead<'package>,
    slots: Arc<ReaderProtocolSlots>,
}

impl<'package> AdmittedEvaluationView<'package> {
    pub(crate) fn in_process(package: &'package CheckedPackage) -> Self {
        Self {
            package,
            identity: Arc::new(()),
            #[cfg(feature = "std")]
            reader: None,
        }
    }

    #[cfg(feature = "std")]
    pub(crate) fn reader(
        read: &'package AdmittedPackageRead<'package>,
        slots: ReaderProtocolSlots,
    ) -> Self {
        Self {
            package: read.source_package(),
            identity: Arc::new(()),
            reader: Some(ReaderBacking {
                read,
                slots: Arc::new(slots),
            }),
        }
    }

    #[cfg(test)]
    pub(crate) fn test_reader_slots(&self) -> Option<Arc<ReaderProtocolSlots>> {
        self.reader
            .as_ref()
            .map(|reader| Arc::clone(&reader.slots))
    }

    /// Admit one current snapshot for a model selected by this package.
    ///
    /// # Errors
    ///
    /// The caller's bounds, storage owner or cancellation stopped admission:
    /// no verdict about the snapshot.
    #[allow(clippy::too_many_arguments)]
    pub fn admit_protocol_observation(
        &self,
        model: &DomainPackageRef,
        packages: &ModelPackageInput,
        model_limits: ModelNormalizationLimits,
        snapshots: &BTreeMap<DocumentRef, Vec<u8>>,
        selected: &DocumentRef,
        limits: ObservationLimits,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<ObservationAdmission<AdmittedProtocolObservation<'package>>, StopRecord> {
        if !self.package.checked().model_selections().contains(model) {
            return Ok(ObservationAdmission::Refused(AdmissionRecord {
                catalog: CatalogCode::new("invalid_model_binding", "wrong-model-selection"),
                fields: BTreeMap::new().into(),
                path: Vec::new(),
                kernel: None,
            }));
        }

        Ok(
            match admit_current_snapshot(
                ModelSelections::new(core::slice::from_ref(model), &[])
                    .with_clock_declaration_table(
                        self.package.checker_record().clock_declaration_table(),
                    ),
                self.package.checker_record().scope().types(),
                packages,
                model_limits,
                snapshots,
                selected,
                limits,
                bounds,
                storage,
            ) {
                Ok((environment, usage)) => {
                    let populations = environment.population_completeness().clone();
                    ObservationAdmission::Admitted(AdmittedProtocolObservation {
                        package: Some(self.package),
                        view_identity: Arc::clone(&self.identity),
                        #[cfg(feature = "std")]
                        prepared_model: None,
                        #[cfg(feature = "std")]
                        reader: self.reader.clone(),
                        model_selection: model.clone(),
                        identity: selected.clone(),
                        snapshot_limits: Some(limits),
                        #[cfg(feature = "std")]
                        population_values: SnapshotPopulationValues(environment.object_owner()),
                        observation: Observation {
                            identity: selected.clone(),
                            populations,
                            environment,
                            out_of_range: Vec::new(),
                        },
                        usage,
                    })
                }
                Err(AdmissionFailure::Refused(record)) => ObservationAdmission::Refused(*record),
                Err(AdmissionFailure::Incomplete(record)) => {
                    ObservationAdmission::Incomplete(*record)
                }
                Err(AdmissionFailure::Fault(fault)) => ObservationAdmission::Fault(fault),
                Err(AdmissionFailure::Stopped(stop)) => return crate::bare::observation_stop(stop),
                Err(AdmissionFailure::Recorded(record)) => return Err(record),
            },
        )
    }

    /// Select one checked protocol expression through this exact admitted
    /// view, copying its frame under the caller's bounds.
    pub fn select_protocol_slot(
        &self,
        descriptor: &ProtocolSlotDescriptor,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<SelectedProtocolTerm<'_, 'package>, SlotSelectionFailure> {
        let Selected {
            body,
            frame,
            root_node,
        } = protocol_selection::select(self.package, descriptor, bounds, storage)?;
        let present = {
            #[cfg(feature = "std")]
            if let Some(reader) = &self.reader {
                reader.read.has_node(&root_node)
            } else {
                self.package
                    .checker_record()
                    .semantic_graph()
                    .node(root_node.clone())
                    .is_some()
            }
            #[cfg(not(feature = "std"))]
            {
                self.package
                    .checker_record()
                    .semantic_graph()
                    .node(root_node.clone())
                    .is_some()
            }
        };
        if !present {
            return Err(SlotSelectionFailure::MissingNode(root_node));
        }
        // The reader takes the slot's projection by its root and its
        // type-declaration origin name, both of which the selector names.
        #[cfg(feature = "std")]
        let reader_slot = match &self.reader {
            Some(reader) => {
                let origin = protocol_selection::slot_origin(body).ok_or_else(|| {
                    SlotSelectionFailure::Fault(InternalFault::new(
                        "FR-390",
                        "selected-protocol-slot-has-a-site-name",
                    ))
                })?;
                let admitted_root = reader.read.settled_node_key(&root_node);
                Some(reader.slots.slot(admitted_root, origin).ok_or_else(|| {
                    SlotSelectionFailure::Fault(InternalFault::new(
                        "FR-390",
                        "selected-protocol-slot-is-projected",
                    ))
                })?)
            }
            None => None,
        };
        let root = TermHandle {
            view: self,
            node: root_node,
            body,
        };
        let frame_len = frame.len();
        let wanted: BTreeSet<&NodeKey> =
            frame.iter().filter_map(|slot| slot.node.as_ref()).collect();
        let mut first_occurrence = BTreeMap::new();
        for (key, _, location) in self.package.checker_record().occurrences(bounds, storage)? {
            if let Some(wanted_key) = wanted.get(&key) {
                first_occurrence
                    .entry((*wanted_key).clone())
                    .or_insert(location);
            }
        }
        let mut sources = frame
            .into_iter()
            .enumerate()
            .filter(|(index, _)| body.reads_local(*index))
            .map(|(index, source)| {
                let binder = source.node.ok_or_else(|| {
                    SlotSelectionFailure::Fault(InternalFault::new(
                        "FR-390",
                        "selected-protocol-source-has-a-keyed-binder",
                    ))
                })?;
                let location = first_occurrence
                    .get(&binder)
                    .map(|location| (*location).clone())
                    .ok_or_else(|| {
                        SlotSelectionFailure::Fault(InternalFault::new(
                            "FR-390",
                            "selected-protocol-source-has-an-occurrence",
                        ))
                    })?;
                Ok(ProtocolSource {
                    index,
                    name: source.name,
                    level: source.level,
                    value_type: source.value_type,
                    binder,
                    location,
                })
            })
            .collect::<Result<Vec<_>, SlotSelectionFailure>>()?;
        sources
            .sort_by(|left, right| (left.level, &left.binder).cmp(&(right.level, &right.binder)));
        Ok(SelectedProtocolTerm {
            root,
            sources,
            frame_len,
            #[cfg(feature = "std")]
            reader_slot,
        })
    }

    /// Every protocol slot this reader-backed view projected at creation.
    #[cfg(all(feature = "std", feature = "test-support"))]
    #[doc(hidden)]
    pub fn reader_slots(&self) -> Option<&ReaderProtocolSlots> {
        self.reader.as_ref().map(|reader| reader.slots.as_ref())
    }

    /// Whether this view came from successful I2 admission of emitted bytes.
    #[cfg(feature = "std")]
    pub fn is_reader_backed(&self) -> bool {
        self.reader.is_some()
    }

    /// Whether two view values retain the same admission owner identity.
    pub fn is_same_view(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.identity, &other.identity)
    }

    /// Whether this view belongs to `package`.
    pub fn is_for_package(&self, package: &CheckedPackage) -> bool {
        core::ptr::eq(self.package, package)
    }
}

/// An opaque checked-node selection tied to one [`AdmittedEvaluationView`].
/// Its only constructor is the view's validated protocol-slot selector.
///
/// ```compile_fail,E0451
/// use fsl_package_read::evaluation_view::{AdmittedEvaluationView, TermHandle};
/// use filament_exact::NodeKey;
/// fn forge<'a>(view: &'a AdmittedEvaluationView<'a>, node: NodeKey) -> TermHandle<'a, 'a> {
///     TermHandle { view, node, body: todo!() }
/// }
/// ```
///
/// ```compile_fail,E0277
/// use fsl_package_read::evaluation_view::TermHandle;
/// use filament_exact::NodeKey;
/// fn from_node(node: NodeKey) { let _: TermHandle<'_, '_> = node.into(); }
/// ```
///
/// ```compile_fail,E0277
/// use fsl_package_read::evaluation_view::TermHandle;
/// use filament_checked::CheckedNode;
/// fn from_checked(node: &CheckedNode<'_>) { let _: TermHandle<'_, '_> = node.into(); }
/// ```
///
/// ```compile_fail,E0277
/// use fsl_package_read::evaluation_view::TermHandle;
/// use filament_checked::CheckedBody;
/// fn from_term(body: &CheckedBody) { let _: TermHandle<'_, '_> = body.into(); }
/// ```
///
/// ```compile_fail,E0277
/// use fsl_package_read::evaluation_view::TermHandle;
/// use filament_contract_model::CheckedPackageV2;
/// fn from_graph(graph: &CheckedPackageV2) { let _: TermHandle<'_, '_> = graph.into(); }
/// ```
///
/// ```compile_fail,E0277
/// use fsl_package_read::evaluation_view::TermHandle;
/// use fsl_semantics::library::ImportView;
/// fn from_import(view: &ImportView) { let _: TermHandle<'_, '_> = view.into(); }
/// ```
///
/// ```compile_fail,E0277
/// use fsl_package_read::evaluation_view::TermHandle;
/// fn from_bytes(bytes: &[u8]) { let _: TermHandle<'_, '_> = bytes.into(); }
/// ```
///
/// ```compile_fail,E0277
/// use fsl_package_read::evaluation_view::TermHandle;
/// fn from_integer(value: usize) { let _: TermHandle<'_, '_> = value.into(); }
/// ```
///
/// ```compile_fail,E0277
/// use fsl_package_read::evaluation_view::{AdmittedEvaluationView, TermHandle};
/// fn from_view(view: &AdmittedEvaluationView<'_>) { let _: TermHandle<'_, '_> = view.into(); }
/// ```
#[derive(Clone)]
pub struct TermHandle<'view, 'package> {
    view: &'view AdmittedEvaluationView<'package>,
    node: NodeKey,
    body: &'package filament_checked::CheckedBody,
}

impl TermHandle<'_, '_> {
    /// The already-checked source package whose expression is selected by
    /// this view. Construction of the handle remains private to the view.
    pub fn package(&self) -> &CheckedPackage {
        self.view.package
    }

    /// The checked expression selected by this handle.
    pub fn checked_body(&self) -> &filament_checked::CheckedBody {
        self.body
    }

    /// The exact evaluation view that validated this handle.
    pub fn view(&self) -> &AdmittedEvaluationView<'_> {
        self.view
    }

    /// The structural node identity selected by this view.
    pub fn node(&self) -> &NodeKey {
        &self.node
    }
}

/// One binder source selected from the checked expression frame.
pub struct ProtocolSource {
    index: usize,
    name: String,
    level: usize,
    value_type: filament_exact::ValueType,
    binder: NodeKey,
    location: filament_semantic_value::location::ExpressionLocation,
}

impl ProtocolSource {
    /// The source's position in the checked frame.
    pub fn index(&self) -> usize {
        self.index
    }
    /// The authored binder name.
    pub fn name(&self) -> &str {
        &self.name
    }
    /// The admitted binder level.
    pub fn level(&self) -> usize {
        self.level
    }
    /// The binder's checked value type.
    pub fn value_type(&self) -> &filament_exact::ValueType {
        &self.value_type
    }
    /// The binder's admitted structural identity.
    pub fn binder(&self) -> &NodeKey {
        &self.binder
    }
    /// The location of the binder's own first occurrence.
    pub fn location(&self) -> &filament_semantic_value::location::ExpressionLocation {
        &self.location
    }
}

/// The selected expression and its sources, all tied to one admitted view.
pub struct SelectedProtocolTerm<'view, 'package> {
    root: TermHandle<'view, 'package>,
    sources: Vec<ProtocolSource>,
    frame_len: usize,
    #[cfg(feature = "std")]
    reader_slot: Option<&'view ReaderSlot>,
}

impl SelectedProtocolTerm<'_, '_> {
    /// The selected opaque expression handle.
    pub fn root(&self) -> &TermHandle<'_, '_> {
        &self.root
    }
    /// The selected expression's ordered source descriptors.
    pub fn sources(&self) -> &[ProtocolSource] {
        &self.sources
    }
    /// The checked body represented by the opaque selected handle.
    pub fn checked_body(&self) -> &filament_checked::CheckedBody {
        self.root.checked_body()
    }
    /// The checked frame length, including unread local slots.
    pub fn frame_len(&self) -> usize {
        self.frame_len
    }
    /// The slot's projection from the retained reader graph, made when the
    /// reader-backed view was created; `None` for an in-process view.
    #[cfg(feature = "std")]
    pub fn reader_slot(&self) -> Option<&ReaderSlot> {
        self.reader_slot
    }
}

/// Why an admitted package could not expose its evaluation view.
#[derive(Debug)]
pub enum ViewFailure {
    /// An emitted source node was absent from the admitted I2 graph.
    ReaderSourceMismatch(InternalFault),
    /// A projection the admitted package needs is unsupported (FR-390
    /// "Typed projection admission"); no view exists.
    #[cfg(feature = "std")]
    Unsupported(Box<crate::reader_protocol_projection::UnsupportedView>),
    /// The admitted package broke a projection invariant; no view exists.
    Fault(InternalFault),
    /// The caller's bounds or storage owner stopped the view.
    Stopped(filament_exact::Stop),
}

/// The successful, immutable current-snapshot authority for protocol slots.
/// Only [`AdmittedEvaluationView::admit_protocol_observation`] constructs it.
/// A caller cannot construct it from a plain observation:
///
/// ```compile_fail,E0277
/// use fsl_package_read::evaluation_view::AdmittedProtocolObservation;
/// use fsl_semantics::model::observation::Observation;
/// fn forge(observation: Observation) -> AdmittedProtocolObservation<'static> {
///     observation.into()
/// }
/// ```
///
/// Its environment is read-only through the public accessors:
///
/// ```compile_fail,E0596
/// # use fsl_package_read::evaluation_view::AdmittedProtocolObservation;
/// fn mutate(authority: &AdmittedProtocolObservation<'_>) {
///     authority.environment().set_place_presence(Default::default());
/// }
/// ```
#[derive(Clone)]
pub struct AdmittedProtocolObservation<'view> {
    /// The in-process package that admitted this observation; `None` when a
    /// `BarePackage` did (FR-533 "Observation admission").
    package: Option<&'view CheckedPackage>,
    /// The identity of the admitting view or `BarePackage` value.
    view_identity: Arc<()>,
    #[cfg(feature = "std")]
    prepared_model: Option<Arc<()>>,
    #[cfg(feature = "std")]
    reader: Option<ReaderBacking<'view>>,
    model_selection: DomainPackageRef,
    identity: DocumentRef,
    snapshot_limits: Option<ObservationLimits>,
    #[cfg(feature = "std")]
    population_values: SnapshotPopulationValues,
    observation: Observation,
    usage: AdmissionUsage,
}

/// The original immutable object store. Proofs borrow field slots from this
/// store without sharing the observation's thread-local evaluation supplier.
#[cfg(feature = "std")]
#[derive(Clone)]
pub(crate) struct SnapshotPopulationValues(Arc<ObjectClosure>);

#[cfg(feature = "std")]
impl fsl_proof_ir::shape::PopulationValues for SnapshotPopulationValues {
    fn field(
        &self,
        object: &filament_exact::ObjectReference,
        position: usize,
    ) -> Option<(&str, &filament_exact::FieldValue)> {
        self.0.object(object)?.iter().nth(position)
    }
}

impl<'view> AdmittedProtocolObservation<'view> {
    /// Whether this authority was admitted by the exact in-process package
    /// instance now evaluating it.
    pub fn is_for_package(&self, package: &CheckedPackage) -> bool {
        self.package
            .is_some_and(|admitting| core::ptr::eq(admitting, package))
    }

    /// Whether this authority was admitted through this exact evaluation view.
    pub fn is_for_view(&self, view: &AdmittedEvaluationView<'_>) -> bool {
        Arc::ptr_eq(&self.view_identity, &view.identity)
    }

    /// The admitted evaluation view, retaining its exact ownership identity;
    /// `None` for an observation a `BarePackage` admitted, which has no view.
    pub fn evaluation_view(&self) -> Option<AdmittedEvaluationView<'view>> {
        Some(AdmittedEvaluationView {
            package: self.package?,
            identity: Arc::clone(&self.view_identity),
            #[cfg(feature = "std")]
            reader: self.reader.clone(),
        })
    }

    /// The observation `owner` admitted through
    /// [`crate::BarePackage::admit_protocol_observation`].
    #[cfg(feature = "std")]
    pub(crate) fn admitted_by_bare(
        owner: Arc<()>,
        model_selection: DomainPackageRef,
        identity: DocumentRef,
        observation: Observation,
        usage: AdmissionUsage,
    ) -> Self {
        Self {
            package: None,
            view_identity: owner,
            prepared_model: None,
            reader: None,
            model_selection,
            identity,
            snapshot_limits: None,
            population_values: SnapshotPopulationValues(observation.environment.object_owner()),
            observation,
            usage,
        }
    }

    #[cfg(feature = "std")]
    pub(crate) fn owned_by_preparation(mut self, original: &Arc<()>) -> Self {
        self.prepared_model = Some(Arc::clone(original));
        self
    }

    #[cfg(feature = "std")]
    pub(crate) fn with_snapshot_limits(mut self, limits: ObservationLimits) -> Self {
        self.snapshot_limits = Some(limits);
        self
    }

    #[cfg(feature = "std")]
    pub(crate) fn is_for_preparation(&self, original: &Arc<()>) -> bool {
        self.prepared_model.as_ref().is_some_and(|prepared| Arc::ptr_eq(prepared, original))
    }

    /// Whether this authority was admitted by this exact `BarePackage`
    /// value.
    #[cfg(feature = "std")]
    pub fn is_for_bare_package(&self, package: &crate::BarePackage<'_>) -> bool {
        self.package.is_none() && Arc::ptr_eq(&self.view_identity, &package.owner())
    }

    /// FR-106 admission usage, separate from S6a evaluation charges.
    pub fn usage(&self) -> AdmissionUsage {
        self.usage
    }

    /// The original document ceilings, when this authority had a document.
    pub fn snapshot_limits(&self) -> Option<ObservationLimits> {
        self.snapshot_limits
    }

    /// The admitted snapshot identity.
    pub fn identity(&self) -> &DocumentRef {
        &self.identity
    }

    /// The exact model selection used for admission.
    pub fn model_selection(&self) -> &DomainPackageRef {
        &self.model_selection
    }

    /// The admitted object environment.
    pub fn environment(&self) -> &fsl_semantics::model::object_environment::ObjectEnvironment {
        &self.observation.environment
    }

    #[cfg(feature = "std")]
    pub(crate) fn population_values(&self) -> &SnapshotPopulationValues {
        &self.population_values
    }

    /// The admitted completeness manifest keyed by population declaration
    /// identity.
    pub fn populations(&self) -> &BTreeMap<PopulationKey, bool> {
        &self.observation.populations
    }

    /// The immutable FR-106 observation retained by this authority.
    pub fn observation(&self) -> &Observation {
        &self.observation
    }
}

impl core::fmt::Debug for AdmittedProtocolObservation<'_> {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        formatter
            .debug_struct("AdmittedProtocolObservation")
            .field("model_selection", &self.model_selection)
            .field("identity", &self.identity)
            .field("observation", &self.observation)
            .field("usage", &self.usage)
            .finish_non_exhaustive()
    }
}
