// SPDX-License-Identifier: AGPL-3.0-or-later
//! The wire contains actual coordinates. A bank rank itself has no wire name.

use super::{
    CertNode, Integer, LuBounds, TaskProductCertificate, TaskProductShapeReason,
    TaskProductShapeRefusal, TimedSystem, Value, WireResources, ZoneCertificateWireError,
};
use crate::certificate::task_product::TaskClosureMethod;
use filament_exact::{
    Cancel, Charge, ChargePoint, IntegerDecimalBudget, LimitKind, Meter, Reservation,
    ReservationDenied,
};
use fsl_eval::simulation::model::{
    ModelKeyBudget, ModelKeyError, ModelRestoreBudget, ModelRestoreError,
};
use fsl_replay_base::reference_codec::ReferenceScopeExt as _;
use ix_trace_rs::implements;

pub(super) enum Names<'a, 's, 'm> {
    Flat(Vec<String>, &'a TimedSystem<'s, 'm>),
    Nested(&'a TimedSystem<'s, 'm>),
}

/// A closed scheduler product has composite keys and no source LU rows.
#[implements("FR-230-AC-78")]
pub(super) fn source_model<'a, 's, 'm>(
    names: Option<&Names<'a, 's, 'm>>,
    product: Option<&TaskProductCertificate>,
) -> Option<&'a TimedSystem<'s, 'm>> {
    match names {
        Some(Names::Nested(source))
            if !product.is_some_and(|item| {
                item.time_progress.method == TaskClosureMethod::ClosedFiniteProduct
            }) =>
        {
            Some(*source)
        }
        _ => None,
    }
}

pub(super) enum Layout<'a> {
    Flat(&'a [String]),
    Nested(Vec<Option<Vec<u8>>>),
}

impl Layout<'_> {
    #[implements("FR-230-AC-78")]
    pub(super) fn name(&self, index: usize) -> Option<&str> {
        match self {
            Self::Flat(names) => Some(&names[index]),
            Self::Nested(names) => names[index]
                .as_deref()
                .map(|bytes| std::str::from_utf8(bytes).expect("canonical JSON is UTF-8")),
        }
    }

    #[implements("FR-230-AC-78")]
    pub(super) fn reserve_rows<E: From<ZoneCertificateWireError>>(
        &self,
        rows: &mut Vec<Value>,
        resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
    ) -> Result<(), E> {
        let Self::Nested(names) = self else {
            return Ok(());
        };
        resources.work("/bounds", names.len())?;
        let count = names.iter().flatten().count();
        let bytes = resources.size_mul(count, size_of::<Value>(), "/bounds")?;
        reserve(resources, bytes, "/bounds")?;
        rows.try_reserve_exact(count).map_err(|_| {
            let cause =
                ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                    requested: bytes,
                });
            failure(resources, "/bounds".into(), cause.into())
        })
    }
}

#[implements("FR-230-AC-78")]
fn reserve<E>(
    resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
    bytes: usize,
    at: &str,
) -> Result<(), E> {
    if let Some(r) = resources.references.as_deref_mut() {
        r.resource_suffix(at, |r| r.resource_reserve(bytes))
            .map_err(resources.stop)?;
    }
    Ok(())
}

#[implements("FR-230-AC-78")]
fn failure<E: From<ZoneCertificateWireError>>(
    resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
    pointer: String,
    error: ModelRestoreError,
) -> E {
    match error {
        ModelRestoreError::Malformed(_) | ModelRestoreError::Key(ModelKeyError::Unsupported(_)) => {
            ZoneCertificateWireError::Shape(TaskProductShapeRefusal {
                pointer,
                reason: TaskProductShapeReason::NotCanonical,
            })
            .into()
        }
        ModelRestoreError::Key(key) if resources.references.is_some() => {
            let r = resources
                .references
                .as_deref_mut()
                .expect("reference context");
            (resources.stop)(
                r.resource_suffix(&pointer, |r| {
                    Err::<(), _>(
                        fsl_replay_base::reference_codec::ReferenceScopeExt::resource_key_error(
                            r, key,
                        ),
                    )
                })
                .unwrap_err(),
            )
        }
        source => ZoneCertificateWireError::ClockLayout {
            pointer,
            source: Box::new(source),
        }
        .into(),
    }
}

impl<'a, 's, 'm> Names<'a, 's, 'm> {
    pub(super) fn source(&self) -> &'a TimedSystem<'s, 'm> {
        match self {
            Self::Flat(_, source) | Self::Nested(source) => source,
        }
    }

    #[implements("FR-230-AC-78")]
    pub(super) fn len(&self) -> usize {
        match self {
            Self::Flat(names, _) => names.len(),
            Self::Nested(source) => source.places().len(),
        }
    }

    #[implements("FR-230-AC-78")]
    pub(super) fn fixed_len(&self) -> usize {
        match self {
            Self::Flat(names, _) => names.len(),
            Self::Nested(_) => 0,
        }
    }

    #[implements("FR-230-AC-78")]
    pub(super) fn resolve<E: From<ZoneCertificateWireError>>(
        &self,
        index: usize,
        node: &CertNode,
        meter: Option<&mut Meter>,
        resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
    ) -> Result<Layout<'_>, E> {
        let source = match self {
            Self::Flat(names, _) => return Ok(Layout::Flat(names)),
            Self::Nested(source) => *source,
        };
        let meter = meter.ok_or(ZoneCertificateWireError::Unsupported("bounds"))?;
        let at = resources.child("/nodes", index)?;
        let pointer = resources.child(&at, "state")?;
        let system = source.system();
        let (identity, cancel) = match resources.references.as_deref() {
            Some(r) => fsl_replay_base::reference_codec::ReferenceScopeExt::resource_identity(r),
            None => (
                system.identity_limits(),
                system.plan_cancel_handle().unwrap_or_else(Cancel::new),
            ),
        };
        let mut budget = Admission {
            resources,
            meter,
            at: &pointer,
            stop: None,
        };
        let result = system
            .restore_state_key_with_budget(
                node.state_key.as_bytes(),
                identity,
                &mut budget,
                &cancel,
            )
            .and_then(|state| {
                fsl_eval::simulation::model::TimedSystem::resolved_clock_place_identities_with_budget(
                        source,
                        &state,
                        identity,
                        &mut budget,
                        &cancel,
                    )
                    .map_err(Into::into)
            });
        if let Some(stop) = budget.stop {
            return Err(stop);
        }
        result
            .map(Layout::Nested)
            .map_err(|error| failure(resources, pointer, error))
    }
}

/// Borrow the wire owner's work/storage and the source's scalar owner.
/// Without a reference carrier the source meter admits all three.
pub(super) struct Admission<'b, 'a, 's, 'c, 'm, 'r, E> {
    resources: &'b mut WireResources<'a, 's, 'c, 'm, 'r, E>,
    meter: &'b mut Meter,
    at: &'b str,
    stop: Option<E>,
}

impl<E: From<ZoneCertificateWireError>> Admission<'_, '_, '_, '_, '_, '_, E> {
    pub(super) fn run<T>(
        resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
        source: &TimedSystem<'_, '_>,
        at: &str,
        apply: impl FnOnce(&mut dyn IntegerDecimalBudget) -> Result<T, ModelKeyError>,
    ) -> Result<T, E> {
        if let Some(cause) = source.system().plan_cancel_cause() {
            return Err(failure(
                resources,
                at.into(),
                ModelKeyError::Cancelled(cause).into(),
            ));
        }
        let mut meter = source.system().evaluation_meter();
        let mut budget = Admission {
            resources,
            at,
            meter: &mut meter,
            stop: None,
        };
        let result = apply(&mut budget);
        if let Some(error) = budget.stop {
            return Err(error);
        }
        result.map_err(|error| failure(resources, at.into(), error.into()))
    }

    #[implements("FR-230-AC-78")]
    fn charge(&mut self, charge: Charge) -> Result<(), ReservationDenied> {
        self.meter.charge(charge).map_err(|cause| {
            self.stop = Some(failure(
                self.resources,
                self.at.into(),
                ModelRestoreError::Accounting(Box::new(cause)),
            ));
            ReservationDenied
        })
    }
}

impl<E: From<ZoneCertificateWireError>> Reservation for Admission<'_, '_, '_, '_, '_, '_, E> {
    #[implements("FR-230-AC-78")]
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        if self.resources.references.is_none() {
            return self.charge(
                Charge::new(ChargePoint::GraphResultRetain)
                    .results(u64::try_from(bytes).map_err(|_| ReservationDenied)?),
            );
        }
        reserve(self.resources, bytes, self.at).map_err(|error| {
            self.stop = Some(error);
            ReservationDenied
        })
    }
}

impl<E: From<ZoneCertificateWireError>> IntegerDecimalBudget
    for Admission<'_, '_, '_, '_, '_, '_, E>
{
    #[implements("FR-230-AC-78")]
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        if self.resources.references.is_none() {
            return self.charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units)));
        }
        self.resources
            .work(
                self.at,
                usize::try_from(units).map_err(|_| ReservationDenied)?,
            )
            .map_err(|error| {
                self.stop = Some(error);
                ReservationDenied
            })
    }
}

impl<E: From<ZoneCertificateWireError>> ModelKeyBudget for Admission<'_, '_, '_, '_, '_, '_, E> {
    #[implements("FR-230-AC-78")]
    fn integer(&mut self, value: &Integer) -> Result<(), ReservationDenied> {
        self.charge(
            Charge::new(ChargePoint::GraphResultRetain)
                .size(LimitKind::IntegerBits, value.magnitude_bits()),
        )
    }
}

impl<E: From<ZoneCertificateWireError>> ModelRestoreBudget
    for Admission<'_, '_, '_, '_, '_, '_, E>
{
    #[implements("FR-230-AC-78")]
    fn meter(&mut self) -> &mut Meter {
        self.meter
    }
}

#[implements("FR-230-AC-78")]
pub(super) fn prepare<E>(
    nested: Option<&TimedSystem<'_, '_>>,
    bounds: &mut LuBounds,
    resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
) -> Result<Vec<bool>, E> {
    let Some(timed) = nested else {
        return Ok(Vec::new());
    };
    let n = timed.places().len();
    let mut assigned = resources.vec(n, "/bounds")?;
    resources.work("/bounds", n)?;
    assigned.resize(n, false);
    bounds.lower.resize(n, None);
    bounds.upper.resize(n, None);
    Ok(assigned)
}

#[implements("FR-230-AC-78")]
pub(super) fn expand<E: From<ZoneCertificateWireError>>(
    timed: &TimedSystem<'_, '_>,
    scale: &Integer,
    assigned: &[bool],
    bounds: &mut LuBounds,
    resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
) -> Result<(), E> {
    let n = timed.places().len();
    resources.work("/bounds", n)?;
    let unseen = (0..n).any(|i| !assigned[timed.bank_start(i).unwrap_or(i)]);
    if unseen {
        let bytes = resources.size_mul(n, size_of::<[Option<Integer>; 2]>(), "/bounds")?;
        reserve(resources, bytes, "/bounds")?;
        let (lower, upper) = super::super::computed_bounds(timed, None, scale)
            .ok_or(ZoneCertificateWireError::Unsupported("scale"))?;
        for (i, (lo, hi)) in lower.into_iter().zip(upper).enumerate() {
            if !assigned[timed.bank_start(i).unwrap_or(i)] {
                bounds.lower[i] = lo;
                bounds.upper[i] = hi;
            }
        }
    }
    for i in 0..n {
        let Some(start) = timed.bank_start(i) else {
            continue;
        };
        if start == i || !assigned[start] {
            continue;
        }
        for side in [&mut bounds.lower, &mut bounds.upper] {
            if let Some(value) = &side[start] {
                let bytes =
                    usize::try_from(value.magnitude_bits().div_ceil(8)).unwrap_or(usize::MAX);
                resources.work("/bounds", bytes)?;
                reserve(resources, bytes, "/bounds")?;
            }
            side[i] = side[start].clone();
        }
    }
    Ok(())
}
