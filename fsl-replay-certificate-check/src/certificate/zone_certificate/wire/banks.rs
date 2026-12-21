// SPDX-License-Identifier: AGPL-3.0-or-later
//! The wire contains actual coordinates. A bank rank itself has no wire name.

use super::{
    CertNode, Integer, LuBounds, TaskProductCertificate, TaskProductShapeReason,
    TaskProductShapeRefusal, TimedSystem, Value, WireResources, ZoneCertificateWireError,
};
use crate::certificate::task_product::TaskClosureMethod;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelKeyError, ModelRestoreError};
use fsl_replay_base::reference_codec::ReferenceScopeExt as _;
use ix_trace_rs::implements;

pub(super) enum Names<'a, 's, 'm, 'c> {
    Flat(Vec<String>, &'a TimedSystem<'s, 'm>),
    /// A nested source, with the caller's context its state keys are
    /// restored and its clock places named under.
    Nested(&'a TimedSystem<'s, 'm>, &'a EvalContext<'c>),
}

/// A closed scheduler product has composite keys and no source LU rows.
#[implements("FR-230-AC-78")]
pub(super) fn source_model<'a, 's, 'm>(
    names: Option<&Names<'a, 's, 'm, '_>>,
    product: Option<&TaskProductCertificate>,
) -> Option<&'a TimedSystem<'s, 'm>> {
    match names {
        Some(Names::Nested(source, _))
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
        resources.poll("/bounds")?;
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

impl<'a, 's, 'm, 'c> Names<'a, 's, 'm, 'c> {
    pub(super) fn source(&self) -> &'a TimedSystem<'s, 'm> {
        match self {
            Self::Flat(_, source) | Self::Nested(source, _) => source,
        }
    }

    #[implements("FR-230-AC-78")]
    pub(super) fn len(&self) -> usize {
        match self {
            Self::Flat(names, _) => names.len(),
            Self::Nested(source, _) => source.places().len(),
        }
    }

    #[implements("FR-230-AC-78")]
    pub(super) fn fixed_len(&self) -> usize {
        match self {
            Self::Flat(names, _) => names.len(),
            Self::Nested(..) => 0,
        }
    }

    #[implements("FR-230-AC-78")]
    pub(super) fn resolve<E: From<ZoneCertificateWireError>>(
        &self,
        index: usize,
        node: &CertNode,
        resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
    ) -> Result<Layout<'_>, E> {
        let (source, ctx) = match self {
            Self::Flat(names, _) => return Ok(Layout::Flat(names)),
            Self::Nested(source, ctx) => (*source, *ctx),
        };
        let at = resources.child("/nodes", index)?;
        let pointer = resources.child(&at, "state")?;
        let system = source.system();
        let identity = match resources.references.as_deref() {
            Some(r) => fsl_replay_base::reference_codec::ReferenceScopeExt::resource_identity(r).0,
            None => system.identity_limits(),
        };
        let result = system
            .restore_state_key(node.state_key.as_bytes(), identity, ctx)
            .and_then(|state| {
                source
                    .resolved_clock_place_identities_with_budget(&state, identity, ctx)
                    .map_err(Into::into)
            });
        result
            .map(Layout::Nested)
            .map_err(|error| failure(resources, pointer, error))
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
    resources.poll("/bounds")?;
    assigned.resize(n, false);
    bounds.lower.resize_with(n, || None);
    bounds.upper.resize_with(n, || None);
    Ok(assigned)
}

/// A kernel stop of the bounds' expansion, as the wire owner's failure.
pub(super) fn stopped<E: From<ZoneCertificateWireError>>(
    resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
    pointer: &str,
    stop: filament_exact::Stop,
) -> E {
    failure(
        resources,
        pointer.into(),
        ModelRestoreError::Key(ModelKeyError::Stopped(stop)),
    )
}

#[implements("FR-230-AC-78")]
pub(super) fn expand<E: From<ZoneCertificateWireError>>(
    timed: &TimedSystem<'_, '_>,
    ctx: &EvalContext<'_>,
    scale: &Integer,
    assigned: &[bool],
    bounds: &mut LuBounds,
    resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
) -> Result<(), E> {
    let n = timed.places().len();
    resources.poll("/bounds")?;
    let unseen = (0..n).any(|i| !assigned[timed.bank_start(i).unwrap_or(i)]);
    if unseen {
        let bytes = resources.size_mul(n, size_of::<[Option<Integer>; 2]>(), "/bounds")?;
        reserve(resources, bytes, "/bounds")?;
        let (lower, upper) = super::super::computed_bounds(timed, None, scale, ctx)
            .map_err(|stop| stopped(resources, "/bounds", stop))?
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
                resources.poll("/bounds")?;
                reserve(resources, bytes, "/bounds")?;
            }
            side[i] = side[start]
                .as_ref()
                .map(|value| crate::certificate::exact_ops::copy_integer(value, ctx))
                .transpose()
                .map_err(|stop| stopped(resources, "/bounds", stop))?;
        }
    }
    Ok(())
}

/// The admission one argument rewrite spends on the wire owner's route.
pub(super) trait Admit {
    /// Poll the route once for `units` of rewrite work.
    fn work(&mut self, units: usize) -> Result<(), ModelKeyError>;
    /// Reserve `bytes` of rewrite storage before a buffer grows.
    fn reserve(&mut self, bytes: usize) -> Result<(), ModelKeyError>;
}

/// The marker a refused admission leaves; the wire owner's own failure,
/// retained in [`Admission::stop`], is what is reported.
const ADMISSION_STOPPED: &str = "wire admission stopped";

/// Borrow the wire owner's poll and storage for one argument rewrite.
/// Without a reference carrier there is no route, so nothing is charged.
pub(super) struct Admission<'b, 'a, 's, 'c, 'm, 'r, E> {
    resources: &'b mut WireResources<'a, 's, 'c, 'm, 'r, E>,
    at: &'b str,
    stop: Option<E>,
}

impl<E: From<ZoneCertificateWireError>> Admission<'_, '_, '_, '_, '_, '_, E> {
    #[implements("FR-230-AC-78")]
    pub(super) fn run<T>(
        resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
        at: &str,
        apply: impl FnOnce(&mut dyn Admit) -> Result<T, ModelKeyError>,
    ) -> Result<T, E> {
        let mut budget = Admission {
            resources,
            at,
            stop: None,
        };
        let result = apply(&mut budget);
        if let Some(error) = budget.stop {
            return Err(error);
        }
        result.map_err(|error| failure(resources, at.into(), error.into()))
    }

    fn held(&mut self, result: Result<(), E>) -> Result<(), ModelKeyError> {
        result.map_err(|error| {
            self.stop.get_or_insert(error);
            ModelKeyError::Unsupported(ADMISSION_STOPPED)
        })
    }
}

impl<E: From<ZoneCertificateWireError>> Admit for Admission<'_, '_, '_, '_, '_, '_, E> {
    #[implements("FR-230-AC-78")]
    fn work(&mut self, _units: usize) -> Result<(), ModelKeyError> {
        let polled = self.resources.poll(self.at);
        self.held(polled)
    }

    #[implements("FR-230-AC-78")]
    fn reserve(&mut self, bytes: usize) -> Result<(), ModelKeyError> {
        let reserved = reserve(self.resources, bytes, self.at);
        self.held(reserved)
    }
}
