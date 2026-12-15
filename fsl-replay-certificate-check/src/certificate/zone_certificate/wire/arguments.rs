// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-418 source arguments. Evaluation keeps data first and clock places last.
//! Only the certificate boundary uses parameter declaration order.

use filament_canonical::{Limits, ReservationRequest};
use filament_checked::key::DeclarationKey;
use filament_exact::IntegerDecimalBudget;
use filament_semantic_value::model_transition::{ModelTransition, TransitionFundingRefusal};
use fsl_eval::simulation::model::ModelKeyError;
use fsl_foundation::diagnostic::EncodingRefusal;
use fsl_replay_base::reference_codec::ReferenceScopeExt as _;
use ix_trace_rs::implements;

use super::{
    banks::Admission, TaskProductCertificate, TaskProductShapeReason, TaskProductShapeRefusal,
    TaskTransitionTemplate, TimedSystem, Value, WireResources, ZoneCertificateWireError,
};

type Budget<'a> = &'a mut dyn IntegerDecimalBudget;

fn work(budget: Budget<'_>, units: usize) -> Result<(), ModelKeyError> {
    budget
        .work(u64::try_from(units).map_err(|_| ModelKeyError::SizeOverflow)?)
        .map_err(|_| ModelKeyError::Denied)
}

fn reserve(budget: Budget<'_>, bytes: usize) -> Result<(), ModelKeyError> {
    budget.reserve(bytes).map_err(|_| ModelKeyError::Denied)
}

fn vector<T>(budget: Budget<'_>, count: usize) -> Result<Vec<T>, ModelKeyError> {
    let requested = count
        .checked_mul(size_of::<T>())
        .ok_or(ModelKeyError::SizeOverflow)?;
    reserve(budget, requested)?;
    let mut result = Vec::new();
    result
        .try_reserve_exact(count)
        .map_err(|_| EncodingRefusal::Allocation { requested })?;
    Ok(result)
}

fn copy_text(budget: Budget<'_>, input: &str) -> Result<String, ModelKeyError> {
    let requested = input.len();
    work(budget, requested)?;
    reserve(budget, requested)?;
    let mut text = String::new();
    text.try_reserve_exact(requested)
        .map_err(|_| EncodingRefusal::Allocation { requested })?;
    text.push_str(input);
    Ok(text)
}

/// Declaration index for each evaluator position. Both directions use
/// this map, including for operations with several interleaved clocks.
struct Order(Vec<usize>);

impl Order {
    #[implements("FR-244-AC-9")]
    fn checked(
        budget: Budget<'_>,
        data: usize,
        clocks: &[(usize, String)],
    ) -> Result<Self, ModelKeyError> {
        let count = data
            .checked_add(clocks.len())
            .ok_or(ModelKeyError::SizeOverflow)?;
        let mut indices = vector(budget, count)?;
        let mut next = clocks.iter().peekable();
        for position in 0..count {
            work(budget, 1)?;
            if next.next_if(|(index, _)| *index == position).is_none() {
                indices.push(position);
            }
        }
        if indices.len() != data {
            return Err(ModelKeyError::Unsupported("clock parameter positions"));
        }
        indices.extend(clocks.iter().map(|(index, _)| *index));
        Ok(Self(indices))
    }

    #[implements("FR-244-AC-9")]
    fn restore(
        &self,
        budget: Budget<'_>,
        held: &ModelTransition,
        limits: Limits,
    ) -> Result<ModelTransition, ModelKeyError> {
        let mut arguments = vector(budget, self.0.len())?;
        for &index in &self.0 {
            arguments.push(copy_text(budget, &held.arguments()[index])?);
        }
        let operation = copy_text(budget, held.operation())?;
        let receiver = held
            .receiver()
            .map(|text| copy_text(budget, text))
            .transpose()?;
        ModelTransition::new_with_admission(
            operation,
            receiver,
            arguments,
            limits,
            &mut |request| match request {
                ReservationRequest::Capacity { bytes } => reserve(budget, bytes),
                ReservationRequest::Work { units, .. } => work(budget, units),
                ReservationRequest::Initialized { bytes, .. } => work(budget, bytes),
                _ => Err(ModelKeyError::Unsupported("transition admission")),
            },
        )
        .map_err(|error| match error {
            TransitionFundingRefusal::Caller(error) => error,
            TransitionFundingRefusal::Invalid(error) => error.into(),
            TransitionFundingRefusal::Identity(error) => error.into(),
        })
    }

    #[implements("FR-244-AC-9")]
    fn write(&self, budget: Budget<'_>, arguments: &mut Vec<Value>) -> Result<(), ModelKeyError> {
        let mut result = vector(budget, arguments.len())?;
        result.resize_with(arguments.len(), || Value::Null);
        for (&index, value) in self.0.iter().zip(arguments.drain(..)) {
            result[index] = value;
        }
        *arguments = result;
        Ok(())
    }
}

enum Direction<'a> {
    Read(&'a Value, &'a mut ModelTransition),
    Write(&'a mut Value),
}

/// The wire carries only the IR node. As in OperationIdentities, repeated
/// applications of the same declaration agree, but two owners make the URI
/// ambiguous. Keep the checked signature borrowed throughout the scan.
#[implements("FR-244-AC-9")]
fn signature<'a, T>(
    operation: &str,
    applications: impl IntoIterator<Item = (&'a DeclarationKey, T)>,
    mut charge: impl FnMut(usize) -> Result<(), ModelKeyError>,
) -> Result<Option<T>, ModelKeyError> {
    let mut found: Option<(&str, T)> = None;
    for (key, declaration) in applications {
        charge(1 + key.node.len().min(operation.len()))?;
        if key.node != operation {
            continue;
        }
        if let Some((package, _)) = &found {
            charge(1 + package.len().min(key.package.len()))?;
            if *package != key.package {
                return Err(ModelKeyError::Unsupported("ambiguous source operation"));
            }
        } else {
            found = Some((&key.package, declaration));
        }
    }
    Ok(found.map(|(_, declaration)| declaration))
}

impl Direction<'_> {
    #[implements("FR-244-AC-9", "FSpec-FR-418-AC-23")]
    fn apply(
        self,
        source: &TimedSystem<'_, '_>,
        budget: Budget<'_>,
        limits: Limits,
    ) -> Result<Option<usize>, ModelKeyError> {
        let value: &Value = match &self {
            Self::Read(value, _) => value,
            Self::Write(value) => value,
        };
        let Some(arguments) = value.get("arguments").and_then(Value::as_array) else {
            return Ok(None);
        };
        let Some(operation) = value.get("operation").and_then(Value::as_str) else {
            return Err(ModelKeyError::Unsupported("source operation"));
        };
        let signature = signature(operation, source.source_signatures(), |units| {
            work(budget, units)
        })?;
        let clocks = signature.map_or(&[][..], |op| op.clock_parameters());
        let data = signature.map_or(arguments.len(), |op| op.parameters().len());
        if !clocks.is_empty() && data.checked_add(clocks.len()) != Some(arguments.len()) {
            return Ok(Some(arguments.len().min(data.saturating_add(clocks.len()))));
        }
        let mut clock = 0;
        for (index, value) in arguments.iter().enumerate() {
            work(budget, 1)?;
            let place = value.get("type").and_then(Value::as_str) == Some("clock_place");
            let expected = match self {
                Self::Read(..) => clocks
                    .get(clock)
                    .is_some_and(|(position, _)| *position == index),
                Self::Write(..) => index >= data && !clocks.is_empty(),
            };
            if place != expected {
                return Ok(Some(index));
            }
            clock += usize::from(place);
        }
        if clocks.first().is_none_or(|(position, _)| *position == data) {
            return Ok(None);
        }
        let order = Order::checked(budget, data, clocks)?;
        match self {
            Self::Read(_, transition) => *transition = order.restore(budget, transition, limits)?,
            Self::Write(value) => order.write(
                budget,
                value["arguments"]
                    .as_array_mut()
                    .ok_or(ModelKeyError::Unsupported("source arguments"))?,
            )?,
        }
        Ok(None)
    }

    #[implements("FR-244-AC-9", "FSpec-FR-418-AC-23")]
    fn bind<E: From<ZoneCertificateWireError>>(
        self,
        source: &TimedSystem<'_, '_>,
        at: &str,
        resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
    ) -> Result<(), E> {
        let limits = resources.references.as_deref().map_or(
            crate::certificate::task_product::wire::IDENTITY_LIMITS,
            |r| Limits::new(r.resource_identity().0.input_bytes),
        );
        if let Some(index) = Admission::run(resources, source, at, |budget| {
            self.apply(source, budget, limits)
        })? {
            let arguments = resources.child(at, "arguments")?;
            return Err(ZoneCertificateWireError::Shape(TaskProductShapeRefusal {
                pointer: resources.child(&arguments, index)?,
                reason: TaskProductShapeReason::NotCanonical,
            })
            .into());
        }
        Ok(())
    }
}

#[implements("FR-244-AC-9")]
pub(super) fn write<E: From<ZoneCertificateWireError>>(
    source: &TimedSystem<'_, '_>,
    value: &mut Value,
    at: &str,
    resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
) -> Result<(), E> {
    if value.get("type").and_then(Value::as_str) == Some("task-transition-template") {
        for name in ["release", "source_transition"] {
            let pointer = resources.child(at, name)?;
            Direction::Write(&mut value[name]).bind(source, &pointer, resources)?;
        }
        Ok(())
    } else {
        Direction::Write(value).bind(source, at, resources)
    }
}

#[implements("FR-244-AC-9")]
pub(super) fn read<E: From<ZoneCertificateWireError>>(
    source: &TimedSystem<'_, '_>,
    value: &Value,
    transition: Option<&mut ModelTransition>,
    task: Option<&mut TaskTransitionTemplate>,
    at: &str,
    resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
) -> Result<(), E> {
    if let Some(transition) = transition {
        Direction::Read(value, transition).bind(source, at, resources)?;
    }
    if let Some(task) = task {
        for (name, transition) in [
            ("release", Some(&mut task.release)),
            ("source_transition", task.source_transition.as_mut()),
        ] {
            if let Some(transition) = transition {
                let pointer = resources.child(at, name)?;
                Direction::Read(&value[name], transition).bind(source, &pointer, resources)?;
            }
        }
    }
    Ok(())
}

#[implements("FSpec-FR-418-AC-23")]
pub(super) fn write_subtractions<E: From<ZoneCertificateWireError>>(
    source: &TimedSystem<'_, '_>,
    value: &mut Value,
    resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
) -> Result<(), E> {
    if let Some(rows) = value.get_mut("subtractions").and_then(Value::as_array_mut) {
        for (index, row) in rows.iter_mut().enumerate() {
            let row_at = resources.child("/task_product/subtractions", index)?;
            let at = resources.child(&row_at, "transition")?;
            write(source, &mut row["transition"], &at, resources)?;
        }
    }
    Ok(())
}

#[implements("FSpec-FR-418-AC-23")]
pub(super) fn read_subtractions<E: From<ZoneCertificateWireError>>(
    source: &TimedSystem<'_, '_>,
    value: &Value,
    product: &mut TaskProductCertificate,
    resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
) -> Result<(), E> {
    for (index, row) in product.subtractions.iter_mut().enumerate() {
        let row_at = resources.child("/task_product/subtractions", index)?;
        let at = resources.child(&row_at, "transition")?;
        read(
            source,
            &value["subtractions"][index]["transition"],
            None,
            Some(&mut row.transition),
            &at,
            resources,
        )?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{signature, DeclarationKey, ModelKeyError};
    use ix_trace_rs::trace;

    #[trace("FR-244-AC-9")]
    #[test]
    fn source_operation_requires_one_declaration_per_uri() {
        let uri = "ix://test/shared/Call/work";
        let first = DeclarationKey {
            package: "test/shared".into(),
            node: uri.into(),
        };
        let other = DeclarationKey {
            package: "test/shared/Call".into(),
            node: uri.into(),
        };
        let inherited = first.clone();
        let clock = (&first, &[0_usize][..]);
        let data = (&other, &[][..]);
        for rows in [[clock, data], [data, clock]] {
            assert!(matches!(
                signature(uri, rows, |_| Ok(())),
                Err(ModelKeyError::Unsupported(_))
            ));
        }
        let repeated = [clock, (&inherited, clock.1)];
        assert_eq!(signature(uri, repeated, |_| Ok(())).unwrap(), Some(clock.1));
    }
}
