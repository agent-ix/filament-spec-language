// SPDX-License-Identifier: AGPL-3.0-or-later
//! Spill the checked outputs of a single general C3 traversal.

use fsl_eval_kernel::row_view::RowBufferError;
use ix_trace_rs::implements;

use super::super::super::super::{encode::bounded, ModelRestoreError};
use super::super::super::canonical;
use super::super::super::ordered_runs::OrderedRuns;
use super::*;

const NO_CUSTODY: usize = usize::MAX;
type Clocks = Vec<(usize, filament_exact::UniverseId)>;

struct Custody {
    origins: Option<fsl_semantics::model::object_environment::ReferenceOriginIndices>,
    clocks: Vec<(usize, Clocks)>,
    _lease: StorageLease,
}

pub(super) struct StepRuns {
    runs: OrderedRuns,
    custody: Vec<Option<Custody>>,
}

impl StepRuns {
    pub(super) fn new(runs: OrderedRuns) -> Self {
        Self {
            runs,
            custody: Vec::new(),
        }
    }

    /// Commit the complete checked output to scratch before releasing its staging.
    #[implements("FR-1070-AC-14", "FR-1097-AC-9")]
    pub(super) fn push(
        &mut self,
        step: &StagedStep,
        transition: &[u8],
        relation: &BorrowedRelation<'_, '_>,
        parent: RowRef<'_>,
        eval: &mut EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let post = step.post_row(parent)?;
        let mut packet = Packet::new(eval)?;
        packet.wide_number(step.binding)?;
        packet.wide_number(step.choice)?;
        packet.push(&[u8::from(step.unchanged), u8::from(step.post.is_some())])?;
        let mut clocks = Vec::new();
        let mut custody_bytes = std::mem::size_of::<Option<Custody>>();
        if step.post.is_some() {
            packet.bytes(post.bytes())?;
            packet.number(post.payload_count())?;
            for ordinal in 0..post.payload_count() {
                packet.bytes(post.payload_at(ordinal).map_err(|_| stop(BROKEN))?)?;
                let payload_clocks = post.payload_clocks(ordinal).map_err(|_| stop(BROKEN))?;
                if !payload_clocks.is_empty() {
                    let clock_bytes = std::mem::size_of_val(payload_clocks);
                    custody_bytes = custody_bytes
                        .saturating_add(clock_bytes)
                        .saturating_add(std::mem::size_of::<(usize, Clocks)>());
                    clocks
                        .try_reserve(1)
                        .map_err(|_| allocation::<(usize, Clocks)>())?;
                    let mut tokens = Vec::new();
                    tokens
                        .try_reserve_exact(payload_clocks.len())
                        .map_err(|_| ExpansionFailure::allocation(clock_bytes))?;
                    tokens.extend_from_slice(payload_clocks);
                    clocks.push((ordinal, tokens));
                }
            }
        }
        let index = if clocks.is_empty() && step.origins.is_none() {
            NO_CUSTODY
        } else {
            let lease = reserve(custody_bytes, eval)?;
            self.custody
                .try_reserve(1)
                .map_err(|_| allocation::<Option<Custody>>())?;
            let index = self.custody.len();
            self.custody.push(Some(Custody {
                origins: step.origins.clone(),
                clocks,
                _lease: lease,
            }));
            index
        };
        packet.number(index)?;
        packet.push(&[u8::from(step.result.is_some())])?;
        if let Some(result) = &step.result {
            packet.value(result, relation.system, eval)?;
        }
        packet.number(step.effects.len())?;
        for effect in &step.effects {
            packet.effect(effect, relation, eval)?;
        }
        let key = relation
            .project_canonical_key(post, eval)
            .map_err(canonical::expansion_failure)?;
        self.runs.push(
            step.occurrence.ordinal(),
            transition,
            &key,
            &[&packet.bytes],
            eval,
        )
    }

    /// Lend only the next ordered, checked output and release its custody after emission.
    #[implements("FR-1070-AC-14", "FR-1097-AC-9")]
    pub(super) fn publish<S: SuccessorSink>(
        self,
        relation: &BorrowedRelation<'_, '_>,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        eval: &mut EvalContext<'_>,
        sink: &mut S,
    ) -> Result<(), S::Error> {
        let Self { runs, mut custody } = self;
        let (binding, parent_id, visit, _) = context.relation.ok_or_else(|| stop(BROKEN))?;
        runs.publish(eval, |position, payload, eval| {
            let occurrence = ActionOccurrence::general(binding, parent_id, visit, position);
            let step = reopen(payload, &mut custody, relation, occurrence, eval)?;
            let step = TicketArc::try_new(step).map_err(|_| allocation::<StagedStep>())?;
            StagedStep::publish(&step, relation, parent, context, eval, sink)
        })
    }
}

struct Packet {
    bytes: Vec<u8>,
    lease: StorageLease,
}

impl Packet {
    fn new(eval: &EvalContext<'_>) -> Result<Self, ExpansionFailure> {
        Ok(Self {
            bytes: Vec::new(),
            lease: reserve(0, eval)?,
        })
    }

    fn push(&mut self, bytes: &[u8]) -> Result<(), ExpansionFailure> {
        let len = self
            .bytes
            .len()
            .checked_add(bytes.len())
            .ok_or_else(|| ExpansionFailure::allocation(bytes.len()))?;
        self.lease
            .resize(len as u64)
            .map_err(ExpansionFailure::from_stop)?;
        self.bytes
            .try_reserve_exact(bytes.len())
            .map_err(|_| ExpansionFailure::allocation(len))?;
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }

    fn number(&mut self, n: usize) -> Result<(), ExpansionFailure> {
        self.push(&n.to_le_bytes())
    }

    fn wide_number(&mut self, n: u128) -> Result<(), ExpansionFailure> {
        self.push(&n.to_le_bytes())
    }

    fn bytes(&mut self, bytes: &[u8]) -> Result<(), ExpansionFailure> {
        self.number(bytes.len())?;
        self.push(bytes)
    }

    fn value(
        &mut self,
        value: &Value,
        system: &ModelSystem<'_>,
        eval: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let bytes = bounded::value_bytes(value, system.typing(), system.identity_limits(), eval)
            .map_err(|error| canonical::expansion_failure(error.into()))?;
        self.bytes(&bytes)
    }

    fn effect(
        &mut self,
        effect: &Effect,
        relation: &BorrowedRelation<'_, '_>,
        eval: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let (tag, population, object) = match effect {
            Effect::Remove(population, object) => (0, population, object),
            Effect::Create(population, object) => (1, population, object),
            Effect::Field(population, object, _, _) => (2, population, object),
        };
        self.push(&[tag])?;
        let members = relation.layout.population_references();
        let population_index = members
            .keys()
            .position(|key| key == population)
            .ok_or_else(|| stop(BROKEN))?;
        let object_index = members
            .get(population)
            .and_then(|objects| objects.iter().position(|member| member == object))
            .ok_or_else(|| stop(BROKEN))?;
        self.number(population_index)?;
        self.number(object_index)?;
        if let Effect::Field(_, _, field, value) = effect {
            let fields = fields_of(relation.system, object)?;
            self.number(
                fields
                    .iter()
                    .position(|declared| declared.key == *field)
                    .ok_or_else(|| stop(BROKEN))?,
            )?;
            match value {
                FieldValue::Absent => self.push(&[0])?,
                FieldValue::Null => self.push(&[1])?,
                FieldValue::Present(value) => {
                    self.push(&[2])?;
                    self.value(value, relation.system, eval)?;
                }
            }
        }
        Ok(())
    }
}

struct Record<'a>(&'a [u8]);

impl<'a> Record<'a> {
    fn take(&mut self, len: usize) -> Result<&'a [u8], ExpansionFailure> {
        let (value, remaining) = self.0.split_at_checked(len).ok_or_else(|| stop(BROKEN))?;
        self.0 = remaining;
        Ok(value)
    }

    fn tag(&mut self) -> Result<u8, ExpansionFailure> {
        Ok(self.take(1)?[0])
    }

    fn boolean(&mut self) -> Result<bool, ExpansionFailure> {
        match self.tag()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(stop(BROKEN)),
        }
    }

    fn number(&mut self) -> Result<usize, ExpansionFailure> {
        Ok(usize::from_le_bytes(
            self.take(std::mem::size_of::<usize>())?.try_into().unwrap(),
        ))
    }

    fn wide_number(&mut self) -> Result<u128, ExpansionFailure> {
        Ok(u128::from_le_bytes(self.take(16)?.try_into().unwrap()))
    }

    fn bytes(&mut self) -> Result<&'a [u8], ExpansionFailure> {
        let count = self.number()?;
        self.take(count)
    }

    fn value(
        &mut self,
        expected: &ValueType,
        system: &ModelSystem<'_>,
        eval: &EvalContext<'_>,
    ) -> Result<Value, ExpansionFailure> {
        let bytes = self.bytes()?;
        system
            .restore_typed_value_bytes(bytes, expected, eval)
            .map_err(|error| match error {
                ModelRestoreError::Key(error) => canonical::expansion_failure(error.into()),
                ModelRestoreError::Malformed(_) => stop(BROKEN),
            })
    }

    fn effect(
        &mut self,
        relation: &BorrowedRelation<'_, '_>,
        eval: &EvalContext<'_>,
    ) -> Result<Effect, ExpansionFailure> {
        let tag = self.tag()?;
        let (population, members) = relation
            .layout
            .population_references()
            .iter()
            .nth(self.number()?)
            .ok_or_else(|| stop(BROKEN))?;
        let object = members.get(self.number()?).ok_or_else(|| stop(BROKEN))?;
        match tag {
            0 => Ok(Effect::Remove(population.clone(), object.clone())),
            1 => Ok(Effect::Create(population.clone(), object.clone())),
            2 => {
                let field = fields_of(relation.system, object)?
                    .get(self.number()?)
                    .ok_or_else(|| stop(BROKEN))?;
                let value = match self.tag()? {
                    0 => FieldValue::Absent,
                    1 => FieldValue::Null,
                    2 => {
                        FieldValue::Present(self.value(&field.value_type, relation.system, eval)?)
                    }
                    _ => return Err(stop(BROKEN)),
                };
                Ok(Effect::Field(
                    population.clone(),
                    object.clone(),
                    field.key.clone(),
                    value,
                ))
            }
            _ => Err(stop(BROKEN)),
        }
    }
}

fn fields_of<'a>(
    system: &'a ModelSystem<'_>,
    object: &ObjectReference,
) -> Result<&'a [StateField], ExpansionFailure> {
    let model_type = system.type_key_of(object).ok_or_else(|| stop(BROKEN))?;
    system
        .fields
        .get(model_type)
        .map(|fields| fields.as_slice())
        .ok_or_else(|| stop(BROKEN))
}

fn reopen(
    payload: &[u8],
    custody: &mut [Option<Custody>],
    relation: &BorrowedRelation<'_, '_>,
    occurrence: ActionOccurrence,
    eval: &EvalContext<'_>,
) -> Result<StagedStep, ExpansionFailure> {
    let _lease = reserve(payload.len(), eval)?;
    let mut record = Record(payload);
    let binding = record.wide_number()?;
    let choice = record.wide_number()?;
    let unchanged = record.boolean()?;
    let mut row = None;
    if record.boolean()? {
        let fixed = record.bytes()?;
        let count = record.number()?;
        let mut parts = Vec::new();
        parts
            .try_reserve_exact(count)
            .map_err(|_| allocation::<&[u8]>())?;
        for _ in 0..count {
            parts.push(record.bytes()?);
        }
        row = Some((fixed, parts));
    }
    let index = record.number()?;
    let tokens = if index == NO_CUSTODY {
        None
    } else {
        Some(
            custody
                .get_mut(index)
                .and_then(Option::take)
                .ok_or_else(|| stop(BROKEN))?,
        )
    };
    let post = row
        .map(|(fixed, parts)| {
            let clocks = tokens
                .as_ref()
                .map_or(&[][..], |tokens| tokens.clocks.as_slice());
            let mut clocks = clocks.iter().peekable();
            let payloads = parts.into_iter().enumerate().map(|(ordinal, bytes)| {
                let held = match clocks.next_if(|(index, _)| *index == ordinal) {
                    Some((_, clocks)) => clocks.as_slice(),
                    None => &[],
                };
                (bytes, held)
            });
            relation
                .layout
                .reopen_scratch_row(fixed, payloads)
                .map(StagedPost::Scratch)
                .map_err(|error| match error {
                    RowBufferError::Allocation => ExpansionFailure::allocation(payload.len()),
                    _ => stop(BROKEN),
                })
        })
        .transpose()?;
    let action = relation
        .general
        .as_ref()
        .ok_or_else(|| stop(BROKEN))?
        .action_at(binding)?;
    let arguments = action.arguments_at(binding, eval)?;
    let result = if record.boolean()? {
        let expected = action
            .application
            .declaration
            .result()
            .ok_or_else(|| stop(BROKEN))?;
        Some(record.value(expected, relation.system, eval)?)
    } else {
        None
    };
    let count = record.number()?;
    let mut effects = Vec::new();
    effects
        .try_reserve_exact(count)
        .map_err(|_| allocation::<Effect>())?;
    for _ in 0..count {
        effects.push(record.effect(relation, eval)?);
    }
    if !record.0.is_empty() {
        return Err(stop(BROKEN));
    }
    let origins = tokens.and_then(|tokens| tokens.origins);
    Ok(StagedStep {
        occurrence,
        binding,
        choice,
        arguments,
        result,
        post,
        unchanged,
        limits: *eval.bounds().limits(),
        effects,
        origins,
        _lease,
    })
}
