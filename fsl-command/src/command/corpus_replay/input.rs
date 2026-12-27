// SPDX-License-Identifier: AGPL-3.0-or-later
//! Logical input bytes owned by one prepared temporal row.

use filament_contract_model::{ClockConfiguration, ClockExactNumber};
use filament_exact::{Integer, Rational};
use fsl_eval::temporal::evidence::TraceBinding;
use fsl_replay_base::shared_wire::request_clocks::RequestClocksExt;
use fsl_replay_spine::spine::trace_input::{LateInputs, TimestampedCover, TimestampedWindow};
use fsl_replay_spine::spine::{ClauseRunSelection, RequestClocks, TraceInput};
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::implements;

use super::PreparedClauseRun;

const TAG: usize = 1;
const WORD: usize = 8;

#[implements("FR-1076-AC-1", "FR-1076-AC-2")]
pub(super) fn temporal_bytes(request: &PreparedClauseRun, limit: usize) -> Option<usize> {
    let mut meter = Meter(limit);
    meter.selection(&request.selection)?;
    meter.clocks(&request.clocks)?;
    for (document, bytes) in request.snapshots.iter().chain(&request.invocations) {
        meter.document(document)?;
        meter.debit(bytes.len())?;
    }
    Some(limit - meter.0)
}

struct Meter(usize);

impl Meter {
    fn debit(&mut self, bytes: usize) -> Option<()> {
        self.0 = self.0.checked_sub(bytes)?;
        Some(())
    }

    fn optional<T>(
        &mut self,
        value: Option<T>,
        charge: impl FnOnce(&mut Self, T) -> Option<()>,
    ) -> Option<()> {
        self.debit(TAG)?;
        match value {
            Some(value) => charge(self, value),
            None => Some(()),
        }
    }

    fn selection(&mut self, selection: &ClauseRunSelection) -> Option<()> {
        self.debit(TAG)?;
        let (name, trace, ledger) = match selection {
            ClauseRunSelection::Temporal {
                name,
                trace,
                over,
                ledger,
            } => {
                self.debit(over.population.as_str().len())?;
                self.debit(over.key.len())?;
                (name, trace, ledger)
            }
            ClauseRunSelection::SampledTemporal {
                name,
                trace,
                ledger,
            } => (name, trace, ledger),
            _ => return None,
        };
        self.debit(name.len())?;
        self.trace(trace)?;
        self.optional(ledger.as_ref(), |meter, ledger| {
            meter.debit(ledger.input_payload_bytes(meter.0)?)
        })
    }

    fn trace(&mut self, trace: &TraceInput) -> Option<()> {
        self.debit(TAG)?;
        match trace {
            TraceInput::Finite(positions) => {
                positions.iter().try_for_each(|doc| self.document(doc))
            }
            TraceInput::Progressed {
                trace,
                progress,
                lower_boundary: _,
                binding,
            } => {
                self.debit(progress.input_payload_bytes())?;
                self.debit(TAG)?;
                self.binding(binding)?;
                trace.iter().try_for_each(|doc| self.document(doc))
            }
            TraceInput::Timestamped {
                observations,
                progress,
                window,
            } => {
                self.debit(progress.input_payload_bytes())?;
                for observation in observations {
                    self.document(&observation.document)?;
                    self.debit(WORD)?;
                    self.optional(observation.order_key.as_ref(), |meter, key| {
                        meter.debit(key.authority.len())?;
                        meter.debit(WORD)
                    })?;
                }
                self.timestamped_window(window)
            }
            TraceInput::Timed {
                prefix,
                repeat,
                period,
                through,
                binding,
            } => {
                for observation in prefix.iter().chain(repeat) {
                    self.document(&observation.document)?;
                    self.rational(&observation.stamp)?;
                }
                self.optional(period.as_ref(), Self::rational)?;
                self.optional(through.as_ref(), Self::rational)?;
                self.optional(binding.as_deref(), Self::binding)
            }
            TraceInput::Lasso { prefix, repeat } => prefix
                .iter()
                .chain(repeat)
                .try_for_each(|doc| self.document(doc)),
            TraceInput::Model {
                initial,
                universes,
                prefix,
                repeat,
                terminal_stutter: _,
                max_candidates: _,
            } => {
                self.document(initial)?;
                for document in universes {
                    self.document(document)?;
                }
                self.debit(TAG + WORD)?;
                for step in prefix.iter().chain(repeat) {
                    self.debit(step.transition.operation().len())?;
                    self.optional(step.transition.receiver(), |meter, receiver| {
                        meter.debit(receiver.len())
                    })?;
                    for argument in step.transition.arguments() {
                        self.debit(argument.len())?;
                    }
                    self.debit(step.post_state.byte_len())?;
                    self.optional(step.delay.as_ref(), Self::rational)?;
                }
                Some(())
            }
        }
    }

    fn timestamped_window(&mut self, window: &TimestampedWindow) -> Option<()> {
        let TimestampedWindow {
            binding,
            authoritative_origin: _,
            cover,
            missing_valuations,
            late,
        } = window;
        self.optional(binding.as_ref(), Self::binding)?;
        self.debit(TAG)?;
        self.optional(*cover, |meter, cover| {
            meter.debit(TAG)?;
            match cover {
                TimestampedCover::Exact => Some(()),
                TimestampedCover::Counter { uncertainty: _ }
                | TimestampedCover::Bounded { uncertainty: _ } => meter.debit(WORD),
            }
        })?;
        self.debit(missing_valuations.len().checked_mul(2 * WORD)?)?;
        let LateInputs {
            intervals,
            arrivals,
            cutoff,
            admit_late,
            relation,
            evidence_ledger: _,
        } = late;
        for interval in intervals {
            self.optional(interval.as_ref(), |meter, _| {
                meter.debit(2 * WORD + 2 * TAG)
            })?;
        }
        for arrival in arrivals {
            self.optional(*arrival, |meter, _| meter.debit(WORD))?;
        }
        self.optional(*cutoff, |meter, _| meter.debit(TAG + WORD))?;
        for observation in admit_late {
            self.debit(observation.len())?;
        }
        // The evidence file itself is charged under the corpus authority rule.
        self.debit(TAG)?;
        self.debit(relation.predecessor().map_or(0, str::len))
    }

    fn document(&mut self, document: &DocumentRef) -> Option<()> {
        self.debit(document.authority.len())?;
        self.debit(document.identity.len())
    }

    fn binding(&mut self, binding: &TraceBinding) -> Option<()> {
        self.debit(binding.profile.len())?;
        self.debit(binding.clock_name.len())?;
        self.clock(&binding.parameters)
    }

    fn clocks(&mut self, clocks: &RequestClocks) -> Option<()> {
        self.optional(clocks.program_source(), |meter, (authority, identity)| {
            meter.debit(authority.len())?;
            meter.debit(identity.len())
        })?;
        for (name, clock) in clocks.members().iter().chain(clocks.dependency_members()) {
            self.debit(name.len())?;
            self.clock(clock)?;
        }
        Some(())
    }

    fn clock(&mut self, clock: &ClockConfiguration) -> Option<()> {
        self.debit(TAG)?;
        match clock {
            ClockConfiguration::EventPosition { sequence_authority } => {
                self.debit(sequence_authority.len())
            }
            ClockConfiguration::FixedSample {
                epoch,
                period,
                unit,
            } => {
                self.clock_number(epoch)?;
                self.clock_number(period)?;
                self.debit(unit.len())
            }
            ClockConfiguration::TimestampedEvent { timestamp_unit } => {
                self.debit(timestamp_unit.len())
            }
            ClockConfiguration::Timed { unit } => self.debit(unit.len()),
        }
    }

    fn clock_number(&mut self, number: &ClockExactNumber) -> Option<()> {
        self.debit(TAG)?;
        match number {
            ClockExactNumber::Integer { decimal } => self.debit(decimal.len()),
            ClockExactNumber::Rational {
                numerator,
                denominator,
            } => {
                self.debit(numerator.len())?;
                self.debit(denominator.len())
            }
        }
    }

    fn rational(&mut self, value: &Rational) -> Option<()> {
        for part in [value.numerator(), value.denominator()] {
            self.debit(TAG)?;
            self.debit(usize::try_from(Integer::magnitude_bits(part).div_ceil(8)).ok()?)?;
        }
        Some(())
    }
}
