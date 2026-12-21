// SPDX-License-Identifier: AGPL-3.0-or-later
//! Resource admission for the attachment wire reader, walk and writer.

use std::cell::RefCell;

use filament_canonical::{
    Encode, Error, Limits, Reservation, ReservationDenied, ReservationRequest, Sink,
};
use filament_exact::{Needed, PhysicalStop, Stop, StorageLease};
use fsl_foundation::diagnostic::{JsonPointer, Locus};
use fsl_foundation::source::provenance::RawSourceRef;

use super::{AttachmentBudget, EvidenceAttachmentError as Fault};

#[derive(Clone, Copy)]
pub(super) enum Charge {
    Work,
    Storage,
}

pub(super) struct Provision<'a> {
    identity: RefCell<Option<RawSourceRef>>,
    pub(super) budget: RefCell<AttachmentBudget<'a>>,
    held: RefCell<Option<StorageLease>>,
    first: RefCell<Option<Fault>>,
}

impl<'a> Provision<'a> {
    pub(super) fn new(identity: RawSourceRef, budget: AttachmentBudget<'a>) -> Self {
        Self {
            identity: RefCell::new(Some(identity)),
            budget: RefCell::new(budget),
            held: RefCell::new(None),
            first: RefCell::new(None),
        }
    }

    pub(super) fn at(&self, pointer: JsonPointer) -> Locus {
        Locus::Artifact {
            identity: self
                .identity
                .borrow_mut()
                .take()
                .expect("the terminal refusal owns the document identity"),
            pointer,
        }
    }

    pub(super) fn root(&self) -> Locus {
        self.at(JsonPointer::root())
    }

    pub(super) fn pointer(
        &self,
        tokens: impl IntoIterator<Item = impl AsRef<str>> + Clone,
    ) -> Result<JsonPointer, Fault> {
        let mut capacity = 0_usize;
        for token in tokens.clone() {
            let token = token.as_ref();
            self.charge(Charge::Work, token.len() as u128 + 1)?;
            let escaped = token
                .bytes()
                .filter(|byte| matches!(*byte, b'/' | b'~'))
                .count();
            capacity = capacity
                .checked_add(token.len())
                .and_then(|size| size.checked_add(escaped))
                .and_then(|size| size.checked_add(1))
                .ok_or_else(|| self.allocation())?;
        }
        self.charge(Charge::Work, capacity as u128)?;
        self.charge(Charge::Storage, capacity as u128)?;
        let mut pointer = JsonPointer::root();
        pointer
            .try_reserve_exact(capacity)
            .map_err(|_| self.allocation())?;
        for token in tokens {
            pointer = pointer.key(token.as_ref());
        }
        Ok(pointer)
    }

    pub(super) fn poll(&self) -> Result<(), Fault> {
        let budget = self.budget.borrow();
        budget.bounds.poll().map_err(|stop| match stop {
            Stop::Cancelled { cause } => Fault::Cancelled(cause),
            stop => Fault::GraphStop {
                stop,
                locus: self.root(),
            },
        })
    }

    pub(super) fn charge(&self, kind: Charge, amount: u128) -> Result<(), Fault> {
        self.poll()?;
        if let Charge::Storage = kind {
            let bytes = u64::try_from(amount).map_err(|_| Fault::GraphStop {
                stop: Stop::Physical(PhysicalStop::Capacity {
                    requested: Needed::Unrepresentable,
                }),
                locus: self.root(),
            })?;
            let budget = self.budget.borrow();
            let mut held = self.held.borrow_mut();
            match held.as_mut() {
                Some(lease) => {
                    let total =
                        lease
                            .bytes()
                            .checked_add(bytes)
                            .ok_or_else(|| Fault::GraphStop {
                                stop: Stop::Physical(PhysicalStop::Capacity {
                                    requested: Needed::from_size(
                                        u128::from(lease.bytes()) + u128::from(bytes),
                                    ),
                                }),
                                locus: self.root(),
                            })?;
                    lease.resize(total).map_err(|stop| Fault::GraphStop {
                        stop,
                        locus: self.root(),
                    })?;
                }
                None => {
                    *held =
                        Some(
                            budget
                                .storage
                                .reserve(bytes)
                                .map_err(|stop| Fault::GraphStop {
                                    stop,
                                    locus: self.root(),
                                })?,
                        );
                }
            }
        }
        Ok(())
    }

    pub(super) fn allocation(&self) -> Fault {
        Fault::Allocation { locus: self.root() }
    }

    pub(super) fn reserve<T>(&self, list: &mut Vec<T>, additional: usize) -> Result<(), Fault> {
        let required = list
            .len()
            .checked_add(additional)
            .ok_or_else(|| self.allocation())?;
        if required > list.capacity() {
            let target = list.capacity().saturating_mul(2).max(required);
            let bytes = target
                .checked_mul(std::mem::size_of::<T>())
                .ok_or_else(|| self.allocation())?;
            self.charge(Charge::Storage, bytes as u128)?;
            self.charge(Charge::Work, list.len() as u128)?;
            list.try_reserve_exact(target - list.len())
                .map_err(|_| self.allocation())?;
        }
        Ok(())
    }

    pub(super) fn push<T>(&self, list: &mut Vec<T>, item: T) -> Result<(), Fault> {
        self.reserve(list, 1)?;
        self.charge(Charge::Work, 1)?;
        list.push(item);
        Ok(())
    }

    pub(super) fn compare(&self, left: &str, right: &str) -> Result<std::cmp::Ordering, Fault> {
        self.charge(Charge::Work, left.len() as u128 + right.len() as u128)?;
        Ok(left.cmp(right))
    }

    pub(super) fn output_name(&self, name: &str) -> Result<String, Fault> {
        self.output_work(name.len())?;
        self.output_materialization(name.len())?;
        let mut text = String::new();
        text.try_reserve_exact(name.len())
            .map_err(|_| self.allocation())?;
        text.push_str(name);
        Ok(text)
    }

    pub(super) fn output_reserve<T>(
        &self,
        list: &mut Vec<T>,
        additional: usize,
    ) -> Result<(), Fault> {
        let capacity = list
            .len()
            .checked_add(additional)
            .ok_or_else(|| self.allocation())?;
        if capacity > list.capacity() {
            let capacity = capacity.max(list.capacity().saturating_mul(2));
            self.output_work(list.len())?;
            self.output_materialization(
                capacity
                    .checked_mul(std::mem::size_of::<T>())
                    .ok_or_else(|| self.allocation())?,
            )?;
            list.try_reserve_exact(capacity - list.len())
                .map_err(|_| self.allocation())?;
        }
        Ok(())
    }

    fn output_work(&self, work: usize) -> Result<(), Fault> {
        self.poll()?;
        let work = u64::try_from(work).map_err(|_| self.allocation())?;
        self.budget
            .borrow_mut()
            .output
            .admit_work(work)
            .map_err(|denial| Fault::OutputLimit {
                denial,
                locus: self.root(),
            })
    }

    fn output_materialization(&self, bytes: usize) -> Result<(), Fault> {
        self.poll()?;
        self.budget
            .borrow_mut()
            .output
            .admit_output_materialization(bytes)
            .map_err(|denial| Fault::OutputLimit {
                denial,
                locus: self.root(),
            })
    }

    fn remember(&self, result: Result<(), Fault>) -> Result<(), ReservationDenied> {
        result.map_err(|fault| {
            self.first.borrow_mut().get_or_insert(fault);
            ReservationDenied
        })
    }

    pub(super) fn read<'p>(
        &'p self,
        bytes: &[u8],
        input_limit: u64,
    ) -> Result<filament_canonical::Document, Fault> {
        let parsed =
            filament_canonical::read_with_reservation(bytes, input_limit, &mut Supply::Graph(self));
        if let Some(fault) = self.first.borrow_mut().take() {
            return Err(fault);
        }
        parsed.map_err(|source| {
            let pointer = match &source {
                filament_canonical::ReadError::DuplicateName { pointer, .. }
                | filament_canonical::ReadError::NumberOutOfRange { pointer, .. } => {
                    let pointer = (|| {
                        self.charge(Charge::Work, (pointer.len() as u128) * 2)?;
                        self.charge(Charge::Storage, pointer.len() as u128)?;
                        let mut copy = String::new();
                        copy.try_reserve_exact(pointer.len())
                            .map_err(|_| self.allocation())?;
                        copy.push_str(pointer);
                        Ok(JsonPointer::try_from(copy).unwrap_or_else(|_| JsonPointer::root()))
                    })();
                    match pointer {
                        Ok(pointer) => pointer,
                        Err(stop) => return stop,
                    }
                }
                _ => JsonPointer::root(),
            };
            Fault::Json {
                source,
                locus: self.at(pointer),
            }
        })
    }

    pub(super) fn check_canonical(
        &self,
        bytes: &[u8],
        tree: &filament_canonical::Document,
    ) -> Result<(), Fault> {
        let mut sink = Compare {
            original: bytes,
            offset: 0,
            equal: true,
            owner: self,
        };
        // Reading already funded input scanning. The canonical encoder also
        // scans string fragments to escape them, so fund that pass separately.
        self.charge(Charge::Work, bytes.len() as u128)?;
        let ceiling = self.budget.borrow().max_input_bytes;
        let encoded = filament_canonical::encode_in_order_with_reservation(
            &mut sink,
            tree,
            Limits::new(ceiling),
            &mut Supply::Graph(self),
        );
        if let Some(fault) = self.first.borrow_mut().take() {
            return Err(fault);
        }
        match encoded {
            Ok(_) if sink.equal && sink.offset == bytes.len() => Ok(()),
            Ok(_) | Err(Error::MemberOrder { .. }) | Err(Error::Limit(_)) => {
                Err(Fault::NotCanonical { locus: self.root() })
            }
            Err(error) => Err(error.into()),
        }
    }

    pub(super) fn encode(&self, value: &impl Encode) -> Result<Vec<u8>, Fault> {
        let ceiling = self.budget.borrow().output.output_limit();
        let mut sink = Output {
            bytes: Vec::new(),
            owner: self,
        };
        let encoded = filament_canonical::encode_with_reservation(
            &mut sink,
            value,
            Limits::new(ceiling),
            &mut Supply::Output(self),
        );
        if let Some(fault) = self.first.borrow_mut().take() {
            return Err(fault);
        }
        if let Err(Error::Limit(limit)) = &encoded {
            if limit.kind == filament_canonical::LimitKind::CanonicalBytes {
                let state = self.budget.borrow();
                return Err(Fault::OutputLimit {
                    denial: fsl_foundation::budget::OutputAdmissionFailure::OutputBytes {
                        limit: state.output.output_limit(),
                        consumed: state.output.output_bytes(),
                        requested: limit.required,
                    },
                    locus: self.root(),
                });
            }
        }
        encoded?;
        self.poll()?;
        Ok(sink.bytes)
    }
}

enum Supply<'p, 'a> {
    Graph(&'p Provision<'a>),
    Output(&'p Provision<'a>),
}

impl Reservation for Supply<'_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        match self {
            Self::Graph(owner) => owner.remember(owner.charge(Charge::Storage, bytes as u128)),
            Self::Output(owner) => owner.remember(owner.output_materialization(bytes)),
        }
    }

    fn request(&mut self, request: ReservationRequest) -> Result<(), ReservationDenied> {
        match request {
            ReservationRequest::Capacity { bytes }
            | ReservationRequest::Initialized { bytes, .. } => self.reserve(bytes),
            ReservationRequest::Work { units, .. } => match self {
                Self::Graph(owner) => owner.remember(owner.charge(Charge::Work, units as u128)),
                Self::Output(owner) => owner.remember(owner.output_work(units)),
            },
            _ => Err(ReservationDenied),
        }
    }
}

struct Compare<'p, 'a> {
    original: &'p [u8],
    offset: usize,
    equal: bool,
    owner: &'p Provision<'a>,
}
impl Sink for Compare<'_, '_> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), Error> {
        self.owner
            .remember(self.owner.charge(Charge::Work, bytes.len() as u128))
            .map_err(|_| Error::ReservationDenied {
                requested: bytes.len(),
            })?;
        let end = self
            .offset
            .checked_add(bytes.len())
            .ok_or(Error::Allocation {
                requested: usize::MAX,
            })?;
        self.equal &= self.original.get(self.offset..end) == Some(bytes);
        self.offset = end;
        Ok(())
    }
}

struct Output<'p, 'a> {
    bytes: Vec<u8>,
    owner: &'p Provision<'a>,
}
impl Sink for Output<'_, '_> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), Error> {
        let mut charge = || {
            self.owner.output_work(bytes.len())?;
            self.owner
                .budget
                .borrow_mut()
                .output
                .admit_output_bytes(bytes.len())
                .map_err(|denial| Fault::OutputLimit {
                    denial,
                    locus: self.owner.root(),
                })?;
            self.owner.output_reserve(&mut self.bytes, bytes.len())
        };
        self.owner
            .remember(charge())
            .map_err(|_| Error::ReservationDenied {
                requested: bytes.len(),
            })?;
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }
}
