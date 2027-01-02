// SPDX-License-Identifier: AGPL-3.0-or-later
//! Size checks, cancellation and fallible allocation for the attachment reader, walk and writer.

use std::cell::RefCell;

use filament_canonical::{Encode, Error, Limits, Sink};
use filament_exact::Stop;
use fsl_foundation::diagnostic::{JsonPointer, Locus};
use fsl_foundation::source::provenance::RawSourceRef;

use super::{AttachmentLimits, EvidenceAttachmentError as Fault};

pub(super) struct Provision<'a> {
    identity: RefCell<Option<RawSourceRef>>,
    pub(super) limits: AttachmentLimits<'a>,
    sink_fault: RefCell<Option<Fault>>,
}

impl<'a> Provision<'a> {
    pub(super) fn new(identity: RawSourceRef, limits: AttachmentLimits<'a>) -> Self {
        Self {
            identity: RefCell::new(Some(identity)),
            limits,
            sink_fault: RefCell::new(None),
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
            self.poll()?;
            let token = token.as_ref();
            self.poll()?;
            let mut escaped = 0_usize;
            for byte in token.bytes() {
                self.poll()?;
                escaped += usize::from(matches!(byte, b'/' | b'~'));
            }
            capacity = capacity
                .checked_add(token.len())
                .and_then(|size| size.checked_add(escaped))
                .and_then(|size| size.checked_add(1))
                .ok_or_else(|| self.allocation())?;
        }
        self.poll()?;
        let mut pointer = JsonPointer::root();
        pointer
            .try_reserve_exact(capacity)
            .map_err(|_| self.allocation())?;
        for token in tokens {
            self.poll()?;
            pointer = pointer.key(token.as_ref());
        }
        Ok(pointer)
    }

    pub(super) fn poll(&self) -> Result<(), Fault> {
        self.limits.bounds.poll().map_err(|stop| match stop {
            Stop::Cancelled { cause } => Fault::Cancelled(cause),
            stop => Fault::GraphStop {
                stop,
                locus: self.root(),
            },
        })
    }

    pub(super) fn allocation(&self) -> Fault {
        Fault::Allocation { locus: self.root() }
    }

    fn remember_sink_fault(&self, result: Result<(), Fault>, requested: usize) -> Result<(), Error> {
        result.map_err(|fault| {
            self.sink_fault.borrow_mut().get_or_insert(fault);
            Error::Allocation { requested }
        })
    }

    pub(super) fn reserve<T>(&self, list: &mut Vec<T>, additional: usize) -> Result<(), Fault> {
        let required = list
            .len()
            .checked_add(additional)
            .ok_or_else(|| self.allocation())?;
        if required > list.capacity() {
            let target = list.capacity().saturating_mul(2).max(required);
            self.poll()?;
            list.try_reserve_exact(target - list.len())
                .map_err(|_| self.allocation())?;
        }
        Ok(())
    }

    pub(super) fn push<T>(&self, list: &mut Vec<T>, item: T) -> Result<(), Fault> {
        self.reserve(list, 1)?;
        self.poll()?;
        list.push(item);
        Ok(())
    }

    pub(super) fn compare(&self, left: &str, right: &str) -> Result<std::cmp::Ordering, Fault> {
        self.poll()?;
        Ok(left.cmp(right))
    }

    pub(super) fn output_name(&self, name: &str) -> Result<String, Fault> {
        self.poll()?;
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
            self.poll()?;
            list.try_reserve_exact(capacity - list.len())
                .map_err(|_| self.allocation())?;
        }
        Ok(())
    }

    pub(super) fn read<'p>(
        &'p self,
        bytes: &[u8],
        input_limit: u64,
    ) -> Result<filament_canonical::Document, Fault> {
        self.poll()?;
        let parsed = filament_canonical::read(bytes, input_limit);
        self.poll()?;
        parsed.map_err(|source| {
            if matches!(&source, filament_canonical::ReadError::Allocation { .. }) {
                return self.allocation();
            }
            let pointer = match &source {
                filament_canonical::ReadError::DuplicateName { pointer, .. }
                | filament_canonical::ReadError::NumberOutOfRange { pointer, .. } => {
                    let pointer = (|| {
                        self.poll()?;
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
        let encoded = filament_canonical::encode(
            &mut sink,
            tree,
            Limits::new(self.limits.max_input_bytes),
        );
        if let Some(fault) = self.sink_fault.borrow_mut().take() {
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
        let mut sink = Output {
            bytes: Vec::new(),
            owner: self,
        };
        let encoded = filament_canonical::encode(
            &mut sink,
            value,
            Limits::new(self.limits.max_input_bytes),
        );
        if let Some(fault) = self.sink_fault.borrow_mut().take() {
            return Err(fault);
        }
        encoded?;
        self.poll()?;
        Ok(sink.bytes)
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
        self.owner.remember_sink_fault(self.owner.poll(), bytes.len())?;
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
        self.owner.remember_sink_fault(
            self.owner.output_reserve(&mut self.bytes, bytes.len()),
            bytes.len(),
        )?;
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }
}
