// SPDX-License-Identifier: AGPL-3.0-or-later
//! Primitive admission policies of the ONE original model-node constructor.

use ix_trace_rs::implements;

use filament_exact::{
    InvalidNodeKey, NodeKey, NodeKeyConstructionError, PathSegment, ReservationDenied,
};
use fsl_foundation::budget::DiagnosticPreparationBudget;

pub(super) trait Provision {
    type Error;
    fn work(&mut self, units: u64) -> Result<(), Self::Error>;
    fn text(&mut self, text: &str) -> Result<String, Self::Error>;
    fn path(&mut self, length: usize) -> Result<Vec<PathSegment>, Self::Error>;
    fn push_path(
        &mut self,
        path: &mut Vec<PathSegment>,
        part: PathSegment,
    ) -> Result<(), Self::Error>;
    fn finish(
        &mut self,
        package: String,
        path: Vec<PathSegment>,
        ordinal: u64,
    ) -> Result<NodeKey, Self::Error>;
}

pub(super) struct Original<'a, Work, Reserve> {
    pub(super) work: &'a mut Work,
    pub(super) reserve: &'a mut Reserve,
}

impl<E, Work, Reserve> Provision for Original<'_, Work, Reserve>
where
    Work: FnMut(u64) -> Result<(), E>,
    Reserve: FnMut(usize) -> Result<(), E>,
{
    type Error = NodeKeyConstructionError<E>;
    fn work(&mut self, units: u64) -> Result<(), Self::Error> {
        (self.work)(units).map_err(NodeKeyConstructionError::Policy)
    }
    fn text(&mut self, value: &str) -> Result<String, Self::Error> {
        let units = u64::try_from(value.len()).map_err(|_| {
            NodeKeyConstructionError::Construction(InvalidNodeKey::Allocation {
                requested: usize::MAX,
            })
        })?;
        self.work(units)?;
        (self.reserve)(value.len()).map_err(NodeKeyConstructionError::Policy)?;
        let mut output = String::new();
        output.try_reserve_exact(value.len()).map_err(|_| {
            NodeKeyConstructionError::Construction(InvalidNodeKey::Allocation {
                requested: value.len(),
            })
        })?;
        output.push_str(value);
        Ok(output)
    }
    fn path(&mut self, length: usize) -> Result<Vec<PathSegment>, Self::Error> {
        let requested = length
            .checked_mul(std::mem::size_of::<PathSegment>())
            .ok_or(NodeKeyConstructionError::Construction(
                InvalidNodeKey::Allocation {
                    requested: usize::MAX,
                },
            ))?;
        (self.reserve)(requested).map_err(NodeKeyConstructionError::Policy)?;
        let mut path = Vec::new();
        path.try_reserve_exact(length).map_err(|_| {
            NodeKeyConstructionError::Construction(InvalidNodeKey::Allocation { requested })
        })?;
        Ok(path)
    }
    fn push_path(
        &mut self,
        path: &mut Vec<PathSegment>,
        part: PathSegment,
    ) -> Result<(), Self::Error> {
        path.push(part);
        Ok(())
    }
    fn finish(
        &mut self,
        package: String,
        path: Vec<PathSegment>,
        ordinal: u64,
    ) -> Result<NodeKey, Self::Error> {
        NodeKey::try_new_with(package, path, ordinal, self.reserve)
    }
}

pub(super) struct Caller<'a, B: ?Sized, Native, Overflow> {
    pub(super) budget: &'a mut B,
    pub(super) native: &'a mut Native,
    pub(super) overflow: &'a mut Overflow,
}

impl<B, Native, Overflow, Error> Caller<'_, B, Native, Overflow>
where
    B: DiagnosticPreparationBudget + ?Sized,
    Native: FnMut(NodeKeyConstructionError<ReservationDenied>) -> Error,
    Overflow: FnMut() -> Error,
{
    #[implements("FR-226-AC-13")]
    fn storage(&mut self, bytes: usize) -> Result<(), Error> {
        self.budget
            .reserve(bytes)
            .map_err(|original| (self.native)(NodeKeyConstructionError::Policy(original)))
    }
    #[implements("FR-226-AC-13")]
    fn permit(&mut self, bytes: usize) -> Result<(), Error> {
        self.budget
            .permit_allocation(bytes)
            .map_err(|original| (self.native)(NodeKeyConstructionError::Policy(original)))
    }
    #[implements("FR-226-AC-13")]
    fn amount(&mut self, length: usize) -> Result<u64, Error> {
        u64::try_from(length).map_err(|_| (self.overflow)())
    }
}

impl<B, Native, Overflow, Error> Provision for Caller<'_, B, Native, Overflow>
where
    B: DiagnosticPreparationBudget + ?Sized,
    Native: FnMut(NodeKeyConstructionError<ReservationDenied>) -> Error,
    Overflow: FnMut() -> Error,
{
    type Error = Error;
    #[implements("FR-226-AC-13")]
    fn work(&mut self, units: u64) -> Result<(), Error> {
        self.budget
            .work(units)
            .map_err(|original| (self.native)(NodeKeyConstructionError::Policy(original)))
    }
    #[implements("FR-226-AC-13")]
    fn text(&mut self, text: &str) -> Result<String, Error> {
        let units = self.amount(text.len())?;
        self.work(units)?;
        self.storage(text.len())?;
        self.permit(text.len())?;
        let mut result = String::new();
        result.try_reserve_exact(text.len()).map_err(|_| {
            (self.native)(NodeKeyConstructionError::Construction(
                InvalidNodeKey::Allocation {
                    requested: text.len(),
                },
            ))
        })?;
        result.push_str(text);
        Ok(result)
    }
    #[implements("FR-226-AC-13")]
    fn path(&mut self, length: usize) -> Result<Vec<PathSegment>, Error> {
        let requested = length
            .checked_mul(std::mem::size_of::<PathSegment>())
            .ok_or_else(&mut *self.overflow)?;
        self.permit(requested)?;
        let mut path = Vec::new();
        path.try_reserve_exact(length).map_err(|_| {
            (self.native)(NodeKeyConstructionError::Construction(
                InvalidNodeKey::Allocation { requested },
            ))
        })?;
        Ok(path)
    }
    #[implements("FR-226-AC-13")]
    fn push_path(&mut self, path: &mut Vec<PathSegment>, part: PathSegment) -> Result<(), Error> {
        self.storage(std::mem::size_of::<PathSegment>())?;
        path.push(part);
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn finish(
        &mut self,
        package: String,
        path: Vec<PathSegment>,
        ordinal: u64,
    ) -> Result<NodeKey, Error> {
        // SAME existing CallerKey final-node policy. The raw path and Exact's
        // final direct-path array are distinct. Moved text/child handles are
        // not initialized a second time; the final node entry and first holder
        // are distinct from the already admitted raw buffers.
        let units = self.amount(package.len())?;
        self.work(units)?;
        for part in &path {
            self.work(1)?;
            if let PathSegment::Text(text) = part {
                let units = self.amount(text.len())?;
                self.work(units)?;
            }
        }
        self.storage(256)?;
        self.storage(8)?;
        let bytes = path
            .len()
            .checked_mul(std::mem::size_of::<PathSegment>())
            .ok_or_else(&mut *self.overflow)?;
        self.storage(bytes)?;
        let mut input = Some((package, path));
        self.budget
            .construct_node_input(&mut |permit| {
                let (package, path) = input
                    .take()
                    .expect("the controlled original node constructor runs once");
                NodeKey::try_new_with(package, path, ordinal, &mut |requested| permit(requested))
            })
            .map_err(&mut *self.native)
    }
}
