// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admission callbacks for the existing source-package record constructor.

use super::*;
use fsl_package_base::internal::native_row;
use fsl_semantics::model::domain_package::ValueTypeRef;
use fsl_semantics::source::SourceRowFunding;

pub(super) struct Funding<'a, 'input>(pub(super) Option<&'a NativeTypePreparation<'input>>);

impl Funding<'_, '_> {
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn length(&self, length: usize) -> SourceReadResult<()> {
        if let Some(native) = self.0 {
            native
                .rows(|rows| native_row::text_length(rows, locus(), length))
                .map_err(|_| SourceReadFailure::Preparation)?;
            native
                .permit(length)
                .map_err(|_| SourceReadFailure::Preparation)?;
        }
        Ok(())
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn declaration(&mut self, key: &DeclarationKey) -> SourceReadResult<()> {
        self.text(&[&key.package])?;
        self.text(&[&key.node])
    }
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn locus() -> NativeJoinLocus {
    NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form: "source-model-input",
    }
}

impl SourceRowFunding for Funding<'_, '_> {
    type Error = SourceReadFailure;

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn step(&mut self) -> SourceReadResult<()> {
        input_work(self.0, 1)
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn text(&mut self, pieces: &[&str]) -> SourceReadResult<()> {
        let mut length = 0_usize;
        for piece in pieces {
            self.step()?;
            length = length.checked_add(piece.len()).ok_or_else(|| {
                if let Some(native) = self.0 {
                    native.overflow();
                }
                SourceReadFailure::Preparation
            })?;
        }
        self.length(length)
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn key(&mut self, identity: &str, path: &[&str]) -> SourceReadResult<()> {
        self.text(&[identity])?;
        let mut length = 5_usize.checked_add(identity.len()).ok_or_else(|| {
            if let Some(native) = self.0 {
                native.overflow();
            }
            SourceReadFailure::Preparation
        })?;
        for segment in path {
            self.step()?;
            length = length
                .checked_add(1)
                .and_then(|length| length.checked_add(segment.len()))
                .ok_or_else(|| {
                    if let Some(native) = self.0 {
                        native.overflow();
                    }
                    SourceReadFailure::Preparation
                })?;
        }
        self.length(length)
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn value_type(&mut self, value: &ValueTypeRef) -> SourceReadResult<()> {
        self.step()?;
        match value {
            ValueTypeRef::Package(key) => self.declaration(key),
            ValueTypeRef::Unit(value) => self.text(&[value]),
            ValueTypeRef::Resolved(value) => {
                if let Some(native) = self.0 {
                    native
                        .storage(1, std::mem::size_of::<ValueType>())
                        .map_err(|_| SourceReadFailure::Preparation)?;
                    native
                        .permit(std::mem::size_of::<ValueType>())
                        .map_err(|_| SourceReadFailure::Preparation)?;
                    native
                        .rows(|rows| native_row::value_type(rows, locus(), value))
                        .map_err(|_| SourceReadFailure::Preparation)?;
                }
                Ok(())
            }
            ValueTypeRef::Clock | ValueTypeRef::Native(_) => Ok(()),
        }
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn effect(&mut self, value: &OperationEffect) -> SourceReadResult<()> {
        for declarations in [
            &value.modifies,
            &value.creates,
            &value.deletes,
            &value.receiver_modifies,
        ] {
            self.step()?;
            if let Some(native) = self.0 {
                native
                    .rows(|rows| native_row::items(rows, locus(), declarations.len()))
                    .map_err(|_| SourceReadFailure::Preparation)?;
                let requested = declarations
                    .len()
                    .checked_mul(std::mem::size_of::<DeclarationKey>())
                    .ok_or_else(|| {
                        native.overflow();
                        SourceReadFailure::Preparation
                    })?;
                native
                    .permit(requested)
                    .map_err(|_| SourceReadFailure::Preparation)?;
            }
            for declaration in declarations {
                self.step()?;
                self.declaration(declaration)?;
            }
        }
        if let Some(native) = self.0 {
            native
                .rows(|rows| native_row::items(rows, locus(), value.deletes_arguments.len()))
                .map_err(|_| SourceReadFailure::Preparation)?;
        }
        if let Some(native) = self.0 {
            native
                .permit(
                    value
                        .deletes_arguments
                        .len()
                        .checked_mul(std::mem::size_of::<String>())
                        .ok_or_else(|| {
                            native.overflow();
                            SourceReadFailure::Preparation
                        })?,
                )
                .map_err(|_| SourceReadFailure::Preparation)?;
        }
        for argument in &value.deletes_arguments {
            self.step()?;
            self.text(&[argument])?;
        }
        Ok(())
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn room<T>(&mut self, values: &mut Vec<T>) -> SourceReadResult<()> {
        input_room(self.0, values)
    }
}
