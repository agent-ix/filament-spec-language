// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed structural measurement through the existing admitted node projection.

use ix_trace_rs::implements;

use filament_exact::{NodeKey, NodePathIter};
use fsl_foundation::node_wire::{project_node_key, NodeIdentitySink};

// Each real node has at least this structural spelling. One traversal frame
// fits within the representation whose actual input bound funds its storage.
const _: () = assert!(
    std::mem::size_of::<NodePathIter<'static>>()
        <= br#"{"ordinal":0,"package":"a","path":[""]}"#.len()
);

/// Admission supplied by the owner of this traversal, before storage grows.
pub(crate) trait Admission {
    type Error;
    fn visit(&mut self) -> Result<(), Self::Error>;
    fn reserve(&mut self, stack_bytes: u64) -> Result<(), Self::Error>;
    fn allocation(&mut self, requested: u64) -> Self::Error;
}

#[implements("FR-069-AC-4")]
pub(crate) fn measure_node<A: Admission>(
    key: &NodeKey,
    admission: &mut A,
) -> Result<u128, A::Error> {
    struct Measure<'a, A> {
        admission: &'a mut A,
        bytes: u128,
    }
    impl<A: Admission> NodeIdentitySink for Measure<'_, A> {
        type Error = A::Error;
        fn visit(&mut self) -> Result<(), Self::Error> {
            self.bytes = self.bytes.saturating_add(1);
            self.admission.visit()
        }
        fn begin_object(&mut self) -> Result<(), Self::Error> {
            self.bytes = self.bytes.saturating_add(2);
            Ok(())
        }
        fn name(&mut self, name: &'static str) -> Result<(), Self::Error> {
            self.bytes = self
                .bytes
                .saturating_add(u128::try_from(name.len()).unwrap_or(u128::MAX))
                .saturating_add(4);
            Ok(())
        }
        fn ordinal(&mut self, ordinal: u64) -> Result<(), Self::Error> {
            self.bytes = self.bytes.saturating_add(u128::from(
                ordinal.checked_ilog10().map_or(1, |digits| digits + 1),
            ));
            Ok(())
        }
        fn text(&mut self, text: &str) -> Result<(), Self::Error> {
            self.bytes = text
                .chars()
                .fold(self.bytes.saturating_add(2), |bytes, scalar| {
                    bytes.saturating_add(match scalar {
                        '"' | '\\' | '\n' | '\r' | '\t' | '\u{08}' | '\u{0c}' => 2,
                        '\u{00}'..='\u{1f}' => 6,
                        scalar => u128::try_from(scalar.len_utf8()).unwrap_or(u128::MAX),
                    })
                });
            Ok(())
        }
        fn begin_array(&mut self) -> Result<(), Self::Error> {
            self.bytes = self.bytes.saturating_add(2);
            Ok(())
        }
        fn end_array(&mut self) -> Result<(), Self::Error> {
            Ok(())
        }
        fn end_object(&mut self) -> Result<(), Self::Error> {
            Ok(())
        }
        #[implements("FR-069-AC-4")]
        fn push_path<'a>(
            &mut self,
            stack: &mut Vec<NodePathIter<'a>>,
            path: NodePathIter<'a>,
        ) -> Result<(), Self::Error> {
            if stack.len() == stack.capacity() {
                let bytes = u64::try_from(stack.len().saturating_add(1))
                    .unwrap_or(u64::MAX)
                    .saturating_mul(
                        u64::try_from(std::mem::size_of::<NodePathIter<'a>>()).unwrap_or(u64::MAX),
                    );
                self.admission.reserve(bytes)?;
                stack
                    .try_reserve_exact(1)
                    .map_err(|_| self.admission.allocation(bytes))?;
            }
            stack.push(path);
            Ok(())
        }
    }
    let mut measurement = Measure {
        admission,
        bytes: 0,
    };
    project_node_key(key, &mut measurement)?;
    Ok(measurement.bytes)
}
