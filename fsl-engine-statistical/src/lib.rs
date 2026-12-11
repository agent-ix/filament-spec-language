// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
#![forbid(unsafe_code)]

//! ADR-040 layer A2: EN-4 statistical model checking.

macro_rules! test_support_public {
    ($fallback:vis, $(#[$attr:meta])* mod $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$attr])*
        pub mod $($item)*

        #[cfg(not(feature = "test-support"))]
        $(#[$attr])*
        $fallback mod $($item)*
    };
    ($fallback:vis, $(#[$attr:meta])* enum $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$attr])*
        pub enum $($item)*

        #[cfg(not(feature = "test-support"))]
        $(#[$attr])*
        $fallback enum $($item)*
    };
    ($fallback:vis, $(#[$attr:meta])* struct $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$attr])*
        pub struct $($item)*

        #[cfg(not(feature = "test-support"))]
        $(#[$attr])*
        $fallback struct $($item)*
    };
    ($fallback:vis, $(#[$attr:meta])* fn $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$attr])*
        pub fn $($item)*

        #[cfg(not(feature = "test-support"))]
        $(#[$attr])*
        $fallback fn $($item)*
    };
    ($fallback:vis, $(#[$attr:meta])* trait $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$attr])*
        pub trait $($item)*

        #[cfg(not(feature = "test-support"))]
        $(#[$attr])*
        $fallback trait $($item)*
    };
}

pub mod statistical;

#[cfg(test)]
#[path = "../../fsl-analyze/src/test_ids.rs"]
mod test_ids;
