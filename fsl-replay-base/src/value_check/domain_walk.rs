// SPDX-License-Identifier: AGPL-3.0-or-later
//! Publicly assembled parameter-domain ownership, beyond the bounded producer.

use core::{fmt, marker::PhantomData};

use filament_exact::{Bounds, Stop, StorageBudget, UnionMember};
use filament_walk::drop_children;
use fsl_foundation::walk::{debug_tree, fold, DebugField, DebugNode, Entered, Fold, Kids};
use ix_trace_rs::implements;

use super::vocabulary::ParameterDomain;

impl Drop for ParameterDomain {
    #[implements("FR-356-AC-14")]
    fn drop(&mut self) {
        drop_children(self, |domain, out| {
            if let Self::Union(cases) = domain {
                for (_, children) in cases {
                    out.append(children);
                }
            }
        });
    }
}

enum Shown<'a> {
    Domain(&'a ParameterDomain),
    Case(&'a UnionMember, &'a [ParameterDomain]),
}

impl fmt::Debug for ParameterDomain {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_tree(f, Shown::Domain(self), |node| match node {
            Shown::Case(member, children) => DebugNode::tuple(
                "",
                [
                    DebugField::Value(member),
                    DebugField::Nodes(children.iter().map(Shown::Domain).collect()),
                ],
            ),
            Shown::Domain(domain) => match domain {
                Self::Boolean => DebugNode::unit("Boolean"),
                Self::Integers(interval) => {
                    DebugNode::tuple("Integers", [DebugField::Value(interval)])
                }
                Self::Values(values) => DebugNode::tuple("Values", [DebugField::Value(values)]),
                Self::Union(cases) => DebugNode::tuple(
                    "Union",
                    [DebugField::Nodes(
                        cases
                            .iter()
                            .map(|(member, children)| Shown::Case(member, children))
                            .collect(),
                    )],
                ),
                Self::Unbounded => DebugNode::unit("Unbounded"),
                Self::Unsupported(reason) => {
                    DebugNode::tuple("Unsupported", [DebugField::Value(reason)])
                }
            },
        })
    }
}

enum Copied {
    Domain(ParameterDomain),
    Case(UnionMember, Vec<ParameterDomain>),
}

enum Frame {
    Union,
    Case(UnionMember),
}

struct Copier<'a, 'k> {
    bounds: &'k Bounds,
    storage: &'k StorageBudget,
    shown: PhantomData<&'a ParameterDomain>,
}

impl<'a> Fold for Copier<'a, '_> {
    type Node = Shown<'a>;
    type Frame = Frame;
    type Out = Option<Copied>;
    type Err = Stop;

    #[implements("FR-356-AC-14")]
    fn enter(
        &mut self,
        node: Self::Node,
        children: &mut Kids<'_, '_, Self::Node>,
    ) -> Result<Entered<Frame, Self::Out>, Stop> {
        self.bounds.poll()?;
        Ok(match node {
            Shown::Case(member, domains) => {
                let member = member.clone();
                children.extend(domains.iter().map(Shown::Domain));
                Entered::Open(Frame::Case(member))
            }
            Shown::Domain(ParameterDomain::Union(cases)) => {
                children.extend(
                    cases
                        .iter()
                        .map(|(member, domains)| Shown::Case(member, domains)),
                );
                Entered::Open(Frame::Union)
            }
            Shown::Domain(domain) => Entered::Done(Some(Copied::Domain(match domain {
                ParameterDomain::Boolean => ParameterDomain::Boolean,
                ParameterDomain::Integers(interval) => ParameterDomain::Integers(
                    interval
                        .as_ref()
                        .map(|interval| interval.checked_copy(self.bounds, self.storage))
                        .transpose()?,
                ),
                ParameterDomain::Values(values) => {
                    let mut copied = Vec::new();
                    copied.try_reserve_exact(values.len()).map_err(|_| {
                        Stop::Physical(filament_exact::PhysicalStop::Allocation {
                            requested_bytes: values
                                .len()
                                .saturating_mul(core::mem::size_of::<filament_exact::Value>()),
                        })
                    })?;
                    for value in values {
                        copied.push(value.checked_copy(self.bounds, self.storage)?);
                    }
                    ParameterDomain::Values(copied)
                }
                ParameterDomain::Unbounded => ParameterDomain::Unbounded,
                ParameterDomain::Unsupported(reason) => ParameterDomain::Unsupported(*reason),
                ParameterDomain::Union(_) => unreachable!("unions open a fold frame"),
            }))),
        })
    }

    #[implements("FR-356-AC-14")]
    fn exit(&mut self, frame: Frame, children: &mut [Self::Out]) -> Result<Self::Out, Stop> {
        Ok(Some(match frame {
            Frame::Case(member) => Copied::Case(
                member,
                children
                    .iter_mut()
                    .map(|child| match child.take() {
                        Some(Copied::Domain(domain)) => domain,
                        _ => unreachable!("a case folds only domain children"),
                    })
                    .collect(),
            ),
            Frame::Union => Copied::Domain(ParameterDomain::Union(
                children
                    .iter_mut()
                    .map(|child| match child.take() {
                        Some(Copied::Case(member, domains)) => (member, domains),
                        _ => unreachable!("a union folds only case children"),
                    })
                    .collect(),
            )),
        }))
    }
}

impl ParameterDomain {
    /// A copy of the domain under the caller's bounds and storage, on a heap
    /// fold of any depth.
    ///
    /// # Errors
    /// The kernel stop of a copied interval or value, or of the cancel.
    #[implements("FR-356-AC-14")]
    pub fn checked_copy(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        let mut copier = Copier {
            bounds,
            storage,
            shown: PhantomData,
        };
        match fold(&mut copier, Shown::Domain(self))? {
            Some(Copied::Domain(domain)) => Ok(domain),
            _ => unreachable!("the root of a domain fold is a domain"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{IntegerInterval, PathSegment, Value};
    use ix_trace_rs::trace;

    #[derive(Debug)]
    #[expect(
        dead_code,
        reason = "prior-derived oracle payloads are observed through Debug"
    )]
    enum Derived<'a> {
        Boolean,
        Integers(&'a Option<IntegerInterval>),
        Values(&'a Vec<Value>),
        Union(Vec<(&'a UnionMember, Vec<Self>)>),
        Unbounded,
        Unsupported(super::super::UnsupportedDomain),
    }

    fn mirrored(value: &ParameterDomain) -> Derived<'_> {
        match value {
            ParameterDomain::Boolean => Derived::Boolean,
            ParameterDomain::Integers(interval) => Derived::Integers(interval),
            ParameterDomain::Values(values) => Derived::Values(values),
            ParameterDomain::Union(cases) => Derived::Union(
                cases
                    .iter()
                    .map(|(member, children)| {
                        (member, children.iter().map(mirrored).collect())
                    })
                    .collect(),
            ),
            ParameterDomain::Unbounded => Derived::Unbounded,
            ParameterDomain::Unsupported(reason) => Derived::Unsupported(*reason),
        }
    }

    fn member() -> UnionMember {
        UnionMember::construct(
            crate::test_support::fixture_key(
                "test/domain",
                vec![PathSegment::Text("choice".into())],
                0,
            ),
            "case".to_owned(),
            crate::test_support::fixture_bounds(),
            crate::test_support::fixture_storage(),
        )
        .expect("nonempty case name")
    }

    #[trace("FR-356-AC-14")]
    #[test]
    fn publicly_nested_domains_keep_clone_and_six_derived_debug_forms() {
        for depth in 0..10 {
            let mut domain = ParameterDomain::Union(vec![(
                member(),
                vec![
                    ParameterDomain::Boolean,
                    ParameterDomain::Integers(None),
                    ParameterDomain::Integers(Some(
                        IntegerInterval::construct(
                            0_i64.into(),
                            15_i64.into(),
                            crate::test_support::fixture_bounds(),
                            crate::test_support::fixture_storage(),
                        )
                        .expect("nonempty interval"),
                    )),
                    ParameterDomain::Values(vec![
                        Value::Boolean(true),
                        Value::Integer(255_i64.into()),
                    ]),
                    ParameterDomain::Unbounded,
                    ParameterDomain::Unsupported(super::super::UnsupportedDomain::ParameterType),
                ],
            )]);
            for _ in 0..depth {
                domain = ParameterDomain::Union(vec![(
                    member(),
                    vec![ParameterDomain::Boolean, domain],
                )]);
            }
            let copy = domain
                .checked_copy(
                    crate::test_support::fixture_bounds(),
                    crate::test_support::fixture_storage(),
                )
                .expect("the fixture domain copies");
            let expected = mirrored(&domain);
            for actual in [&domain, &copy] {
                assert_eq!(format!("{actual:?}"), format!("{expected:?}"));
                assert_eq!(format!("{actual:#?}"), format!("{expected:#?}"));
                assert_eq!(format!("{actual:x?}"), format!("{expected:x?}"));
                assert_eq!(format!("{actual:X?}"), format!("{expected:X?}"));
                assert_eq!(format!("{actual:#x?}"), format!("{expected:#x?}"));
                assert_eq!(format!("{actual:#X?}"), format!("{expected:#X?}"));
            }
        }
    }

    struct Count(usize);
    impl fmt::Write for Count {
        fn write_str(&mut self, value: &str) -> fmt::Result {
            if value == "Union" {
                self.0 += 1;
            }
            Ok(())
        }
    }

    fn leaf(mut domain: &ParameterDomain) -> (usize, &ParameterDomain) {
        let mut depth = 0;
        while let ParameterDomain::Union(cases) = domain {
            assert_eq!(cases.len(), 1);
            assert_eq!(cases[0].1.len(), 1);
            domain = &cases[0].1[0];
            depth += 1;
        }
        (depth, domain)
    }

    #[trace("FR-356-AC-14")]
    #[test]
    fn publicly_nested_domains_clone_format_and_release_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let member = member();
                let mut domain = ParameterDomain::Boolean;
                for _ in 0..100_000 {
                    domain = ParameterDomain::Union(vec![(member.clone(), vec![domain])]);
                }
                let mut copied = domain
                    .checked_copy(
                        crate::test_support::fixture_bounds(),
                        crate::test_support::fixture_storage(),
                    )
                    .expect("the deep domain copies");
                assert_eq!(leaf(&domain).0, 100_000);
                assert_eq!(leaf(&copied).0, 100_000);
                let mut last = &mut copied;
                while let ParameterDomain::Union(cases) = last {
                    last = &mut cases[0].1[0];
                }
                *last = ParameterDomain::Unbounded;
                assert!(matches!(leaf(&domain).1, ParameterDomain::Boolean));
                assert!(matches!(leaf(&copied).1, ParameterDomain::Unbounded));
                let mut count = Count(0);
                fmt::write(&mut count, format_args!("{copied:?}")).expect("native debug writes");
                assert_eq!(count.0, 100_000);
            })
            .expect("small-stack worker starts")
            .join()
            .expect("native public assembly operations and normal cleanup finish");
    }
}
