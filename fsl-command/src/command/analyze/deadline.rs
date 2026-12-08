// SPDX-License-Identifier: AGPL-3.0-or-later
//! The command's one deadline timer. Every run that bounds work by a request
//! deadline arms it here.

use std::sync::mpsc::{channel, RecvTimeoutError};
use std::time::Duration;

use filament_exact::{Cancel, CancelCause};
use ix_trace_rs::implements;

/// Run `work`, cancelling `cancel` with [`CancelCause::Deadline`] once
/// `remaining` elapses; `None` arms no timer. A zero `remaining` has passed
/// before `work` starts (FR-287).
#[implements("FR-620-AC-6")]
pub(in crate::command) fn with_deadline<T>(
    cancel: &Cancel,
    remaining: Option<Duration>,
    work: impl FnOnce() -> T,
) -> T {
    match remaining {
        None => work(),
        Some(wait) if wait.is_zero() => {
            cancel.cancel(CancelCause::Deadline);
            work()
        }
        Some(wait) => std::thread::scope(|scope| {
            let (done, finished) = channel::<()>();
            let timer = cancel.clone();
            scope.spawn(move || {
                if let Err(RecvTimeoutError::Timeout) = finished.recv_timeout(wait) {
                    timer.cancel(CancelCause::Deadline);
                }
            });
            let value = work();
            // The timer thread ends on this message or on its timeout; a
            // closed channel also ends it.
            let _ = done.send(());
            value
        }),
    }
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};
    use std::time::{Duration, Instant};

    use filament_exact::{Cancel, CancelCause};
    use ix_trace_rs::trace;
    use syn::visit::{self, Visit};

    use super::with_deadline;

    #[test]
    #[trace("FR-620-AC-6")]
    fn only_a_reached_deadline_cancels_the_handle() {
        for unreached in [None, Some(Duration::from_secs(3600))] {
            let cancel = Cancel::new();
            assert_eq!(with_deadline(&cancel, unreached, || cancel.cause()), None);
            assert_eq!(cancel.cause(), None);
        }
        let cancel = Cancel::new();
        assert_eq!(
            with_deadline(&cancel, Some(Duration::ZERO), || cancel.cause()),
            Some(CancelCause::Deadline)
        );
        let cancel = Cancel::new();
        let seen = with_deadline(&cancel, Some(Duration::from_millis(1)), || {
            let give_up = Instant::now() + Duration::from_secs(30);
            while cancel.cause().is_none() && Instant::now() < give_up {
                std::thread::yield_now();
            }
            cancel.cause()
        });
        assert_eq!(seen, Some(CancelCause::Deadline));
    }

    /// What one function body does that makes it a deadline timer.
    #[derive(Default)]
    struct Body {
        names_deadline: bool,
        cancels: bool,
        waits: bool,
    }

    /// The functions of one source file that are deadline timers: each names
    /// `CancelCause::Deadline`, calls `.cancel(..)` and waits on a clock, in
    /// its own body or its closures. `#[cfg(test)]` and `#[test]` items are
    /// not read.
    ///
    /// Not seen: a cause that reaches the body from outside it (a parameter, a
    /// field, a constant or an imported bare `Deadline`), a timer split over
    /// two functions, and code written inside a macro's arguments. A file
    /// reached by a `#[cfg(test)] mod name;` declaration is read as any other.
    #[derive(Default)]
    struct Timers {
        body: Body,
        found: Vec<String>,
    }

    impl Timers {
        fn in_source(source: &str) -> Vec<String> {
            let mut timers = Self::default();
            timers.visit_file(&syn::parse_file(source).unwrap());
            timers.found
        }

        fn function(&mut self, name: &syn::Ident, walk: impl FnOnce(&mut Self)) {
            let outer = std::mem::take(&mut self.body);
            walk(self);
            let body = std::mem::replace(&mut self.body, outer);
            if body.names_deadline && body.cancels && body.waits {
                self.found.push(name.to_string());
            }
        }
    }

    fn is_test_only(attributes: &[syn::Attribute]) -> bool {
        attributes.iter().any(|attribute| {
            attribute.path().is_ident("test")
                || (attribute.path().is_ident("cfg")
                    && attribute
                        .parse_args::<syn::Ident>()
                        .is_ok_and(|predicate| predicate == "test"))
        })
    }

    impl<'ast> Visit<'ast> for Timers {
        fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
            if !is_test_only(&item.attrs) {
                visit::visit_item_mod(self, item);
            }
        }

        fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
            if !is_test_only(&item.attrs) {
                visit::visit_item_impl(self, item);
            }
        }

        fn visit_item_fn(&mut self, item: &'ast syn::ItemFn) {
            if !is_test_only(&item.attrs) {
                self.function(&item.sig.ident, |timers| {
                    visit::visit_item_fn(timers, item);
                });
            }
        }

        fn visit_impl_item_fn(&mut self, item: &'ast syn::ImplItemFn) {
            if !is_test_only(&item.attrs) {
                self.function(&item.sig.ident, |timers| {
                    visit::visit_impl_item_fn(timers, item);
                });
            }
        }

        fn visit_trait_item_fn(&mut self, item: &'ast syn::TraitItemFn) {
            if !is_test_only(&item.attrs) {
                self.function(&item.sig.ident, |timers| {
                    visit::visit_trait_item_fn(timers, item);
                });
            }
        }

        fn visit_expr_path(&mut self, expression: &'ast syn::ExprPath) {
            let mut segments = expression.path.segments.iter().rev();
            if segments.next().is_some_and(|last| last.ident == "Deadline")
                && segments.next().is_some_and(|of| of.ident == "CancelCause")
            {
                self.body.names_deadline = true;
            }
            visit::visit_expr_path(self, expression);
        }

        fn visit_expr_method_call(&mut self, call: &'ast syn::ExprMethodCall) {
            self.body.cancels |= call.method == "cancel";
            self.body.waits |= ["recv_timeout", "recv_deadline", "wait_timeout"]
                .iter()
                .any(|wait| call.method == wait);
            visit::visit_expr_method_call(self, call);
        }

        fn visit_expr_call(&mut self, call: &'ast syn::ExprCall) {
            if let syn::Expr::Path(function) = &*call.func {
                self.body.waits |= function.path.segments.last().is_some_and(|last| {
                    ["sleep", "sleep_until", "park_timeout"]
                        .iter()
                        .any(|wait| last.ident == wait)
                });
            }
            visit::visit_expr_call(self, call);
        }
    }

    fn crate_timers(directory: &Path, found: &mut Vec<(PathBuf, String)>) {
        for entry in std::fs::read_dir(directory).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                crate_timers(&path, found);
            } else if path.extension().is_some_and(|extension| extension == "rs") {
                let source = std::fs::read_to_string(&path).unwrap();
                for function in Timers::in_source(&source) {
                    found.push((path.clone(), function));
                }
            }
        }
    }

    #[test]
    fn the_command_has_one_deadline_timer() {
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
        let mut found = Vec::new();
        crate_timers(&source, &mut found);
        let timer = source.join("command/analyze/deadline.rs");
        assert_eq!(found, [(timer, "with_deadline".to_owned())]);
    }

    #[test]
    fn the_guard_finds_a_cause_split_over_lines_or_bound_in_the_body() {
        let split = "fn split(c: &Cancel, r: Receiver<()>) {
            let _ = r.recv_timeout(WAIT);
            c.cancel(
                filament_exact::CancelCause::
                    Deadline,
            );
        }";
        assert_eq!(Timers::in_source(split), ["split"]);
        let bound = "impl T { fn bound(c: Cancel) {
            let cause = CancelCause::Deadline;
            spawn(move || { std::thread::sleep(WAIT); c.cancel(cause) });
        } }";
        assert_eq!(Timers::in_source(bound), ["bound"]);
    }

    #[test]
    fn the_guard_reads_each_production_function_by_itself() {
        let none = "
            fn stops(c: &Cancel) { c.cancel(CancelCause::Deadline) }
            fn pauses() { std::thread::sleep(WAIT) }
            fn forwards(c: &Cancel, r: Receiver<()>, cause: CancelCause) {
                let _ = r.recv_timeout(WAIT);
                c.cancel(cause)
            }
            #[test]
            fn a_test(c: &Cancel) { sleep(WAIT); c.cancel(CancelCause::Deadline) }
            #[cfg(test)]
            mod tests {
                fn helper(c: &Cancel) { sleep(WAIT); c.cancel(CancelCause::Deadline) }
            }
        ";
        assert_eq!(Timers::in_source(none), Vec::<String>::new());
    }
}
