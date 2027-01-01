---
id: FR-757
title: "Lower a TL-supported temporal clause to a TL formula and cross-evaluate it with the TL evaluator"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-004
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-527
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-045
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-095
    type: depends_on
---
# FR-757: Lower a TL-supported temporal clause to a TL formula and cross-evaluate it with the TL evaluator

## Description

For a temporal clause that FR-527 classifies as supported under a versioned
TL correspondence, FSL SHALL lower the clause's checked formula to the
correspondence's `tl-syntax` formula edition. Ordinary supported discrete FSL
evaluation uses TL production across its execution domain, whether or not the
caller requests a lowering record. FR-527's classification is the narrower
public correspondence admission: an `Unsupported` disposition withholds that
correspondence formula and record; it does not assert that TL cannot execute
the clause through ordinary evaluation. Ordinary producer requests SHALL NOT
run native `TemporalTrace` as a second evaluator. FSL SHALL run the native
reading for differential comparison only when a `tl_lowering.cross_evaluate`
request or a qualification procedure explicitly requests that comparison. The
differential path uses the same authenticated semantic inputs and SHALL report
any verdict mismatch as a fault. Separately, `TemporalTrace` SHALL remain
required for independent proof checking and replay; those checker/replay uses
do not make it a second evaluator in ordinary production.
Neither a TL classification nor a TL verdict certifies the native result or
replaces the independent checker/replay path. The `tl_lowering` request in
FR-931 is an optional formula/classification record and differential interface;
it does not enable the TL production route.
The FSL/TL producer and qualification route for `mltl.infinite-trace/v1` is
distinct from Contract IR FR-350's projection bridge. FR-350's lasso
projection remains pending the versioned TL lasso-request input and strict
reader prerequisite; formula production or direct FSL/TL qualification does
not imply that the bridge can currently issue a lasso projection record.

## Inputs

A checked temporal clause. Public correspondence admission additionally
requires its FR-527 classification with authenticated selection. Differential
cross-evaluation takes a finite trace for finite correspondences or an exact
lasso trace for `mltl.infinite-trace/v1`.

## Outputs

The typed, owner-admitted `tl-syntax` formula passed to the TL evaluator, its
correspondence identity (for example `mltl.closed-trace/v1`) and its atom
table mapping each TL atom to
the atom text of the clause's `holds` leaf (FR-931 "Atom text", printed from
the leaf's checked expression, never sliced from source); or the classification's own
unsupported disposition, unchanged.

## Behavior

- The lowering SHALL accept only a classification that FR-527 marked
  supported and whose selection belongs to the clause's package; any other
  input returns the classification's disposition and no formula.
- Each `holds(e)` leaf SHALL become one TL atom whose truth at a position is
  the native value of `e` there; operators and intervals SHALL map one to one
  under the correspondence's table, with no rewrite, profile substitution or
  bound change.
- A finite future-only correspondence SHALL emit the `tl-syntax.formula/v1`
  wire edition with `mltl.closed-trace/v1` or `mltl.online-prefix/v1`, as
  selected by surrounding closure.
- A finite bounded-past-only correspondence SHALL emit the
  `tl-syntax.formula/v2` wire edition with
  `mltl.origin-complete-history/v1`.
- The closed-past-only infinite-trace correspondence SHALL emit
  `tl-syntax.formula-unbounded/v1` and use `mltl.infinite-trace/v1`.
- Public infinite-trace correspondence admission SHALL require at least one
  temporal operator, only closed-interval FR-092 past operators, and no
  reachable future operator. Its differential input SHALL preserve the exact
  lasso prefix and loop.
- Formula-v1, Formula-v2 and formula-unbounded/v1 identify wire editions; each
  `mltl.*` identifier names its semantic profile. The correspondence profile
  does not change the wire edition or authorize a second FSL lowering route.
- When cross-evaluation is requested, it SHALL evaluate the lowered formula
  with `tl-mltl` over the checked clause's atom valuation and compare its
  verdict with the independent native `TemporalTrace` verdict at every
  activation position. The native and TL evaluators SHALL retain independent
  evaluation and automaton/monitor construction. The native checker SHALL
  reconstruct its atom-to-predicate mapping from authenticated source and
  observations and SHALL NOT consume the TL producer's atom table. The
  comparison may share only authenticated checked semantic inputs. A
  disagreement SHALL be a `correspondence-loss` fault naming the clause,
  position and both verdicts. The TL result SHALL NOT be used as evidence that
  the native checker agrees with itself.
- Within one explicit comparison, identical observed atom tables SHALL reuse
  their column mapping. A prepared TL plan SHALL be reused only for the same
  profile, registry and trace extent. Each trace SHALL have its own evaluation
  state and work and storage bounds.
- The FSL-to-TL execution adapter SHALL prepare once from the authenticated
  package, clause occurrence, subject, profile, surrounding closure, clock and
  explicit slot-equivalence mapping. It SHALL feed each requested position
  through a typed read boundary equivalent to
  `read(instance, position, atom) -> Result<Cell, HostStop>`. `Cell` SHALL be
  `Known(true)` or `Known(false)`, or a keyed `Missing` or `Conflicting` value
  where the admitted correspondence defines those cells; the key retains the
  authenticated instance, position and atom. The adapter SHALL not infer slot
  identity from equal labels or reuse an unauthenticated atom map.
- At preparation, the FSL host SHALL supply the declared structural,
  value-size and search bounds, any request deadline and the cancellation
  signal.
- The TL adapter SHALL enforce the supplied bounds and observe the request's
  deadline and cancellation signal.
- The adapter SHALL expose batch, incremental and property evaluation through
  the same prepared boundary.
- The diagnostic adapter SHALL bound the retained carry by the trace and
  formula reach and by the request's builder byte limit. If the carry cannot
  fit that byte limit, the adapter SHALL report a capacity refusal.
- A `HostStop` SHALL preserve the observed stop's type, cause and payload and
  name one category: `undefined`, `insufficient`, `unavailable`, `refusal`,
  `family-incomplete` or `interruption`.
- A stopped operation SHALL leave no partial commit.
- The Contract IR bridge SHALL consume this lowering instead of deriving its
  own.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-757-AC-1 | `always [0, 3] holds(c.value <= 2)` under the event-position false-extension profile lowers to the TL formula `G[0,3] p0` with `p0` naming the `holds` leaf, under `mltl.closed-trace/v1`. | Test (TC-2107) |
| FR-757-AC-2 | On a fixed corpus of finite traces, the native and `tl-mltl` verdicts agree at every activation position; a deliberately mis-mapped atom yields a `correspondence-loss` fault naming the clause and position. | Test (TC-2107) |
| FR-757-AC-3 | A clause that checks and that FR-527 classifies unsupported returns that disposition and no formula: `always [0 ms, 3 ms] holds(c.versionNumber <= 2)` over the ConfigVersion model timed by `time Config dense unit ms` (FR-233-AC-5), under `filament.temporal.timed/v1` with no `clock` member, so bound `model-time`, lowers to no formula and reports the `unsupported` disposition; the timed profile never lowers to a TL target (FSpec FR-250-AC-7). | Test (TC-2107) |
| FR-757-AC-4 | A two-position carry for a prepared one-slot plan opens with a sufficient request builder byte limit. A request builder byte limit too small for the carry returns a capacity refusal identifying that setting. | Test (TC-2107) |

## Dependencies

- FR-527 and FR-045 (classification); FSpec FR-095 (TL correspondence).
- FR-931 (the `tl_lowering` request member, correspondence selection and
  `fsl-analyze` adapter exposed by `fsl-command`); FR-932 (the independent
  `tl-mltl` differential).
