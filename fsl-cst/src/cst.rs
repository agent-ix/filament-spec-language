// SPDX-License-Identifier: AGPL-3.0-or-later
//! The lossless complete-V1 concrete syntax tree: the recovering node/token
//! tree and incremental whitespace-only editing. The definition/model
//! selection values the parser recovers are `fsl_foundation::selection`'s.
use fsl_foundation::{SignificantContent, Source, Span};
use ix_trace_rs::implements;

/// Public lossless leaf classification; token spellings remain exact bytes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TokenClass {
    /// Significant grammar token.
    Token,
    /// Exact whitespace bytes omitted by the generated lexer.
    Whitespace,
    /// Exact line-comment bytes.
    Comment,
    /// Invalid bytes retained in a recovering CST.
    Invalid,
}

/// Public lexical kind retained for every lossless leaf.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TokenKind {
    /// Reserved word, delimiter or operator.
    Grammar,
    /// User-defined ASCII identifier.
    Identifier,
    /// Unsigned decimal integer literal.
    Integer,
    /// JSON-compatible quoted text literal.
    Text,
    /// `0x` prefix of a bit-exact float literal.
    HexPrefix,
    /// One lowercase hexadecimal digit.
    HexDigit,
    /// Whitespace trivia.
    Whitespace,
    /// Line-comment trivia.
    Comment,
    /// Lexically invalid retained bytes.
    Invalid,
}

// A production with real, non-obvious grammar shape may carry an explicit
// `#[doc = "..."]` immediately before its name in the `productions!` call
// below; this TT-muncher gives that production's hand-written doc instead of
// the mechanical one. A production with no such override gets the mechanical
// "The `Name` production ..." doc, which is deliberately fine for the many
// self-evident productions (e.g. `EnumDeclaration`, `Field`). See
// `grammar.rs` for every production's actual rule.
macro_rules! productions {
    ($($input:tt)*) => {
        productions_impl! { @collect [] [] $($input)* }
    };
}

macro_rules! productions_impl {
    (@collect [$($variants:tt)*] [$($idents:tt)*]) => {
        /// Every named grammar production represented by the complete-V1 parser.
        #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
        pub enum Production {
            $($variants)*
        }

        impl Production {
            /// Closed production inventory used by grammar/corpus coverage gates.
            pub const fn all() -> &'static [Self] {
                &[$($idents)*]
            }
        }
    };
    (@collect [$($variants:tt)*] [$($idents:tt)*] #[doc = $doc:literal] $production:ident, $($rest:tt)*) => {
        productions_impl! {
            @collect
            [$($variants)* #[doc = $doc] $production,]
            [$($idents)* Self::$production,]
            $($rest)*
        }
    };
    (@collect [$($variants:tt)*] [$($idents:tt)*] #[doc = $doc:literal] $production:ident) => {
        productions_impl! {
            @collect
            [$($variants)* #[doc = $doc] $production,]
            [$($idents)* Self::$production,]
        }
    };
    (@collect [$($variants:tt)*] [$($idents:tt)*] $production:ident, $($rest:tt)*) => {
        productions_impl! {
            @collect
            [$($variants)* #[doc = concat!(
                "The `", stringify!($production), "` production of the complete-V1 grammar."
            )] $production,]
            [$($idents)* Self::$production,]
            $($rest)*
        }
    };
    (@collect [$($variants:tt)*] [$($idents:tt)*] $production:ident) => {
        productions_impl! {
            @collect
            [$($variants)* #[doc = concat!(
                "The `", stringify!($production), "` production of the complete-V1 grammar."
            )] $production,]
            [$($idents)* Self::$production,]
        }
    };
}

productions! {
    CompleteUnit, ModelUnit, DomainDeclaration, DomainObject, DomainRecordDeclaration, DomainField,
    DomainRelationship, DomainMultiplicity, DomainPopulation, DomainOperation,
    DomainContract, DomainInvariant, MapDeclaration, EventDeclaration,
    MachineDeclaration, TransitionDeclaration, ProcessDeclaration, StepDeclaration,
    StoreDeclaration, NamespaceDeclaration, InterfaceDeclaration, PartDeclaration,
    PortDeclaration, ConnectionDeclaration, AllocationDeclaration,
    Header, Profile, ImportDeclaration, Model, Declaration,
    TypeReference, QualifiedName, ModelName, TypeName, OperationName, ParameterType,
    RoundingMode, TextProfile,
    DimensionDeclaration, DimensionTerm, UnitExpression,
    #[doc = "`dimension <qualified-name> ~ <qualified-name> by <ratio-term> = <ratio-term> ;`: a dimension equivalence (FSpec FR-142 \"Dimension equivalence\")."]
    DimensionEquivalence,
    #[doc = "`(<uint> | <exact-number>) <qualified-name>`: one side of a dimension equivalence's `by` clause."]
    RatioTerm,
    UnitDeclaration, EnumDeclaration,
    EnumMember, RecordDeclaration, Field, TupleDeclaration, UnionDeclaration, UnionMember, AliasDeclaration,
    FunctionDeclaration, Predicate, Parameter, OperationParameter, StateClause, OperationBody, PopulationBound,
    #[doc = "`[abstract] object <identifier> [extends <type-name>, ...] [identity ( <identifier>, ... )] { <object-member>* }`: a source-declared object type (FR-569)."]
    ObjectDeclaration,
    #[doc = "`[symmetric] population <identifier> ;`: a closed population of an object declaration's own type."]
    ObjectPopulation,
    #[doc = "`operation <identifier> ( <parameter>, ... ) [: <type-reference>] [redefines <identifier> :: <member-name>] <frame-clause>* ;`: an operation of an object declaration."]
    ObjectOperation,
    #[doc = "`modifies <field-target>, ...`, `creates <identifier>, ...` or `deletes <delete-target>, ...`: one frame clause of an operation."]
    FrameClause,
    #[doc = "`self . <identifier>` or `<identifier> [. <identifier>]`: one `modifies` entry."]
    FieldTarget,
    #[doc = "`self` or `<identifier>`: one `deletes` entry."]
    DeleteTarget,
    #[doc = "`<identifier> [:: <member-name>]`: a population name, a source population or a model population."]
    PopulationName,
    Block, Expression,
    Implication, Disjunction, Conjunction, Comparison, Sum, Product, Unary,
    Postfix, Primary, CaseExpression, CaseArm, CaseBinder,
    ScrutineeExpression, ScrutineeImplication, ScrutineeDisjunction,
    ScrutineeConjunction, ScrutineeComparison, ScrutineeSum, ScrutineeProduct,
    ScrutineeUnary, ScrutineePostfix, ScrutineePrimary, ExactNumber, FloatValue,
    #[doc = "`0x` followed by exactly 8 hexadecimal digits: the bit-exact `float32` literal payload in `float32(bits: <Hex32>)`."]
    Hex32,
    #[doc = "`0x` followed by exactly 16 hexadecimal digits: the bit-exact `float64` literal payload in `float64(bits: <Hex64>)`."]
    Hex64,
    HexDigit,
    EnumValue, CollectionValue, MapValue, MapEntry, RecordValue, FieldValue, TupleValue, ReferenceLiteral,
    CollectionCall,
    #[doc = "`(count | exists | all) ( <population-binder> )`, `(sum | only) ( <population-binder> : <expression> )` or `seq ( <identifier> in <expression> .. <expression> : <expression> )`: a population-valued form of a refinement row (FR-139)."]
    PopulationCall,
    #[doc = "`<identifier> in <model-name> [where <expression>]`: the binder of a population-valued form (FR-139)."]
    PopulationBinder,
    SignedInteger, TemporalClause,
    #[doc = "`on origin` or `on each ( <parameter> ) [when ( <expression> )]`: which events start a `temporal` clause."]
    Activation,
    #[doc = "`capture <parameter> = <expression> ;`: binds a named value inside a `temporal` clause body."]
    Capture,
    #[doc = "`fair [weak | strong] [whole | each] <qualified-name> ;`: a fairness constraint over one model operation, before a `temporal` clause's captures."]
    Fairness,
    Interval,
    #[doc = "`[ <uint> , <uint> ]`: inclusive channel delivery count bounds (FR-509)."]
    DeliveryInterval,
    #[doc = "`( [ | ( ) <quantity-literal> , <quantity-literal> ( ] | ) )`: a temporal operator's timed interval, each end closed or open (FR-393)."]
    TimedInterval,
    #[doc = "`time <identifier> [:: <member-name>] (dense | tick <qualified-name> period <quantity-literal>) unit <qualified-name> ;`: a model's time source (FR-393)."]
    TimeDeclaration,
    #[doc = "`time invariant <identifier> when <block> { <clock-bound | quantified-clock-bound> (and ...)* }`: a time invariant (FR-393)."]
    TimeInvariant,
    #[doc = "`<postfix> (< | <=) <quantity-literal>`: one upper bound on a clock (FR-393)."]
    ClockBound,
    #[doc = "`forall|exists ( <identifier> in <expression> : <postfix> (< | <=) <quantity-literal> )`: one quantified invariant bound (FR-393)."]
    QuantifiedClockBound,
    #[doc = "`urgent <identifier> (when <block> | <qualified-name>) ;`: an urgency declaration (FR-393)."]
    UrgentDeclaration,
    #[doc = "`taskset <identifier> { <task>* }`: a task set for one preemptive uniprocessor (FSpec FR-419)."]
    TasksetDeclaration,
    #[doc = "`task <identifier> (periodic | sporadic) <signed-quantity> deadline <signed-quantity> [bcet <signed-quantity>] wcet <signed-quantity> [priority <uint>] [jitter <signed-quantity>] [blocking <signed-quantity>] (lo [wcet_hi <signed-quantity>] | hi wcet_hi <signed-quantity>) ;`: one task of a task set."]
    Task,
    #[doc = "`[-] <quantity-literal>`: a time value a task states, whose sign S3 checks."]
    SignedQuantity,
    #[doc = "`schedulable <identifier> on <identifier> under <policy> ;`: a schedulability claim over a task set."]
    SchedulableDeclaration,
    #[doc = "`response <identifier> on <identifier> . <identifier> <= <quantity-literal> under fixed_priority ;`: a response-time claim over one task of a task set."]
    ResponseDeclaration,
    #[doc = "`release <identifier> . <identifier> on <qualified-name> ;`: each step of an operation releases one job of a task of a task set (FSpec FR-419)."]
    ReleaseDeclaration,
    #[doc = "`mode <identifier> hi on <qualified-name> ;`: a step of an operation switches the task product of a task set to `HI` mode (FSpec FR-419 \"Criticality mode\")."]
    ModeSwitchDeclaration,
    TemporalExpression, TemporalImplication, TemporalDisjunction,
    TemporalConjunction, TemporalRelation, TemporalUnary, TemporalPrimary,
    AggregateAtom, AggregateTerm, AggregateKind, PastWindow,
    #[doc = "`terminal <identifier> using <identifier> on <identifier> (when <block> | any) ;`: a model's intended terminal states."]
    TerminalDeclaration,
    #[doc = "`random <qualified-name> ( <identifier> ) ~ { <weighted-value>, ... } ;`: a distribution on an operation parameter."]
    RandomDeclaration,
    #[doc = "`<expression> : <exact-value>`: one value of a random parameter's distribution and its weight."]
    WeightedValue,
    #[doc = "`reward <identifier> on <qualified-name> = <expression> ;`: a named reward on an operation."]
    RewardDeclaration,
    #[doc = "`delay <qualified-name> ~ <delay-distribution> ;`: a delay distribution on an operation of a `time dense` model."]
    DelayDeclaration,
    #[doc = "`uniform [[<quantity-literal>, <quantity-literal>]]`, `exponential (<exact-value>)` or `discrete { <weighted-delay>, ... }`: the families a delay is drawn from."]
    DelayDistribution,
    #[doc = "`<quantity-literal> : <exact-value>`: one delay of a discrete distribution and its weight."]
    WeightedDelay,
    #[doc = "`workload <identifier> on <identifier> { <workload-weight>+ }`: a weight for each operation of a model."]
    WorkloadDeclaration,
    #[doc = "`weight <qualified-name> = <exact-value> ;`: one operation's weight in a workload."]
    WorkloadWeight,
    #[doc = "`probabilistic <identifier> using <identifier> on <identifier> [over (<parameter>)] <scheduler-clause> <activation> [<confidence>] { <probabilistic-form> }`: a statistical claim over a model."]
    ProbabilisticClause,
    #[doc = "`under <identifier>` or `under every scheduler <fairness-item>*`: the scheduler a probabilistic claim holds under."]
    SchedulerClause,
    #[doc = "`fair (weak | strong) [each] <qualified-name>`: one fairness item of `under every scheduler`."]
    FairnessItem,
    #[doc = "`with <confidence-item>, ...`: a probabilistic claim's confidence parameters."]
    Confidence,
    #[doc = "`(alpha | beta | indifference) <exact-value>`: one confidence parameter."]
    ConfidenceItem,
    #[doc = "`probability`, `quantile`, `mean of`, `long_run_fraction` or `expected`: the body of a probabilistic claim."]
    ProbabilisticForm,
    #[doc = "A temporal formula, or a measure compared with a threshold: a `probability` claim's event."]
    Event,
    #[doc = "`accumulate`, `steps` or `elapsed` from a predicate until a predicate within a horizon, or a fraction."]
    Measure,
    #[doc = "`fraction holds ( <expression> ) over [0, <horizon>] [<weighting>]`."]
    Fraction,
    #[doc = "`weighted by <identifier>`: weights a fraction or a long-run fraction."]
    Weighting,
    #[doc = "An unsigned integer or a quantity literal: a measure's window."]
    Horizon,
    #[doc = "An unsigned integer, a decimal literal or an exact number."]
    ExactValue,
    #[doc = "`<exact-value> <qualified-name>`: a magnitude and its unit."]
    QuantityLiteral,
    #[doc = "`possible`, `always possible` or `unique path` followed by a name, `using`, `over ( <parameter> )` and the form's predicates: a claim about a model's state graph."]
    StateGraphClaim,
    #[doc = "`{ <fairness>* <predicate> }`: the braced predicate of a `possible` or `always possible` claim, whose fairness constraints the checker refuses."]
    StateGraphBody,
    #[doc = "A state-graph claim predicate: an expression, which may carry leading or joining temporal operators for the checker to refuse at their spans."]
    StateGraphPredicate,
    StateGraphImplication, StateGraphDisjunction, StateGraphConjunction,
    StateGraphRelation, StateGraphUnary,
    ProtocolClause, Role, RoleLifetime, Relationship, Channel, Ordering, DeliveryPolicy,
    Capacity, OverflowPolicy, ProtocolRequirement, NodeReference, Compensation,
    #[doc = "`terminal when <block>;` or `terminal any;`: a protocol clause's intended terminal states."]
    ProtocolTerminal,
    #[doc = "`scheduling adversarial;`: a protocol clause's opt-out of derived scheduler fairness."]
    ProtocolScheduling,
    #[doc = "`memory ( sc | tso | ra )`: a `parallel` control's default memory model, between its name and `{`."]
    MemoryClause,
    #[doc = "`relaxed`, `acquire`, `release`, `acq_rel` or `seq_cst`: an `attempt` node's access ordering."]
    MemoryOrder,
    #[doc = "`acquire`, `release`, `acq_rel` or `seq_cst`: a `fence` control's ordering."]
    FenceOrder,
    #[doc = "`fence <identifier> ordering <fence-order> ;`: a memory fence control."]
    Fence,
    #[doc = "`refinement <identifier> using <identifier> abstract <identifier> [:: <member-name>] concrete <identifier> { <refinement-row>* }`: a refinement declaration and its population, object, step, history and fairness rows."]
    Refinement,
    #[doc = "`population <model-name> from <model-name> ;`: maps one abstract population from a concrete one."]
    PopulationRow,
    #[doc = "`object <type-name> from <type-name> { <field-row>* }`: maps one abstract object type from a concrete one."]
    ObjectRow,
    #[doc = "`<member-name> = <expression> ;`: defines one abstract field in an object row."]
    FieldRow,
    #[doc = "`history <type-name> . <member-name> : <type-reference> = <history-literal> { <history-update>* }`: adds an auxiliary field to a concrete object type."]
    HistoryRow,
    #[doc = "`on <operation-name> : <expression> ;`: one concrete operation's update of a history field."]
    HistoryUpdate,
    #[doc = "An integer, `true`, `false`, `none`, a string, an exact number or a qualified name: a history row's initial value."]
    HistoryLiteral,
    #[doc = "`(assume | ensure) fair (weak | strong) [each | whole] <operation-name> ;`: one member of a refinement's concrete or abstract fairness set."]
    FairnessRow,
    #[doc = "`step <step-source> -> <step-target> ;`: one explicit refinement row for a concrete step class."]
    StepRow,
    #[doc = "The concrete side of a step row: an operation, or a protocol node, template, channel, role, trigger or `memory` step kind."]
    StepSource,
    #[doc = "The abstract side of a step row: an abstract operation application, `node`, `stutter` or `any`."]
    StepTarget,
    #[doc = "`_` or an expression: one argument of a step target."]
    StepArgument,
    Control, Sequence,
    #[doc = "`visible ( <expression-list>? )`: attached to `choice` and `repeat` control blocks."]
    Visibility,
    Choice, Case, Parallel,
    #[doc = "`all`, `any`, `quorum ( <count> )`, or `predicate ( <identifier> )`: how a `parallel` block's branches converge."]
    JoinPolicy,
    Branch,
    Repetition, AwaitControl,
    #[doc = "`related by <identifier> ( <expression>, <expression> )`: attached to an event node to correlate it with another by a named relation."]
    Related,
    EventNode, Check, Commit, Finish,
    RelationClause, ExecutionBinding, HyperClause, TraceDomain,
    #[doc = "`behaviours [( [<parameter> {, <parameter>}] )]`: a `hyper` clause whose trace variables range over behaviours of model subjects."]
    BehavioursDomain,
    #[doc = "`(forall | exists) trace <identifier> [of <identifier> <fairness>*]`: one trace quantifier of a `hyper` clause."]
    Quantifier,
    #[doc = "`align skip { <qualified-name> {, <qualified-name>} }`: the operations whose steps a `hyper` clause skips when it aligns its traces."]
    AlignSkip,
    #[doc = "`match <block>`: the step labels a `hyper` clause's traces must agree on."]
    MatchBlock,
    #[doc = "`<identifier> . step . (op | receiver | <qualified-name> . <member>)`: one trace's step label, read in a `hyper` clause's `match` block."]
    StepLabel,
    #[doc = "`<postfix> @ <identifier>`: a model member read from the named trace of a `hyper` clause."]
    IndexedRead,
    HyperExpression, HyperImplication, HyperDisjunction, HyperConjunction,
    HyperComparison, HyperSum, HyperProduct, HyperUnary, HyperPostfix, HyperPrimary,
    HybridDeclaration,
    #[doc = "`initial { <initial-entry>+ }`: the optional first member of a `hybrid` declaration body; `initial` is a keyword only there."]
    HybridInitial,
    #[doc = "`mode <identifier> when <block> ;`: one initial entry of a `hybrid` declaration."]
    InitialEntry,
    HybridMode, Equation, SynthesisDeclaration,
    #[doc = "`<identifier> . steps . sum ( <identifier> => <expression> ) [+ [-] <numeric-literal>]`: the per-step sum of a plan synthesis objective, the only position that admits `=>`."]
    StepSumObjective,
    VerificationPlan, VerificationStep,
    #[doc = "`abstraction <identifier> using <identifier> { <binding>+ }`: a model-to-implementation abstraction relation."]
    AbstractionDeclaration,
    #[doc = "`type <type-name> to <string> [{ <field-binding>+ }] ;`: one object type's Rust type and fields."]
    ObjectBinding,
    #[doc = "`construct <string> ( <member>,+ )`: the Rust object constructor and its argument order."]
    BindingConstructor,
    #[doc = "`<member> to <string> ;`: one object field's Rust field."]
    FieldBinding,
    #[doc = "`get <string>`: a field observation through a Rust getter."]
    BindingGetter,
    #[doc = "`via <string> inverse <string>`: both directions of a field conversion."]
    BindingConversion,
    #[doc = "`population <model-name> to <string> ;`: one population's Rust collection."]
    PopulationBinding,
    #[doc = "`relationship <model-name> to <string> { source field <string>; target field <string>; ... }`: one relationship extent's Rust collection and endpoint fields."]
    RelationshipBinding,
    #[doc = "`source | target | source_position | target_position field <string> ;`: one relationship extent field selector."]
    RelationshipSelector,
    #[doc = "`operation <operation-name> to <string> receiver <string> ( <parameter-binding>,* ) ;`: one operation frame's Rust function."]
    FrameBinding,
    #[doc = "`<member> to <string>`: one operation parameter's Rust parameter."]
    ParameterBinding,
    #[doc = "`means <type-reference> [{ member to <string>; ... }]`: an FSL value type and its Rust member map."]
    ValueView,
    #[doc = "`member to <string> [means <nested-view>] ;`: one recursive value member mapping."]
    ValueViewMember,
    #[doc = "`result means <type-reference> ...`: an operation result's value view."]
    ResultView,
    #[doc = "`cases { <binding-outcome>+ }`: the Rust constructor paths for a result union."]
    BindingOutcomes,
    #[doc = "`<string> as <member> ;`: one Rust constructor and its model outcome."]
    BindingOutcome,
    #[doc = "`types ( <string>,+ )`: Rust type arguments in declaration order."]
    BindingTypeArguments,
    #[doc = "`effects ( <member>,* )`: the allowed model writes."]
    BindingEffects,
    #[doc = "`executor <string>`: the controlled executor for an asynchronous operation."]
    BindingExecutor,
    #[doc = "`guarantee <identifier> of <identifier> using <identifier> { <guarantee-initial> <guarantee-member>* }`: an implementation guarantee declaration (FSpec FR-490); `guarantee` is a keyword only as a declaration's first token."]
    GuaranteeDeclaration,
    #[doc = "`initial to <string> ;`: the Rust function whose result is an implementation initial state."]
    GuaranteeInitial,
    #[doc = "`progress <operation-name> (decreases <string> | bound <integer>) ;`: one operation's no-divergence premise."]
    GuaranteeProgress,
    #[doc = "`environment <identifier> by <string> (<fairness> | assumes <qualified-name> ;)`: one environment premise."]
    GuaranteeEnvironment,
    #[doc = "`induction <identifier> of <identifier> { <induction-member>* }`: an induction declaration naming a property and its base case, inductive step and well-founded order (FR-1064); `induction` is a keyword only as a declaration's first token."]
    InductionDeclaration,
    #[doc = "`(base | step | order) <identifier> ;`: one member of an induction declaration, naming the declaration that supplies it."]
    InductionMember,
    #[doc = "`compose <identifier> rule <composition-rule> { <component>{2,} <composition-member>* }`: a component composition declaration (FSpec FR-491); `compose` is a keyword only as a declaration's first token."]
    CompositionDeclaration,
    #[doc = "`component <identifier> from <identifier> using <identifier> ;`: one component of a composition."]
    CompositionComponent,
    #[doc = "`guarantee <model-name> ;`: a component guarantee of the composed claim."]
    CompositionGuarantee,
    #[doc = "`rely <model-name> on <model-name> ;`: a `relies` premise."]
    CompositionRely,
    #[doc = "`depends <model-name> on <model-name> ;`: a `liveness_dependencies` premise."]
    CompositionDepends,
    #[doc = "`supplies <fairness>`: a fairness constraint the composition supplies."]
    CompositionSupplies,
    #[doc = "`<leading-keyword> <identifier> { [<clause-name> : <expression> {, <clause-name> : <expression>}] }`: one declaration form of a selected extension, read from its grammar schema (FR-354, FSpec FR-467 \"Production\"). It exists only in a parse given the extension's forms."]
    ExtensionDeclaration,
}

/// Structural CST identity: the node's byte range and its position in the
/// current parse. The structural path is derived from parent links on request.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NodeIdentity {
    /// Exact node byte range in the current parse.
    pub span: Span,
    /// The node's position in the current parse; resolves the structural path
    /// through [`LosslessCst::structural_path`].
    pub node: NodeIndex,
}

/// A node's position in one revision's [`LosslessCst::nodes`].
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct NodeIndex(usize);

impl NodeIndex {
    /// The index into [`LosslessCst::nodes`].
    pub fn get(self) -> usize {
        self.0
    }
}

/// One source edit between two revisions: `range` of the earlier revision's
/// bytes was replaced by `inserted` bytes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SourceChange {
    /// Replaced byte range in the earlier revision.
    pub range: Span,
    /// Length in bytes of the replacement.
    pub inserted: usize,
}

/// Ordered CST child reference.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CstElement {
    /// Index into [`LosslessCst::tokens`].
    Token(usize),
    /// Index into [`LosslessCst::nodes`].
    Node(usize),
}

/// Exact lossless source leaf.
#[derive(Clone, Debug)]
pub struct CstToken {
    source: Source,
    class: TokenClass,
    kind: TokenKind,
    span: Span,
}

impl CstToken {
    /// Leaf classification.
    pub fn class(&self) -> TokenClass {
        self.class
    }
    /// Exact lexical kind.
    pub fn kind(&self) -> TokenKind {
        self.kind
    }
    /// Exact half-open source range.
    pub fn span(&self) -> Span {
        self.span
    }
    /// Exact original bytes.
    #[implements("FR-339-AC-2")]
    pub fn spelling(&self) -> &[u8] {
        &self.source.text().as_bytes()[self.span.start..self.span.end]
    }
}

/// Named interior grammar node.
#[derive(Clone, Debug)]
pub struct CstNode {
    production: Production,
    span: Span,
    children: Vec<CstElement>,
    identity: NodeIdentity,
    /// Parent node index; `None` only for the root.
    parent: Option<usize>,
    /// Ordinal among the parent's node children.
    ordinal: u32,
}

impl CstNode {
    /// Named grammar production.
    pub fn production(&self) -> Production {
        self.production
    }
    /// Exact half-open source range.
    pub fn span(&self) -> Span {
        self.span
    }
    /// Ordered lossless children.
    pub fn children(&self) -> &[CstElement] {
        &self.children
    }
    /// Revision-bound exchange identity.
    pub fn identity(&self) -> &NodeIdentity {
        &self.identity
    }
}

/// How a parser-proposed [`Recovery`] would repair the source at its span.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RecoveryKind {
    /// Proposed zero-width insertion.
    Insert,
    /// Proposed deletion of a fixed-width source region.
    Delete,
}

/// Proposed edit used to explain recovery. It never mutates source bytes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Recovery {
    /// Proposed edit operation.
    pub kind: RecoveryKind,
    /// Source-correspondent edit range.
    pub span: Span,
    /// Human-readable grammar expectation.
    pub expected: String,
}

/// Exact CST plus a separate non-mutating recovery stream.
#[derive(Clone, Debug)]
pub struct LosslessCst {
    source: Source,
    tokens: Vec<CstToken>,
    nodes: Vec<CstNode>,
    root: usize,
    recoveries: Vec<Recovery>,
}

impl LosslessCst {
    pub(crate) fn new(
        source: Source,
        tokens: Vec<CstToken>,
        mut nodes: Vec<RawNode>,
        root: usize,
        recoveries: Vec<Recovery>,
    ) -> Self {
        materialize_elements(&tokens, &mut nodes);
        let mut links = vec![(None, 0_u32); nodes.len()];
        for (index, node) in nodes.iter().enumerate() {
            let children = node.children.iter().filter_map(|child| match child {
                CstElement::Node(child) => Some(*child),
                CstElement::Token(_) => None,
            });
            for (ordinal, child) in children.enumerate() {
                if let Some(link) = links.get_mut(child) {
                    *link = (Some(index), u32::try_from(ordinal).unwrap_or(u32::MAX));
                }
            }
        }
        let nodes = nodes
            .into_iter()
            .zip(links)
            .enumerate()
            .map(|(index, (node, (parent, ordinal)))| CstNode {
                production: node.production,
                span: node.span,
                children: node.children,
                identity: NodeIdentity {
                    span: node.span,
                    node: NodeIndex(index),
                },
                parent,
                ordinal,
            })
            .collect();
        Self {
            source,
            tokens,
            nodes,
            root,
            recoveries,
        }
    }

    /// Immutable source backing every token and node span.
    pub fn source(&self) -> &Source {
        &self.source
    }
    /// Lossless leaves in source order.
    pub fn tokens(&self) -> &[CstToken] {
        &self.tokens
    }
    /// Named production nodes.
    pub fn nodes(&self) -> &[CstNode] {
        &self.nodes
    }
    /// Complete-unit root.
    pub fn root(&self) -> &CstNode {
        &self.nodes[self.root]
    }
    /// Proposed recovery edits, never applied to source bytes.
    pub fn recoveries(&self) -> &[Recovery] {
        &self.recoveries
    }
    /// Reproduce every original source byte in order.
    #[implements("FR-339-AC-2")]
    pub fn render(&self) -> Vec<u8> {
        self.tokens
            .iter()
            .flat_map(|token| token.spelling().iter().copied())
            .collect()
    }
    /// Render one node through its ordered token/node children.
    pub fn render_node(&self, node: &CstNode) -> Result<Vec<u8>, Box<super::CompleteDiagnostic>> {
        let Some(own) = self.resolve(node.identity()) else {
            return Err(super::diagnostic::error_without_region(
                &self.source,
                super::CompleteCode::InvalidSourceMap,
                super::CompleteCause::Host(super::HostCause::ForeignNode),
                fsl_foundation::Phase::SourceMap,
                "CST node belongs to a different parsed source",
            ));
        };
        // Explicit stack of pending children, rightmost on the bottom, so a
        // deep node never recurses.
        let mut output = Vec::new();
        let mut pending: Vec<CstElement> = own.children.iter().rev().copied().collect();
        while let Some(element) = pending.pop() {
            match element {
                CstElement::Token(token) => {
                    if let Some(token) = self.tokens.get(token) {
                        output.extend_from_slice(token.spelling());
                    }
                }
                CstElement::Node(child) => {
                    if let Some(child) = self.nodes.get(child) {
                        pending.extend(child.children.iter().rev().copied());
                    }
                }
            }
        }
        Ok(output)
    }
    /// The significant tokens `node` is written with, in order: its content
    /// with no span, whitespace, comment or parse position. Moving a node
    /// within its source, or reformatting it, leaves its content equal;
    /// changing any token it is written with changes it.
    #[implements("FR-498-AC-2")]
    pub fn significant_content(&self, node: &CstNode) -> SignificantContent {
        let mut spellings = Vec::new();
        let mut pending: Vec<CstElement> = node.children.iter().rev().copied().collect();
        while let Some(element) = pending.pop() {
            match element {
                CstElement::Token(token) => {
                    if let Some(token) = self
                        .tokens
                        .get(token)
                        .filter(|token| token.class == TokenClass::Token)
                    {
                        spellings.push(token.spelling());
                    }
                }
                CstElement::Node(child) => {
                    if let Some(child) = self.nodes.get(child) {
                        pending.extend(child.children.iter().rev().copied());
                    }
                }
            }
        }
        SignificantContent::from_tokens(spellings)
    }
    /// The node `identity` names in this revision, if it names one here.
    pub fn resolve(&self, identity: &NodeIdentity) -> Option<&CstNode> {
        self.nodes
            .get(identity.node.get())
            .filter(|node| node.identity == *identity)
    }
    /// Child-node ordinals from the root to `node`, derived from parent
    /// links on request (FR-302 structural path).
    pub fn structural_path(&self, node: &CstNode) -> Vec<u32> {
        let mut path: Vec<u32> = self
            .ancestry(node)
            .filter(|step| step.parent.is_some())
            .map(|step| step.ordinal)
            .collect();
        path.reverse();
        path
    }
    /// Productions of `node`'s ancestors, nearest parent first.
    pub fn ancestor_productions<'s>(
        &'s self,
        node: &'s CstNode,
    ) -> impl Iterator<Item = Production> + 's {
        self.ancestry(node).skip(1).map(CstNode::production)
    }
    /// `node` followed by each of its ancestors up to the root.
    fn ancestry<'s>(&'s self, node: &'s CstNode) -> impl Iterator<Item = &'s CstNode> + 's {
        std::iter::successors(Some(node), |step| {
            step.parent.and_then(|parent| self.nodes.get(parent))
        })
    }
    /// FR-302 reuse: for each node of this revision, the node of
    /// `successor` that keeps its identity after `change`, or `None`.
    ///
    /// A node is reused only when it lies wholly outside the changed range,
    /// so its bytes are unchanged, and the successor has a node with the
    /// same production and the same ancestor production path at the same
    /// span (before the change) or at the span shifted by the change's
    /// length difference (after it). Two nodes with equal bytes and
    /// ancestors, such as the two `x` in `x + x`, are told apart by their
    /// spans, so the mapping is one-to-one. It is built in one linear pass
    /// over each tree, comparing typed productions; nothing is digested.
    ///
    /// Returns `None` when `successor`'s source is not this revision's
    /// source with `change` applied.
    pub fn reuse_map(
        &self,
        successor: &LosslessCst,
        change: SourceChange,
    ) -> Option<Vec<Option<NodeIndex>>> {
        self.reuse_map_by(successor, change, |production| production)
    }

    /// [`Self::reuse_map`] over productions relabelled by `label`. The
    /// bound admits only equality and hashing, so the decision can depend
    /// on production identity alone, never on a spelling.
    fn reuse_map_by<L: Copy + Eq + std::hash::Hash>(
        &self,
        successor: &LosslessCst,
        change: SourceChange,
        label: impl Fn(Production) -> L,
    ) -> Option<Vec<Option<NodeIndex>>> {
        let before = self.source.text().as_bytes();
        let after = successor.source.text().as_bytes();
        let (start, end) = (change.range.start, change.range.end);
        let suffix = before.len().checked_sub(end)?;
        let resumed = start.checked_add(change.inserted)?;
        if start > end
            || after.len() != resumed.checked_add(suffix)?
            || before.get(..start)? != after.get(..start)?
            || before.get(end..)? != after.get(resumed..)?
        {
            return None;
        }
        let mut paths = std::collections::HashMap::new();
        let before_paths = self.path_ids(&label, &mut paths);
        let after_paths = successor.path_ids(&label, &mut paths);
        // `None` marks a key two successor nodes share: never reused.
        let mut located = std::collections::HashMap::new();
        for (index, node) in successor.nodes.iter().enumerate() {
            located
                .entry((node.span.start, node.span.end, after_paths[index]))
                .and_modify(|found: &mut Option<usize>| *found = None)
                .or_insert(Some(index));
        }
        let mut taken = vec![false; successor.nodes.len()];
        let map = self
            .nodes
            .iter()
            .enumerate()
            .map(|(index, node)| {
                let span = if node.span.end <= start {
                    node.span
                } else if node.span.start >= end {
                    Span {
                        start: node.span.start - end + resumed,
                        end: node.span.end - end + resumed,
                    }
                } else {
                    return None;
                };
                let found = (*located.get(&(span.start, span.end, before_paths[index]))?)?;
                let slot = taken.get_mut(found)?;
                if *slot {
                    return None;
                }
                *slot = true;
                Some(NodeIndex(found))
            })
            .collect();
        Some(map)
    }

    /// An id per node for its production path from the root down to and
    /// including itself, interned in `paths` so that equal ids across two
    /// trees mean equal paths. Parents follow their children in the arena,
    /// so a reverse pass sees every parent first.
    fn path_ids<L: Copy + Eq + std::hash::Hash>(
        &self,
        label: &impl Fn(Production) -> L,
        paths: &mut std::collections::HashMap<(Option<usize>, L), usize>,
    ) -> Vec<usize> {
        let mut ids = vec![usize::MAX; self.nodes.len()];
        for index in (0..self.nodes.len()).rev() {
            let node = &self.nodes[index];
            let parent = node.parent.map(|parent| ids[parent]);
            let next = paths.len();
            ids[index] = *paths
                .entry((parent, label(node.production)))
                .or_insert(next);
        }
        ids
    }
    /// Smallest named node that completely contains the requested range.
    pub fn node_covering(&self, span: Span) -> Option<&CstNode> {
        self.nodes
            .iter()
            .filter(|node| node.span.start <= span.start && node.span.end >= span.end)
            .min_by_key(|node| node.span.end.saturating_sub(node.span.start))
    }

    /// Apply a single whitespace-only insertion to this CST without
    /// reparsing, or `None` if the fast path does not apply. Kept
    /// `pub(crate)`: `ParsedSource::with_whitespace_insertion` is the only
    /// public entry point, since it also checks the predecessor parse is
    /// admissible and pairs the result through `ParsedSource::from_parts`.
    pub(crate) fn with_whitespace_insertion(
        &self,
        source: Source,
        at: usize,
        inserted: &str,
    ) -> Option<Self> {
        if !self.recoveries.is_empty() || !crate::token::is_lexer_whitespace(inserted) {
            return None;
        }
        let target = self.tokens.iter().position(|token| {
            token.class == TokenClass::Whitespace && token.span.start <= at && at <= token.span.end
        })?;
        let added = inserted.len();
        let mut tokens = Vec::with_capacity(self.tokens.len());
        for (index, existing) in self.tokens.iter().enumerate() {
            let mut token = existing.clone();
            token.source = source.clone();
            if index == target {
                if at < token.span.start || at > token.span.end {
                    return None;
                }
                token.span.end = token.span.end.checked_add(added)?;
                if !crate::token::is_lexer_whitespace(
                    &source.text()[token.span.start..token.span.end],
                ) {
                    return None;
                }
            } else if index > target {
                token.span.start = token.span.start.checked_add(added)?;
                token.span.end = token.span.end.checked_add(added)?;
            }
            tokens.push(token);
        }
        let mut nodes = Vec::with_capacity(self.nodes.len());
        for existing in &self.nodes {
            let mut span = existing.span;
            if span.start >= at {
                span.start = span.start.checked_add(added)?;
                span.end = span.end.checked_add(added)?;
            } else if span.end > at {
                span.end = span.end.checked_add(added)?;
            }
            nodes.push(RawNode {
                production: existing.production,
                span,
                children: existing
                    .children
                    .iter()
                    .filter_map(|element| match element {
                        CstElement::Node(index) => Some(CstElement::Node(*index)),
                        CstElement::Token(_) => None,
                    })
                    .collect(),
            });
        }
        nodes.get_mut(self.root)?.span = Span {
            start: 0,
            end: source.text().len(),
        };
        Some(Self::new(source, tokens, nodes, self.root, Vec::new()))
    }
}

#[derive(Clone, Debug)]
pub(crate) struct RawNode {
    pub production: Production,
    pub span: Span,
    pub children: Vec<CstElement>,
}

pub(crate) fn token(source: &Source, class: TokenClass, kind: TokenKind, span: Span) -> CstToken {
    CstToken {
        source: source.clone(),
        class,
        kind,
        span,
    }
}

fn materialize_elements(tokens: &[CstToken], nodes: &mut [RawNode]) {
    for index in 0..nodes.len() {
        let child_nodes: Vec<_> = nodes[index]
            .children
            .iter()
            .filter_map(|child| match child {
                CstElement::Node(node) => Some(*node),
                CstElement::Token(_) => None,
            })
            .collect();
        let span = nodes[index].span;
        let mut children = Vec::new();
        let mut cursor = span.start;
        for child in child_nodes {
            let child_span = nodes[child].span;
            append_tokens(tokens, cursor, child_span.start, &mut children);
            children.push(CstElement::Node(child));
            cursor = child_span.end.max(cursor);
        }
        append_tokens(tokens, cursor, span.end, &mut children);
        nodes[index].children = children;
    }
}

fn append_tokens(tokens: &[CstToken], start: usize, end: usize, output: &mut Vec<CstElement>) {
    let first = tokens.partition_point(|token| token.span.end <= start);
    output.extend(
        tokens[first..]
            .iter()
            .enumerate()
            .take_while(|(_, token)| token.span.end <= end)
            .map(|(offset, _)| CstElement::Token(first + offset)),
    );
}

impl LosslessCst {
    /// Test-only fixture: a lossless CST over the given significant token
    /// spellings (space-joined into the backing source text, in order): a
    /// root node over the whole text with one `Declaration` child node over
    /// the `declaration` spellings, and the given recovery stream.
    ///
    /// The real complete-V1 grammar admits only `edition "1-draft"` and a
    /// closed declaration keyword set (`grammar.rs`'s `CompleteUnit`/`Header`
    /// rules), so it cannot produce a CST carrying an out-of-catalog literal
    /// edition or an unrecognized leading token — exactly the shapes the S2
    /// `forms` stage's own tests need to exercise the carry-through and
    /// dispatch mechanism without depending on a real family (FR-067-AC-1,
    /// AC-7, AC-8; TC-167). This fixture builds the CST directly instead.
    ///
    /// `header` is any leading prelude, and `declaration` the one
    /// declaration S2 dispatches on by its first spelling. Neither node has
    /// token-level children beyond what [`Self::tokens`] holds: nothing the
    /// dispatch mechanism reads needs more.
    ///
    /// Gated on `feature = "test-support"` (rather than a bare
    /// `#[cfg(test)]`) because `cfg(test)` gates only fsl-cst's own test
    /// build, never a downstream crate's: `fsl-forms`'s `dispatch` unit
    /// tests are the only caller, and reach this through its
    /// `[dev-dependencies]` enabling the feature, in both the
    /// default-feature and `--all-features` lanes (mirrors the repo's own
    /// convention, e.g. `src/model/key.rs`'s `DeclarationKey::fixture`).
    #[cfg(any(test, feature = "test-support"))]
    pub fn fixture(header: &[&str], declaration: &[&str], recoveries: Vec<Recovery>) -> Self {
        assert!(
            !declaration.is_empty(),
            "a fixture declaration needs at least one token"
        );
        let mut text = String::new();
        let mut spans = Vec::with_capacity(header.len() + declaration.len());
        let mut declaration_span = Span { start: 0, end: 0 };
        for (index, spelling) in header.iter().chain(declaration).enumerate() {
            if index > 0 {
                text.push(' ');
            }
            let start = text.len();
            text.push_str(spelling);
            let end = text.len();
            spans.push(Span { start, end });
            if index == header.len() {
                declaration_span.start = start;
            }
            declaration_span.end = end;
        }
        let source = fsl_foundation::Source::read(
            fsl_foundation::SourceIdentity {
                authority: "test".into(),
                identity: "forms-fixture".into(),
            },
            "forms-fixture",
            text.as_bytes(),
            fsl_foundation::source::MAX_SOURCE_BYTES,
        )
        .expect("fixture text is within the byte limit");
        let tokens = spans
            .into_iter()
            .map(|span| token(&source, TokenClass::Token, TokenKind::Grammar, span))
            .collect();
        let root = RawNode {
            production: Production::CompleteUnit,
            span: Span {
                start: 0,
                end: text.len(),
            },
            children: vec![CstElement::Node(1)],
        };
        let declaration = RawNode {
            production: Production::Declaration,
            span: declaration_span,
            children: Vec::new(),
        };
        Self::new(source, tokens, vec![root, declaration], 0, recoveries)
    }
}

#[cfg(test)]
mod tests {
    use super::{LosslessCst, Production, SourceChange};
    use crate::{parse, ParserContext, SyntaxLimits};
    use fsl_foundation::{SourceIdentity, Span};

    const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\nprofile Complete = \"filament.value.complete/v1\";\n";

    fn functions(count: usize, body: &str) -> String {
        let mut text = HEADER.to_string();
        for index in 0..count {
            text.push_str(&format!(
                "function f{index} using Complete (x: Integer): Integer pure {{ {body} }}\n"
            ));
        }
        text
    }

    fn cst(text: &str) -> LosslessCst {
        let context = ParserContext::new();
        let parsed = parse(
            &context,
            SourceIdentity {
                authority: "test".into(),
                identity: "test:cst-unit".into(),
            },
            "unit.native",
            text.as_bytes(),
            SyntaxLimits::default(),
        )
        .expect("parses");
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        parsed.cst().clone()
    }

    // Reuse sees productions only through a label that admits equality and
    // hashing; any other labelling, here one that scrambles the inventory's
    // order and shares nothing with the variant names, yields the same map.
    // Renaming a variant cannot change a decision.
    #[ix_trace_rs::trace("TC-222", "FR-302-AC-3")]
    #[test]
    fn reuse_decisions_depend_on_production_identity_alone() {
        let text = functions(3, "if x > 0 then x + 1 else x + 1");
        let before = cst(&text);
        let at = text.find("x > 0").expect("edit site");
        let after = cst(&text.replacen("x > 0", "x >= 10", 1));
        let change = SourceChange {
            range: Span {
                start: at,
                end: at + "x > 0".len(),
            },
            inserted: "x >= 10".len(),
        };
        let by_production = before.reuse_map(&after, change).expect("same edit");
        let count = Production::all().len();
        let scrambled = before
            .reuse_map_by(&after, change, |production| {
                let position = Production::all()
                    .iter()
                    .position(|known| *known == production)
                    .expect("closed inventory");
                (position * 7919 + 13) % (count * 7919)
            })
            .expect("same edit");
        assert_eq!(by_production, scrambled);
        assert!(by_production.iter().any(Option::is_some));
        assert!(by_production.iter().any(Option::is_none));
    }
}
