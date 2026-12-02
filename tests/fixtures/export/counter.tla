---- MODULE M_test_u3A_w21_u3A_unit_u2E_native ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC

\* fsl: {"ordinal":0,"package":"example/counter-third","path":["model","object_type","ix://example/counter-third/Counter"]} agent-ix/test:w21:unit.native:124-164
VARIABLES v_Counter

\* fsl: {"ordinal":0,"package":"example/counter-third","path":["model","object_type","ix://example/counter-third/Counter"]} agent-ix/test:w21:unit.native:124-164
vars == <<v_Counter>>

\* fsl: {"ordinal":0,"package":"example/counter-third","path":["model","object_type","ix://example/counter-third/Counter"]} agent-ix/test:w21:unit.native:124-164
TypeOK ==
  /\ DOMAIN v_Counter \subseteq Seq(Nat)
  /\ \A k \in DOMAIN v_Counter : v_Counter[k].fld_value \in Int /\ v_Counter[k].fld_value >= 0 /\ v_Counter[k].fld_value <= 9

\* fsl: {"ordinal":0,"package":"example/counter-third","path":["model","object_type","ix://example/counter-third/Counter"]} agent-ix/test:w21:unit.native:124-164
Init ==
  /\ v_Counter = [k \in {<<99>>} |-> CASE k = <<99>> -> [fld_value |-> 0]]

\* fsl: {"ordinal":0,"package":"test:w21:unit.native","path":["state","operation_anchor",{"node":0},"inc"]} agent-ix/test:w21:unit.native:211-225
op_Counter_inc(r_self) ==
  /\ r_self \in DOMAIN v_Counter
  /\ ((v_Counter[r_self].fld_value < 5))
  /\ (((v_Counter[r_self].fld_value < 5) => ((0 <= (v_Counter[r_self].fld_value + 1)) /\ ((v_Counter[r_self].fld_value + 1) <= 9))) /\ ((v_Counter[r_self].fld_value < 5) /\ (v_Counter'[r_self].fld_value = (v_Counter[r_self].fld_value + 1))))
  /\ DOMAIN v_Counter' = DOMAIN v_Counter
  /\ TypeOK'

\* fsl: {"ordinal":0,"package":"example/counter-third","path":["model","object_type","ix://example/counter-third/Counter"]} agent-ix/test:w21:unit.native:124-164
Next ==
  \/ \E r_self \in DOMAIN v_Counter : op_Counter_inc(r_self)

\* fsl: {"ordinal":0,"package":"example/counter-third","path":["model","object_type","ix://example/counter-third/Counter"]} agent-ix/test:w21:unit.native:124-164
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

\* fsl: {"ordinal":0,"package":"test:w21:unit.native","path":["state","state_clause","invariant",{"node":0},{"node":12}]} agent-ix/test:w21:unit.native:390-405
c_Bounded == \A r_self \in DOMAIN v_Counter : ((v_Counter[r_self].fld_value <= 5))

\* fsl: {"ordinal":0,"package":"test:w21:unit.native","path":["state","state_clause","invariant",{"node":0},{"node":12}]} agent-ix/test:w21:unit.native:390-405
THEOREM Th_Bounded == Spec => []c_Bounded

====
