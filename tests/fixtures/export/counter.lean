namespace M_test_u3A_w21_u3A_unit_u2E_native

-- fsl: {"ordinal":0,"package":"example/counter-third","path":["model","object_type","ix://example/counter-third/Counter"]} agent-ix/test:w21:unit.native:124-164
def F_key_lt (a : List Nat) (b : List Nat) : Prop :=
  match a, b with
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | x :: xs, y :: ys => x < y \/ (x = y /\ F_key_lt xs ys)

-- fsl: {"ordinal":0,"package":"example/counter-third","path":["model","object_type","ix://example/counter-third/Counter"]} agent-ix/test:w21:unit.native:124-164
structure T_Counter where
  fld_value : Int

-- fsl: {"ordinal":0,"package":"example/counter-third","path":["model","object_type","ix://example/counter-third/Counter"]} agent-ix/test:w21:unit.native:124-164
def F_default_Counter : T_Counter := { fld_value := 0 }

-- fsl: {"ordinal":0,"package":"example/counter-third","path":["model","object_type","ix://example/counter-third/Counter"]} agent-ix/test:w21:unit.native:124-164
def F_get_Counter (k : List Nat) (l : List (Prod (List Nat) T_Counter)) : T_Counter :=
  match l with
  | [] => F_default_Counter
  | e :: rest => if e.1 = k then e.2 else F_get_Counter k rest

-- fsl: {"ordinal":0,"package":"example/counter-third","path":["model","object_type","ix://example/counter-third/Counter"]} agent-ix/test:w21:unit.native:124-164
def F_has_Counter (k : List Nat) (l : List (Prod (List Nat) T_Counter)) : Prop :=
  match l with
  | [] => False
  | e :: rest => e.1 = k \/ F_has_Counter k rest

-- fsl: {"ordinal":0,"package":"example/counter-third","path":["model","object_type","ix://example/counter-third/Counter"]} agent-ix/test:w21:unit.native:124-164
def F_sorted_Counter (l : List (Prod (List Nat) T_Counter)) : Prop :=
  match l with
  | [] => True
  | e :: rest =>
    match rest with
    | [] => True
    | f :: more => F_key_lt e.1 f.1 /\ F_sorted_Counter rest

-- fsl: {"ordinal":0,"package":"example/counter-third","path":["model","object_type","ix://example/counter-third/Counter"]} agent-ix/test:w21:unit.native:124-164
def F_ok_Counter (l : List (Prod (List Nat) T_Counter)) : Prop :=
  match l with
  | [] => True
  | e :: rest => (e.2.fld_value >= 0 /\ e.2.fld_value <= 9) /\ F_ok_Counter rest

-- fsl: {"ordinal":0,"package":"example/counter-third","path":["model","object_type","ix://example/counter-third/Counter"]} agent-ix/test:w21:unit.native:124-164
structure State where
  v_Counter : List (Prod (List Nat) T_Counter)

-- fsl: {"ordinal":0,"package":"example/counter-third","path":["model","object_type","ix://example/counter-third/Counter"]} agent-ix/test:w21:unit.native:124-164
def WF (s : State) : Prop :=
  F_sorted_Counter s.v_Counter /\
  F_ok_Counter s.v_Counter

-- fsl: {"ordinal":0,"package":"example/counter-third","path":["model","object_type","ix://example/counter-third/Counter"]} agent-ix/test:w21:unit.native:124-164
def Init (s : State) : Prop :=
  s.v_Counter = [([99], { fld_value := 0 })]

-- fsl: {"ordinal":0,"package":"test:w21:unit.native","path":["state","operation_anchor",{"node":0},"inc"]} agent-ix/test:w21:unit.native:211-225
def op_Counter_inc (s : State) (s' : State) (r_self : List Nat) : Prop :=
  (F_has_Counter r_self s.v_Counter) /\
  ((((F_get_Counter r_self s.v_Counter).fld_value < 5))) /\
  (((((F_get_Counter r_self s.v_Counter).fld_value < 5) -> ((0 <= ((F_get_Counter r_self s.v_Counter).fld_value + 1)) /\ (((F_get_Counter r_self s.v_Counter).fld_value + 1) <= 9))) /\ (((F_get_Counter r_self s.v_Counter).fld_value < 5) /\ ((F_get_Counter r_self s'.v_Counter).fld_value = ((F_get_Counter r_self s.v_Counter).fld_value + 1))))) /\
  (List.map (fun e => e.1) s'.v_Counter = List.map (fun e => e.1) s.v_Counter) /\
  (WF s')

-- fsl: {"ordinal":0,"package":"example/counter-third","path":["model","object_type","ix://example/counter-third/Counter"]} agent-ix/test:w21:unit.native:124-164
def Step (s : State) (s' : State) : Prop :=
  (exists r_self, op_Counter_inc s s' r_self)

-- fsl: {"ordinal":0,"package":"example/counter-third","path":["model","object_type","ix://example/counter-third/Counter"]} agent-ix/test:w21:unit.native:124-164
structure Behaviour where
  st : Nat -> State
  init : Init (st 0)
  next : forall n, Step (st n) (st (n + 1)) \/ (Not (exists t, Step (st n) t) /\ st (n + 1) = st n)

-- fsl: {"ordinal":0,"package":"test:w21:unit.native","path":["state","state_clause","invariant",{"node":0},{"node":12}]} agent-ix/test:w21:unit.native:390-405
def c_Bounded (s : State) : Prop :=
  forall r_self, F_has_Counter r_self s.v_Counter -> (((F_get_Counter r_self s.v_Counter).fld_value <= 5))

-- fsl: {"ordinal":0,"package":"test:w21:unit.native","path":["state","state_clause","invariant",{"node":0},{"node":12}]} agent-ix/test:w21:unit.native:390-405
def holds_Bounded (b : Behaviour) (i : Nat) : Prop :=
  forall j, i <= j -> c_Bounded (b.st j)

-- fsl: {"ordinal":0,"package":"test:w21:unit.native","path":["state","state_clause","invariant",{"node":0},{"node":12}]} agent-ix/test:w21:unit.native:390-405
def Ob_Bounded : Prop :=
  forall b : Behaviour, holds_Bounded b 0

end M_test_u3A_w21_u3A_unit_u2E_native
