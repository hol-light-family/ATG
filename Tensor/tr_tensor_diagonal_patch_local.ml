(* ------------------------------------------------------------------------- *)
(* Local rules and open partition functions: each vertex chooses one of      *)
(* finitely many states, which fixes its weight and its messages; across     *)
(* each edge the two message pairs match in opposite order; designated stubs *)
(* (legs) carry prescribed messages.                                         *)
(*                                                                           *)
(* Encoding:                                                                 *)
(* - A local rule is a record over a state type S (the type                  *)
(*   (S)tr_tensor_diagonal_local_rule): the finite set of states, the        *)
(*   messages (num pairs) at the four ports and the weight;                  *)
(*   tr_tensor_diagonal_local_rule r is validity (finitely many states).     *)
(* - A family of states (one state per vertex) is a function A->S; the       *)
(*   families are the members of cartesian_product V of the state sets       *)
(*   (tr_tensor_diagonal_local_rule_states V r), and the partition function  *)
(*   sums over them.                                                         *)
(* - The legs are a function on an index set Ix with darts as values;        *)
(*   tr_tensor_diagonal_map_matched and tr_tensor_diagonal_map_partition     *)
(*   take Ix and the vertex set V.                                           *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_map.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let tr_tensor_diagonal_local_rule_INDUCT,tr_tensor_diagonal_local_rule_RECURSION = define_type
 "tr_tensor_diagonal_local_rule =
    tr_tensor_diagonal_mk_local_rule (S->bool) (S->num->num#num) (S->int)";;

let tr_tensor_diagonal_local_rule_state = define
 `tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_mk_local_rule (st:S->bool) msg wt) = st`;;

let tr_tensor_diagonal_local_rule_msg = define
 `tr_tensor_diagonal_local_rule_msg (tr_tensor_diagonal_mk_local_rule (st:S->bool) msg wt) = msg`;;

let tr_tensor_diagonal_local_rule_wt = define
 `tr_tensor_diagonal_local_rule_wt (tr_tensor_diagonal_mk_local_rule (st:S->bool) msg wt) = wt`;;

let tr_tensor_diagonal_local_rule = new_definition
 `tr_tensor_diagonal_local_rule (r:(S)tr_tensor_diagonal_local_rule) <=>
    FINITE (tr_tensor_diagonal_local_rule_state r)`;;

let tr_tensor_diagonal_local_rule_small = new_definition
 `tr_tensor_diagonal_local_rule_small (r:(S)tr_tensor_diagonal_local_rule) w <=>
    FINITE (tr_tensor_diagonal_local_rule_state r) /\
    CARD (tr_tensor_diagonal_local_rule_state r) <= 2 EXP w /\
    (!s p. s IN tr_tensor_diagonal_local_rule_state r /\ p < 4
           ==> FST (tr_tensor_diagonal_local_rule_msg r s p) < 2 EXP w /\
               SND (tr_tensor_diagonal_local_rule_msg r s p) < 2 EXP w) /\
    (!s. s IN tr_tensor_diagonal_local_rule_state r ==> abs (tr_tensor_diagonal_local_rule_wt r s) <= &1)`;;

let TR_TENSOR_DIAGONAL_LOCAL_RULE_SMALL_MONO = prove
 (`!(r:(S)tr_tensor_diagonal_local_rule) w w'.
     tr_tensor_diagonal_local_rule_small r w /\ w <= w' ==> tr_tensor_diagonal_local_rule_small r w'`,
  ASM_SMT_TAC[tr_tensor_diagonal_local_rule_small; LE_EXP; LE_TRANS]);;

let tr_tensor_diagonal_local_rule_messages = new_definition
 `tr_tensor_diagonal_local_rule_messages (r:A->(S)tr_tensor_diagonal_local_rule) (s:A->S)
                         (d:A#num) =
    tr_tensor_diagonal_local_rule_msg (r (FST d)) (s (FST d)) (SND d)`;;

let tr_tensor_diagonal_local_rule_states = new_definition
 `tr_tensor_diagonal_local_rule_states (V:A->bool) (r:A->(S)tr_tensor_diagonal_local_rule) =
    cartesian_product V (\v. tr_tensor_diagonal_local_rule_state (r v))`;;

let TR_TENSOR_DIAGONAL_LOCAL_RULE_CARD_STATES = prove
 (`!(V:A->bool) (r:A->(S)tr_tensor_diagonal_local_rule) w.
     FINITE V /\ (!v. v IN V ==> tr_tensor_diagonal_local_rule_small (r v) w)
     ==> FINITE (tr_tensor_diagonal_local_rule_states V r) /\
         CARD (tr_tensor_diagonal_local_rule_states V r) <= 2 EXP (w * CARD V)`,
  ASM_SMT_TAC[tr_tensor_diagonal_local_rule_small; tr_tensor_diagonal_local_rule_states;
    FINITE_CARTESIAN_PRODUCT_FINITE; TR_TENSOR_DIAGONAL_MAP_CARD_CP; NPRODUCT_LE;
    NPRODUCT_CONST; EXP_EXP]);;

let TR_TENSOR_DIAGONAL_LOCAL_RULE_ABS_PROD_WT = prove
 (`!(V:A->bool) (r:A->(S)tr_tensor_diagonal_local_rule) w s.
     FINITE V /\ (!v. v IN V ==> tr_tensor_diagonal_local_rule_small (r v) w) /\
     (!v. v IN V ==> s v IN tr_tensor_diagonal_local_rule_state (r v))
     ==> abs (iproduct V (\v. tr_tensor_diagonal_local_rule_wt (r v) (s v))) <= &1`,
  ASM_SMT_TAC[tr_tensor_diagonal_local_rule_small; IPRODUCT_ABS; IPRODUCT_LE_1]);;

let tr_tensor_diagonal_map_matched = new_definition
 `tr_tensor_diagonal_map_matched (V:A->bool) (G:A#num->A#num) (Ix:I->bool) (leg:I->A#num)
                 (x:I->num#num) (m:A#num->num#num) <=>
    (!d. d IN tr_tensor_diagonal_dart V /\ ~(?i. i IN Ix /\ leg i = d)
         ==> m (G d) = tr_tensor_diagonal_swap (m d)) /\
    (!i. i IN Ix ==> m (leg i) = x i)`;;

let tr_tensor_diagonal_map_partition = new_definition
 `tr_tensor_diagonal_map_partition (V:A->bool) (G:A#num->A#num)
                   (r:A->(S)tr_tensor_diagonal_local_rule) (Ix:I->bool)
                   (leg:I->A#num) (x:I->num#num) =
    isum (tr_tensor_diagonal_local_rule_states V r)
      (\s. if tr_tensor_diagonal_map_matched V G Ix leg x (tr_tensor_diagonal_local_rule_messages r s)
           then iproduct V (\v. tr_tensor_diagonal_local_rule_wt (r v) (s v)) else &0)`;;

let TR_TENSOR_DIAGONAL_MAP_PARTITION_EQ = prove
 (`!(V:A->bool) G (r:A->(S)tr_tensor_diagonal_local_rule) (Ix:I->bool) leg x.
     tr_tensor_diagonal_map_partition V G r Ix leg x =
     isum (cartesian_product V (\v. tr_tensor_diagonal_local_rule_state (r v)))
       (\s. if tr_tensor_diagonal_map_matched V G Ix leg x (tr_tensor_diagonal_local_rule_messages r s)
            then iproduct V (\v. tr_tensor_diagonal_local_rule_wt (r v) (s v)) else &0)`,
  REWRITE_TAC[tr_tensor_diagonal_map_partition; tr_tensor_diagonal_local_rule_states]);;

let TR_TENSOR_DIAGONAL_MAP_ABS_PARTITION_LE = prove
 (`!(V:A->bool) G (r:A->(S)tr_tensor_diagonal_local_rule) (Ix:I->bool) leg x w.
     FINITE V /\ (!v. v IN V ==> tr_tensor_diagonal_local_rule_small (r v) w)
     ==> abs (tr_tensor_diagonal_map_partition V G r Ix leg x) <= &2 pow (w * CARD V)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_LOCAL_RULE_CARD_STATES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_map_partition] THEN
  MATCH_MP_TAC INT_LE_TRANS THEN
  EXISTS_TAC `&(CARD (tr_tensor_diagonal_local_rule_states (V:A->bool) (r:A->(S)tr_tensor_diagonal_local_rule))) * &1:int` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_ABS_BOUND THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s:A->S` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[INT_ABS_NUM; INT_OF_NUM_LE; ARITH] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_LOCAL_RULE_ABS_PROD_WT THEN
    EXISTS_TAC `w:num` THEN ASM_SMT_TAC[tr_tensor_diagonal_local_rule_states; IN_CARTESIAN_PRODUCT];
    ASM_REWRITE_TAC[INT_MUL_RID; INT_OF_NUM_POW; INT_OF_NUM_LE]]);;
