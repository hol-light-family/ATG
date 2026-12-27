(* ========================================================================= *)
(* On at most one site every nonzero object restricts to every object (all   *)
(* tensors are pure there): RH_TENSOR_RATE_RES_LONE.                         *)
(*                                                                           *)
(* Encoding (Tensor/rh_tensor_rate_basic.ml): the sites are a site set s     *)
(* with at most one element, and x, y are objects supported in s             *)
(* (rh_tensor_rate_objs k s).                                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_tensor_rate_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_TENSOR_RATE_RES_LONE = prove
 (`!(k:A ring) (s:S->bool) x y.
        field k /\ (!a b. a IN s /\ b IN s ==> a = b) /\
        x IN rh_tensor_rate_objs k s /\ ~(x = tr_schanuel_tensor_price_obj_zero k) /\
        y IN rh_tensor_rate_objs k s
        ==> tr_schanuel_tensor_price_obj_res k x y`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `(x:(S)layout#(idx->A)) IN rh_tensor_rate_objs k s` THEN
  UNDISCH_TAC `(y:(S)layout#(idx->A)) IN rh_tensor_rate_objs k s` THEN
  REWRITE_TAC[rh_tensor_rate_objs; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `y = tr_schanuel_tensor_price_obj_zero (k:A ring):(S)layout#(idx->A)` THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `?a:S. tr_tensor_layout_supp (FST(y:(S)layout#(idx->A))) SUBSET {a}`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `tr_schanuel_tensor_price_obj_supp (k:A ring) (y:(S)layout#(idx->A)) SUBSET s` THEN
    ASM_REWRITE_TAC[tr_schanuel_tensor_price_obj_supp] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `y:(S)layout#(idx->A)`] TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_PURE THEN
  ASM_REWRITE_TAC[tr_tensor_layout_pure] THEN
  MAP_EVERY EXISTS_TAC [`{a:S}`; `ring_1 (k:A ring)`; `\i:S. SND(y:(S)layout#(idx->A))`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_schanuel_tensor_price_raw]) THEN
  ASM_SIMP_TAC[FINITE_SING; RING_1; IN_SING; RING_PRODUCT_SING; RING_MUL_LID; FORALL_UNWIND_THM2;
    tr_tensor_layout_at] THEN ASM_SMT_TAC[TR_TENSOR_LAYOUT_SEPARATE; TR_TENSOR_LAYOUT_REL_IN;
    TR_TENSOR_LAYOUT_REL_OF_NOT_MEM]);;
