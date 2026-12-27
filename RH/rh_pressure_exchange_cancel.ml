(* ========================================================================= *)
(* Mask cancellation in thermal comparisons. A mask whose profile lies       *)
(* strictly below an existing read can be removed from a balanced comparison *)
(* (its dummy cost cancels on both sides): RH_LOCAL_DATA_MASK_CANCEL, and    *)
(* RH_LOCAL_DATA_MASK_ZERO_CANCEL for a mask at the signal 0.                *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_exchange_defs.ml, RH/rh_pressure_mask_law.ml,    *)
(* RH/rh_pressure_bose_tap_pl.ml).                                           *)
(*  - That TT with the weight w is balanced is                               *)
(*    rh_local_data_balanced r k p D TT w. The mask law is not a hypothesis: *)
(*    its lower and upper bounds for one mask are the first two conjuncts of *)
(*    the theorem RH_MASK_LAW (RH/rh_pressure_mask_proof.ml), cited at the   *)
(*    coefficient and field types. The signal 0 is                           *)
(*    ring_0 (rh_bose_signals r TT).                                         *)
(*  - The typing is explicit: a valid system with FINITE labels and rows, a  *)
(*    valid mask, the signal in the signal ring, the weight in the weight    *)
(*    ring. The read signal is y.                                            *)
(*                                                                           *)
(* Internal lemmas (prefix RH_EXCHANGE_CANCEL_): _EREAL_LE_SUB,              *)
(* _EREAL_SUB_LE, _EREAL_ADD_ZERO (extended real arithmetic), _INTEGRAL_ZERO *)
(* (the Bose integral of the positive part of a negative function vanishes). *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_exchange_defs.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_pressure_bose_tap_pl.ml";;
needs "RH/rh_pressure_mask_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_EXCHANGE_CANCEL_INTEGRAL_ZERO = prove
 (`!t f g. (!x. f x < g x)
           ==> rh_bose_integral t (\x. max (f x - g x) (&0)) = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^2. max (f x - g x) (&0)) = (\x. &0)` SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[rh_bose_integral; REAL_MUL_RZERO; LIFT_NUM; INTEGRAL_0; DROP_VEC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

let RH_EXCHANGE_CANCEL_EREAL_ADD_ZERO = prove
 (`!a. lib_ereal_add a (lib_ereal (&0)) = a`,
  LIB_EREAL_ARITH_TAC);;

let RH_EXCHANGE_CANCEL_EREAL_SUB_LE = prove
 (`!a b d. lib_ereal_le b (lib_ereal_add a (lib_ereal d))
           ==> lib_ereal_le (lib_ereal_sub b (lib_ereal d)) a`,
  REWRITE_TAC[lib_ereal_sub] THEN LIB_EREAL_ARITH_TAC);;

let RH_EXCHANGE_CANCEL_EREAL_LE_SUB = prove
 (`!a b d. lib_ereal_le (lib_ereal_add a (lib_ereal d)) b
           ==> lib_ereal_le a (lib_ereal_sub b (lib_ereal d))`,
  REWRITE_TAC[lib_ereal_sub] THEN LIB_EREAL_ARITH_TAC);;

let RH_LOCAL_DATA_MASK_CANCEL = prove
 (`!(r:A ring) (k:B ring) p D TT M y h w.
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        rh_mask_valid M /\ y IN ring_carrier (rh_bose_signals r TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        rh_bose_read r TT y h /\
        (!P. rh_pl_fun (rh_mask_profile M) P < rh_pl_fun h P) /\
        rh_local_data_balanced r k p D (rh_bose_mask r TT M y)
          (rh_bose_weight_rename k (rh_bose_l TT) ixinl w)
        ==> rh_local_data_balanced r k p D TT w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_local_data_balanced] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `rh_mask_dummy M` o MATCH_MP RH_LOCAL_DATA_REL_SUB) THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] RH_LOCAL_DATA_REL_MONO)) THEN
  CONJ_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_local_data_admissible] THEN STRIP_TAC THEN
  REWRITE_TAC[] THENL
   [ASM_SMT_TAC[RH_EXCHANGE_CANCEL_EREAL_LE_SUB; RH_MASK_LAW];
    MATCH_MP_TAC RH_EXCHANGE_CANCEL_EREAL_SUB_LE THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `H:pricing`;
                   `t:real`; `TT:(A)rh_bose`; `w:idx->(idx->num)->B`; `M:rh_mask`;
                   `y:idx->(idx->num)->A`; `h:pl`]
           (CONJUNCT1(CONJUNCT2 RH_MASK_LAW))) THEN
    ASM_SIMP_TAC[RH_EXCHANGE_CANCEL_INTEGRAL_ZERO; RH_EXCHANGE_CANCEL_EREAL_ADD_ZERO]]);;

let RH_LOCAL_DATA_MASK_ZERO_CANCEL = prove
 (`!(r:A ring) (k:B ring) p D TT M w.
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        rh_mask_valid M /\ w IN ring_carrier (rh_bose_weights k TT) /\
        rh_local_data_balanced r k p D
          (rh_bose_mask r TT M (ring_0 (rh_bose_signals r TT)))
          (rh_bose_weight_rename k (rh_bose_l TT) ixinl w)
        ==> rh_local_data_balanced r k p D TT w`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_LOCAL_DATA_MASK_CANCEL THEN
  MAP_EVERY EXISTS_TAC [`M:rh_mask`; `ring_0 (rh_bose_signals (r:A ring) (TT:(A)rh_bose))`;
                        `rh_pl_add (rh_mask_profile M) (rh_pl_const (&1))`] THEN
  ASM_REWRITE_TAC[RING_0; RH_BOSE_READ_ZERO; RH_PL_ADD_APPLY; RH_PL_CONST_APPLY] THEN
  REAL_ARITH_TAC);;
