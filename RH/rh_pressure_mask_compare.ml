(* ========================================================================= *)
(* Normalization and comparison for mask families. By the lower bound of the *)
(* mask law, after subtracting the dummy costs, adding masks can only        *)
(* increase pressure (RH_BOSE_PRESS_LE_NORM_PRESS); so to bound the          *)
(* normalized pressure of a family M by that of N it suffices to bound M     *)
(* relative to the system with N already applied                             *)
(* (RH_BOSE_NORM_PRESS_COMPARE).                                             *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_mask_law.ml, RH/rh_pressure_mask_reindex.ml).    *)
(*  - The mask law is not a hypothesis: the proofs cite its lower bound,     *)
(*    the first conjunct of the theorem RH_MASK_LAW                          *)
(*    (RH/rh_pressure_mask_proof.ml), at the coefficient and field types;    *)
(*    the typing is explicit (valid pricing, 0 < t, valid system with FINITE *)
(*    labels and rows, weight in the weight ring); the mask families are     *)
(*    indexed by FINITE sets As, Bs of idx with valid masks and typed        *)
(*    signals; the sum of the dummy costs of the second family is the sum    *)
(*    over Bs.                                                               *)
(*  - The added term C of RH_BOSE_NORM_PRESS_COMPARE is an extended real,    *)
(*    C:lib_ereal.                                                           *)
(*  - Internal: RH_BOSE_COMPARE_... (shifts of extended reals by reals, the  *)
(*    induction over the finite family behind RH_BOSE_PRESS_LE_NORM_PRESS).  *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_pressure_mask_reindex.ml";;
needs "RH/rh_pressure_mask_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: extended reals shifted by reals, and the induction.      *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_COMPARE_CASES_TAC =
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun v -> STRIP_ASSUME_TAC(SPEC v LIB_EREAL_CASES))
    [`a:lib_ereal`; `b:lib_ereal`] THEN
  ASM_REWRITE_TAC[lib_ereal_sub; lib_ereal_neg; lib_ereal_add; lib_ereal_le;
                  LIB_EREAL_INJ; LIB_EREAL_DISTINCT] THEN
  REAL_ARITH_TAC;;

let RH_BOSE_COMPARE_LE_SUB = prove
 (`!a b c. lib_ereal_le (lib_ereal_add a (lib_ereal c)) b
           ==> lib_ereal_le a (lib_ereal_sub b (lib_ereal c))`,
  RH_BOSE_COMPARE_CASES_TAC);;

let RH_BOSE_COMPARE_ADD_LE = prove
 (`!a b c. lib_ereal_le a (lib_ereal_sub b (lib_ereal c))
           ==> lib_ereal_le (lib_ereal_add a (lib_ereal c)) b`,
  RH_BOSE_COMPARE_CASES_TAC);;

let RH_BOSE_COMPARE_SUB_MONO = prove
 (`!a b c. lib_ereal_le a b
           ==> lib_ereal_le (lib_ereal_sub a (lib_ereal c))
                            (lib_ereal_sub b (lib_ereal c))`,
  RH_BOSE_COMPARE_CASES_TAC);;

let RH_BOSE_COMPARE_SUB_ADD_COMM = prove
 (`!a b c. lib_ereal_add (lib_ereal_sub a (lib_ereal c)) b =
           lib_ereal_sub (lib_ereal_add a b) (lib_ereal c)`,
  RH_BOSE_COMPARE_CASES_TAC);;

let RH_BOSE_COMPARE_INDUCT = prove
 (`!As. FINITE As
        ==> !(r:A ring) (k:B ring) pr t TT w M z.
              rh_pricing r k pr /\ &0 < t /\
              rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
              w IN ring_carrier (rh_bose_weights k TT) /\
              (!i. i IN As ==> rh_mask_valid (M i) /\
                               z i IN ring_carrier (rh_bose_signals r TT))
              ==> lib_ereal_le (rh_bose_press k TT pr t w)
                               (rh_bose_norm_press r k TT pr t As M z w)`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_NORM_PRESS_EMPTY; LIB_EREAL_LE_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:idx`; `s:idx->bool`] THEN STRIP_TAC THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`;
                 `t:real`; `TT:(A)rh_bose`; `w:idx->(idx->num)->B`;
                 `(x:idx) INSERT s`; `M:idx->rh_mask`; `z:idx->idx->(idx->num)->A`;
                 `x:idx`] RH_BOSE_NORM_PRESS_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; IN_INSERT]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `((x:idx) INSERT s) DELETE x = s` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_COMPARE_LE_SUB THEN
  TRANS_TAC LIB_EREAL_LE_TRANS `rh_bose_press (k:B ring) (rh_bose_mask (r:A ring) TT
    ((M:idx->rh_mask) x) ((z:idx->idx->(idx->num)->A) x)) pr t (rh_bose_weight_rename k
    (rh_bose_l (TT:(A)rh_bose)) ixinl w)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(CONJUNCT1 RH_MASK_LAW) THEN ASM_SIMP_TAC[IN_INSERT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`r:A ring`; `k:B ring`; `pr:pricing`; `t:real`;
    `rh_bose_mask (r:A ring) TT ((M:idx->rh_mask) x)
       ((z:idx->idx->(idx->num)->A) x)`;
    `rh_bose_weight_rename (k:B ring) (rh_bose_l (TT:(A)rh_bose)) ixinl w`;
    `M:idx->rh_mask`;
    `\j. rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl
           ((z:idx->idx->(idx->num)->A) j)`]) THEN
  ASM_SMT_TAC[RH_BOSE_REINDEX_MASK_PROJ; RH_BOSE_MASK; TR_BASIC_FINITE_IXSUM; rh_mask_valid;
    rh_bose_weights;
    RH_BOSE_REINDEX_WEIGHT_INL; rh_bose_signals; RH_BOSE_REINDEX_SIGNAL_INL]);;

let RH_BOSE_PRESS_LE_NORM_PRESS = prove
 (`!(r:A ring) (k:B ring) pr t TT w As M z.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        FINITE As /\
        (!i. i IN As ==> rh_mask_valid (M i) /\
                         z i IN ring_carrier (rh_bose_signals r TT))
        ==> lib_ereal_le (rh_bose_press k TT pr t w)
                         (rh_bose_norm_press r k TT pr t As M z w)`,
  ASM_SMT_TAC[RH_BOSE_COMPARE_INDUCT]);;

let RH_BOSE_NORM_PRESS_ADD_LE = prove
 (`!(r:A ring) (k:B ring) pr t TT w As M z Bs N y.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        FINITE As /\
        (!i. i IN As ==> rh_mask_valid (M i) /\
                         z i IN ring_carrier (rh_bose_signals r TT)) /\
        FINITE Bs /\
        (!j. j IN Bs ==> rh_mask_valid (N j) /\
                         y j IN ring_carrier (rh_bose_signals r TT))
        ==> lib_ereal_le
              (lib_ereal_add (rh_bose_norm_press r k TT pr t As M z w)
                 (lib_ereal (sum Bs (\j. rh_mask_dummy (N j) t))))
              (rh_bose_norm_press r k (rh_bose_masks r TT Bs N y) pr t As M
                 (\i. rh_signal_rename r (rh_bose_l TT) ixinl (z i))
                 (rh_bose_weight_rename k (rh_bose_l TT) ixinl w))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_bose_norm_press; RH_BOSE_REINDEX_MASKS_PROJ;
    RH_BOSE_COMPARE_SUB_ADD_COMM] THEN
  MATCH_MP_TAC RH_BOSE_COMPARE_SUB_MONO THEN
  ASM_SIMP_TAC[GSYM RH_BOSE_PRESS_MASKS_MASKS_COMM] THEN
  ASM_SMT_TAC[RH_BOSE_COMPARE_ADD_LE; RH_BOSE_PRESS_LE_NORM_PRESS; rh_bose_norm_press;
    RH_BOSE_REINDEX_MASKS_PROJ; rh_mask_valid; RH_BOSE_MASKS; TR_BASIC_FINITE_IXSUM;
    TR_BASIC_FINITE_IXSIGMA; rh_bose_weights; RH_BOSE_REINDEX_WEIGHT_INL; rh_bose_signals;
    RH_BOSE_REINDEX_SIGNAL_INL]);;

let RH_BOSE_NORM_PRESS_COMPARE = prove
 (`!(r:A ring) (k:B ring) pr t TT w As M z Bs N y C.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        FINITE As /\
        (!i. i IN As ==> rh_mask_valid (M i) /\
                         z i IN ring_carrier (rh_bose_signals r TT)) /\
        FINITE Bs /\
        (!j. j IN Bs ==> rh_mask_valid (N j) /\
                         y j IN ring_carrier (rh_bose_signals r TT)) /\
        lib_ereal_le
          (rh_bose_norm_press r k (rh_bose_masks r TT Bs N y) pr t As M
             (\i. rh_signal_rename r (rh_bose_l TT) ixinl (z i))
             (rh_bose_weight_rename k (rh_bose_l TT) ixinl w))
          (lib_ereal_add
             (rh_bose_press k (rh_bose_masks r TT Bs N y) pr t
                (rh_bose_weight_rename k (rh_bose_l TT) ixinl w))
             C)
        ==> lib_ereal_le (rh_bose_norm_press r k TT pr t As M z w)
                         (lib_ereal_add (rh_bose_norm_press r k TT pr t Bs N y w)
                                        C)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [rh_bose_norm_press] THEN
  REWRITE_TAC[RH_BOSE_COMPARE_SUB_ADD_COMM] THEN
  MATCH_MP_TAC RH_BOSE_COMPARE_LE_SUB THEN
  TRANS_TAC LIB_EREAL_LE_TRANS `rh_bose_norm_press (r:A ring) (k:B ring) (rh_bose_masks r TT
    Bs N y) pr t As M (\i. rh_signal_rename r (rh_bose_l (TT:(A)rh_bose)) ixinl
    ((z:idx->idx->(idx->num)->A) i)) (rh_bose_weight_rename k (rh_bose_l TT) ixinl w)` THEN
  ASM_SIMP_TAC[RH_BOSE_NORM_PRESS_ADD_LE]);;
