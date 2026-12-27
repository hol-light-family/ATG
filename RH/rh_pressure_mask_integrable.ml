(* ========================================================================= *)
(* Strict inequalities between PL functions persist near a point             *)
(* (RH_PL_EVENTUALLY_LT); positive parts of differences that vanish near the *)
(* origin (RH_PL_INTEGRABLE_EXCESS), and the dummy profile of a mask         *)
(* (RH_MASK_INTEGRABLE_DUMMY_PROFILE), are integrable for the Bose measure.  *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_measure_defs.ml, RH/rh_pressure_mask_basic.ml).  *)
(*  - That f is integrable for the Bose measure at t is                      *)
(*    rh_bose_integrable t f.                                                *)
(*  - That a property holds near x (x itself included) is written with a     *)
(*    ball: ?e. &0 < e /\ !p. norm(p - x) < e ==> ...                        *)
(*  - The positive part of f p - g p is max (f p - g p) (&0); the row y of   *)
(*    M as a function is rh_pair_eval (rh_mask_row M y); the masks are valid *)
(*    (rh_mask_valid M).                                                     *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_mask_affine.ml";;
needs "RH/rh_pressure_measure_hinge.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_PL_EVENTUALLY_LT = prove
 (`!(f:pl) (g:pl) (x:real^2).
        rh_pl_fun f x < rh_pl_fun g x
        ==> ?e. &0 < e /\
                !p. norm(p - x) < e ==> rh_pl_fun f p < rh_pl_fun g p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `f:pl` RH_PL_EXISTS_LIPSCHITZ) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `g:pl` RH_PL_EXISTS_LIPSCHITZ) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(rh_pl_fun g x - rh_pl_fun f x) / (a + b + &1)` THEN
  ASM_SMT_TAC[REAL_LT_RDIV_EQ; NORM_POS_LE]);;

let RH_PL_INTEGRABLE_EXCESS = prove
 (`!(f:pl) (g:pl) t.
        rh_pl_fun f (vec 0) < rh_pl_fun g (vec 0)
        ==> rh_bose_integrable t (\p. max (rh_pl_fun f p - rh_pl_fun g p) (&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\p. max (rh_pl_fun f p - rh_pl_fun g p) (&0)) =
    rh_pl_fun (rh_pl_sup (rh_pl_sub f g) rh_pl_zero)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; RH_PL_SUP_APPLY; RH_PL_SUB_APPLY; RH_PL_ZERO_APPLY];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_PL_INTEGRABLE_BOSE THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP RH_PL_EVENTUALLY_LT) THEN
  ASM_SMT_TAC[VECTOR_SUB_RZERO; RH_PL_SUP_APPLY; RH_PL_SUB_APPLY;
    RH_PL_ZERO_APPLY]);;

let RH_MASK_EVENTUALLY_FINITE = prove
 (`!(s:K->bool) (P:K->real^2->bool) (x:real^2).
        FINITE s /\
        (!j. j IN s ==> ?e. &0 < e /\ !p. norm(p - x) < e ==> P j p)
        ==> ?e. &0 < e /\ !p. norm(p - x) < e ==> !j. j IN s ==> P j p`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN EXISTS_TAC `&1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let RH_MASK_EVENTUALLY_SIDE_PROFILE = prove
 (`!(M:rh_mask) y.
        rh_mask_valid M /\ y IN rh_mask_y M
        ==> ?e. &0 < e /\
                !p. norm(p:real^2) < e
                    ==> rh_pl_fun (rh_mask_side_profile M y) p =
                        rh_pair_eval (rh_mask_row M y) p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_mask_valid]) THEN
  MP_TAC(ISPECL [`rh_mask_j M y`;
                 `\j p. rh_pair_eval (rh_mask_side M y j) p <
                        rh_pair_eval (rh_mask_row M y) p`;
                 `vec 0:real^2`] RH_MASK_EVENTUALLY_FINITE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_PL_EVENTUALLY_LT; RH_PAIR_PL_APPLY; RH_PAIR_APPLY_ZERO];
    ALL_TAC] THEN
  REWRITE_TAC[VECTOR_SUB_RZERO] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `e:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:real^2` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[RH_MASK_ROW_LE; rh_pl_le; RH_PAIR_PL_APPLY]] THEN
  REWRITE_TAC[rh_mask_side_profile] THEN
  ASM_SIMP_TAC[RH_PL_FIN_SUP_APPLY; TR_BASIC_FINITE_IXOPTION; ixoption;
    NOT_INSERT_EMPTY] THEN MATCH_MP_TAC RH_FIN_SUP_LE THEN
  ASM_SIMP_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE;
    NOT_INSERT_EMPTY] THEN
  ASM_SMT_TAC[RH_MASK_SIDE_FACET_NONE; RH_MASK_SIDE_FACET_SOME;
              RH_PAIR_PL_APPLY; TR_BASIC_FINITE_IXOPTION; ixoption]);;

let RH_MASK_EVENTUALLY_PROFILE = prove
 (`!M:rh_mask.
        rh_mask_valid M
        ==> ?e. &0 < e /\
                !p. norm(p:real^2) < e
                    ==> rh_pl_fun (rh_mask_profile M) p =
                        rh_pl_fun (rh_mask_head_profile M) p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_mask_valid]) THEN
  MP_TAC(ISPECL [`rh_mask_y M`;
                 `\y p. rh_pl_fun (rh_mask_head_profile M) p <
                        rh_pl_fun (rh_mask_side_profile M y) p`;
                 `vec 0:real^2`] RH_MASK_EVENTUALLY_FINITE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_PL_EVENTUALLY_LT; RH_MASK_HEAD_PROFILE_LT;
      RH_MASK_ROW_LE; rh_pl_le; RH_PAIR_PL_APPLY; RH_PAIR_APPLY_ZERO];
    ALL_TAC] THEN
  REWRITE_TAC[VECTOR_SUB_RZERO] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `e:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:real^2` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_MASK_PROFILE_LE_HEAD; rh_pl_le];
    ALL_TAC] THEN
  REWRITE_TAC[rh_mask_profile] THEN
  SUBGOAL_THEN `FINITE (ixoption (rh_mask_y M)) /\
                ~(ixoption (rh_mask_y M) = {})` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXOPTION; ixoption; NOT_INSERT_EMPTY];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PL_FIN_INF_APPLY] THEN ASM_SIMP_TAC[RH_LE_FIN_INF; ixoption;
    FORALL_IN_INSERT; FORALL_IN_IMAGE; RH_MASK_CLAUSE_NONE; RH_MASK_CLAUSE_SOME;
    REAL_LE_REFL; REAL_LT_IMP_LE]);;

let RH_MASK_INTEGRABLE_DUMMY_PROFILE = prove
 (`!(M:rh_mask) t.
        rh_mask_valid M
        ==> rh_bose_integrable t (rh_pl_fun (rh_mask_dummy_profile M))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_PL_INTEGRABLE_BOSE THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_mask_valid]) THEN
  MP_TAC(SPEC_ALL RH_MASK_EVENTUALLY_PROFILE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`rh_mask_y M`;
                 `\y p. rh_pl_fun (rh_mask_side_profile M y) p =
                        rh_pair_eval (rh_mask_row M y) p`;
                 `vec 0:real^2`] RH_MASK_EVENTUALLY_FINITE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[VECTOR_SUB_RZERO; RH_MASK_EVENTUALLY_SIDE_PROFILE];
    REWRITE_TAC[VECTOR_SUB_RZERO]] THEN
  ASM_SMT_TAC[RH_MASK_DUMMY_PROFILE_APPLY; SUM_EQ_0]);;
