(* ========================================================================= *)
(* Box expansion: elementary scale inequalities for one step size. For a     *)
(* length s >= 1000 and a scale L, the step increment is d = L / (8 s);      *)
(* abc_transport_box_aux_scales s L d records s >= 1000, L = 8 s d and       *)
(* d >= 100 s^2, and the theorems below are the real inequalities used by    *)
(* the box geometry (ABC/abc_transport_box_dilation.ml,                      *)
(* ABC/abc_transport_box_boundary.ml, ABC/abc_transport_box_main.ml).        *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The ceiling of x is written (minimal n. x <= &n), the least natural     *)
(*   number at least x (0 for x <= 0), as elsewhere in RH/ and ABC/.         *)
(* - abc_transport_box_aux_scales s L d is a predicate, the conjunction of   *)
(*   the three conditions.                                                   *)
(* - The length s is a natural number, cast to the reals as &s.              *)
(* - abc_transport_box_aux_set_pow grp S n is the pointwise power S^n of a   *)
(*   set S in a group grp (S^0 = 1 and S^(n+1) = S S^n with group_setmul),   *)
(*   used by ABC/abc_transport_box_dilation.ml and                           *)
(*   ABC/abc_transport_box_word.ml, neither of which loads the other.        *)
(* Priority: real.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 18 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Exponential estimates.                                                    *)
(* ------------------------------------------------------------------------- *)

let ABC_TRANSPORT_BOX_AUX_ONE_PLUS_EXP_LE = prove
 (`!x. &0 <= x ==> &1 + exp x <= exp(&1 + x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_EXP_ADD] THEN
  MP_TAC(SPEC `&1` REAL_EXP_LE_X) THEN MP_TAC(SPEC `x:real` REAL_EXP_LE_X) THEN
  MP_TAC(SPEC `x:real` REAL_EXP_POS_LT) THEN
  SPEC_TAC(`exp x`,`e:real`) THEN SPEC_TAC(`exp(&1)`,`c:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `&2 * e` THEN
  ASM_SMT_TAC[REAL_LE_RMUL]);;

let ABC_TRANSPORT_BOX_AUX_CEIL = prove
 (`!x. &0 <= x
       ==> x <= &(minimal n. x <= &n) /\ &(minimal n. x <= &n) < x + &1`,
  ASM_SMT_TAC[MINIMAL; REAL_ARCH_SIMPLE; REAL_OF_NUM_SUB]);;

let ABC_TRANSPORT_BOX_AUX_CEIL_EXP_LE = prove
 (`!x. &0 <= x ==> &(minimal n. exp x <= &n) <= exp(&1 + x)`,
  ASM_SMT_TAC[ABC_TRANSPORT_BOX_AUX_ONE_PLUS_EXP_LE;
    ABC_TRANSPORT_BOX_AUX_CEIL; REAL_EXP_POS_LE]);;

let ABC_TRANSPORT_BOX_AUX_BUDGET_LENGTH = prove
 (`!s. &1000 <= &s ==> (&s + &1) pow 2 * &8 pow s <= exp(&s pow 2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `exp(&s) pow 2 * exp(&7) pow s` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL2; REAL_POW_LE; REAL_POW_LE2;
     REAL_EXP_LE_X];
    REWRITE_TAC[GSYM REAL_EXP_N; GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE;
      REAL_POW_2] THEN
    MP_TAC(SPECL [`&9`; `&s`; `&s`] REAL_LE_RMUL) THEN
    ASM_REAL_ARITH_TAC]);;

let ABC_TRANSPORT_BOX_AUX_BUDGET_CARD = prove
 (`!s L. &1000 <= s /\ &1 <= L
         ==> (s + &1) pow 2 * (&1 + s * L) <= &4 * s pow 3 * L`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&2 * s pow 2) * (&2 * (s * L))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    SUBGOAL_THEN `&1 <= s * L` ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `&1 * &1` THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    REWRITE_TAC[REAL_POW_2] THEN
    MP_TAC(SPECL [`&1000`; `s:real`; `s:real`] REAL_LE_RMUL) THEN
    ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The scales s, L, d.                                                       *)
(* ------------------------------------------------------------------------- *)

let abc_transport_box_aux_scales = new_definition
 `abc_transport_box_aux_scales (s:num) (L:real) (d:real) <=>
        &1000 <= &s /\ L = &8 * &s * d /\ &100 * &s pow 2 <= d`;;

let ABC_TRANSPORT_BOX_AUX_SCALES_OF_GE = prove
 (`!s L. 1000 <= s /\ &s pow 4 <= L
         ==> abc_transport_box_aux_scales s L (L / (&8 * &s))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_transport_box_aux_scales] THEN
  SUBGOAL_THEN `&1000 <= &s` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &8 * &s` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `&0 < &8 * &s` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  TRANS_TAC REAL_LE_TRANS `&s pow 4` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= &s pow 3` ASSUME_TAC THENL
   [SIMP_TAC[REAL_POW_LE; REAL_POS]; ALL_TAC] THEN
  MP_TAC(SPECL [`&1000`; `&s`; `&s pow 3`] REAL_LE_RMUL) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let ABC_TRANSPORT_BOX_AUX_SCALES_FACTS = prove
 (`!s L d. abc_transport_box_aux_scales s L d
           ==> &1000 <= &s /\ &100000 <= d /\ &100 * &s <= d /\
               &8000 * d <= L /\ &0 <= d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_transport_box_aux_scales] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&1000 * &s <= &s pow 2` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_2; REAL_LE_RMUL]; ALL_TAC] THEN
  SUBGOAL_THEN `&1000 * d <= &s * d` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let ABC_TRANSPORT_BOX_AUX_SCALES_L_ONE = prove
 (`!s L d. abc_transport_box_aux_scales s L d ==> &1 <= L`,
  ASM_SMT_TAC[ABC_TRANSPORT_BOX_AUX_SCALES_FACTS]);;

let ABC_TRANSPORT_BOX_AUX_SCALES_L_NONNEG = prove
 (`!s L d. abc_transport_box_aux_scales s L d ==> &0 <= L`,
  ASM_SMT_TAC[ABC_TRANSPORT_BOX_AUX_SCALES_FACTS]);;

let ABC_TRANSPORT_BOX_AUX_SCALES_GAP_SIZE = prove
 (`!s L d. abc_transport_box_aux_scales s L d ==> &1 + (L + d) <= &2 * L`,
  ASM_SMT_TAC[ABC_TRANSPORT_BOX_AUX_SCALES_FACTS]);;

let ABC_TRANSPORT_BOX_AUX_SCALES_CONJ_BUDGET = prove
 (`!s L d.
        abc_transport_box_aux_scales s L d
        ==> (&s + ((&s + L / &4) + (--L + L / &4))) + L / &4 <= --d`,
  ASM_SMT_TAC[ABC_TRANSPORT_BOX_AUX_SCALES_FACTS]);;

let ABC_TRANSPORT_BOX_AUX_SCALES_BOUNDARY_BUDGET = prove
 (`!s L d w.
        abc_transport_box_aux_scales s L d
        ==> ((&(minimal n. exp(d / &2) <= &n) * (&s + &1) pow 2) * &2) *
            exp((&s - d) + w) <= exp w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP ABC_TRANSPORT_BOX_AUX_SCALES_FACTS) THEN
  STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `((exp(&1 + d / &2) * exp(&s) pow 2) *
    exp(&1)) * exp((&s - d) + w)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_POW_2;
      REAL_LE_MUL2; ABC_TRANSPORT_BOX_AUX_CEIL_EXP_LE;
      REAL_POW_LE2; REAL_EXP_LE_X];
    REWRITE_TAC[GSYM REAL_EXP_N; GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
    ASM_REAL_ARITH_TAC]);;

let ABC_TRANSPORT_BOX_AUX_SCALES_PREFIX_BUDGET = prove
 (`!s L d n.
        abc_transport_box_aux_scales s L d /\ &n <= exp(&s pow 2)
        ==> (&1 + &n * ((&s + &1) * exp(&1 + d))) pow (s + 1)
            <= exp(L / &4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ABC_TRANSPORT_BOX_AUX_SCALES_FACTS) THEN
  STRIP_TAC THEN
  UNDISCH_TAC `abc_transport_box_aux_scales s L d` THEN
  REWRITE_TAC[abc_transport_box_aux_scales] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `exp(&1 + (&s pow 2 + (&s + (&1 + d)))) pow (s + 1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL; REAL_EXP_POS_LE];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `&1 + exp(&s pow 2) * (exp(&s) * exp(&1 + d))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LADD; REAL_LE_MUL2; REAL_LE_MUL;
       REAL_EXP_LE_X];
      ASM_SMT_TAC[REAL_EXP_ADD; ABC_TRANSPORT_BOX_AUX_ONE_PLUS_EXP_LE;
        REAL_POW_LE]];
    REWRITE_TAC[GSYM REAL_EXP_N; REAL_EXP_MONO_LE] THEN
    SUBGOAL_THEN `&100 * &s pow 3 <= &s * d` ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `&s * &100 * &s pow 2` THEN
      ASM_SMT_TAC[REAL_LE_LMUL];
      ALL_TAC] THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Pointwise powers of a set in a group, shared by                           *)
(* ABC/abc_transport_box_dilation.ml and ABC/abc_transport_box_word.ml.      *)
(* ------------------------------------------------------------------------- *)

let abc_transport_box_aux_set_pow = define
 `(!(grp:G group) (S:G->bool).
        abc_transport_box_aux_set_pow grp S 0 = {group_id grp}) /\
  (!(grp:G group) (S:G->bool) n.
        abc_transport_box_aux_set_pow grp S (SUC n) =
        group_setmul grp S (abc_transport_box_aux_set_pow grp S n))`;;
