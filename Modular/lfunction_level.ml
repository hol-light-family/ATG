(* ========================================================================= *)
(* Growth and the cusps: a criterion in terms of growth for the cusp forms   *)
(* of a subgroup of finite index of the modular group.                       *)
(*                                                                           *)
(* For a subgroup G of finite index of the modular group (G subgroup_of      *)
(* modular_group /\ FINITE(group_cosets modular_group G)) and a function f   *)
(* that is invariant under G in weight k (modular_slash k g f z = f z for g  *)
(* in G and z in the upper half-plane):                                      *)
(*   MODULAR_SLASH_GROWTH, LIM_NULL_MODULAR_SLASH_GROWTH: if                 *)
(*     |f(z)| <= K Im(z)^-d for Im z <= 1, then for x in the modular group   *)
(*     with nonzero lower left entry the slash of f by x is O(Im(z)^(d-k))   *)
(*     for Im z >= 1; so it tends to 0 at +i oo if d < k.                    *)
(*   IN_CUSP_FORMS_GROWTH: so a holomorphic f with such a bound is a cusp    *)
(*     form for G if d < k and it tends to 0 at +i oo.                       *)
(*                                                                           *)
(* Method. The slash of f by x is periodic, and on a vertical strip the      *)
(* automorphy factor of x is comparable to Im z.                             *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 45 theorems of this file are kept.   *)

needs "Modular/hecke.ml";;
needs "Modular/eisenstein.ml";;
needs "Multivariate/zeta.ml";;
needs "Algebra/matrix_modules.ml";;
needs "Modular/congruence_forms.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

let MODULAR_SLASH_GROWTH_LEMMA_1 = prove
 (`!M s y N. &0 < y /\ y <= N /\ N <= M * y
             ==> N rpow s <= max (&1) (M rpow s) * y rpow s`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `&0 <= s` THENL
   [TRANS_TAC REAL_LE_TRANS `(M * y) rpow s` THEN ASM_SMT_TAC[RPOW_LE2;
     RPOW_MUL; REAL_LE_RMUL; RPOW_POS_LE];
    TRANS_TAC REAL_LE_TRANS `y rpow s` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RPOW_NEG; REAL_LE_INV2; RPOW_POS_LT; RPOW_LE2];
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      ASM_SMT_TAC[REAL_LE_RMUL; RPOW_POS_LE]]]);;

(* ------------------------------------------------------------------------- *)
(* Growth. If f is invariant under a subgroup G of finite index and          *)
(* |f(z)| <= K Im(z)^-d for Im z <= 1, then for x in the modular group with  *)
(* nonzero lower left entry the slash of f by x is O(Im(z)^(d-k)) for        *)
(* Im z >= 1 (it is periodic, and on a vertical strip the automorphy factor  *)
(* is comparable to Im z). So it tends to 0 at +i oo if d < k. Hence a       *)
(* criterion for cusp forms in terms of growth.                              *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_GROWTH = prove
 (`!k G f K d x.
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z) /\
        (!z. z IN upper_halfplane /\ Im z <= &1
             ==> norm(f z) <= K * inv(Im z) rpow d) /\
        x IN group_carrier modular_group /\ ~(x$2$1 = &0)
        ==> ?L. !z. &1 <= Im z
                    ==> norm(modular_slash k x f z) <=
                        L * Im z rpow (d - real_of_int k)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `w = modular_cusp_width G (x:int^2^2)` THEN
  SUBGOAL_THEN `1 <= w` ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULAR_CUSP_WIDTH_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. &0 < Im z
        ==> modular_slash k x f (z + Cx(&w)) = modular_slash k x f z`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULAR_SLASH_PERIODIC; int_of_num_th; IN_UPPER_HALFPLANE;
     subgroup_of; MODULAR_CUSP_WIDTH];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= K` ASSUME_TAC THENL
   [ASM_SMT_TAC[II_IN_UPPER_HALFPLANE; IM_II; REAL_INV_1; RPOW_ONE;
     NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (x:int^2^2) = &1`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM IN_MODULAR_GROUP]; ALL_TAC] THEN
  ABBREV_TAC `c1 = real_of_int((x:int^2^2)$2$1)` THEN
  ABBREV_TAC `c2 = real_of_int((x:int^2^2)$2$2)` THEN
  SUBGOAL_THEN `&1 <= abs c1` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `M = abs c1 * (&w + &1) + abs c2` THEN
  EXISTS_TAC `K * max (&1) (M rpow (&2 * d - real_of_int k))` THEN
  SUBGOAL_THEN
   `!z. &0 <= Re z /\ Re z <= &w /\ &1 <= Im z
        ==> norm(modular_slash k x f z) <=
            (K * max (&1) (M rpow (&2 * d - real_of_int k))) *
            Im z rpow (d - real_of_int k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `J = automorphy_factor x z` THEN
    SUBGOAL_THEN `Re J = c1 * Re z + c2 /\ Im J = c1 * Im z`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[automorphy_factor; RE_ADD; RE_MUL_CX; RE_CX; IM_ADD;
       IM_MUL_CX; IM_CX];
      ALL_TAC] THEN
    SUBGOAL_THEN `Im z <= norm(J:complex)` ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `abs(Im J)` THEN
      ASM_SIMP_TAC[COMPLEX_NORM_GE_RE_IM; REAL_ABS_MUL;
        REAL_ARITH `&0 < x ==> abs x = x`] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `norm(J:complex) <= M * Im z` ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `abs(Re J) + abs(Im J)` THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_LE_RE_IM] THEN
      SUBGOAL_THEN
       `abs(c1 * Re z + c2) <= (abs c1 * &w + abs c2) * Im z /\
        abs(c1 * Im z) = abs c1 * Im z`
      MP_TAC THENL
       [CONJ_TAC THENL
         [TRANS_TAC REAL_LE_TRANS `abs c1 * &w + abs c2` THEN CONJ_TAC THENL
           [MATCH_MP_TAC(REAL_ARITH
             `abs(x) <= a ==> abs(x + d) <= a + abs d`) THEN
            ASM_SMT_TAC[REAL_ABS_MUL; REAL_LE_LMUL];
            GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
            ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL]];
          REWRITE_TAC[REAL_ABS_MUL] THEN AP_TERM_TAC THEN
          ASM_REAL_ARITH_TAC];
        EXPAND_TAC "M" THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < norm(J:complex)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `fractional_linear x z IN upper_halfplane` ASSUME_TAC THENL
     [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; INT_LT_01];
      ALL_TAC] THEN
    SUBGOAL_THEN `Im(fractional_linear x z) <= &1` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_POW_LT; REAL_MUL_LID;
        IM_FRACTIONAL_LINEAR; int_of_num_th] THEN
      TRANS_TAC REAL_LE_TRANS `Im z pow 2` THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_POW_2] THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[modular_slash; COMPLEX_NORM_DIV; COMPLEX_NORM_ZPOW] THEN
    TRANS_TAC REAL_LE_TRANS
     `(K * inv(Im z / norm(J:complex) pow 2) rpow d) /
      norm(J:complex) zpow k` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_DIV2_EQ; REAL_ZPOW_LT; IM_FRACTIONAL_LINEAR];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_INV_DIV] THEN
    SUBGOAL_THEN
     `(K * (norm(J:complex) pow 2 / Im z) rpow d) / norm J zpow k =
      K * norm J rpow (&2 * d - real_of_int k) * Im z rpow (--d)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[real_div; RPOW_MUL; RPOW_INV; RPOW_NEG; RPOW_POW; RPOW_RPOW;
       RPOW_ZPOW; RPOW_SUB];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `Im z rpow (d - real_of_int k) =
      Im z rpow (&2 * d - real_of_int k) * Im z rpow (--d)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_RMUL; MODULAR_SLASH_GROWTH_LEMMA_1;
      RPOW_POS_LE];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`modular_slash k x f`; `&w:real`; `&0`]
    PERIODIC_INTEGER_MULTIPLE_HALFPLANE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`--floor(Re z / &w)`; `z:complex`]) THEN
  ASM_SMT_TAC[INTEGER_NEG; FLOOR; RE_ADD; IM_ADD; RE_CX; IM_CX;
    REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ]);;

let LIM_NULL_MODULAR_SLASH_GROWTH = prove
 (`!k G f K d x.
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z) /\
        (!z. z IN upper_halfplane /\ Im z <= &1
             ==> norm(f z) <= K * inv(Im z) rpow d) /\
        d < real_of_int k /\
        x IN group_carrier modular_group /\ ~(x$2$1 = &0)
        ==> (modular_slash k x f --> Cx(&0)) at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL MODULAR_SLASH_GROWTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `L:real`) THEN
  REWRITE_TAC[LIM_AT_IM_POSINFINITY; dist; COMPLEX_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC `s = real_of_int k - d` THEN
  SUBGOAL_THEN `&0 <= (abs L / e) rpow inv s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LE; REAL_LE_DIV; REAL_ABS_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  EXISTS_TAC `&1 + (abs L / e) rpow inv s` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= Im z /\ &0 < Im z` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex` o
    check (can (find_term ((=) `L:real`)) o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b < e ==> a <= b ==> a < e`) THEN
  SUBGOAL_THEN `d - real_of_int k = --s` SUBST1_TAC THENL
   [EXPAND_TAC "s" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[RPOW_NEG] THEN
  SUBGOAL_THEN `abs L / e < Im z rpow s` ASSUME_TAC THENL
   [TRANS_TAC REAL_LET_TRANS `((abs L / e) rpow inv s) rpow s` THEN
    ASM_SMT_TAC[RPOW_RPOW; REAL_LE_DIV; REAL_MUL_LINV; RPOW_POW; RPOW_LT2];
    ALL_TAC] THEN
  ASM_SMT_TAC[real_div; REAL_LT_LDIV_EQ; RPOW_POS_LT]);;

let IN_CUSP_FORMS_GROWTH = prove
 (`!k G f K d.
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
        f holomorphic_on upper_halfplane /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z) /\
        (!z. z IN upper_halfplane /\ Im z <= &1
             ==> norm(f z) <= K * inv(Im z) rpow d) /\
        d < real_of_int k /\ (f --> Cx(&0)) at_im_posinfinity
        ==> f IN cusp_forms k G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[IN_CUSP_FORMS] THEN
  ASM_SMT_TAC[LIM_MODULAR_SLASH_UPPER_TRIANGULAR_GEN; complex_div;
    COMPLEX_MUL_LZERO; IN_MODULAR_GROUP; LIM_NULL_MODULAR_SLASH_GROWTH]);;
