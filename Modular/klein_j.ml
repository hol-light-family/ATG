(* ========================================================================= *)
(* The modular invariant j.                                                  *)
(*                                                                           *)
(*   klein_j z = eisenstein_e 4 z pow 3 / modular_discriminant z             *)
(*                                                                           *)
(* that is, j = E_4^3 / Delta = 1/q + 744 + ..., with q = nome (&1) z, in    *)
(* the classical normalization.                                              *)
(*                                                                           *)
(* Main results:                                                             *)
(*   HOLOMORPHIC_ON_KLEIN_J, KLEIN_J_FRACTIONAL_LINEAR (with                 *)
(*     KLEIN_J_PERIODIC): j is holomorphic on the upper half-plane and       *)
(*     invariant under the modular group.                                    *)
(*   LIM_NOME_MUL_KLEIN_J: q j tends to 1 at +i oo (a simple pole).          *)
(*   MODULAR_INVARIANT_POLYNOMIAL_KLEIN_J: a holomorphic function f on the   *)
(*     upper half-plane that is invariant under the modular group and such   *)
(*     that q^n f is bounded at +i oo is a polynomial of degree at most n in *)
(*     j.                                                                    *)
(*                                                                           *)
(* Method. The polynomials in j are found by induction on n. If q^(n+1) f    *)
(* tends to a at +i oo, then the function f - a j^(n+1) is again invariant,  *)
(* and q^n times it is bounded at +i oo                                      *)
(* (HOLOMORPHIC_PERIODIC_DIV_NOME_BOUNDED); for n = 0 the function is        *)
(* constant (MODULAR_INVARIANT_BOUNDED_CONSTANT).                            *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 39 theorems of this file are kept.  *)

needs "Modular/discriminant.ml";;
needs "Modular/modular_action.ml";;
needs "Multivariate/cauchy.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The modular invariant: holomorphy and invariance.                         *)
(* ------------------------------------------------------------------------- *)

let klein_j = new_definition
 `klein_j z = eisenstein_e 4 z pow 3 / modular_discriminant z`;;

let HOLOMORPHIC_ON_KLEIN_J = prove
 (`klein_j holomorphic_on upper_halfplane`,
  GEN_REWRITE_TAC LAND_CONV [GSYM ETA_AX] THEN REWRITE_TAC[klein_j] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
  ASM_SMT_TAC[HOLOMORPHIC_ON_MODULAR_DISCRIMINANT;
    MODULAR_DISCRIMINANT_NONZERO; HOLOMORPHIC_ON_POW;
    HOLOMORPHIC_ON_EISENSTEIN_E]);;

let KLEIN_J_FRACTIONAL_LINEAR = prove
 (`!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
         ==> klein_j(fractional_linear g z) = klein_j z`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[klein_j;
    MODULAR_DISCRIMINANT_FRACTIONAL_LINEAR] THEN
  MP_TAC(SPEC `4` EISENSTEIN_E_MODULAR_FORM) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MODULAR_FORMS_LEVEL_ONE] THEN
  DISCH_THEN(MP_TAC o SPECL [`g:int^2^2`; `z:complex`] o
    CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[modular_slash; COMPLEX_ZPOW_NUM] THEN
  SUBGOAL_THEN
   `~(automorphy_factor g z = Cx(&0)) /\ ~(modular_discriminant z = Cx(&0))`
  MP_TAC THENL
   [ASM_SIMP_TAC[AUTOMORPHY_FACTOR_NONZERO_MODULAR;
                 MODULAR_DISCRIMINANT_NONZERO];
    CONV_TAC COMPLEX_FIELD]);;

let KLEIN_J_NOME_EQ = prove
 (`!w z. nome (&1) w = nome (&1) z ==> klein_j w = klein_j z`,
  SIMP_TAC[klein_j; eisenstein_e; MODULAR_DISCRIMINANT_NOME_CEXP]);;

let KLEIN_J_TRANSLATION = prove
 (`!n z. integer n ==> klein_j(z + Cx n) = klein_j z`,
  ASM_SMT_TAC[KLEIN_J_NOME_EQ; NOME_ADD_INTEGER_PERIOD]);;

let KLEIN_J_PERIODIC = prove
 (`!z. klein_j(z + Cx(&1)) = klein_j z`,
  SIMP_TAC[KLEIN_J_TRANSLATION; INTEGER_CLOSED]);;

(* ------------------------------------------------------------------------- *)
(* The simple pole at +i oo.                                                 *)
(* ------------------------------------------------------------------------- *)

let LIM_NOME_MUL_KLEIN_J = prove
 (`((\z. nome (&1) z * klein_j z) --> Cx(&1)) at_im_posinfinity`,
  SUBGOAL_THEN
   `(\z. nome (&1) z * klein_j z) =
    (\z. eisenstein_e 4 z pow 3 / (modular_discriminant z / nome (&1) z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; klein_j; complex_div; COMPLEX_INV_MUL;
                COMPLEX_INV_INV] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`at_im_posinfinity`; `\z. eisenstein_e 4 z pow 3`;
    `\z. modular_discriminant z / nome (&1) z`;
    `Cx(&1) pow 3`; `Cx(&1)`] LIM_COMPLEX_DIV) THEN
  REWRITE_TAC[LIM_MODULAR_DISCRIMINANT_DIV_NOME; COMPLEX_POW_ONE;
              COMPLEX_DIV_1; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  ASM_SMT_TAC[LIM_COMPLEX_POW; LIM_EISENSTEIN_E; COMPLEX_POW_ONE]);;

let KLEIN_J_POLE = prove
 (`!B. eventually (\z. B <= norm(klein_j z)) at_im_posinfinity`,
  GEN_TAC THEN
  MP_TAC(SPEC `Cx(abs B + &1)` (MATCH_MP LIM_COMPLEX_LMUL
   (MATCH_MP LIM_NOME_AT_IM_POSINFINITY REAL_LT_01))) THEN
  MP_TAC LIM_NOME_MUL_KLEIN_J THEN
  REWRITE_TAC[LIM_AT_IM_POSINFINITY; EVENTUALLY_AT_IM_POSINFINITY] THEN
  DISCH_THEN(MP_TAC o SPEC `&1 / &2`) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  DISCH_THEN(X_CHOOSE_TAC `b0:real`) THEN
  DISCH_THEN(MP_TAC o SPEC `&1 / &2`) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  DISCH_THEN(X_CHOOSE_TAC `b1:real`) THEN
  EXISTS_TAC `max b0 b1` THEN X_GEN_TAC `z:complex` THEN
  REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`)) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; dist; COMPLEX_SUB_RZERO] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
              REAL_ARITH `abs(abs x + &1) = abs x + &1`] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `norm(nome (&1) z) * (abs B + &1) <
    norm(nome (&1) z) * norm(klein_j z)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC(REAL_ARITH
     `!h. a * q < h /\ h < x ==> q * a < x`) THEN
    EXISTS_TAC `&1 / &2` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `&1` COMPLEX_NORM_CX) THEN
    UNDISCH_TAC `norm(nome (&1) z * klein_j z - Cx(&1)) < &1 / &2` THEN
    REWRITE_TAC[REAL_ABS_NUM] THEN CONV_TAC NORM_ARITH;
    SIMP_TAC[REAL_LT_LMUL_EQ; COMPLEX_NORM_NZ; NOME_NZ] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The expansion in powers of the nome: q j = 1 + 744 q + ...                *)
(* ------------------------------------------------------------------------- *)

let KLEIN_J_QSERIES = prove
 (`!z. z IN upper_halfplane
       ==> ((\n. qcoefficient (&1) (\z. nome (&1) z * klein_j z) n *
                 nome (&1) z pow n)
            sums nome (&1) z * klein_j z) (from 0) /\
           ((\n. qcoefficient (&1) (\z. nome (&1) z * klein_j z) n *
                 nome (&1) z pow n / nome (&1) z)
            sums klein_j z) (from 0)`,
  MP_TAC(ISPECL [`&1`; `klein_j`; `&0`; `1`]
    HOLOMORPHIC_PERIODIC_QSERIES_POLE) THEN
  REWRITE_TAC[REAL_LT_01; GSYM upper_halfplane; HOLOMORPHIC_ON_KLEIN_J;
              KLEIN_J_PERIODIC; COMPLEX_POW_1; IN_UPPER_HALFPLANE] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC LIM_IMP_EVENTUALLY_BOUNDED THEN EXISTS_TAC `Cx(&1)` THEN
  REWRITE_TAC[LIM_NOME_MUL_KLEIN_J]);;

(* ------------------------------------------------------------------------- *)
(* Surjectivity.                                                             *)
(* ------------------------------------------------------------------------- *)

let LIM_INV_KLEIN_J_SUB = prove
 (`!c. ((\z. inv(klein_j z - c)) --> Cx(&0)) at_im_posinfinity`,
  GEN_TAC THEN REWRITE_TAC[LIM_AT_IM_POSINFINITY] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `norm(c:complex) + inv e + &1` KLEIN_J_POLE) THEN
  REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:real` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[dist; COMPLEX_SUB_RZERO; COMPLEX_NORM_INV] THEN
  DISCH_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
  MATCH_MP_TAC REAL_LT_INV2 THEN ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC NORM_ARITH);;

let KLEIN_J_SURJECTIVE = prove
 (`!c. ?z. z IN upper_halfplane /\ klein_j z = c`,
  GEN_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o
    REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`]) THEN
  MP_TAC(SPEC `\z. inv(klein_j z - c)`
    MODULAR_INVARIANT_BOUNDED_CONSTANT) THEN
  REWRITE_TAC[NOT_IMP] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_INV THEN
    ASM_SIMP_TAC[COMPLEX_SUB_0] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX; HOLOMORPHIC_ON_KLEIN_J];
    SIMP_TAC[KLEIN_J_FRACTIONAL_LINEAR];
    MATCH_MP_TAC LIM_IMP_EVENTUALLY_BOUNDED THEN EXISTS_TAC `Cx(&0)` THEN
    REWRITE_TAC[LIM_INV_KLEIN_J_SUB];
    DISCH_THEN(X_CHOOSE_TAC `a:complex`) THEN
    SUBGOAL_THEN `a = Cx(&0)` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC(ISPEC `at_im_posinfinity` LIM_UNIQUE) THEN
      EXISTS_TAC `\z. inv(klein_j z - c)` THEN
      REWRITE_TAC[TRIVIAL_LIMIT_AT_IM_POSINFINITY; LIM_INV_KLEIN_J_SUB] THEN
      MATCH_MP_TAC LIM_EVENTUALLY THEN
      MP_TAC EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `ii`) THEN
      ASM_SIMP_TAC[II_IN_UPPER_HALFPLANE; COMPLEX_INV_EQ_0;
                   COMPLEX_SUB_0]]]);;

(* ------------------------------------------------------------------------- *)
(* Holomorphic functions on the upper half-plane that are invariant under    *)
(* the modular group and have at most a pole at +i oo are polynomials in j.  *)
(* ------------------------------------------------------------------------- *)

let MODULAR_INVARIANT_POLYNOMIAL_KLEIN_J = prove
 (`!f n. f holomorphic_on upper_halfplane /\
         (!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
                ==> f(fractional_linear g z) = f z) /\
         (?B. eventually (\z. norm(nome (&1) z pow n * f z) <= B)
                         at_im_posinfinity)
         ==> ?c. !z. z IN upper_halfplane
                     ==> f z = vsum (0..n) (\i. c i * klein_j z pow i)`,
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN INDUCT_TAC THEN
  X_GEN_TAC `f:complex->complex` THENL
   [REWRITE_TAC[complex_pow; COMPLEX_MUL_LID; VSUM_SING_NUMSEG;
                COMPLEX_MUL_RID] THEN
    DISCH_THEN(X_CHOOSE_TAC `a:complex` o
      MATCH_MP MODULAR_INVARIANT_BOUNDED_CONSTANT) THEN
    EXISTS_TAC `\i:num. a:complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inv") ASSUME_TAC)) THEN
  SUBGOAL_THEN `!z. &0 < Im z ==> (f:complex->complex)(z + Cx(&1)) = f z`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULAR_GROUP_GENERATORS; FRACTIONAL_LINEAR_T;
     IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  ABBREV_TAC `a = qcoefficient (&1) (\z. nome (&1) z pow SUC n * f z) 0` THEN
  SUBGOAL_THEN
   `((\z. nome (&1) z pow SUC n * f z) --> a) at_im_posinfinity`
  ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN MATCH_MP_TAC HOLOMORPHIC_PERIODIC_LIMIT THEN
    EXISTS_TAC `&0` THEN
    ASM_SIMP_TAC[REAL_LT_01; GSYM upper_halfplane; NOME_ADD_PERIOD;
      HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_POW; ETA_AX; HOLOMORPHIC_ON_NOME];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `\z. (f:complex->complex) z - a * klein_j z pow SUC n`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_MUL;
        HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_POW; HOLOMORPHIC_ON_KLEIN_J];
      ASM_SIMP_TAC[KLEIN_J_FRACTIONAL_LINEAR];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`&1`;
      `\z. nome (&1) z pow SUC n * (f z - a * klein_j z pow SUC n)`;
      `&0`] HOLOMORPHIC_PERIODIC_DIV_NOME_BOUNDED) THEN
    REWRITE_TAC[REAL_LT_01; GSYM upper_halfplane] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_SIMP_TAC[HOLOMORPHIC_ON_POW;
          ETA_AX; HOLOMORPHIC_ON_NOME; HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_MUL;
          HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_KLEIN_J];
        ASM_SIMP_TAC[NOME_ADD_PERIOD; KLEIN_J_PERIODIC];
        SUBGOAL_THEN
         `(\z. nome (&1) z pow SUC n * (f z - a * klein_j z pow SUC n)) =
          (\z. nome (&1) z pow SUC n * f z -
               a * (nome (&1) z * klein_j z) pow SUC n)`
        SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; COMPLEX_POW_MUL] THEN
          CONV_TAC COMPLEX_RING;
          ALL_TAC] THEN
        SUBGOAL_THEN `Cx(&0) = a - a * Cx(&1) pow SUC n` SUBST1_TAC THENL
         [REWRITE_TAC[COMPLEX_POW_ONE] THEN CONV_TAC COMPLEX_RING;
          ALL_TAC] THEN
        ASM_SIMP_TAC[LIM_SUB; LIM_COMPLEX_LMUL; LIM_COMPLEX_POW;
          LIM_NOME_MUL_KLEIN_J]];
      SIMP_TAC[CONJUNCT2 complex_pow; NOME_NZ;
        COMPLEX_FIELD `~(q = Cx(&0)) ==> ((q * x) * y) / q = x * y`]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:num->complex`) THEN
  EXISTS_TAC `\i. if i = SUC n then a else (c:num->complex) i` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THEN
  SUBGOAL_THEN
   `vsum (0..n) (\i. (if i = SUC n then a else c i) * klein_j z pow i) =
    vsum (0..n) (\i. c i * klein_j z pow i)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[VSUM_EQ_NUMSEG];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* At +i oo, q^n times a polynomial of degree at most n in j tends to the    *)
(* coefficient of j^n, since q j tends to 1.                                 *)
(* ------------------------------------------------------------------------- *)

let LIM_NOME_POW_MUL_POLYFUN_KLEIN_J = prove
 (`!c n. ((\z. nome (&1) z pow n * vsum (0..n) (\i. c i * klein_j z pow i))
          --> c n) at_im_posinfinity`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[VSUM_SING_NUMSEG; complex_pow; COMPLEX_MUL_LID;
                COMPLEX_MUL_RID; LIM_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THEN
  SUBGOAL_THEN
   `(\z. nome (&1) z pow SUC n *
         (vsum (0..n) (\i. c i * klein_j z pow i) +
          c (SUC n) * klein_j z pow SUC n)) =
    (\z. nome (&1) z *
         nome (&1) z pow n * vsum (0..n) (\i. c i * klein_j z pow i) +
         c (SUC n) * (nome (&1) z * klein_j z) pow SUC n)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; COMPLEX_POW_MUL; complex_pow] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\z. nome (&1) z *
          nome (&1) z pow n * vsum (0..n) (\i. c i * klein_j z pow i) +
          c (SUC n) * (nome (&1) z * klein_j z) pow SUC n)
     --> Cx(&0) * c n + c (SUC n) * Cx(&1) pow SUC n) at_im_posinfinity`
  MP_TAC THENL
   [MATCH_MP_TAC LIM_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIM_COMPLEX_MUL THEN
      ASM_SIMP_TAC[ETA_AX; LIM_NOME_AT_IM_POSINFINITY; REAL_LT_01];
      MATCH_MP_TAC LIM_COMPLEX_LMUL THEN MATCH_MP_TAC LIM_COMPLEX_POW THEN
      REWRITE_TAC[LIM_NOME_MUL_KLEIN_J]];
    REWRITE_TAC[COMPLEX_POW_ONE; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID;
                COMPLEX_MUL_RID]]);;
