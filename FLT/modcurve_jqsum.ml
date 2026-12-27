(* ========================================================================= *)
(* The q-expansion of the modular invariant j as a sum over the integers.    *)
(*                                                                           *)
(* Statement:                                                                *)
(* - for z in the upper half plane, the Laurent series modular_jq over Q     *)
(*   (FLT/modcurve_jq.ml) evaluated at q = nome 1 z sums                     *)
(*   unconditionally (family_sums) over the integers to j(z) = E_4(z)^3 /    *)
(*   Delta(z) (klein_j, Modular/klein_j.ml). The proof shifts                *)
(*   MODULAR_JQ_JINV_SUMS (FLT/modcurve_curve.ml)                            *)
(*   by q^-1, after absolute convergence (QEXPANSION_ABSCONV) turns the      *)
(*   series into an unconditional sum.                                       *)
(*                                                                           *)
(* The theorem: HASSUM_JQ_QPARAM.                                            *)
(*                                                                           *)
(* No new constants. The file needs FLT/modcurve_curve.ml,                   *)
(* FLT/modcurve_qparam.ml and FLT/modcurve_jq.ml.                            *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 9 theorems of this file are kept.    *)

needs "FLT/modcurve_curve.ml";;
needs "FLT/modcurve_qparam.ml";;
needs "FLT/modcurve_jq.ml";;

let HASSUM_JQ_QPARAM_SUP = prove
 (`!f:int->complex l.
      (!x. ~(x IN IMAGE (\n:num. &n - &1:int) (from 0)) ==> f x = vec 0) /\
      (f family_sums l) (IMAGE (\n:num. &n - &1:int) (from 0))
      ==> (f family_sums l) (:int)`,
  ASM_SMT_TAC[FAMILY_SUMS_SUPERSET]);;

let HASSUM_JQ_QPARAM = prove
 (`!z. z IN upper_halfplane
      ==> ((\m:int. Cx(laurent_coeff rational_field m
                         (modular_jq rational_field)) *
                    nome (&1) (Cx(real_of_int m) * z))
           family_sums (eisenstein_e 4 z pow 3 / modular_discriminant z))
               (:int)`,
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[GSYM klein_j] THEN
  SUBGOAL_THEN
   `((\m. Cx(real_of_int(coeff m modular_jnum)) * nome (&1) z pow m)
     family_sums (nome (&1) z * klein_j z)) (from 0)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `family_summable (from 0)
        (\m. Cx(real_of_int(coeff m modular_jnum)) * nome (&1) z pow m)`
    MP_TAC THENL
     [MATCH_MP_TAC USUMMABLE_REAL_SUMMABLE THEN
      EXISTS_TAC
       `\m. norm(Cx(real_of_int(coeff m modular_jnum)) *
                 nome (&1) z pow m)` THEN
      BETA_TAC THEN REWRITE_TAC[REAL_LE_REFL; REAL_SUMMABLE; o_DEF] THEN
      MATCH_MP_TAC QEXPANSION_ABSCONV THEN
      EXISTS_TAC `\w. nome (&1) w * klein_j w` THEN
      ASM_SIMP_TAC[MODULAR_JQ_JINV_SUMS; REAL_LT_01];
      ASM_SMT_TAC[USUMS_USUM; FAMILY_SUMS_SERIES; SERIES_UNIQUE;
        MODULAR_JQ_JINV_SUMS]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `inv(nome (&1) z)` o
                MATCH_MP FAMILY_SUMS_COMPLEX_LMUL) THEN
  SUBGOAL_THEN `inv(nome (&1) z) * nome (&1) z * klein_j z = klein_j z`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`&1:real`; `z:complex`] NOME_NZ) THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC HASSUM_JQ_QPARAM_SUP THEN CONJ_TAC THENL
   [ASM_SMT_TAC[MODULAR_JQ; FIELD_RATIONAL_FIELD; IN_IMAGE; IN_FROM;
     RATIONAL_FIELD_CLAUSES; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN from 0 /\ y IN from 0 /\
          (\n:num. &n - &1:int) x = (\n:num. &n - &1:int) y ==> x = y`
  (fun th -> REWRITE_TAC[MATCH_MP FAMILY_SUMS_REINDEX th]) THENL
   [REWRITE_TAC[INT_ARITH `a - &1:int = b - &1 <=> a = b`; INT_OF_NUM_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT] FAMILY_SUMS_EQ)) THEN
  REWRITE_TAC[IN_FROM; LE_0; o_DEF] THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[CONJUNCT2(MATCH_MP MODULAR_JQ FIELD_RATIONAL_FIELD);
              INT_ARITH `&n - &1 + &1:int = &n`; INT_POS; NUM_OF_INT_OF_NUM;
              RATIONAL_FIELD_OF_INT] THEN
  SUBGOAL_THEN
   `nome (&1) (Cx(real_of_int(&n - &1)) * z) =
    inv(nome (&1) z) * nome (&1) z pow n`
  SUBST1_TAC THENL
   [REWRITE_TAC[nome; COMPLEX_DIV_1; int_sub_th; int_of_num_th;
                GSYM CEXP_N; GSYM CEXP_NEG; GSYM CEXP_ADD] THEN
    AP_TERM_TAC THEN REWRITE_TAC[CX_SUB] THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[COMPLEX_MUL_AC]]);;

let RING_HOMOMORPHISM_RATIONAL_CX = prove
 (`ring_homomorphism(rational_field,complex_ring) Cx`,
  ASM_SIMP_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES; COMPLEX_RING_CLAUSES;
    SUBSET; IN_UNIV; CX_ADD; CX_MUL; CX_NEG]);;
