(* ========================================================================= *)
(* Library support of Beal/beal_degree_multinomial.ml and                    *)
(* Beal/beal_degree_action.ml: the multinomial coefficient                   *)
(* (BEAL_DEG_MULTINOMIAL_SPEC, BEAL_DEG_MULTINOMIAL_POS) and the             *)
(* multinomial theorem for the coefficients of a power of the sum of the     *)
(* variables (BEAL_DEG_MULTINOMIAL_COEFF).                                   *)
(*                                                                           *)
(*   beal_deg_multinomial s f     (sum_{i in s} f i)! / prod_{i in s} (f i)! *)
(*                                                                           *)
(* Encoding: s is a set s:B->bool with FINITE s in the statements; the       *)
(* quotient is DIV on num (exact: BEAL_DEG_MULTINOMIAL_SPEC). Polynomials    *)
(* as in Beal/beal_lib_pa.ml: the sum of the variables is                    *)
(* ring_sum (poly_ring k s) s (\i. poly_var k i), its power is ring_pow of   *)
(* poly_ring k s, the coefficient at m is the application to m.              *)
(* Inputs: Library/ringtheory.ml through Beal/pbeal_prelude.ml.              *)
(* Used in Beal/beal_degree_multinomial.ml (BEAL_DEG_VP_MULTINOMIAL_LE,      *)
(* BEAL_DEG_AV_MULTINOMIAL) and Beal/beal_degree_action.ml                   *)
(* (BEAL_DEG_HOMOG_FROM_HUB).                                                *)
(* Proofs: the product of the factorials divides the factorial of the sum    *)
(* (BEAL_DEG_MULTINOMIAL_DIVIDES, by BINOM_FACT); the coefficient theorem    *)
(* by induction on d from the recursion of the multinomial coefficients      *)
(* (BEAL_DEG_MULTINOMIAL_STEP: the sum over the i with m i > 0 of the        *)
(* coefficients of m with one X_i removed is the coefficient of m;           *)
(* BEAL_DEG_MULTINOMIAL_DIV_VAR) and TR_MV_POLYNOMIAL_COEFF_X_MUL_APPLY. No  *)
(* file outside the prelude is needed (RH_EXCHANGE_MULTINOMIAL of            *)
(* RH/rh_pressure_exchange_coeff.ml is the same theorem multiplied by the    *)
(* product of the factorials; that file is not loaded).                      *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let beal_deg_multinomial = new_definition
 `beal_deg_multinomial (s:B->bool) (f:B->num) =
    FACT (nsum s f) DIV nproduct s (\i. FACT (f i))`;;

let BEAL_DEG_MULTINOMIAL_DIVIDES = prove
 (`!(f:B->num) (s:B->bool).
        FINITE s ==> nproduct s (\i. FACT (f i)) divides FACT (nsum s f)`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[NPRODUCT_CLAUSES; NSUM_CLAUSES] THEN
  ASM_SMT_TAC[DIVIDES_REFL; DIVIDES_MUL2; BINOM_FACT;
    DIVIDES_RMUL]);;

let BEAL_DEG_MULTINOMIAL_SPEC = prove
 (`!(s:B->bool) (f:B->num).
        FINITE s
        ==> nproduct s (\i. FACT (f i)) * beal_deg_multinomial s f =
            FACT (nsum s f)`,
  ASM_SMT_TAC[beal_deg_multinomial; DIVIDES_DIV_MULT;
    BEAL_DEG_MULTINOMIAL_DIVIDES]);;

let BEAL_DEG_MULTINOMIAL_POS = prove
 (`!(s:B->bool) (f:B->num). FINITE s ==> 0 < beal_deg_multinomial s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ARITH_RULE `0 < n <=> ~(n = 0)`] THEN
  ASM_SMT_TAC[BEAL_DEG_MULTINOMIAL_SPEC; FACT_NZ]);;

let BEAL_DEG_MULTINOMIAL_DIV_VAR = prove
 (`!(s:V->bool) (m:V->num) i.
        FINITE s /\ i IN s /\ ~(m i = 0)
        ==> nsum s m = nsum s (monomial_div m (monomial_var i)) + 1 /\
            nproduct s (\j. FACT (m j)) =
            m i * nproduct s (\j. FACT (monomial_div m (monomial_var i) j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `m' = monomial_div (m:V->num) (monomial_var i)` THEN
  SUBGOAL_THEN `!j:V. m' j = if j = i then m j - 1 else m j` ASSUME_TAC THENL
   [ASM_SMT_TAC[monomial_div; monomial_var];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`m:V->num`; `s:V->bool`; `i:V`] NSUM_DELETE) THEN
    ASM_SMT_TAC[NSUM_DELETE; NSUM_EQ];
    MP_TAC(ISPECL [`\j:V. FACT (m j)`; `s:V->bool`; `i:V`]
      NPRODUCT_DELETE) THEN
    MP_TAC(ISPECL [`\j:V. FACT (m' j)`; `s:V->bool`; `i:V`]
      NPRODUCT_DELETE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    SUBGOAL_THEN
     `nproduct (s DELETE i)
        (\j:V. FACT (if j = i then m j - 1 else m j)) =
      nproduct (s DELETE i) (\j. FACT (m j))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC NPRODUCT_EQ THEN SIMP_TAC[IN_DELETE]; ALL_TAC] THEN
    ASM_SMT_TAC[FACT]]);;

let BEAL_DEG_MULTINOMIAL_STEP = prove
 (`!(s:V->bool) (m:V->num).
        FINITE s /\ ~(nsum s m = 0)
        ==> nsum s (\i. if m i = 0 then 0
                        else beal_deg_multinomial s
                               (monomial_div m (monomial_var i))) =
            beal_deg_multinomial s m`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `P = nproduct s (\j:V. FACT (m j))` THEN
  SUBGOAL_THEN `~(P = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN ASM_SIMP_TAC[NPRODUCT_EQ_0; FACT_NZ]; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[EQ_MULT_RCANCEL]
   `!p:num. ~(p = 0) /\ a * p = b * p ==> a = b`) THEN
  EXISTS_TAC `P:num` THEN ASM_REWRITE_TAC[GSYM NSUM_RMUL] THEN
  MP_TAC(ISPECL [`s:V->bool`; `m:V->num`] BEAL_DEG_MULTINOMIAL_SPEC) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [MULT_SYM] THEN
  DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS `nsum s (\i:V. m i * FACT (nsum s m - 1))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[NSUM_EQ; BEAL_DEG_MULTINOMIAL_DIV_VAR; BEAL_DEG_MULTINOMIAL_SPEC;
     MULT_AC];
    ASM_SMT_TAC[NSUM_RMUL; FACT]]);;

let BEAL_DEG_MULTINOMIAL_COEFF = prove
 (`!(k:A ring) (s:V->bool) (d:num) (m:V->num).
        FINITE s /\ monomial s m
        ==> ring_pow (poly_ring k s)
              (ring_sum (poly_ring k s) s (\i. poly_var k i)) d m =
            if monomial_deg m = d
            then ring_of_num k (beal_deg_multinomial s m)
            else ring_0 k`,
  GEN_TAC THEN GEN_TAC THEN
  ASM_CASES_TAC `FINITE (s:V->bool)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!m:V->num. monomial s m ==> nsum s m = monomial_deg m`
  ASSUME_TAC THENL
   [REWRITE_TAC[monomial; monomial_deg] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NSUM_SUPERSET THEN
    ASM_REWRITE_TAC[monomial_vars; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `sx = ring_sum (poly_ring (k:A ring) (s:V->bool)) s (\i. poly_var k i)` THEN
  INDUCT_TAC THEN X_GEN_TAC `m:V->num` THEN DISCH_TAC THENL
   [REWRITE_TAC[ring_pow; POLY_RING_CLAUSES; poly_1; poly_const] THEN
    MP_TAC(ISPECL [`s:V->bool`; `m:V->num`] MONOMIAL_DEG_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[beal_deg_multinomial; monomial_1; NSUM_0;
      FACT; NPRODUCT_ONE] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[RING_OF_NUM_1];
    ALL_TAC] THEN
  ABBREV_TAC
   `Z = ring_pow (poly_ring (k:A ring) (s:V->bool)) (sx:(V->num)->A) d` THEN
  SUBGOAL_THEN `(Z:(V->num)->A) IN ring_carrier (poly_ring k s)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POW; RING_SUM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ring_pow] THEN
  SUBGOAL_THEN
   `ring_mul (poly_ring (k:A ring) (s:V->bool)) sx Z =
    ring_sum (poly_ring k s) s
      (\i. ring_mul (poly_ring k s) (poly_var k i) Z)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_SUM_RMUL; POLY_VAR];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_SUM o rator o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; POLY_VAR];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[el 6 (CONJUNCTS POLY_RING_CLAUSES)] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:V->bool`] TR_MV_POLYNOMIAL_COEFF_X_MUL_APPLY) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:A ring) (s:V->bool)
      (\i:V. if monomial_deg (m:V->num) = SUC d
             then ring_of_num k
                    (if m i = 0 then 0
                     else beal_deg_multinomial s
                            (monomial_div m (monomial_var i)))
             else ring_0 k)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_OF_NUM_0; BEAL_DEG_MULTINOMIAL_DIV_VAR;
     MONOMIAL_DIV];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_SUM_0; RING_OF_NUM_NSUM; BEAL_DEG_MULTINOMIAL_STEP]);;

type_invention_error := false;;
