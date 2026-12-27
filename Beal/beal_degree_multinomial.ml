(* ========================================================================= *)
(* A nonarchimedean absolute value with v(p) < 1 on the natural numbers      *)
(* (v(m) = v(p)^(v_p(m)): BEAL_DEG_AV_NAT), the bound of the p-adic          *)
(* valuation of a multinomial coefficient by #s t + (sum f)/t for every      *)
(* t > 0 (BEAL_DEG_VP_MULTINOMIAL_LE), and the resulting lower bound of the  *)
(* absolute value of a multinomial coefficient (BEAL_DEG_AV_MULTINOMIAL).    *)
(*                                                                           *)
(*   beal_deg_defect p m               the defect of Legendre's bound,       *)
(*                                     m / (p - 1) - index p (FACT m), with  *)
(*                                     the lemmas BEAL_DEG_DEFECT_NONNEG,    *)
(*                                     _STEP, _LE_NAT, _LE                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A field with an absolute value is k:A ring with field k and v:A->real   *)
(*   with absolute_value k v (ANT/dedekind_absolute.ml); a nonarchimedean    *)
(*   one has nonarchimedean_absolute_value k v (which contains               *)
(*   absolute_value k v); characteristic zero is ring_char k = 0.            *)
(* - The natural number m in the field is ring_of_num k m.                   *)
(* - The p-adic valuation of m is index p m (0 at m = 0); the factorial is   *)
(*   FACT m; division of natural numbers is m DIV p.                         *)
(* - The multinomial coefficient is beal_deg_multinomial s f                 *)
(*   (Beal/beal_degree_support_multinomial.ml); s is a set s:B->bool with    *)
(*   FINITE s, and #s is CARD s.                                             *)
(* - log (v p) is log at a positive argument: v(p) > 0 because p is prime    *)
(*   and the characteristic is 0 (the hypotheses of                          *)
(*   BEAL_DEG_AV_MULTINOMIAL).                                               *)
(* BEAL_DEG_AV_NAT is NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM_INDEX of     *)
(* FLT/finiteplacelog.ml.                                                    *)
(* Inputs: Beal/beal_degree_support_multinomial.ml; ANT/dedekind_absolute.ml *)
(* and Library/prime.ml through Beal/pbeal_prelude.ml;                       *)
(* FLT/finiteplacelog.ml (the theorem above).                                *)
(* Lemmas of the library for the proofs: INDEX_FACT, INDEX_FACT_ALT,         *)
(* INDEX_FACT_PRIME_MULT (Library/prime.ml: Legendre's formula and           *)
(* index p (FACT (p * n)) = n + index p (FACT n)), INDEX_MUL.                *)
(* Two further lemmas of this file: BEAL_DEG_INDEX_FACT_DIV                  *)
(* (index p (FACT m) = m DIV p + index p (FACT (m DIV p))) and               *)
(* BEAL_DEG_INDEX_FACT_LE (index p (FACT m) * (p - 1) <= m).                 *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 12 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_degree_support_multinomial.ml";;
needs "FLT/finiteplacelog.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let beal_deg_defect = new_definition
 `beal_deg_defect (p:num) (m:num) =
    &m / (&p - &1) - &(index p (FACT m))`;;

(* ------------------------------------------------------------------------- *)
(* v(n) = v(p)^(index p n) (NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM_INDEX  *)
(* of the same file).                                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_DEG_AV_NAT = prove
 (`!(k:A ring) (v:A->real) p n.
        field k /\ nonarchimedean_absolute_value k v /\ prime p /\
        v(ring_of_num k p) < &1 /\ ~(n = 0)
        ==> v(ring_of_num k n) = v(ring_of_num k p) pow (index p n)`,
  MATCH_ACCEPT_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM_INDEX);;

(* ------------------------------------------------------------------------- *)
(* The defect of Legendre's bound.                                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_DEG_INDEX_FACT_DIV = prove
 (`!p m. prime p
         ==> index p (FACT m) = m DIV p + index p (FACT (m DIV p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `p:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = m DIV p` THEN ABBREV_TAC `r = m MOD p` THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  ASM_SIMP_TAC[GSYM INDEX_FACT_PRIME_MULT; INDEX_FACT] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV o LAND_CONV)
   [MULT_SYM] THEN
  SIMP_TAC[NSUM_ADD_SPLIT; ARITH_RULE `1 <= n + 1`; EQ_ADD_LCANCEL_0] THEN
  MATCH_MP_TAC NSUM_EQ_0_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[INDEX_EQ_0] THEN DISJ2_TAC THEN
  REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `q < c /\ c < q + 1` MP_TAC THENL [ALL_TAC; ARITH_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC(MESON[LT_MULT_LCANCEL]
   `(p:num) * a < p * b ==> a < b`) THEN
  ASM_ARITH_TAC);;

let BEAL_DEG_INDEX_FACT_LE = prove
 (`!p m. prime p ==> index p (FACT m) * (p - 1) <= m`,
  GEN_TAC THEN ASM_CASES_TAC `prime p` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `m = 0` THENL
   [ASM_SIMP_TAC[FACT; INDEX_1; MULT_CLAUSES; LE_REFL]; ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_DEG_INDEX_FACT_DIV]);;

let BEAL_DEG_DEFECT_NONNEG = prove
 (`!(p:num) m. prime p ==> &0 <= beal_deg_defect p m`,
  ASM_SMT_TAC[beal_deg_defect; PRIME_GE_2; REAL_LE_RDIV_EQ;
    BEAL_DEG_INDEX_FACT_LE; REAL_OF_NUM_LE;
    REAL_OF_NUM_MUL; REAL_OF_NUM_SUB]);;

let BEAL_DEG_DEFECT_STEP = prove
 (`!(p:num) m.
        prime p ==> beal_deg_defect p m <= beal_deg_defect p (m DIV p) + &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_deg_defect] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  MP_TAC(SPEC_ALL BEAL_DEG_INDEX_FACT_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  SUBGOAL_THEN `&0 < &p - &1` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_SUB_LT; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&m + &1 <= &p + &p * &(m DIV p)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_OF_NUM_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `a <= b + q + &1 ==> a - (q + i) <= b - i + &1`) THEN
  SUBGOAL_THEN
   `&(m DIV p) / (&p - &1) + &(m DIV p) + &1 =
    (&(m DIV p) + (&(m DIV p) + &1) * (&p - &1)) / (&p - &1)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < &p - &1` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN ASM_REAL_ARITH_TAC);;

let BEAL_DEG_DEFECT_LE_NAT = prove
 (`!(p:num) m (s:num).
        prime p ==> beal_deg_defect p m <= &s + &m / (&s + &1)`,
  GEN_TAC THEN ASM_CASES_TAC `prime p` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN INDUCT_TAC THEN
  X_GEN_TAC `m:num` THENL
   [REWRITE_TAC[REAL_ADD_LID; REAL_DIV_1; beal_deg_defect] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= i /\ x <= m ==> x - i <= m`) THEN
    ASM_SMT_TAC[REAL_LE_SUB_LADD; REAL_OF_NUM_ADD; REAL_OF_NUM_LE;
      REAL_LE_LDIV_EQ; REAL_MUL_RID; REAL_LE_LMUL; REAL_POS];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_DEG_DEFECT_STEP) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m DIV p`) THEN
  SUBGOAL_THEN `&(m DIV p) / (&s + &1) <= &m / (&(SUC s) + &1)` MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN REAL_ARITH_TAC] THEN
  SIMP_TAC[GSYM REAL_OF_NUM_SUC; RAT_LEMMA4;
    REAL_ARITH `&0 <= s ==> &0 < s + &1`;
    REAL_POS] THEN
  SUBGOAL_THEN `&2 * &(m DIV p) <= &m` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
    MP_TAC(SPECL [`m:num`; `p:num`] DIVISION) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
     (ARITH_RULE `(m:num) = a + b /\ b < p ==> a <= m`)) THEN
    MATCH_MP_TAC(ARITH_RULE `(c:num) <= a ==> a <= m ==> c <= m`) THEN
    GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&m - &2 * &(m DIV p)`; `&s + &1`] REAL_LE_MUL) THEN
  MP_TAC(ISPECL [`&(m DIV p)`; `&s`] REAL_LE_MUL) THEN
  ASM_SMT_TAC[]);;

let BEAL_DEG_DEFECT_LE = prove
 (`!(p:num) m t.
        prime p /\ &0 < t ==> beal_deg_defect p m <= t + &m / t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `t:real` FLOOR_POS) THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  DISCH_THEN(X_CHOOSE_TAC `s:num`) THEN
  MP_TAC(SPEC_ALL BEAL_DEG_DEFECT_LE_NAT) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `s <= t /\ a <= b ==> d <= s + a ==> d <= t + b`) THEN
  ASM_SMT_TAC[real_div; REAL_LE_LMUL; REAL_LE_INV2; FLOOR]);;

(* ------------------------------------------------------------------------- *)
(* Multinomial coefficients.                                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_DEG_VP_MULTINOMIAL_LE = prove
 (`!(p:num) (s:B->bool) (f:B->num) t.
        prime p /\ FINITE s /\ &0 < t
        ==> &(index p (beal_deg_multinomial s f)) <=
            &(CARD s) * t + sum s (\i. &(f i)) / t`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sum s (\x:B. beal_deg_defect p (f x))` THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC_ALL BEAL_DEG_MULTINOMIAL_SPEC) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `index p`) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) INDEX_MUL o lhand o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[NPRODUCT_EQ_0; FACT_NZ; BEAL_DEG_MULTINOMIAL_POS];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[INDEX_NPRODUCT; FACT_NZ] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD] THEN
    ASM_SIMP_TAC[REAL_OF_NUM_SUM] THEN
    MP_TAC(SPECL [`p:num`; `nsum s (f:B->num)`] BEAL_DEG_DEFECT_NONNEG) THEN
    ASM_SIMP_TAC[beal_deg_defect; SUM_SUB; REAL_OF_NUM_SUM; real_div;
      SUM_RMUL] THEN REAL_ARITH_TAC;
    ASM_SMT_TAC[SUM_LE; BEAL_DEG_DEFECT_LE; SUM_ADD; SUM_CONST;
      real_div; SUM_RMUL]]);;

let BEAL_DEG_AV_MULTINOMIAL = prove
 (`!(k:A ring) v (p:num) (s:B->bool) (f:B->num) t.
        field k /\ ring_char k = 0 /\ nonarchimedean_absolute_value k v /\
        prime p /\ v (ring_of_num k p) < &1 /\ FINITE s /\ &0 < t
        ==> exp ((&(CARD s) * t + sum s (\i. &(f i)) / t) *
                 log (v (ring_of_num k p))) <=
            v (ring_of_num k (beal_deg_multinomial s f))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN `&0 < v (ring_of_num (k:A ring) p)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT; RING_OF_NUM; RING_CHAR_EQ_0; PRIME_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `p:num`;
                 `beal_deg_multinomial (s:B->bool) f`] BEAL_DEG_AV_NAT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_DEG_MULTINOMIAL_POS];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `v (ring_of_num (k:A ring) p) pow
      (index p (beal_deg_multinomial (s:B->bool) f)) =
    exp (&(index p (beal_deg_multinomial s f)) * log (v (ring_of_num k p)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[REAL_EXP_N; EXP_LOG]; ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `a * l <= b * l <=> b * --l <= a * --l`] THEN
  ASM_SMT_TAC[REAL_LE_RMUL; BEAL_DEG_VP_MULTINOMIAL_LE; REAL_NEG_GE0; LOG_1;
    LOG_MONO_LE_IMP]);;

type_invention_error := false;;
