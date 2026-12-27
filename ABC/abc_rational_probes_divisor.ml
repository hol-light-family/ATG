(* ========================================================================= *)
(* Integer divisors by block (section 4.3): the Taylor coefficients up to    *)
(* order J of a probe block are divisible by the product of the factor       *)
(* values g x to the remaining multiplicities quota' - J; this divisor is    *)
(* positive, divides n^T, and its logarithm is at least                      *)
(* T ((log n - log rad n) / 2 - 4 eps log n).                                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Factors as in ABC/abc_rational_probes_grouping.ml (the bare function g  *)
(*   with abc_rational_probes_factors E n g); forms, rows and the probes     *)
(*   abc_rational_form_s as in ABC/abc_rational_form.ml; the monomials are   *)
(*   tr_poly_action_mon vs J.                                                *)
(* - The remaining multiplicity is abc_rational_probes_remain eps Td J x     *)
(*   and the divisor is abc_rational_probes_factors_divisor E g eps Td J     *)
(*   (E is an explicit argument: the product is over x < E).                 *)
(* - ABC_RATIONAL_PROBES_FACTORS_DIVISOR_DVD_PROBE: the row r ranges over    *)
(*   abc_rational_form_row and the column c over tr_poly_action_mon vs J,    *)
(*   the form is valid over vs, and the hypothesis on g is for x < E.        *)
(* - F and T are the variables Fm and Td (F and T are HOL constants).        *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_rational_probes_bounds.ml";;
needs "ABC/abc_rational_probes_grouping.ml";;
needs "ABC/abc_residual_hasse_power.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let abc_rational_probes_remain = new_definition
 `abc_rational_probes_remain (eps:real) (Td:num) (J:num) (x:num) =
    abc_rational_quota_prime eps Td J x - J`;;

let ABC_RATIONAL_PROBES_SUB_LE = prove
 (`!a b. &a - &b <= &(a - b)`,
  ASM_SMT_TAC[]);;

let ABC_RATIONAL_PROBES_REMAIN_LB = prove
 (`!(eps:real) Td J x.
        &0 <= eps /\ &3 * &J + &1 <= eps * &Td
        ==> &Td * ((&1 / &2 - &3 * eps) * &(abc_rational_pow_idx x) - &1 / &2)
            <= &(abc_rational_probes_remain eps Td J x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_rational_probes_remain; abc_rational_quota_prime;
              abc_rational_quota] THEN
  ABBREV_TAC `p = abc_rational_pow_idx x` THEN
  ABBREV_TAC `y = &Td * ((&p - &1) / &2 - &2 * eps * &p)` THEN
  MP_TAC(SPEC `y:real` ABC_NAT_FLOOR_LT) THEN
  MP_TAC(SPECL [`abc_nat_floor y`; `2 * J`] ABC_RATIONAL_PROBES_SUB_LE) THEN
  MP_TAC(SPECL [`abc_nat_floor y - 2 * J`; `J:num`] ABC_RATIONAL_PROBES_SUB_LE) THEN
  SUBGOAL_THEN `(eps * &Td) * &1 <= (eps * &Td) * &p` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; abc_rational_pow_idx];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let abc_rational_probes_factors_divisor = new_definition
 `abc_rational_probes_factors_divisor (E:num) (g:num->num) (eps:real)
                                      (Td:num) (J:num) =
    nproduct {x | x < E} (\x. g x EXP abc_rational_probes_remain eps Td J x)`;;

let ABC_RATIONAL_PROBES_FACTORS_DIVISOR_POS = prove
 (`!E n g (eps:real) Td J.
        abc_rational_probes_factors E n g
        ==> 0 < abc_rational_probes_factors_divisor E g eps Td J`,
  REWRITE_TAC[abc_rational_probes_factors; abc_rational_probes_factors_divisor] THEN
  ASM_SMT_TAC[NPRODUCT_POS_LT; FINITE_NUMSEG_LT; EXP_LT_0]);;

let ABC_RATIONAL_PROBES_NPRODUCT_DIVIDES = prove
 (`!(f:A->num) g s. FINITE s /\ (!x. x IN s ==> f x divides g x)
                    ==> nproduct s f divides nproduct s g`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[NPRODUCT_CLAUSES; DIVIDES_REFL; FORALL_IN_INSERT; DIVIDES_MUL2]);;

let ABC_RATIONAL_PROBES_FACTORS_DIVISOR_DVD_POW = prove
 (`!E n g (eps:real) Td J.
        abc_rational_probes_factors E n g /\ &0 <= eps
        ==> abc_rational_probes_factors_divisor E g eps Td J divides n EXP Td`,
  REWRITE_TAC[abc_rational_probes_factors; abc_rational_probes_factors_divisor] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  SIMP_TAC[GSYM ABC_RATIONAL_PROBES_NPRODUCT_EXP; FINITE_NUMSEG_LT; EXP_EXP] THEN
  MATCH_MP_TAC ABC_RATIONAL_PROBES_NPRODUCT_DIVIDES THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_SMT_TAC[DIVIDES_EXP_LE_IMP;
    abc_rational_probes_remain; ABC_RATIONAL_PROBES_QUOTA_PRIME_LE]);;

let ABC_RATIONAL_PROBES_TRANSLATE_POLYNOMIAL = prove
 (`!(z:V->int) p.
        ring_polynomial integer_ring p
        ==> ring_polynomial integer_ring
              (tr_mv_polynomial_translate integer_ring z p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring integer_ring (:V)`; `poly_ring integer_ring (:V)`;
                 `tr_mv_polynomial_translate integer_ring (z:V->int)`;
                 `p:(V->num)->int`] RING_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_SIMP_TAC[TR_MV_POLYNOMIAL_TRANSLATE_HOMOMORPHISM; INTEGER_RING; IN_UNIV;
    POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV]);;

let ABC_RATIONAL_PROBES_TRANSLATE_PROD_POW_MUL = prove
 (`!(z:V->int) s (f:num->(V->num)->int) q X.
        FINITE s /\
        (!i. i IN s ==> f i IN ring_carrier(poly_ring integer_ring (:V))) /\
        X IN ring_carrier(poly_ring integer_ring (:V))
        ==> tr_mv_polynomial_translate integer_ring z
              (poly_mul integer_ring
                 (ring_product (poly_ring integer_ring (:V)) s
                    (\i. ring_pow (poly_ring integer_ring (:V)) (f i) (q i)))
                 X) =
            poly_mul integer_ring
              (ring_product (poly_ring integer_ring (:V)) s
                 (\i. poly_pow integer_ring
                        (tr_mv_polynomial_translate integer_ring z (f i)) (q i)))
              (tr_mv_polynomial_translate integer_ring z X)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `(:V)`; `z:V->int`]
    TR_MV_POLYNOMIAL_TRANSLATE_HOMOMORPHISM) THEN
  REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN DISCH_TAC THEN
  REWRITE_TAC[POLY_CLAUSES] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_PRODUCT; RING_HOMOMORPHISM_PRODUCT_POW]);;

let ABC_RATIONAL_PROBES_FACTORS_DIVISOR_DVD_PROBE = prove
 (`!E n g (eps:real) Td J (vs:V->bool) Fm (z:V->int) l r c.
        abc_rational_probes_factors E n g /\ abc_rational_form vs E Fm /\
        (!x. x < E
             ==> poly_evaluate integer_ring (abc_rational_form_g Fm l x) z =
                 &(g x)) /\
        r IN abc_rational_form_row vs E Fm eps Td J /\
        c IN tr_poly_action_mon vs J
        ==> &(abc_rational_probes_factors_divisor E g eps Td J) divides
            abc_rational_form_s E Fm eps Td J z l r c`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`E:num`; `n:num`; `g:num->num`; `eps:real`; `Td:num`; `J:num`;
    `vs:V->bool`; `Fm:(V)abc_rational_form`; `z:V->int`; `l:num`;
    `l':num`; `m:V->num`; `c:V->num`] THEN
  REWRITE_TAC[abc_rational_form_row; IN_ELIM_PAIR_THM; abc_rational_form_s] THEN
  STRIP_TAC THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC;
    REWRITE_TAC[INTEGER_RULE `!a:int. a divides &0`]] THEN
  SUBGOAL_THEN
   `!x. x < E ==> abc_rational_form_g (Fm:(V)abc_rational_form) l x IN
                  ring_carrier(poly_ring integer_ring (:V))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_RATIONAL_PROBES_POLY_UNIV; abc_rational_form];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`vs:V->bool`; `abc_rational_form_l E (Fm:(V)abc_rational_form) eps Td J l`;
                 `m:V->num`] ABC_RATIONAL_PROBES_MONOMIAL_ONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[abc_rational_form_h] THEN
  MP_TAC(ISPECL [`z:V->int`; `{x:num | x < E}`;
                 `abc_rational_form_g (Fm:(V)abc_rational_form) l`;
                 `abc_rational_quota_prime eps Td J`;
                 `tr_mv_polynomial_monomial integer_ring m (&1):(V->num)->int`]
         ABC_RATIONAL_PROBES_TRANSLATE_PROD_POW_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; ABC_RATIONAL_PROBES_POLY_UNIV];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `{x:num | x < E}`;
                 `\i. tr_mv_polynomial_translate integer_ring z
                        (abc_rational_form_g (Fm:(V)abc_rational_form) l i)`;
                 `abc_rational_quota_prime eps Td J`;
                 `tr_mv_polynomial_translate integer_ring z
                    (tr_mv_polynomial_monomial integer_ring m (&1)):(V->num)->int`;
                 `c:V->num`; `J:num`] ABC_RESIDUAL_DVD_COEFF_PROD_POW_MUL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_RATIONAL_PROBES_TRANSLATE_POLYNOMIAL THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
      ASM_SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
      MATCH_MP_TAC ABC_RATIONAL_PROBES_TRANSLATE_POLYNOMIAL THEN
      UNDISCH_TAC `tr_mv_polynomial_monomial integer_ring m (&1) IN
                   ring_carrier (poly_ring integer_ring (vs:V->bool))` THEN
      SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
      UNDISCH_TAC `c IN tr_poly_action_mon (vs:V->bool) J` THEN
      SIMP_TAC[tr_poly_action_mon; IN_ELIM_THM]];
    ALL_TAC] THEN
  REWRITE_TAC[INTEGER_RING_DIVIDES] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SIMP_TAC[abc_rational_probes_factors_divisor; abc_rational_probes_remain;
    INT_OF_NUM_NPRODUCT; FINITE_NUMSEG_LT; INTEGER_RING_PRODUCT; INTEGER_RING_POW;
    GSYM INT_OF_NUM_POW] THEN
  MATCH_MP_TAC IPRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `x:num` THEN DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_MV_POLYNOMIAL_CONSTANT_COEFF_TRANSLATE o
    lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:num`) THEN
    ASM_SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]);;

let ABC_RATIONAL_PROBES_FACTORS_LOG_DIVISOR_LB = prove
 (`!E n g (eps:real) Td J.
        abc_rational_probes_factors E n g /\ &0 <= eps /\
        &3 * &J + &1 <= eps * &Td /\ 0 < n /\ &1 / &E <= &2 * eps
        ==> &Td * ((log(&n) - log(&(abc_radical n))) / &2 -
                   &4 * eps * log(&n)) <=
            log(&(abc_rational_probes_factors_divisor E g eps Td J))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_rational_probes_factors_divisor] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP ABC_RATIONAL_PROBES_FACTORS_LOG_PROD th]) THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {x | x < E}
      (\x. (&Td * ((&1 / &2 - &3 * eps) * &(abc_rational_pow_idx x) - &1 / &2)) *
           log(&(g x)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[SUM_LE; FINITE_NUMSEG_LT; IN_ELIM_THM; REAL_LE_RMUL;
      ABC_RATIONAL_PROBES_REMAIN_LB; ABC_RATIONAL_PROBES_FACTORS_LOG_NONNEG]] THEN
  SUBGOAL_THEN
   `sum {x | x < E}
      (\x. (&Td * ((&1 / &2 - &3 * eps) * &(abc_rational_pow_idx x) - &1 / &2)) *
           log(&(g x))) =
    (&Td * (&1 / &2 - &3 * eps)) *
    sum {x | x < E} (\x. &(abc_rational_pow_idx x) * log(&(g x))) -
    (&Td / &2) * sum {x | x < E} (\x. log(&(g x)))`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM SUM_LMUL; GSYM SUM_SUB; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP ABC_RATIONAL_PROBES_FACTORS_SUM_LOG th]) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[abc_rational_probes_factors]) THEN
  SUBGOAL_THEN `&0 <= log(&n)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 / &E) * log(&n) <= (&2 * eps) * log(&n)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_POS]);;
