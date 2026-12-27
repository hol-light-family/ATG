(* ========================================================================= *)
(* Additive polynomials in characteristic p: univariate polynomials whose    *)
(* nonzero coefficients sit in degrees that are powers of p; over an         *)
(* infinite domain of characteristic p, a polynomial whose evaluation is     *)
(* additive is additive in this sense.                                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Univariate polynomials are those of Library/ringtheory.ml in one        *)
(*   variable: f IN ring_carrier(poly_ring r (:1)); the coefficient of       *)
(*   degree i is coeff i f, a constant is poly_const r a, and the value of   *)
(*   f at x is poly_eval r f x.                                              *)
(* - That f is additive is oai_ring_theory_is_additive_polynomial r p f (the *)
(*   ring r is needed for its zero).                                         *)
(* - The hypotheses of OAI_RING_THEORY_IS_ADDITIVE_POLYNOMIAL_OF_EVAL_ADD    *)
(*   are prime p, ring_char r = p, integral_domain r and                     *)
(*   INFINITE(ring_carrier r); the additivity of evaluation is assumed on    *)
(*   the carrier.                                                            *)
(* - Proof of OAI_RING_THEORY_IS_ADDITIVE_POLYNOMIAL_OF_EVAL_ADD: by Taylor  *)
(*   coefficients. The coefficients of f(X + y) are the values at y of the   *)
(*   Hasse derivatives (TR_MV_POLYNOMIAL_COEFF_TRANSLATE of                  *)
(*   Tensor/tr_shared_mv_polynomial_hasse.ml), a polynomial vanishing on an  *)
(*   infinite domain is 0 (INFINITE_INTEGRAL_DOMAIN_POLY_EVAL_ALL_ZERO), so  *)
(*   p divides binom(n,j) for 0 < j < n whenever the coefficient of X^n is   *)
(*   nonzero. The arithmetic lemma (p does not divide binom(m,p^i) if p^i    *)
(*   exactly divides m) and its two lemmas are                               *)
(*   OAI_RING_THEORY_ADDITIVE_BINOM_EXACT, _BINOM_MULTIPLE and _BINOM_PRED.  *)
(* Priority: num, degrees and exponents are natural numbers.                 *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 13 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Tensor/tr_shared_mv_polynomial_hasse.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let oai_ring_theory_is_additive_polynomial = new_definition
 `oai_ring_theory_is_additive_polynomial (r:A ring) p (f:(1->num)->A) <=>
        !i. ~(coeff i f = ring_0 r) ==> ?n. i = p EXP n`;;

let OAI_RING_THEORY_ADDITIVE_BINOM_MULTIPLE = prove
 (`!p i m k. prime p /\ (p EXP i) divides m /\ 0 < k /\ k < p EXP i
             ==> p divides binom(m,k)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `p divides binom(m,k)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`m:num`; `k:num`] DIVIDES_GCD_BINOM) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(p EXP i) divides gcd(m,k)` MP_TAC THENL
   [MATCH_MP_TAC COPRIME_DIVPROD THEN ASM_SMT_TAC[DIVIDES_TRANS; COPRIME_LEXP;
      PRIME_COPRIME_EQ_NONDIVISIBLE];
    DISCH_TAC THEN
    SUBGOAL_THEN `(p EXP i) divides k` MP_TAC THENL
     [TRANS_TAC DIVIDES_TRANS `gcd(m:num,k)` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC]]);;

let OAI_RING_THEORY_ADDITIVE_BINOM_PRED = prove
 (`!p i m j. prime p /\ (p EXP i) divides m /\ ~(m = 0) /\ j < p EXP i
             ==> ~(p divides binom(m - 1,j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`j:num`,`j:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[binom; DIVIDES_ONE] THEN ASM_MESON_TAC[PRIME_1];
    DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `i:num`; `m:num`; `SUC j`]
      OAI_RING_THEORY_ADDITIVE_BINOM_MULTIPLE) THEN
    ASM_REWRITE_TAC[LT_0] THEN
    SUBGOAL_THEN `binom(m,SUC j) = binom(m - 1,SUC j) + binom(m - 1,j)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[binom];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MESON_TAC[NUMBER_RULE
     `!p a b:num. p divides a + b /\ p divides a ==> p divides b`]]);;

let OAI_RING_THEORY_ADDITIVE_BINOM_EXACT = prove
 (`!p i m. prime p /\ (p EXP i) divides m /\ ~((p EXP (i + 1)) divides m)
           ==> ~(p divides binom(m,p EXP i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p EXP i = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`m - 1`; `p EXP i - 1`] BINOM_BOTH_STEP) THEN
  SUBGOAL_THEN `p EXP i - 1 + 1 = p EXP i /\ m - 1 + 1 = m`
   (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC o
    REWRITE_RULE[divides])
  THEN
  ASM_REWRITE_TAC[GSYM MULT_ASSOC; EQ_MULT_LCANCEL] THEN
  DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP PRIME_DIVPROD o CONJ (ASSUME `prime p`)) THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN CONJ_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((p EXP (i + 1)) divides (p EXP i * n))` THEN
    REWRITE_TAC[EXP_ADD; EXP_1] THEN
    UNDISCH_TAC `p divides (n:num)` THEN CONV_TAC NUMBER_RULE;
    MATCH_MP_TAC OAI_RING_THEORY_ADDITIVE_BINOM_PRED THEN
    EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [CONV_TAC NUMBER_RULE; ASM_ARITH_TAC]]);;

let OAI_RING_THEORY_ADDITIVE_BINOM_WITNESS = prove
 (`!p n. prime p /\ ~(n = 0) /\ ~(?e. n = p EXP e)
         ==> ?j. 0 < j /\ j < n /\ ~(p divides binom(n,j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE(BETA_RULE(ISPEC
    `\e. ~((p EXP (e + 1)) divides n)` MINIMAL)))) THEN
  ANTS_TAC THENL
   [EXISTS_TAC `n:num` THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    ASM_REWRITE_TAC[NOT_LE] THEN
    TRANS_TAC LTE_TRANS `2 EXP n` THEN REWRITE_TAC[LT_POW2_REFL] THEN
    TRANS_TAC LE_TRANS `p EXP n` THEN
    ASM_SMT_TAC[EXP_MONO_LE_IMP; PRIME_GE_2; LE_EXP];
    ALL_TAC] THEN
  SPEC_TAC(`minimal e. ~((p EXP (e + 1)) divides n)`, `e:num`) THEN
  GEN_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(p EXP e) divides n` ASSUME_TAC THENL
   [ASM_CASES_TAC `e = 0` THEN ASM_REWRITE_TAC[EXP; DIVIDES_1] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e - 1`) THEN
    ASM_SIMP_TAC[ARITH_RULE `~((e:num) = 0) ==> e - 1 < e /\ e - 1 + 1 = e`];
    ALL_TAC] THEN
  EXISTS_TAC `p EXP e` THEN ASM_SMT_TAC[EXP_EQ_0; DIVIDES_LE;
    OAI_RING_THEORY_ADDITIVE_BINOM_EXACT]);;

let OAI_RING_THEORY_ADDITIVE_FINITE_VARS = prove
 (`!k:1->num. FINITE(monomial_vars k)`,
  MATCH_ACCEPT_TAC FINITE_MONOMIAL_VARS_1);;

let OAI_RING_THEORY_ADDITIVE_TRANSLATE = prove
 (`!(r:A ring) (f:(1->num)->A) y k.
        integral_domain r /\ INFINITE(ring_carrier r) /\
        f IN ring_carrier(poly_ring r (:1)) /\ y IN ring_carrier r /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> poly_eval r f (ring_add r x y) =
                   ring_add r (poly_eval r f x) (poly_eval r f y))
        ==> tr_mv_polynomial_translate r (\v:1. y) f k =
            if k = monomial_1 then ring_add r (f k) (poly_eval r f y)
            else f k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_polynomial r (f:(1->num)->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[POLY_RING_CLAUSES; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_mv_polynomial_translate r (\v:1. y) (f:(1->num)->A) IN
    ring_carrier(poly_ring r (:1))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(:1)`; `\v:1. (y:A)`]
      TR_MV_POLYNOMIAL_TRANSLATE_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_polynomial r
      (tr_mv_polynomial_translate r (\v:1. y) (f:(1->num)->A))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[POLY_RING_CLAUSES; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `poly_sub r (poly_sub r (tr_mv_polynomial_translate r (\v:1. y) f) f)
                (poly_const r (poly_eval r (f:(1->num)->A) y))`]
   INFINITE_INTEGRAL_DOMAIN_POLY_EVAL_ALL_ZERO) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
        RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_CONST; POLY_EVAL];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[POLY_EVAL_SUB; RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_CONST;
        POLY_EVAL; POLY_EVAL_CONST; poly_eval;
        TR_MV_POLYNOMIAL_EVAL_TRANSLATE] THEN
      REWRITE_TAC[GSYM poly_eval] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`y:A`; `x:A`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `f:(1->num)->A`; `x:A`] POLY_EVAL) THEN
      MP_TAC(ISPECL [`r:A ring`; `f:(1->num)->A`; `y:A`] POLY_EVAL) THEN
      RING_TAC];
    DISCH_THEN(MP_TAC o C AP_THM `k:1->num`) THEN
    REWRITE_TAC[POLY_RING_CLAUSES; poly_0; poly_sub; poly_const; COND_ID] THEN
    SUBGOAL_THEN
     `tr_mv_polynomial_translate r (\v:1. y) (f:(1->num)->A) k IN
      ring_carrier r /\ f k IN ring_carrier r`
    MP_TAC THENL
     [ASM_SMT_TAC[ring_polynomial; ring_powerseries]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `f:(1->num)->A`; `y:A`] POLY_EVAL) THEN
    COND_CASES_TAC THEN RING_TAC]);;

let OAI_RING_THEORY_ADDITIVE_HASSE = prove
 (`!(r:A ring) (f:(1->num)->A) k n.
        integral_domain r /\ INFINITE(ring_carrier r) /\
        f IN ring_carrier(poly_ring r (:1)) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> poly_eval r f (ring_add r x y) =
                   ring_add r (poly_eval r f x) (poly_eval r f y)) /\
        ~(k = monomial_1) /\ ~(n = monomial_1)
        ==> tr_mv_polynomial_hasse r k f n = ring_0 r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_polynomial r (f:(1->num)->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[POLY_RING_CLAUSES; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_polynomial r (tr_mv_polynomial_hasse r k (f:(1->num)->A))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[POLY_RING_CLAUSES; IN_ELIM_THM;
      TR_MV_POLYNOMIAL_HASSE_IN_POLY_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:(1->num)->A) k IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_polynomial; ring_powerseries]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `poly_sub r (tr_mv_polynomial_hasse r k f)
                (poly_const r ((f:(1->num)->A) k))`]
   INFINITE_INTEGRAL_DOMAIN_POLY_EVAL_ALL_ZERO) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
        RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_CONST];
      ASM_SMT_TAC[POLY_EVAL_SUB; RING_POLYNOMIAL_CONST; POLY_EVAL_CONST;
        TR_MV_POLYNOMIAL_COEFF_TRANSLATE; OAI_RING_THEORY_ADDITIVE_FINITE_VARS;
        poly_eval; OAI_RING_THEORY_ADDITIVE_TRANSLATE; RING_SUB_REFL]];
    ASM_SMT_TAC[POLY_RING_CLAUSES; poly_0; poly_sub; poly_const;
      ring_polynomial; ring_powerseries; RING_SUB_RZERO]]);;

let OAI_RING_THEORY_ADDITIVE_COEFF_0 = prove
 (`!(r:A ring) (f:(1->num)->A).
        integral_domain r /\ INFINITE(ring_carrier r) /\
        f IN ring_carrier(poly_ring r (:1)) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> poly_eval r f (ring_add r x y) =
                   ring_add r (poly_eval r f x) (poly_eval r f y))
        ==> f monomial_1 = ring_0 r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_polynomial r (f:(1->num)->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[POLY_RING_CLAUSES; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `f:(1->num)->A`; `ring_0 r:A`; `monomial_1:1->num`]
    OAI_RING_THEORY_ADDITIVE_TRANSLATE) THEN
  ASM_SIMP_TAC[RING_0; TR_MV_POLYNOMIAL_COEFF_TRANSLATE;
    OAI_RING_THEORY_ADDITIVE_FINITE_VARS] THEN
  SUBGOAL_THEN `tr_mv_polynomial_hasse r monomial_1 (f:(1->num)->A) = f`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; TR_MV_POLYNOMIAL_COEFF_HASSE;
                TR_FINSUPP_CHOOSE_ZERO_RIGHT; RING_OF_NUM_1] THEN
    X_GEN_TAC `n:1->num` THEN
    ASM_SIMP_TAC[monomial_mul; monomial_1; ADD_CLAUSES; ETA_AX] THEN
    ASM_SMT_TAC[RING_MUL_LID; ring_polynomial; ring_powerseries];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM poly_eval] THEN
  SUBGOAL_THEN `(f:(1->num)->A) monomial_1 IN ring_carrier r` MP_TAC THENL
   [ASM_SMT_TAC[ring_polynomial; ring_powerseries]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `f:(1->num)->A`; `ring_0 r:A`] POLY_EVAL) THEN
  RING_TAC);;

let OAI_RING_THEORY_IS_ADDITIVE_POLYNOMIAL_OF_EVAL_ADD = prove
 (`!(r:A ring) p (f:(1->num)->A).
        prime p /\ integral_domain r /\ ring_char r = p /\
        INFINITE(ring_carrier r) /\ f IN ring_carrier(poly_ring r (:1)) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> poly_eval r f (ring_add r x y) =
                   ring_add r (poly_eval r f x) (poly_eval r f y))
        ==> oai_ring_theory_is_additive_polynomial r p f`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[oai_ring_theory_is_additive_polynomial; COEFF] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_polynomial r (f:(1->num)->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[POLY_RING_CLAUSES; IN_ELIM_THM]; ALL_TAC] THEN
  ASM_CASES_TAC `i = 0` THENL
   [MP_TAC(SPEC_ALL OAI_RING_THEORY_ADDITIVE_COEFF_0) THEN
    ASM_REWRITE_TAC[monomial_1] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((f:(1->num)->A) (\v. i) = ring_0 r)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `?e. i = p EXP e` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`p:num`; `i:num`] OAI_RING_THEORY_ADDITIVE_BINOM_WITNESS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`r:A ring`; `f:(1->num)->A`; `\v:1. (j:num)`;
                 `\v:1. (i:num) - j`] OAI_RING_THEORY_ADDITIVE_HASSE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[monomial_1];
    ALL_TAC] THEN
  REWRITE_TAC[TR_MV_POLYNOMIAL_COEFF_HASSE] THEN
  SUBGOAL_THEN `monomial_mul (\v:1. i - j) (\v. j) = (\v. i)` SUBST1_TAC THENL
   [REWRITE_TAC[monomial_mul; FUN_EQ_THM] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[tr_finsupp_choose; MONOMIAL_VARS_UNIVARIATE; NPRODUCT_SING;
    ring_polynomial; ring_powerseries; INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM;
    RING_OF_NUM_EQ_0]);;
