(* ========================================================================= *)
(* A Tauberian theorem for bounded nonnegative weights m on the rational     *)
(* primes (independent of number fields): if the Dirichlet series            *)
(* sum_p m(p) log p p^(-s) is F(s) + 1/(s - 1) for Re s > 1, with F          *)
(* extending to the closed half-plane Re s >= 1 (the hypothesis              *)
(* tr_arith_prime_pit_boundary m), then                                      *)
(*   theta_m(x) = sum over primes p <= x of m(p) log p                       *)
(* satisfies theta_m(x) / x --> 1                                            *)
(* (TR_ARITH_PRIME_PIT_TAUBERIAN_WEIGHT_THETA_TENDSTO).                      *)
(*                                                                           *)
(* Encodings:                                                                *)
(*  - A prime is p:num with prime p; weights are m:num->real, used at        *)
(*    primes.                                                                *)
(*  - The sum of a series over the primes is sums over the set of primes     *)
(*    (partial sums in increasing order, the convention of                   *)
(*    RH/rh_primes_dirichlet.ml and RH/erh_hecke_l.ml); the series of        *)
(*    tr_arith_prime_pit_boundary converges absolutely for Re s > 1 (m       *)
(*    bounded), so that the order does not matter. The summand               *)
(*    (m p log p) exp(-s log p) is the product of Cx(m p log p) and          *)
(*    cexp(--s Cx(log p)). F is written f (F is a HOL constant).             *)
(*  - tr_arith_prime_pit_tauberian_theta m x is the sum over the primes p    *)
(*    with &p <= x. tr_arith_prime_pit_tauberian_weight m C is a             *)
(*    conjunction: m is nonnegative and at most C at the primes p, and       *)
(*    &0 <= C.                                                               *)
(*  - The limit for real x to infinity is ---> at_posinfinity.               *)
(*                                                                           *)
(* The boundary hypothesis. In tr_arith_prime_pit_boundary the function f    *)
(* must be analytic on the set of s with &1 <= Re s (in a neighbourhood of   *)
(* every point of the closed half-plane). With f only continuous there the   *)
(* proof would be a Fourier-analytic Wiener-Ikehara argument, which needs    *)
(* Fourier transforms on R that the tree does not provide in usable form.    *)
(* With the analytic hypothesis the Newman-Ingham theorem of 100/pnt.ml      *)
(* (NEWMAN_INGHAM_THEOREM_STRONG) applies to the Dirichlet series of the     *)
(* bounded coefficients theta_m(n) / n - 1, and a monotonicity argument      *)
(* gives theta_m(x) / x --> 1. The hypothesis is used only in                *)
(* RH/erh_primes_chebotarev_proof.ml, whose weights have meromorphic         *)
(* continuations (rh_primes_prime_analytic), so the analytic form is         *)
(* available there.                                                          *)
(*                                                                           *)
(* Proof (lemmas TR_ARITH_PRIME_PIT_TAUBERIAN_...). With c_p =               *)
(* m(p) log p and T(n) the sum of c_p over the primes p <= n:                *)
(* TR_ARITH_PRIME_PIT_TAUBERIAN_CHEB (the sum of log p over p <= n is at     *)
(* most n log 4, from PRIMORIAL_LE_4_EXP of 100/bertrand.ml), so             *)
(* T(n) <= C n log 4; TR_ARITH_PRIME_PIT_TAUBERIAN_NEAR_SERIES (the prime    *)
(* series of c_p times the near-zeta remainder of 100/pnt.ml is holomorphic  *)
(* on Re s > 1); TR_ARITH_PRIME_PIT_TAUBERIAN_EXCHANGE (for Re s > 2,        *)
(* sum_n T(n) n^(-s) is the prime series of c_p times the zeta tail          *)
(* starting at p); hence the Dirichlet series of the coefficients            *)
(* T(n)/n - 1 extends to the function F0 analytic on Re z >= 1, and          *)
(* Newman-Ingham gives the convergence of sum_n (T(n)/n - 1)/n;              *)
(* TR_ARITH_PRIME_PIT_TAUBERIAN_STEP (T(n)/n --> 1, by the monotonicity of   *)
(* T and SUM_GOESTOZERO_THEOREM of 100/pnt.ml) and                           *)
(* TR_ARITH_PRIME_PIT_TAUBERIAN_THETA_REAL_LIMIT (from integers to real x).  *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 25 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/prime.ml";;
needs "Multivariate/cauchy.ml";;
needs "100/pnt.ml";;
needs "100/bertrand.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The boundary hypothesis for a weight m (f analytic on the closed          *)
(* half-plane: see the head of the file).                                    *)
(* ------------------------------------------------------------------------- *)

let tr_arith_prime_pit_boundary = new_definition
 `tr_arith_prime_pit_boundary (m:num->real) <=>
        ?f:complex->complex.
            f analytic_on {s | &1 <= Re s} /\
            !s. &1 < Re s
                ==> ((\p. Cx(m p * log(&p)) * cexp(--s * Cx(log(&p)))) sums
                     (f s + Cx(&1) / (s - Cx(&1)))) {p | prime p}`;;

(* ------------------------------------------------------------------------- *)
(* Chebyshev-type sums and weights.                                          *)
(* ------------------------------------------------------------------------- *)

let TR_ARITH_PRIME_PIT_TAUBERIAN_LOG_NN = prove
 (`!p. prime p ==> &0 <= log(&p)`,
  ASM_SMT_TAC[LOG_POS; PRIME_GE_2]);;

let tr_arith_prime_pit_tauberian_theta = new_definition
 `tr_arith_prime_pit_tauberian_theta (m:num->real) (x:real) =
        sum {p | prime p /\ &p <= x} (\p. m p * log(&p))`;;

let tr_arith_prime_pit_tauberian_weight = new_definition
 `tr_arith_prime_pit_tauberian_weight (m:num->real) (C:real) <=>
        (!p. prime p ==> &0 <= m p) /\
        (!p. prime p ==> m p <= C) /\
        &0 <= C`;;

(* ------------------------------------------------------------------------- *)
(* Chebyshev's bound theta(x) <= x log 4 and the weighted sums.              *)
(* ------------------------------------------------------------------------- *)

let TR_ARITH_PRIME_PIT_TAUBERIAN_CHEB = prove
 (`!n. sum {p | prime p /\ p <= n} (\p. log(&p)) <= &n * log(&4)`,
  GEN_TAC THEN
  MP_TAC(GEN_REWRITE_RULE I [GSYM REAL_OF_NUM_LE]
           (SPEC `n:num` PRIMORIAL_LE_4_EXP)) THEN
  SIMP_TAC[REAL_OF_NUM_NPRODUCT; FINITE_ATMOST; GSYM REAL_OF_NUM_POW] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < product {p | prime p /\ p <= n} (\p. &p)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRODUCT_POS_LT; FINITE_ATMOST; IN_ELIM_THM; REAL_OF_NUM_LT; PRIME_IMP_NZ;
      LT_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\p:num. &p:real`; `{p | prime p /\ p <= n}`] LOG_PRODUCT) THEN
  REWRITE_TAC[FINITE_ATMOST; IN_ELIM_THM; REAL_OF_NUM_LT] THEN
  ANTS_TAC THENL [MESON_TAC[PRIME_IMP_NZ; LT_NZ]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC REAL_LE_TRANS `log(&4 pow n)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[LOG_MONO_LE_IMP; ETA_AX];
    SIMP_TAC[LOG_POW; REAL_ARITH `&0 < &4`; REAL_LE_REFL]]);;

let TR_ARITH_PRIME_PIT_TAUBERIAN_NUM_FLOOR = prove
 (`!x. &0 <= x ==> ?n. &n <= x /\ x < &n + &1`,
  ASM_SMT_TAC[FLOOR_POS; FLOOR]);;

let TR_ARITH_PRIME_PIT_TAUBERIAN_THETA_FLOOR = prove
 (`!(m:num->real) x n.
        &n <= x /\ x < &n + &1
        ==> tr_arith_prime_pit_tauberian_theta m x =
            sum {p | prime p /\ p <= n} (\p. m p * log(&p))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_arith_prime_pit_tauberian_theta] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[]);;

let TR_ARITH_PRIME_PIT_TAUBERIAN_THETA_NUM_LE = prove
 (`!(m:num->real) C n.
        tr_arith_prime_pit_tauberian_weight m C
        ==> sum {p | prime p /\ p <= n} (\p. m p * log(&p)) <=
            C * log(&4) * &n`,
  REWRITE_TAC[tr_arith_prime_pit_tauberian_weight] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {p | prime p /\ p <= n} (\p. C * log(&p))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[FINITE_ATMOST; IN_ELIM_THM] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; TR_ARITH_PRIME_PIT_TAUBERIAN_LOG_NN];
    REWRITE_TAC[SUM_LMUL] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; TR_ARITH_PRIME_PIT_TAUBERIAN_CHEB]]);;

let TR_ARITH_PRIME_PIT_TAUBERIAN_THETA_NN = prove
 (`!(m:num->real) C x.
        tr_arith_prime_pit_tauberian_weight m C
        ==> &0 <= tr_arith_prime_pit_tauberian_theta m x`,
  ASM_SMT_TAC[tr_arith_prime_pit_tauberian_weight; tr_arith_prime_pit_tauberian_theta;
    SUM_POS_LE; REAL_LE_MUL; TR_ARITH_PRIME_PIT_TAUBERIAN_LOG_NN]);;

(* ------------------------------------------------------------------------- *)
(* The monotone Tauberian step (from SUM_GOESTOZERO_THEOREM).                *)
(* ------------------------------------------------------------------------- *)

let TR_ARITH_PRIME_PIT_TAUBERIAN_LOG_STEP = prove
 (`!n. 1 <= n ==> &1 / (&n + &1) <= log(&n + &1) - log(&n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= &n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  MP_TAC(SPEC `--(&1 / (&n + &1))` LOG_LE_STRONG) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_ARITH `&0 < &1 + --x <=> x < &1`; REAL_LT_LDIV_EQ;
      REAL_ARITH `&1 <= n ==> &0 < n + &1`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 + --(&1 / (&n + &1)) = &n / (&n + &1)` SUBST1_TAC THENL
   [UNDISCH_TAC `&1 <= &n` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SMT_TAC[LOG_DIV]);;

let TR_ARITH_PRIME_PIT_TAUBERIAN_STEP = prove
 (`!(th:num->real) B l.
        (!n. th n <= th(n + 1)) /\ (!n. &0 <= th n) /\
        (!n. th n <= B * &n) /\
        ((\n. (th n / &n - &1) / &n) real_sums l) (from 1)
        ==> ((\n. th n / &n) ---> &1) sequentially`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `K = max B (&1)` THEN
  SUBGOAL_THEN `&1 <= K /\ B <= K` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `a = \n. if n = 0 then (th 1 / &1 - &1) / K - log(&0)
            else (th n / &n - &1) / K` THEN
  MP_TAC(ISPECL [`a:num->real`; `l / K`] SUM_GOESTOZERO_THEOREM) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_SUMS_EQ THEN
      EXISTS_TAC `\n. inv K * (th n / &n - &1) / &n` THEN CONJ_TAC THENL
       [ASM_SMT_TAC[real_div];
        SUBGOAL_THEN `l / K = inv K * l` SUBST1_TAC THENL
         [REWRITE_TAC[real_div; REAL_MUL_SYM]; ALL_TAC] THEN
        MATCH_MP_TAC REAL_SERIES_LMUL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THENL
     [ASM_SMT_TAC[LOG_1];
      ALL_TAC] THEN
    EXPAND_TAC "a" THEN ASM_REWRITE_TAC[ADD_EQ_0; GSYM REAL_OF_NUM_ADD] THEN
    SUBGOAL_THEN `&0 < &n /\ &0 < &n + &1` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_ADD] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `th n / &n - th(n + 1) / (&n + &1) <= K / (&n + &1)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
      SUBGOAL_THEN `(th n / &n - th(n + 1) / (&n + &1)) * (&n + &1) =
                    th n + th n / &n - th(n + 1)` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < &n` THEN UNDISCH_TAC `&0 < &n + &1` THEN
        CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      ASM_SMT_TAC[REAL_LE_LDIV_EQ];
      ALL_TAC] THEN
    ASM_SMT_TAC[TR_ARITH_PRIME_PIT_TAUBERIAN_LOG_STEP; REAL_LE_LDIV_EQ; real_div];
    ALL_TAC] THEN
  REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN DISCH_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / K`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&1 <= K ==> &0 < K`] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N + 1` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ASM_SMT_TAC[REAL_SUB_RZERO; REAL_ABS_DIV; REAL_LT_DIV2_EQ]);;

(* ------------------------------------------------------------------------- *)
(* From integers to real arguments.                                          *)
(* ------------------------------------------------------------------------- *)

let TR_ARITH_PRIME_PIT_TAUBERIAN_THETA_REAL_LIMIT = prove
 (`!(m:num->real) C.
        tr_arith_prime_pit_tauberian_weight m C /\
        ((\n. sum {p | prime p /\ p <= n} (\p. m p * log(&p)) / &n) ---> &1)
        sequentially
        ==> ((\x. tr_arith_prime_pit_tauberian_theta m x / x) ---> &1)
            at_posinfinity`,
  REWRITE_TAC[REALLIM_SEQUENTIALLY; REALLIM_AT_POSINFINITY; real_ge] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  EXISTS_TAC `max (&N + &1) (&2 / e + &1)` THEN
  X_GEN_TAC `x:real` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &2 / e` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &2`]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `x:real` TR_ARITH_PRIME_PIT_TAUBERIAN_NUM_FLOOR) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[TR_ARITH_PRIME_PIT_TAUBERIAN_THETA_FLOOR] THEN
  SUBGOAL_THEN `N <= n /\ 0 < n` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_LT] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `Tn = sum {p | prime p /\ p <= n} (\p. m p * log(&p))` THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `Tn / x = (Tn / &n) * (&n / x)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < &n` THEN UNDISCH_TAC `&1 < x` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Tn / &n` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS] THEN
    EXPAND_TAC "Tn" THEN
    MP_TAC(ISPECL [`m:num->real`; `C:real`; `&n`]
      TR_ARITH_PRIME_PIT_TAUBERIAN_THETA_NN) THEN
    ASM_SIMP_TAC[TR_ARITH_PRIME_PIT_TAUBERIAN_THETA_FLOOR; REAL_LE_REFL;
                 REAL_ARITH `x < x + &1`];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &1 - &n / x /\ (&1 - &n / x) < inv x` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_SUB_LE; REAL_LE_LDIV_EQ; REAL_ARITH `&1 < x ==> &0 < x`;
                 REAL_MUL_LID] THEN
    SUBGOAL_THEN `&1 - &n / x = (x - &n) * inv x` SUBST1_TAC THENL
     [UNDISCH_TAC `&1 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SMT_TAC[REAL_LT_RMUL; REAL_LT_INV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `inv x <= e / (&2 + e)` ASSUME_TAC THENL
   [SUBGOAL_THEN `e / (&2 + e) = inv((&2 + e) / e)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_INV_DIV]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `(&2 + e) / e = &2 / e + &1` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < e` THEN CONV_TAC REAL_FIELD; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 + e / &2) * (e / (&2 + e)) = e / &2` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < e` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ABBREV_TAC `u = Tn / &n` THEN ABBREV_TAC `v = &n / x` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `u * (&1 - v) < e / &2` ASSUME_TAC THENL
   [TRANS_TAC REAL_LET_TRANS `(&1 + e / &2) * (&1 - v)` THEN ASM_SMT_TAC[REAL_LE_RMUL;
     REAL_LT_LMUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The prime series of the near-zeta remainders (holomorphic, Re s > 1).     *)
(* ------------------------------------------------------------------------- *)

let TR_ARITH_PRIME_PIT_TAUBERIAN_DIV_MONO = prove
 (`!a b c d. &0 <= a /\ a <= c /\ &0 < d /\ d <= b ==> a / b <= c / d`,
  MATCH_ACCEPT_TAC REAL_LE_DIV_BOTH);;

let TR_ARITH_PRIME_PIT_TAUBERIAN_NEAR_SERIES = prove
 (`!(c:num->real) B.
   (!p. prime p ==> &0 <= c p /\ c p <= B * log(&p))
   ==> ?E. !s. s IN {s | Re s > &1}
               ==> ((\p. Cx(c p) *
                         ((s - Cx(&1)) *
                          (riemann_zeta s - inv(s - Cx(&1)) -
                           vsum(1..p - 1) (\m. Cx(&1) / Cx(&m) cpow s)) +
                          Cx(&1) - Cx(&1) / Cx(&p) cpow (s - Cx(&1))))
                    sums (E s)) {p | prime p} /\
                   E complex_differentiable (at s)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SERIES_DIFFERENTIABLE_COMPARISON_COMPLEX THEN
  REWRITE_TAC[OPEN_HALFSPACE_RE_GT; IN_ELIM_THM; real_gt] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:num`; `z:complex`] THEN STRIP_TAC THEN
  MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_MUL_AT THEN
  ASM_SMT_TAC[COMPLEX_DIFFERENTIABLE_CONST; COMPLEX_DIFFERENTIABLE_NEARZETA;
    PRIME_IMP_NZ];
    ALL_TAC] THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  EXISTS_TAC `min (&1 / &2) ((Re s - &1) / &2)` THEN
  EXISTS_TAC `\p. Cx(abs B * (norm(s:complex) + &2) pow 3) *
                  clog(Cx(&p)) /
                  Cx(&p) cpow (Cx(&1 + (Re s - &1) / &2))` THEN
  EXISTS_TAC `0` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]
  THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUMMABLE_COMPLEX_LMUL THEN
    MATCH_MP_TAC SUMMABLE_SUBSET_COMPLEX THEN EXISTS_TAC `from 1` THEN
    SIMP_TAC[IN_FROM; SUBSET; IN_ELIM_THM; GSYM CX_LOG; CPOW_REAL_REAL; RE_CX; REAL_CX;
      REAL_OF_NUM_LT; LE_1; PRIME_IMP_NZ; GSYM CX_DIV; LOG_POS; REAL_OF_NUM_LE; REAL_LE_DIV;
      REAL_EXP_POS_LE; summable] THEN
    EXISTS_TAC
     `--(complex_derivative riemann_zeta
          (Cx(&1 + (Re s - &1) / &2)))` THEN
    GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV o ABS_CONV)
     [GSYM COMPLEX_NEG_NEG] THEN
    MATCH_MP_TAC SERIES_NEG THEN
    REWRITE_TAC[complex_div; GSYM COMPLEX_MUL_LNEG] THEN
    REWRITE_TAC[GSYM complex_div] THEN
    ASM_SMT_TAC[COMPLEX_DERIVATIVE_ZETA_CONVERGES; RE_CX];
    ALL_TAC]
  THEN CONJ_TAC THENL
   [X_GEN_TAC `p:num` THEN
    SIMP_TAC[CPOW_REAL_REAL; REAL_CX; RE_CX; GSYM CX_LOG; REAL_OF_NUM_LT;
             LT_NZ; PRIME_IMP_NZ; GSYM CX_DIV; GSYM CX_MUL] THEN
    DISCH_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_POW_LE THEN NORM_ARITH_TAC;
      ASM_SMT_TAC[REAL_LE_DIV; REAL_EXP_POS_LE; LOG_POS; PRIME_GE_2]];
    ALL_TAC]
  THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_BALL; REAL_LT_MIN; dist] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `norm(y:complex) <= norm(s:complex) + norm(s - y)` ASSUME_TAC THENL
   [NORM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `s - y:complex` COMPLEX_NORM_GE_RE_IM) THEN
  REWRITE_TAC[RE_SUB] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 + (Re s - &1) / &2 < Re y /\ &1 < Re y /\
                norm(y:complex) + &1 <= norm(s:complex) + &2`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `y:complex`] NEARZETA_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `nz = (y - Cx(&1)) *
         (riemann_zeta y - inv(y - Cx(&1)) -
          vsum(1..p - 1) (\m. Cx(&1) / Cx(&m) cpow y)) +
         Cx(&1) - Cx(&1) / Cx(&p) cpow (y - Cx(&1))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < log(&p)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; COMPLEX_NORM_DIV; NORM_CPOW_REAL; REAL_CX;
    RE_CX; REAL_OF_NUM_LT; LT_NZ; GSYM CX_LOG; REAL_ABS_MUL; REAL_ABS_ABS] THEN
  SUBGOAL_THEN `abs(log(&p)) = log(&p) /\ abs((norm(s:complex) + &2) pow 3) =
                (norm s + &2) pow 3` (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> abs x = x`) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_POW_LE THEN
    NORM_ARITH_TAC;
    ALL_TAC]
  THEN SUBGOAL_THEN `abs(c p) <= abs B * log(&p)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_TRANS; REAL_LE_RMUL];
    ALL_TAC]
  THEN SUBGOAL_THEN
   `norm(nz:complex) <=
    (norm(s:complex) + &2) pow 3 / exp((&1 + (Re s - &1) / &2) * log(&p))`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `(norm(y:complex) + &1) pow 3 / Re y / exp(Re y * log(&p))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC TR_ARITH_PRIME_PIT_TAUBERIAN_DIV_MONO THEN
    REWRITE_TAC[REAL_EXP_POS_LT; REAL_EXP_MONO_LE] THEN
    SUBGOAL_THEN `&0 <= (norm(y:complex) + &1) pow 3` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN NORM_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      TRANS_TAC REAL_LE_TRANS `(norm(y:complex) + &1) pow 3` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 < x ==> &0 < x`] THEN
        MATCH_MP_TAC(REAL_ARITH
         `&0 <= a /\ &0 <= a * (y - &1) ==> a <= a * y`) THEN
        ASM_SMT_TAC[REAL_LE_MUL];
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN
        NORM_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC]
  THEN TRANS_TAC REAL_LE_TRANS
   `(abs B * log(&p)) *
    ((norm(s:complex) + &2) pow 3 /
     exp((&1 + (Re s - &1) / &2) * log(&p)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE];
    REWRITE_TAC[real_div; REAL_MUL_AC; REAL_LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Exchange of summation: sum_n T(n) n^(-s) over the prime series.           *)
(* ------------------------------------------------------------------------- *)

let TR_ARITH_PRIME_PIT_TAUBERIAN_SWAP = prove
 (`!(f:num->num->complex) n.
     vsum (1..n) (\m. vsum {p | prime p /\ p <= m} (\p. f p m)) =
     vsum {p | prime p /\ p <= n} (\p. vsum (p..n) (\m. f p m))`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[VSUM_VSUM_PRODUCT; FINITE_NUMSEG; FINITE_ATMOST; IN_ELIM_THM; IN_NUMSEG;
    GSYM CONJ_ASSOC] THEN
  MATCH_MP_TAC VSUM_EQ_GENERAL_INVERSES THEN
  REPEAT(EXISTS_TAC `\(x:num,y:num). (y,x)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  ASM_SMT_TAC[PRIME_IMP_NZ]);;

let TR_ARITH_PRIME_PIT_TAUBERIAN_EXP_LOG_SUC = prove
 (`!n. exp(log(&(n + 1))) = &(n + 1)`,
  ASM_SMT_TAC[EXP_LOG]);;

let TR_ARITH_PRIME_PIT_TAUBERIAN_EXCHANGE = prove
 (`!(c:num->real) B s Q.
   &2 < Re s /\ (!p. prime p ==> &0 <= c p) /\
   (!n. sum {p | prime p /\ p <= n} c <= B * &n) /\
   ((\p. Cx(c p) *
         (riemann_zeta s - vsum(1..p - 1) (\m. Cx(&1) / Cx(&m) cpow s)))
    sums Q) {p | prime p}
   ==> ((\n. Cx(sum {p | prime p /\ p <= n} c) / Cx(&n) cpow s) sums Q)
       (from 1)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[sums; FROM_INTER_NUMSEG; LIM_SEQUENTIALLY] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC
   `gz = \p. riemann_zeta s -
             vsum(1..p - 1) (\m. Cx(&1) / Cx(&m) cpow s)` THEN
  SUBGOAL_THEN
   `(!n. ~(n = 0)
         ==> norm((gz:num->complex) n) <=
             (&1 / &n + &1 / (Re s - &1)) * exp((&1 - Re s) * log(&n))) /\
    (!p n. prime p /\ p <= n
           ==> gz p - vsum(p..n) (\m. Cx(&1) / Cx(&m) cpow s) =
               gz(n + 1))`
  (CONJUNCTS_THEN2 (LABEL_TAC "bound") ASSUME_TAC)
  THENL
   [EXPAND_TAC "gz" THEN
    ASM_SIMP_TAC[GENZETA_BOUND; REAL_ARITH `&2 < x ==> &1 < x`; ADD_SUB] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
    MP_TAC(ISPECL [`\m. Cx(&1) / Cx(&m) cpow s`; `1`; `p - 1`; `n:num`]
      VSUM_COMBINE_R) THEN
    ASM_SIMP_TAC[SUB_ADD; LE_1; ARITH_RULE `p <= n ==> p - 1 <= n`] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC]
  THEN SUBGOAL_THEN `((\p. Cx(c p) * gz p) sums Q) {p | prime p}` MP_TAC THENL
   [EXPAND_TAC "gz" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [sums] THEN
  SUBGOAL_THEN `!n. {p | prime p} INTER (0..n) = {p | prime p /\ p <= n}`
   (fun th -> REWRITE_TAC[th])
  THENL [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; IN_NUMSEG; LE_0];
         ALL_TAC] THEN
  REWRITE_TAC[LIM_SEQUENTIALLY] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF; dist] THEN
  DISCH_THEN(X_CHOOSE_THEN `N0:num` (LABEL_TAC "0"))
  THEN ABBREV_TAC `K = abs B * (&1 + &1 / (Re s - &1))` THEN
  SUBGOAL_THEN `&0 <= K` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_DIV];
    ALL_TAC] THEN
  MP_TAC(SPEC `Cx(Re s - &2)` LIM_1_OVER_POWER) THEN
  REWRITE_TAC[RE_CX] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LIM_SEQUENTIALLY; dist; COMPLEX_SUB_RZERO] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &2 / (K + &1)`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:num` (LABEL_TAC "1"))
  THEN EXISTS_TAC `N0 + N1 + 1` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REMOVE_THEN "0" (MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(x - y) < e / &2 ==> norm(x - a) < e / &2 ==> norm(y - a) < e`)
  THEN SIMP_TAC[GSYM VSUM_CX; complex_div; GSYM VSUM_COMPLEX_RMUL; FINITE_ATMOST;
    TR_ARITH_PRIME_PIT_TAUBERIAN_SWAP; VSUM_COMPLEX_LMUL; FINITE_NUMSEG; GSYM VSUM_SUB]
  THEN SUBGOAL_THEN
   `vsum {p | prime p /\ p <= n}
     (\x. Cx (c x) * gz x - Cx (c x) * vsum (x..n) (\n'. inv (Cx (&n') cpow s))) =
    Cx(sum {p | prime p /\ p <= n} c) * gz(n + 1)`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM VSUM_CX; GSYM VSUM_COMPLEX_RMUL; FINITE_ATMOST] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `p:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_SUB_LDISTRIB] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `n:num`] o
      check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[complex_div; COMPLEX_MUL_LID];
    ALL_TAC]
  THEN USE_THEN "1" (MP_TAC o SPEC `n + 1`) THEN ANTS_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "bound" (MP_TAC o SPEC `n + 1`) THEN
  SIMP_TAC[ADD_EQ_0; ARITH_EQ; COMPLEX_NORM_DIV; COMPLEX_NORM_CX; NORM_CPOW_REAL; REAL_CX;
    RE_CX; REAL_OF_NUM_LT; ARITH_RULE `0 < n + 1`; REAL_ABS_NUM; COMPLEX_NORM_MUL] THEN
  SUBGOAL_THEN
   `&(n + 1) * exp((&1 - Re s) * log(&(n + 1))) =
    inv(exp((Re s - &2) * log(&(n + 1))))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_PRIME_PIT_TAUBERIAN_EXP_LOG_SUC; REAL_EXP_ADD; REAL_EXP_NEG];
    ALL_TAC] THEN
  ABBREV_TAC `X = exp((&1 - Re s) * log(&(n + 1)))` THEN
  ABBREV_TAC `Y = exp((Re s - &2) * log(&(n + 1)))` THEN
  SUBGOAL_THEN `&0 < X /\ &0 < Y` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["X"; "Y"] THEN REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= sum {p | prime p /\ p <= n} c` ASSUME_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
  SUBGOAL_THEN `sum {p | prime p /\ p <= n} c <= abs B * &(n + 1)`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `B * &n` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `abs B * &n` THEN ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&1 / &(n + 1) + &1 / (Re s - &1) <= &1 + &1 / (Re s - &1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `a <= &1 ==> a + b <= &1 + b`) THEN
    ASM_SMT_TAC[REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  TRANS_TAC REAL_LET_TRANS
   `(abs B * &(n + 1)) * ((&1 + &1 / (Re s - &1)) * X)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL2; NORM_POS_LE; REAL_LE_TRANS; REAL_LE_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(abs B * &(n + 1)) * ((&1 + &1 / (Re s - &1)) * X) = K * inv Y`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  TRANS_TAC REAL_LET_TRANS `(K * e / &2) / (K + &1)` THEN CONJ_TAC THENL
   [REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC] THEN
    ASM_SMT_TAC[REAL_LE_LMUL];
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_ARITH `&0 <= K ==> &0 < K + &1`] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Tauberian theorem.                                                    *)
(* ------------------------------------------------------------------------- *)

let TR_ARITH_PRIME_PIT_TAUBERIAN_WEIGHT_THETA_TENDSTO = prove
 (`!(m:num->real) (C:real).
        tr_arith_prime_pit_tauberian_weight m C /\
        tr_arith_prime_pit_boundary m
        ==> ((\x. tr_arith_prime_pit_tauberian_theta m x / x) ---> &1)
            at_posinfinity`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_ARITH_PRIME_PIT_TAUBERIAN_THETA_REAL_LIMIT THEN
  EXISTS_TAC `C:real` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[tr_arith_prime_pit_boundary] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ser"))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [tr_arith_prime_pit_tauberian_weight]) THEN
  MP_TAC(ISPECL [`\p:num. m p * log(&p)`; `C:real`]
     TR_ARITH_PRIME_PIT_TAUBERIAN_NEAR_SERIES) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_PRIME_PIT_TAUBERIAN_LOG_NN; REAL_LE_MUL; REAL_LE_RMUL];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; real_gt] THEN
  DISCH_THEN(X_CHOOSE_THEN `E:complex->complex` (LABEL_TAC "E")) THEN
  SUBGOAL_THEN `(\z. E(z + Cx(&1))) analytic_on {z | Re z >= &1}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `{z | Re z > &0}` THEN
    SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_HALFSPACE_RE_GT; HOLOMORPHIC_ON_OPEN] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_ELIM_THM; real_gt] THEN
      DISCH_TAC THEN REWRITE_TAC[GSYM complex_differentiable] THEN
      SUBGOAL_THEN `(\z. E(z + Cx(&1))) = (E:complex->complex) o (\z. z + Cx(&1))`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_COMPOSE_AT THEN CONJ_TAC THENL
       [COMPLEX_DIFFERENTIABLE_TAC;
        ASM_SMT_TAC[RE_ADD; RE_CX]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; real_ge; real_gt] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC
   `nz1 = \s. (s - Cx(&1)) *
              (riemann_zeta s - inv(s - Cx(&1)) -
               vsum(1..1 - 1) (\m. Cx(&1) / Cx(&m) cpow s)) +
              Cx(&1) - Cx(&1) / Cx(&1) cpow (s - Cx(&1))` THEN
  SUBGOAL_THEN `nz1 holomorphic_on (:complex)` ASSUME_TAC THENL
   [EXPAND_TAC "nz1" THEN MATCH_MP_TAC HOLOMORPHIC_NEARZETA THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(nz1:complex->complex)(Cx(&1)) = Cx(&0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[CPOW_1; COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO; COMPLEX_DIV_1; COMPLEX_ADD_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. ~(z = Cx(&1))
        ==> (nz1:complex->complex) z / (z - Cx(&1)) =
            riemann_zeta z - inv(z - Cx(&1))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN EXPAND_TAC "nz1" THEN
    REWRITE_TAC[CPOW_1; SUB_REFL; NUMSEG_CLAUSES; ARITH_EQ; VSUM_CLAUSES; COMPLEX_VEC_0] THEN
    UNDISCH_TAC `~(z = Cx(&1))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC
   `Z1 = \z. if z = Cx(&1) then complex_derivative nz1 (Cx(&1))
             else (nz1:complex->complex) z / (z - Cx(&1))` THEN
  SUBGOAL_THEN `Z1 holomorphic_on (:complex)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`nz1:complex->complex`; `(:complex)`; `Cx(&1)`]
      POLE_LEMMA_OPEN) THEN
    ASM_REWRITE_TAC[OPEN_UNIV; COMPLEX_SUB_RZERO];
    ALL_TAC] THEN
  ABBREV_TAC
   `F0 = \z. ((E(z + Cx(&1)) + f z) - Cx(&1)) / z - (Z1:complex->complex) z` THEN
  SUBGOAL_THEN `F0 analytic_on {z | Re z >= &1}` ASSUME_TAC THENL
   [EXPAND_TAC "F0" THEN MATCH_MP_TAC ANALYTIC_ON_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC ANALYTIC_ON_DIV THEN REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[ANALYTIC_ON_SUB; ANALYTIC_ON_CONST; ANALYTIC_ON_ADD; real_ge];
        REWRITE_TAC[ANALYTIC_ON_ID];
        ASM_SMT_TAC[RE_CX]];
      ASM_SMT_TAC[ANALYTIC_ON_SUBSET; ANALYTIC_ON_OPEN; OPEN_UNIV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p z. prime p
          ==> cexp(--z * Cx(log(&p))) = Cx(&1) / Cx(&p) cpow z`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ; cpow; CX_INJ; CX_LOG; COMPLEX_MUL_LNEG; CEXP_NEG; complex_div;
     COMPLEX_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. &1 < Re z
        ==> ((\p. Cx(m p * log(&p)) *
                  (riemann_zeta (z + Cx(&1)) -
                   vsum(1..p - 1) (\m. Cx(&1) / Cx(&m) cpow (z + Cx(&1)))))
             sums ((E(z + Cx(&1)) + (f z + Cx(&1) / (z - Cx(&1)))) / z))
            {p | prime p}`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
     [ASM_SMT_TAC[RE_CX];
      ALL_TAC] THEN
    USE_THEN "E" (MP_TAC o SPEC `z + Cx(&1)`) THEN
    REWRITE_TAC[RE_ADD; RE_CX] THEN ANTS_TAC THENL
     [ASM_REAL_ARITH_TAC; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    USE_THEN "ser" (MP_TAC o C MATCH_MP (ASSUME `&1 < Re z`) o
      SPEC `z:complex`) THEN
    ONCE_REWRITE_TAC[TAUT `a ==> b ==> c <=> b /\ a ==> c`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SERIES_ADD) THEN
    DISCH_THEN(MP_TAC o SPEC `inv z:complex` o MATCH_MP SERIES_COMPLEX_RMUL) THEN
    REWRITE_TAC[GSYM complex_div] THEN
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC SUMS_IFF THEN
    X_GEN_TAC `p:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_RING `(z + Cx(&1)) - Cx(&1) = z`] THEN
    SUBGOAL_THEN `~(Cx(&p) cpow z = Cx(&0))` MP_TAC THENL
     [ASM_SMT_TAC[CPOW_EQ_0; CX_INJ; PRIME_IMP_NZ];
      ALL_TAC] THEN
    UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. Re z > &1
        ==> ((\n. Cx(sum {p | prime p /\ p <= n} (\p. m p * log(&p)) / &n -
                     &1) / Cx(&n) cpow z) sums F0 z) (from 1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN REWRITE_TAC[real_gt] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(z = Cx(&0)) /\ ~(z = Cx(&1))` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RE_CX];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\p:num. m p * log(&p)`; `C * log(&4)`; `z + Cx(&1)`;
                   `(E(z + Cx(&1)) + (f z + Cx(&1) / (z - Cx(&1)))) / z`]
      TR_ARITH_PRIME_PIT_TAUBERIAN_EXCHANGE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[RE_ADD; RE_CX; REAL_LE_MUL; TR_ARITH_PRIME_PIT_TAUBERIAN_LOG_NN;
       REAL_MUL_ASSOC; TR_ARITH_PRIME_PIT_TAUBERIAN_THETA_NUM_LE];
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `F0 z = (E(z + Cx(&1)) + (f z + Cx(&1) / (z - Cx(&1)))) / z -
             riemann_zeta z`
    SUBST1_TAC THENL
     [EXPAND_TAC "F0" THEN EXPAND_TAC "Z1" THEN ASM_SIMP_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`~(z = Cx(&0))`; `~(z = Cx(&1))`] THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC SUMS_EQ THEN
    EXISTS_TAC
     `\n. Cx(sum {p | prime p /\ p <= n} (\p. m p * log(&p))) /
          Cx(&n) cpow (z + Cx(&1)) - Cx(&1) / Cx(&n) cpow z` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
      REWRITE_TAC[CPOW_ADD] THEN
      SUBGOAL_THEN
       `Cx(&n) cpow Cx(&1) = Cx(&n) /\ ~(Cx(&n) = Cx(&0)) /\
        ~(Cx(&n) cpow z = Cx(&0))`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[CPOW_N; CX_INJ; CPOW_EQ_0; COMPLEX_POW_1];
        ALL_TAC] THEN
      ASM_SIMP_TAC[CX_SUB; CX_DIV] THEN
      MAP_EVERY UNDISCH_TAC
       [`~(Cx(&n) = Cx(&0))`; `~(Cx(&n) cpow z = Cx(&0))`] THEN
      CONV_TAC COMPLEX_FIELD;
      MATCH_MP_TAC SERIES_SUB THEN ASM_SIMP_TAC[ZETA_CONVERGES]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. &0 <= sum {p | prime p /\ p <= n} (\p. m p * log(&p)) /\
        sum {p | prime p /\ p <= n} (\p. m p * log(&p)) <=
        (C * log(&4)) * &n`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_POS_LE; REAL_LE_MUL;
     TR_ARITH_PRIME_PIT_TAUBERIAN_LOG_NN; REAL_MUL_ASSOC;
     TR_ARITH_PRIME_PIT_TAUBERIAN_THETA_NUM_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`F0:complex->complex`;
    `\n. Cx(sum {p | prime p /\ p <= n} (\p. m p * log(&p)) / &n - &1)`;
    `C * log(&4) + &1`] NEWMAN_INGHAM_THEOREM_STRONG) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[COMPLEX_NORM_CX; REAL_LE_DIV; REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(&1)`) THEN
  REWRITE_TAC[RE_CX; real_ge; REAL_LE_REFL] THEN
  DISCH_THEN(LABEL_TAC "rs" o MATCH_MP REAL_SUMS_RE) THEN
  MATCH_MP_TAC TR_ARITH_PRIME_PIT_TAUBERIAN_STEP THEN
  MAP_EVERY EXISTS_TAC [`C * log(&4)`; `Re(F0(Cx(&1)))`] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    REWRITE_TAC[FINITE_ATMOST; SUBSET; IN_ELIM_THM; IN_DIFF] THEN
    ASM_SMT_TAC[REAL_LE_MUL; LOG_POS];
    ALL_TAC] THEN
  REMOVE_THEN "rs" MP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REAL_SUMS_EQ) THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM; o_DEF] THEN ASM_SMT_TAC[CPOW_N; COMPLEX_POW_1;
    CX_DIV; RE_CX]);;
