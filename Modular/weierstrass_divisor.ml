(* ========================================================================= *)
(* The functions exp(c u) prod sigma(u - a_i)^(n_i) of a lattice: growth,    *)
(* multipliers and logarithmic derivative.                                   *)
(*                                                                           *)
(*   lattice_divisor_function w1 w2 s a n c u                                *)
(*                            exp(c u) times the product over i in s of      *)
(*                            sigma(u - a i)^(n i), with integers n i        *)
(*                                                                           *)
(* The lattice with basis w1, w2, the functions sigma, zeta, wp and wp', the *)
(* quasi-periods eta and the constant s2 are those of Modular/weierstrass.ml *)
(* and Modular/weierstrass_sigma.ml. Where a factor with a negative exponent *)
(* vanishes the value of the function is 0, by the convention for            *)
(* complex_zpow.                                                             *)
(*                                                                           *)
(* Growth: sigma is an entire function of order 2, that is,                  *)
(* |sigma(z)| <= exp(C (1 + |z|)^2) for some C (LATTICE_SIGMA_GROWTH): every *)
(* z is z0 + l with l in the lattice and z0 in a fixed disc, and             *)
(* sigma(z0 + l) = +-exp(eta(l) (z0 + l / 2)) sigma(z0) with                 *)
(* |eta(l)| <= K |l|. Bounds of this form are stable under products, powers, *)
(* differences and translations, so wp and the functions above are           *)
(* quotients of entire functions with such bounds (LATTICE_WP_ORDER_2, from  *)
(* the addition formula of sigma, and LATTICE_DIVISOR_FUNCTION_ORDER_2).     *)
(*                                                                           *)
(* The logarithmic derivative: off the points of the a i + lattice the       *)
(* function does not vanish (LATTICE_DIVISOR_FUNCTION_NZ), and there its     *)
(* logarithmic derivative is c + sum n i zeta(u - a i)                       *)
(* (LATTICE_DIVISOR_FUNCTION_DERIVATIVE).                                    *)
(*                                                                           *)
(* Divisors of degree 0: if the sum of the n i is 0, then a lattice point l  *)
(* multiplies the function by exp(c l - eta(l) sum n i a i)                  *)
(* (LATTICE_DIVISOR_FUNCTION_PERIODIC), and by the addition theorem of zeta  *)
(* the sum of the n i zeta(u - a i) is the sum of the                        *)
(* n i ((wp'(u) + wp'(a i)) / (2 (wp(u) - wp(a i))) - zeta(a i))             *)
(* (LATTICE_ZETA_SUM_WP), so that the logarithmic derivative is a constant   *)
(* plus a rational function of wp and wp'.                                   *)
(*                                                                           *)
(* Sources: K. Chandrasekharan, Elliptic Functions, chapter IV (sigma, zeta  *)
(* and the quasi-periods); J. H. Silverman, The Arithmetic of Elliptic       *)
(* Curves, chapter VI, section 3 (elliptic functions as products of          *)
(* translates of sigma); M. Waldschmidt, Elliptic functions and              *)
(* transcendence, in Surveys in Number Theory, Springer 2008 (the order of   *)
(* sigma from its quasi-periodicity; the multipliers of the functions        *)
(* sigma(z + u) exp(-zeta(u) z) / (sigma(z) sigma(u)) of J.-P. Serre).       *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 31 theorems of this file are kept.  *)

needs "Modular/weierstrass_addition.ml";;
needs "Multivariate/cauchy.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

let lattice_divisor_function = new_definition
 `lattice_divisor_function w1 w2 (s:A->bool) (a:A->complex) (n:A->int)
                           (c:complex) (u:complex) =
        cexp(c * u) *
        cproduct s (\i. complex_zpow (lattice_sigma w1 w2 (u - a i)) (n i))`;;

(* ------------------------------------------------------------------------- *)
(* Functions with a bound exp(C (1 + |z|)^2): constants, exp(c z), products, *)
(* powers, differences, translates and finite products.                      *)
(* ------------------------------------------------------------------------- *)

let WDIV_ONE_LE = prove
 (`!z:complex. &1 <= (&1 + norm z) pow 2`,
  ASM_SMT_TAC[REAL_POW_LE_1; NORM_POS_LE]);;

let WDIV_GROWTH_CONST = prove
 (`!c:complex. ?C. !z:complex. norm c <= exp(C * (&1 + norm z) pow 2)`,
  GEN_TAC THEN EXISTS_TAC `norm(c:complex)` THEN GEN_TAC THEN
  TRANS_TAC REAL_LE_TRANS `exp(norm(c:complex))` THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `norm(c:complex)` REAL_EXP_LE_X) THEN REAL_ARITH_TAC;
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    ASM_SIMP_TAC[REAL_LE_LMUL; NORM_POS_LE; WDIV_ONE_LE]]);;

let WDIV_GROWTH_CEXP = prove
 (`!c. ?C. !z. norm(cexp(c * z)) <= exp(C * (&1 + norm z) pow 2)`,
  GEN_TAC THEN EXISTS_TAC `norm(c:complex)` THEN GEN_TAC THEN
  REWRITE_TAC[NORM_CEXP; REAL_EXP_MONO_LE] THEN
  ASM_SMT_TAC[COMPLEX_NORM_GE_RE_IM; COMPLEX_NORM_MUL]);;

let WDIV_GROWTH_MUL = prove
 (`!f g:complex->complex.
        (?C. !z. norm(f z) <= exp(C * (&1 + norm z) pow 2)) /\
        (?C. !z. norm(g z) <= exp(C * (&1 + norm z) pow 2))
        ==> ?C. !z. norm(f z * g z) <= exp(C * (&1 + norm z) pow 2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `C1:real`)
                             (X_CHOOSE_TAC `C2:real`)) THEN
  EXISTS_TAC `C1 + C2:real` THEN ASM_SMT_TAC[COMPLEX_NORM_MUL;
    REAL_ADD_RDISTRIB; REAL_EXP_ADD; REAL_LE_MUL2; NORM_POS_LE]);;

let WDIV_GROWTH_POW = prove
 (`!(f:complex->complex) k.
        (?C. !z. norm(f z) <= exp(C * (&1 + norm z) pow 2))
        ==> ?C. !z. norm(f z pow k) <= exp(C * (&1 + norm z) pow 2)`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[complex_pow; WDIV_GROWTH_CONST] THEN
  MATCH_MP_TAC WDIV_GROWTH_MUL THEN ASM_REWRITE_TAC[]);;

let WDIV_GROWTH_SUB = prove
 (`!f g:complex->complex.
        (?C. !z. norm(f z) <= exp(C * (&1 + norm z) pow 2)) /\
        (?C. !z. norm(g z) <= exp(C * (&1 + norm z) pow 2))
        ==> ?C. !z. norm(f z - g z) <= exp(C * (&1 + norm z) pow 2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `C1:real`)
                             (X_CHOOSE_TAC `C2:real`)) THEN
  EXISTS_TAC `abs C1 + abs C2 + &1` THEN X_GEN_TAC `z:complex` THEN
  TRANS_TAC REAL_LE_TRANS `norm((f:complex->complex) z) +
    norm((g:complex->complex) z)` THEN
  CONJ_TAC THENL [CONV_TAC NORM_ARITH; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `exp(C1 * (&1 + norm(z:complex)) pow 2) + exp(C2 *
    (&1 + norm z) pow 2)` THEN
  ASM_SIMP_TAC[REAL_LE_ADD2] THEN
  MP_TAC(SPEC_ALL WDIV_ONE_LE) THEN
  ABBREV_TAC `X = (&1 + norm(z:complex)) pow 2` THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `&2 * exp((abs C1 + abs C2) * X)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `a <= c /\ b <= c ==> a + b <= &2 * c`) THEN
    ASM_SMT_TAC[REAL_EXP_MONO_LE; REAL_LE_RMUL];
    REWRITE_TAC[REAL_ARITH `(a + b + &1) * X = X + (a + b) * X`] THEN
    ASM_SMT_TAC[REAL_EXP_ADD; REAL_LE_RMUL; REAL_EXP_POS_LE; REAL_EXP_LE_X]]);;

let WDIV_GROWTH_SHIFT = prove
 (`!(f:complex->complex) a.
        (?C. !z. norm(f z) <= exp(C * (&1 + norm z) pow 2))
        ==> ?C. !z. norm(f(z + a)) <= exp(C * (&1 + norm z) pow 2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  EXISTS_TAC `abs C * (&1 + norm(a:complex)) pow 2` THEN
  X_GEN_TAC `z:complex` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z + a:complex`) THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs C * (&1 + norm(z + a:complex)) pow 2` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_POW_2];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_POW_MUL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN
  ASM_SMT_TAC[NORM_TRIANGLE; NORM_POS_LE; REAL_LE_MUL]);;

let WDIV_GROWTH_CPRODUCT = prove
 (`!(f:A->complex->complex) s.
        FINITE s /\
        (!i. i IN s ==> ?C. !z. norm(f i z) <= exp(C * (&1 + norm z) pow 2))
        ==> ?C. !z. norm(cproduct s (\i. f i z)) <=
                    exp(C * (&1 + norm z) pow 2)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES; WDIV_GROWTH_CONST; FORALL_IN_INSERT;
    WDIV_GROWTH_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The sigma function has order 2.                                           *)
(* ------------------------------------------------------------------------- *)

let WDIV_REAL_LEMMA = prove
 (`!(K:real) (R:real) (e:real) (n:real) (p:real) (q:real).
        &0 <= K /\ &0 <= R /\ &0 <= q /\ &0 <= n /\ &0 <= e /\ &0 <= p /\
        e <= K * n /\ p <= R + n / &2 /\ n <= q + R
        ==> e * p <= (K * (&1 + R) * (&1 + &2 * R)) * (&1 + q) pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= R * q` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(K * ((&1 + R) * (&1 + q))) * ((&1 + &2 * R) * (&1 + q))` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  ASM_SMT_TAC[REAL_LE_MUL2; REAL_LE_TRANS]);;

let LATTICE_SIGMA_GROWTH = prove
 (`!w1 w2. lattice_basis w1 w2
           ==> ?C. !z. norm(lattice_sigma w1 w2 z) <=
                       exp(C * (&1 + norm z) pow 2)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `R = norm(w1:complex) + norm(w2:complex)` THEN
  ABBREV_TAC `K = norm(lattice_s2 w1 w2) + pi / abs(Im(cnj w1 * w2))` THEN
  SUBGOAL_THEN `&0 <= R /\ &0 <= K` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[NORM_POS_LE; REAL_LE_DIV; PI_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?M. &0 < M /\
        !z. norm z <= R ==> norm(lattice_sigma w1 w2 z) <= M`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`lattice_sigma w1 w2`; `cball(Cx(&0),R)`]
      COMPACT_CONTINUOUS_IMAGE) THEN
    ASM_SIMP_TAC[COMPACT_CBALL; HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
                 HOLOMORPHIC_ON_LATTICE_SIGMA] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_CBALL; dist;
                COMPLEX_SUB_LZERO; NORM_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. l IN period_lattice w1 w2
        ==> norm(lattice_eta w1 w2 l) <= K * norm l`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LATTICE_ETA_CANONICAL; NORM_TRIANGLE; COMPLEX_NORM_MUL;
     COMPLEX_NORM_CX; COMPLEX_NORM_CNJ; REAL_ABS_DIV; REAL_ABS_PI];
    ALL_TAC] THEN
  EXISTS_TAC `K * (&1 + R) * (&1 + &2 * R) + M` THEN
  X_GEN_TAC `z:complex` THEN
  MP_TAC(SPEC_ALL LATTICE_REDUCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `z - l:complex`; `l:complex`]
    LATTICE_SIGMA_PERIODIC) THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_ADD] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `norm(lattice_psi w1 w2 l) = &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[lattice_psi; NORM_NEG; COMPLEX_NORM_CX];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL; REAL_MUL_LID] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [REAL_ADD_RDISTRIB] THEN
  REWRITE_TAC[REAL_EXP_ADD] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN CONJ_TAC THENL
   [REWRITE_TAC[NORM_CEXP; REAL_EXP_MONO_LE] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm(lattice_eta w1 w2 l * (z - l + l / Cx(&2)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `abs x <= a ==> x <= a`) THEN
      REWRITE_TAC[COMPLEX_NORM_GE_RE_IM];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC WDIV_REAL_LEMMA THEN
    EXISTS_TAC `norm(l:complex)` THEN
    ASM_SIMP_TAC[NORM_POS_LE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(NORM_ARITH
       `norm(z - l:complex) <= R /\ norm(h) = norm l / &2
        ==> norm(z - l + h) <= R + norm l / &2`) THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX] THEN
      REAL_ARITH_TAC;
      UNDISCH_TAC `norm(z - l:complex) <= R` THEN CONV_TAC NORM_ARITH];
    TRANS_TAC REAL_LE_TRANS `M:real` THEN
    ASM_SIMP_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `exp M` THEN CONJ_TAC THENL
     [MP_TAC(SPEC `M:real` REAL_EXP_LE_X) THEN REAL_ARITH_TAC;
      REWRITE_TAC[REAL_EXP_MONO_LE] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LT_IMP_LE; WDIV_ONE_LE]]]);;

(* ------------------------------------------------------------------------- *)
(* wp is a quotient of entire functions of order 2: for the half period      *)
(* b = w1 / 2, by the addition formula of sigma,                             *)
(* wp(z) = (wp(b) sigma(b)^2 sigma(z)^2 - sigma(z + b) sigma(z - b)) /       *)
(*         (sigma(b)^2 sigma(z)^2).                                          *)
(* ------------------------------------------------------------------------- *)

let WDIV_GROWTH_PAIR = prove
 (`!(f:complex->complex) (g:complex->complex).
        (?C. !z. norm(f z) <= exp(C * (&1 + norm z) pow 2)) /\
        (?C. !z. norm(g z) <= exp(C * (&1 + norm z) pow 2))
        ==> ?C. !z. norm(f z) <= exp(C * (&1 + norm z) pow 2) /\
                    norm(g z) <= exp(C * (&1 + norm z) pow 2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `C1:real`)
                             (X_CHOOSE_TAC `C2:real`)) THEN
  EXISTS_TAC `max C1 C2` THEN X_GEN_TAC `z:complex` THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`)) THEN
  SUBGOAL_THEN
   `exp(C1 * (&1 + norm(z:complex)) pow 2) <=
    exp(max C1 C2 * (&1 + norm z) pow 2) /\
    exp(C2 * (&1 + norm(z:complex)) pow 2) <=
    exp(max C1 C2 * (&1 + norm z) pow 2)`
  MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  ASM_SMT_TAC[REAL_EXP_MONO_LE; REAL_LE_RMUL; REAL_LE_POW_2]);;

let LATTICE_WP_ORDER_2 = prove
 (`!w1 w2.
     lattice_basis w1 w2
     ==> ?g h C. g holomorphic_on (:complex) /\ h holomorphic_on (:complex) /\
                 (!z. norm(g z) <= exp(C * (&1 + norm z) pow 2) /\
                      norm(h z) <= exp(C * (&1 + norm z) pow 2)) /\
                 (!z. ~(z IN period_lattice w1 w2)
                      ==> ~(h z = Cx(&0)) /\ lattice_wp w1 w2 z = g z / h z)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `b = w1 / Cx(&2)` THEN
  SUBGOAL_THEN `~(b IN period_lattice w1 w2)` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN ASM_SIMP_TAC[LATTICE_HALF_PERIODS]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL LATTICE_SIGMA_GROWTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\z. lattice_wp w1 w2 b * lattice_sigma w1 w2 b pow 2 *
         lattice_sigma w1 w2 z pow 2 -
         lattice_sigma w1 w2 (z + b) * lattice_sigma w1 w2 (z - b)`;
    `\z. lattice_sigma w1 w2 b pow 2 * lattice_sigma w1 w2 z pow 2`]
   WDIV_GROWTH_PAIR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC WDIV_GROWTH_SUB THEN CONJ_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[WDIV_GROWTH_MUL; WDIV_GROWTH_CONST; WDIV_GROWTH_POW;
      complex_sub; WDIV_GROWTH_SHIFT];
    DISCH_THEN(X_CHOOSE_TAC `C:real`)] THEN
  MAP_EVERY EXISTS_TAC
   [`\z. lattice_wp w1 w2 b * lattice_sigma w1 w2 b pow 2 *
         lattice_sigma w1 w2 z pow 2 -
         lattice_sigma w1 w2 (z + b) * lattice_sigma w1 w2 (z - b)`;
    `\z. lattice_sigma w1 w2 b pow 2 * lattice_sigma w1 w2 z pow 2`;
    `C:real`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_POW;
      HOLOMORPHIC_ON_LATTICE_SIGMA_COMPOSE; HOLOMORPHIC_ON_ADD;
      HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID];
    ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_POW;
      HOLOMORPHIC_ON_LATTICE_SIGMA_COMPOSE; HOLOMORPHIC_ON_ID];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[LATTICE_SIGMA_ADDITION] THEN
    MP_TAC(SPECL [`w1:complex`; `w2:complex`] LATTICE_SIGMA_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
      MP_TAC(SPEC `z:complex` th) THEN MP_TAC(SPEC `b:complex` th)) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Integer powers of exponentials and of a fixed number, and sums of         *)
(* integers as complex numbers.                                              *)
(* ------------------------------------------------------------------------- *)

let WDIV_ZPOW_CEXP = prove
 (`!z n. complex_zpow (cexp z) n = cexp(Cx(real_of_int n) * z)`,
  ASM_SMT_TAC[INT_IMAGE; COMPLEX_ZPOW_POW; CX_NEG;
    COMPLEX_MUL_LNEG; CEXP_NEG; CEXP_N]);;

let WDIV_CPRODUCT_ZPOW = prove
 (`!(n:A->int) s x.
        FINITE s /\ ~(x = Cx(&0))
        ==> cproduct s (\i. complex_zpow x (n i)) =
            complex_zpow x (isum s n)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[CPRODUCT_CLAUSES; ISUM_CLAUSES; COMPLEX_ZPOW_0;
           COMPLEX_ZPOW_ADD]);;

let WDIV_CX_ISUM = prove
 (`!(n:A->int) s.
        FINITE s
        ==> Cx(real_of_int(isum s n)) = vsum s (\i. Cx(real_of_int(n i)))`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[ISUM_CLAUSES; VSUM_CLAUSES; int_of_num_th; int_add_th; CX_ADD;
           COMPLEX_VEC_0]);;

(* ------------------------------------------------------------------------- *)
(* The multipliers: for a lattice point l and sum n i = 0, the value at      *)
(* u + l is exp(c l - eta(l) sum n i a i) times the value at u. This holds   *)
(* at all u: where a factor vanishes both sides are 0.                       *)
(* ------------------------------------------------------------------------- *)

let LATTICE_DIVISOR_FUNCTION_PERIODIC = prove
 (`!w1 w2 (s:A->bool) a n c u l.
     lattice_basis w1 w2 /\ FINITE s /\ isum s n = &0 /\
     l IN period_lattice w1 w2
     ==> lattice_divisor_function w1 w2 s a n c (u + l) =
         cexp(c * l -
              lattice_eta w1 w2 l *
              vsum s (\i. Cx(real_of_int(n i)) * a i)) *
         lattice_divisor_function w1 w2 s a n c u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[lattice_divisor_function] THEN
  SUBGOAL_THEN
   `!i:A. lattice_sigma w1 w2 ((u + l) - a i) =
          lattice_psi w1 w2 l *
          cexp(lattice_eta w1 w2 l * ((u - a i) + l / Cx(&2))) *
          lattice_sigma w1 w2 (u - a i)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN
    ASM_SIMP_TAC[GSYM LATTICE_SIGMA_PERIODIC] THEN
    AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_ZPOW_MUL; WDIV_ZPOW_CEXP] THEN
  ASM_SIMP_TAC[CPRODUCT_MUL] THEN
  ASM_SIMP_TAC[WDIV_CPRODUCT_ZPOW; LATTICE_PSI_NZ; COMPLEX_ZPOW_0] THEN
  ASM_SIMP_TAC[GSYM CEXP_VSUM] THEN
  SUBGOAL_THEN
   `vsum s (\i:A. Cx(real_of_int(n i)) *
                  lattice_eta w1 w2 l * ((u - a i) + l / Cx(&2))) =
    (lattice_eta w1 w2 l * (u + l / Cx(&2))) *
    vsum s (\i. Cx(real_of_int(n i))) -
    lattice_eta w1 w2 l * vsum s (\i. Cx(real_of_int(n i)) * a i)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_SUB] THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM WDIV_CX_ISUM; int_of_num_th; COMPLEX_MUL_RID;
    COMPLEX_MUL_ASSOC; GSYM CEXP_ADD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Off the points of the a i + lattice the function does not vanish, and its *)
(* logarithmic derivative is c + sum n i zeta(u - a i).                      *)
(* ------------------------------------------------------------------------- *)

let LATTICE_DIVISOR_FUNCTION_NZ = prove
 (`!w1 w2 (s:A->bool) a n c u.
     lattice_basis w1 w2 /\ FINITE s /\
     (!i. i IN s ==> ~(u - a i IN period_lattice w1 w2))
     ==> ~(lattice_divisor_function w1 w2 s a n c u = Cx(&0))`,
  ASM_SMT_TAC[lattice_divisor_function; COMPLEX_ENTIRE; CEXP_NZ; CPRODUCT_EQ_0;
    COMPLEX_ZPOW_EQ_0; LATTICE_SIGMA_EQ_0]);;

let WDIV_HAS_COMPLEX_DERIVATIVE_CPRODUCT = prove
 (`!(f:A->complex->complex) d z s.
        FINITE s /\
        (!i. i IN s ==> (f i has_complex_derivative d i * f i z) (at z))
        ==> ((\w. cproduct s (\i. f i w)) has_complex_derivative
             vsum s d * cproduct s (\i. f i z)) (at z)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[CPRODUCT_CLAUSES; VSUM_CLAUSES; COMPLEX_VEC_0;
                COMPLEX_MUL_LZERO; HAS_COMPLEX_DERIVATIVE_CONST];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[CPRODUCT_CLAUSES; VSUM_CLAUSES] THEN
  REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`(f:A->complex->complex) x`;
    `(d:A->complex) x * (f:A->complex->complex) x z`;
    `\w. cproduct s (\i:A. (f:A->complex->complex) i w)`;
    `vsum s (d:A->complex) * cproduct s (\i. (f:A->complex->complex) i z)`;
    `z:complex`] HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

let WDIV_HAS_COMPLEX_DERIVATIVE_FACTOR = prove
 (`!w1 w2 a n u.
        lattice_basis w1 w2 /\ ~(u - a IN period_lattice w1 w2)
        ==> ((\w. complex_zpow (lattice_sigma w1 w2 (w - a)) n)
             has_complex_derivative
             (Cx(real_of_int n) * lattice_zeta w1 w2 (u - a)) *
             complex_zpow (lattice_sigma w1 w2 (u - a)) n) (at u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\w. lattice_sigma w1 w2 (w - a)`;
    `lattice_sigma w1 w2 (u - a) * lattice_zeta w1 w2 (u - a)`;
    `u:complex`; `n:int`] HAS_COMPLEX_DERIVATIVE_COMPLEX_ZPOW_AT) THEN
  ASM_SIMP_TAC[LATTICE_SIGMA_EQ_0] THEN ANTS_TAC THENL
   [REWRITE_TAC[complex_sub] THEN
    ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_SHIFT; complex_sub;
      HAS_COMPLEX_DERIVATIVE_LATTICE_SIGMA];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `~(lattice_sigma w1 w2 (u - a) = Cx(&0))` MP_TAC THENL
     [ASM_SIMP_TAC[LATTICE_SIGMA_EQ_0]; ALL_TAC] THEN
    SIMP_TAC[COMPLEX_ZPOW_SUB; COMPLEX_ZPOW_1] THEN
    CONV_TAC COMPLEX_FIELD]);;

let LATTICE_DIVISOR_FUNCTION_DERIVATIVE = prove
 (`!w1 w2 (s:A->bool) a n c u.
     lattice_basis w1 w2 /\ FINITE s /\
     (!i. i IN s ==> ~(u - a i IN period_lattice w1 w2))
     ==> (lattice_divisor_function w1 w2 s a n c has_complex_derivative
          (c + vsum s (\i. Cx(real_of_int(n i)) *
                           lattice_zeta w1 w2 (u - a i))) *
          lattice_divisor_function w1 w2 s a n c u) (at u)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV) [GSYM ETA_AX] THEN
  REWRITE_TAC[lattice_divisor_function] THEN
  MP_TAC(ISPECL
   [`\w. cexp(c * w)`; `c * cexp(c * u)`;
    `\w. cproduct s
          (\i:A. complex_zpow (lattice_sigma w1 w2 (w - a i)) (n i))`;
    `vsum s (\i:A. Cx(real_of_int(n i)) * lattice_zeta w1 w2 (u - a i)) *
     cproduct s
      (\i. complex_zpow (lattice_sigma w1 w2 (u - a i)) (n i))`;
    `u:complex`] HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
  ASM_SIMP_TAC[WDIV_HAS_COMPLEX_DERIVATIVE_CPRODUCT;
    WDIV_HAS_COMPLEX_DERIVATIVE_FACTOR] THEN ANTS_TAC THENL
   [COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The logarithmic derivative in terms of wp and wp': by the addition        *)
(* theorem of zeta at u and -a, zeta(u - a) = zeta(u) - zeta(a) +            *)
(* (wp'(u) + wp'(a)) / (2 (wp(u) - wp(a))), and the terms n i zeta(u) add up *)
(* to 0 when the sum of the n i is 0.                                        *)
(* ------------------------------------------------------------------------- *)

let LATTICE_ZETA_SUM_WP = prove
 (`!w1 w2 (s:A->bool) a n u.
     lattice_basis w1 w2 /\ FINITE s /\ isum s n = &0 /\
     ~(u IN period_lattice w1 w2) /\
     (!i. i IN s ==> ~(a i IN period_lattice w1 w2) /\
                     ~(u - a i IN period_lattice w1 w2) /\
                     ~(u + a i IN period_lattice w1 w2))
     ==> vsum s (\i. Cx(real_of_int(n i)) * lattice_zeta w1 w2 (u - a i)) =
         vsum s (\i. Cx(real_of_int(n i)) *
                     ((lattice_wp_deriv w1 w2 u +
                       lattice_wp_deriv w1 w2 (a i)) /
                      (Cx(&2) *
                       (lattice_wp w1 w2 u - lattice_wp w1 w2 (a i))) -
                      lattice_zeta w1 w2 (a i)))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `vsum s (\i:A. lattice_zeta w1 w2 u * Cx(real_of_int(n i))
    + Cx(real_of_int(n i)) * ((lattice_wp_deriv w1 w2 u + lattice_wp_deriv w1
    w2 (a i)) / (Cx(&2) * (lattice_wp w1 w2 u - lattice_wp w1 w2 (a i))) -
    lattice_zeta w1 w2 (a i)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:A`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`w1:complex`; `w2:complex`; `u:complex`;
                  `--((a:A->complex) i)`] LATTICE_ZETA_ADDITION) THEN
    ASM_REWRITE_TAC[PERIOD_LATTICE_NEG; GSYM complex_sub;
                    COMPLEX_RING `u - --a:complex = u + a`] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[LATTICE_ZETA_NEG; LATTICE_WP_DERIV_NEG; LATTICE_WP_NEG;
      IN_DELETE; complex_div] THEN CONV_TAC COMPLEX_RING;
    ASM_SIMP_TAC[VSUM_ADD; VSUM_COMPLEX_LMUL; GSYM WDIV_CX_ISUM; int_of_num_th;
      COMPLEX_MUL_RZERO; COMPLEX_ADD_LID]]);;

(* ------------------------------------------------------------------------- *)
(* The function is a quotient of entire functions of order 2: the numerator  *)
(* is exp(c u) times the product of the factors with n i >= 0, the           *)
(* denominator the product of the sigma(u - a i)^(-n i) with n i < 0.        *)
(* ------------------------------------------------------------------------- *)

let LATTICE_DIVISOR_FUNCTION_ORDER_2 = prove
 (`!w1 w2 (s:A->bool) a n c.
     lattice_basis w1 w2 /\ FINITE s
     ==> ?g h C. g holomorphic_on (:complex) /\ h holomorphic_on (:complex) /\
                 (!z. norm(g z) <= exp(C * (&1 + norm z) pow 2) /\
                      norm(h z) <= exp(C * (&1 + norm z) pow 2)) /\
                 (!u. (!i. i IN s ==> ~(u - a i IN period_lattice w1 w2))
                      ==> ~(h u = Cx(&0)) /\
                          lattice_divisor_function w1 w2 s a n c u =
                          g u / h u)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!b k. ?C. !z. norm(lattice_sigma w1 w2 (z - b) pow k) <=
                  exp(C * (&1 + norm z) pow 2)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[WDIV_GROWTH_POW; complex_sub; WDIV_GROWTH_SHIFT;
      LATTICE_SIGMA_GROWTH];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\u. cexp(c * u) *
         cproduct s
          (\i:A. if &0 <= n i
                 then lattice_sigma w1 w2 (u - a i) pow num_of_int(n i)
                 else Cx(&1))`;
    `\u. cproduct s
          (\i:A. if &0 <= n i then Cx(&1)
                 else lattice_sigma w1 w2 (u - a i) pow num_of_int(--(n i)))`]
   WDIV_GROWTH_PAIR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC WDIV_GROWTH_MUL THEN REWRITE_TAC[WDIV_GROWTH_CEXP];
      ALL_TAC] THEN
    MATCH_MP_TAC WDIV_GROWTH_CPRODUCT THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `&0 <= (n:A->int) i` THEN
    ASM_REWRITE_TAC[WDIV_GROWTH_CONST];
    DISCH_THEN(X_CHOOSE_TAC `C:real`)] THEN
  MAP_EVERY EXISTS_TAC
   [`\u. cexp(c * u) *
         cproduct s
          (\i:A. if &0 <= n i
                 then lattice_sigma w1 w2 (u - a i) pow num_of_int(n i)
                 else Cx(&1))`;
    `\u. cproduct s
          (\i:A. if &0 <= n i then Cx(&1)
                 else lattice_sigma w1 w2 (u - a i) pow num_of_int(--(n i)))`;
    `C:real`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!b k. (\u. lattice_sigma w1 w2 (u - b) pow k) holomorphic_on (:complex)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_POW; HOLOMORPHIC_ON_LATTICE_SIGMA_COMPOSE;
      HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`\u:complex. c * u`; `cexp`; `(:complex)`]
        HOLOMORPHIC_ON_COMPOSE) THEN
      REWRITE_TAC[o_DEF; HOLOMORPHIC_ON_CEXP] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID];
      ALL_TAC] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN
    ASM_SMT_TAC[HOLOMORPHIC_ON_CONST];
    MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN
    ASM_SMT_TAC[HOLOMORPHIC_ON_CONST];
    X_GEN_TAC `u:complex` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[CPRODUCT_EQ_0; NOT_EXISTS_THM] THEN
      X_GEN_TAC `i:A` THEN
      ASM_CASES_TAC `(i:A) IN s` THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN
      ASM_SIMP_TAC[COMPLEX_POW_EQ_0; LATTICE_SIGMA_EQ_0] THEN
      CONV_TAC COMPLEX_RING;
      REWRITE_TAC[lattice_divisor_function; complex_div;
                  GSYM COMPLEX_MUL_ASSOC] THEN
      AP_TERM_TAC THEN
      ASM_SIMP_TAC[GSYM CPRODUCT_INV; GSYM CPRODUCT_MUL] THEN
      MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SMT_TAC[complex_zpow; COMPLEX_INV_1;
        COMPLEX_MUL_RID; COMPLEX_MUL_LID]]]);;
