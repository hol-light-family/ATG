(* ========================================================================= *)
(* Belyi's theorem on P^1 over Q, in polynomial form.                        *)
(*                                                                           *)
(* For every nonzero polynomial f with rational coefficients there is a     *)
(* Shabat (Belyi) polynomial P with rational coefficients, of degree N >= 1, *)
(* whose finite critical values lie in the set of 0 and 1 and which maps   *)
(* every root of f to 0 or 1. As a map of P^1 it is unramified outside 0,  *)
(* 1 and infinity and the marks (the fibres of 0, 1 and infinity) contain  *)
(* the roots of f and infinity; there are N + 2 of them                     *)
(* (ABC/abc_app_belyi_count.ml).                                             *)
(* G. V. Belyi, Izv. Akad. Nauk SSSR 43 (1979) 267-276; the polynomial      *)
(* form of the second step is the usual variant with an affine map and the *)
(* maps x^m (1 - x)^n.                                                       *)
(*                                                                           *)
(* Main results.                                                             *)
(* - ABC_APP_BELYI_POLY: the Shabat polynomial P (coefficients c, degree N). *)
(* - ABC_APP_BELYI_DATA: the same with the radical polynomial g of exact    *)
(*   degree N + 1, whose zeros are the z with P(z) = 0 or P(z) = 1          *)
(*   (ABC_APP_BELYI_SHABAT_RADICAL); the input of ABC/abc_app_langevin.ml.  *)
(*                                                                           *)
(* Proof. Every polynomial is handled as a function with abc_app_ratpoly of  *)
(* ABC/abc_app_belyi_lib.ml; f is the polynomial with coefficients a.        *)
(* Step 1 (rational marks), ABC_APP_BELYI_STEP1, by strong induction on a   *)
(* degree bound of h: with the current composite Q (nonconstant), a finite  *)
(* set R of rationals and a nonzero rational polynomial h, every z with     *)
(* f(z) = 0 or Q'(z) = 0 has Q(z) in R or h(Q(z)) = 0. Start with Q the     *)
(* identity, R empty and h = f. If h has exact degree k >= 1, replace Q by  *)
(* h(Q), R by 0 and the values h(r), r in R, and h by the critical value    *)
(* polynomial C of h (ABC_APP_BELYI_CRITVAL: monic of degree k - 1,         *)
(* rational, C(h(b)) = 0 whenever h'(b) = 0); if h is a nonzero constant, Q *)
(* and R are as required. The rational roots of h are not stripped first    *)
(* (the degree of h drops by one in every step anyway).                     *)
(* Critical values: h' = k c_k times the product of the z - b_i             *)
(* (COMPLEX_POLYFUN_FACTOR of Baker/algebraic.ml); the monic product has    *)
(* rational coefficients, so all power sums of the b_i are rational, then   *)
(* all power sums of the h(b_i) (powers of h are rational polynomials),     *)
(* then the coefficients of the product of the w - h(b_i) are rational.     *)
(* Both directions of Newton's identities over Q are the subring lemmas     *)
(* powersums_subring_if_poly_subring and                                    *)
(* coeff_poly_subring_if_powersums_subring of 100/transcendence.ml for the  *)
(* subring QinC of the complex numbers (ABC_APP_BELYI_NEWTON_POWER_SUMS,    *)
(* ABC_APP_BELYI_NEWTON_COEFFS), with ABC_APP_BELYI_QINC_REAL of            *)
(* ABC/abc_app_belyi_lib.ml identifying QinC with the rational reals.       *)
(* Step 2 (marks to 0 and 1): an affine map sends min R to 0 and max R to 1 *)
(* (ABC_APP_BELYI_STEP2_AFFINE); then, by induction on the number of marks  *)
(* strictly between 0 and 1 (ABC_APP_BELYI_STEP2_LOOP), for such a mark s = *)
(* p/(p + q) the polynomial B(x) = x^p (1 - x)^q / (s^p (1 - s)^q) maps the *)
(* interval to itself (ABC_APP_BELYI_AMGM, proved with 1 + x <= exp x and   *)
(* not with AGM, a name that Library/agm.ml and                             *)
(* Multivariate/realanalysis.ml bind to different statements), sends 0 and  *)
(* 1 to 0 and s to 1, and has the critical points 0, 1 and s only           *)
(* (ABC_APP_BELYI_BMAP_CRIT); replace Q by B(Q).                            *)
(* At the end the marks lie in the set of 0 and 1, and                      *)
(* ABC_APP_RATPOLY_DEGREE_NONCONSTANT gives N and c. DATA adds              *)
(* ABC_APP_BELYI_SHABAT_RADICAL.                                            *)
(* Internal lemmas (reusable): ABC_APP_BELYI_QINC_VSUM (finite sums in      *)
(* QinC), _NEWTON_POWER_SUMS, _NEWTON_COEFFS                                *)
(* (Newton over Q for a product of linear factors), _CRITVAL (rational      *)
(* critical value polynomial), _AMGM (x^p (1 - x)^q is largest at p/(p + q) *)
(* on the unit interval), _RATIONAL_UNIT,                                   *)
(* _CV_NONCONSTANT, _STEP2_HAS_DERIVATIVE, _BMAP_RATPOLY, _BMAP_DERIVATIVE, *)
(* _BMAP_CRIT, _BMAP_VALUES, _STEP1, _STEP2_AFFINE, _STEP2_LOOP.            *)
(* Priority: real (the coefficients are real numbers).                       *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 18 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_app_belyi_count.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Finite sums in QinC, the subring of the rational numbers inside C.       *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_BELYI_QINC_VSUM = prove
 (`!(f:A->complex) s.
        FINITE s /\ (!i. i IN s ==> f i IN QinC) ==> vsum s f IN QinC`,
  SIMP_TAC[COMPLEX_SUBRING_VSUM; QinC_subring_complex]);;

(* ------------------------------------------------------------------------- *)
(* Newton's identities over Q.                                              *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_BELYI_NEWTON_POWER_SUMS = prove
 (`!s (z:A->complex) c.
        FINITE s /\
        (!x. cproduct s (\i. x - z i) = vsum(0..CARD s) (\k. c k * x pow k)) /\
        (!k. k <= CARD s ==> c k IN QinC)
        ==> !m. vsum s (\i. z i pow m) IN QinC`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL [`complex_ring`; `QinC`; `s:A->bool`; `z:A->complex`;
                 `m:num`] powersums_subring_if_poly_subring) THEN
  MP_TAC(SPEC_ALL MONIC_VANISHING_AT_COMPLEX_COEFF) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; QinC_subring_complex;
               IN_UNIV; COMPLEX_RING_CLAUSES; COMPLEX_RING_SUM;
               COMPLEX_RING_POW] THEN
  ASM_SMT_TAC[QinC_0]);;

let ABC_APP_BELYI_NEWTON_COEFFS = prove
 (`!s (z:A->complex) c.
        FINITE s /\
        (!x. cproduct s (\i. x - z i) = vsum(0..CARD s) (\k. c k * x pow k)) /\
        (!m. vsum s (\i. z i pow m) IN QinC)
        ==> !k. k <= CARD s ==> c k IN QinC`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `QinC`; `s:A->bool`; `z:A->complex`]
    coeff_poly_subring_if_powersums_subring) THEN
  MP_TAC(SPEC_ALL MONIC_VANISHING_AT_COMPLEX_COEFF) THEN
  ASM_SIMP_TAC[subring_complex_QinC; ring_hasQ_QinC; QinC_ring_clauses;
               IN_UNIV; COMPLEX_RING_CLAUSES; COMPLEX_RING_SUM;
               COMPLEX_RING_POW] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[]) THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The critical value polynomial of a rational polynomial.                  *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_BELYI_CV_NONCONSTANT = prove
 (`!(c:num->real) k.
        1 <= k /\ ~(c k = &0)
        ==> ~(?w. !z. vsum(0..k) (\i. Cx(c i) * z pow i) = w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_POLYFUN_EQ_CONST; IN_NUMSEG; CX_INJ] THEN
  ASM_MESON_TAC[LE_REFL]);;

let ABC_APP_BELYI_CRITVAL = prove
 (`!(c:num->real) k.
        1 <= k /\ (!i. rational(c i)) /\ ~(c k = &0)
        ==> ?e:num->real.
              (!i. rational(e i)) /\ e(k - 1) = &1 /\
              !b. vsum(1..k) (\i. Cx(&i * c i) * b pow (i - 1)) = Cx(&0)
                  ==> vsum(0..k-1) (\j. Cx(e j) *
                         vsum(0..k) (\i. Cx(c i) * b pow i) pow j) = Cx(&0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_APP_POLY_DERIVATIVE_SHIFT] THEN
  SUBGOAL_THEN `~(&k * (c:num->real) k = &0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_ENTIRE; REAL_OF_NUM_EQ; ARITH_RULE `1 <= k ==> ~(k = 0)`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k - 1`; `\j. Cx(&(j + 1) * (c:num->real)(j + 1))`]
    COMPLEX_POLYFUN_FACTOR) THEN
  ASM_SIMP_TAC[SUB_ADD; CX_INJ] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num->complex` (LABEL_TAC "rfac")) THEN
  SUBGOAL_THEN `!p. vsum(1..k-1) (\i. (r:num->complex) i pow p) IN QinC`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_APP_BELYI_NEWTON_POWER_SUMS THEN
    EXISTS_TAC `\j. Cx((&(j + 1) * (c:num->real)(j + 1)) / (&k * c k))` THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; CARD_NUMSEG_1; ABC_APP_BELYI_QINC_CX;
      RATIONAL_CLOSED] THEN
    REWRITE_TAC[CX_DIV; complex_div;
      COMPLEX_RING `(a * i) * p:complex = i * a * p`] THEN
    ASM_SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; CX_INJ; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. vsum(1..k-1) (\i. vsum(0..k) (\j. Cx(c j) * (r:num->complex) i pow j)
                          pow p) IN QinC`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN
    MP_TAC(ISPECL [`k:num`; `p:num`;
                   `\z. vsum(0..k) (\j. Cx((c:num->real) j) * z pow j)`]
      ABC_APP_RATPOLY_POW) THEN
    ASM_SIMP_TAC[ABC_APP_RATPOLY_POLY; abc_app_ratpoly] THEN
    DISCH_THEN(X_CHOOSE_THEN `ee:num->real` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [VSUM_SWAP_NUMSEG] THEN
    ASM_SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG; ABC_APP_BELYI_QINC_VSUM;
      mul_in_QinC; ABC_APP_BELYI_QINC_CX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`1..k-1`;
                 `\i. vsum(0..k) (\j. Cx(c j) * (r:num->complex) i pow j)`]
    CPRODUCT_LINEAR_POLYFUN) THEN
  REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:num->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cfac"))) THEN
  SUBGOAL_THEN `!j. j <= k - 1 ==> (C:num->complex) j IN QinC`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`1..k-1`;
                   `\i. vsum(0..k) (\j. Cx(c j) * (r:num->complex) i pow j)`;
                   `C:num->complex`]
      ABC_APP_BELYI_NEWTON_COEFFS) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; CARD_NUMSEG_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j <= k - 1 ==> Cx(Re((C:num->complex) j)) = C j /\
                                   rational(Re(C j))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_APP_BELYI_QINC_REAL; RE_CX];
    ALL_TAC] THEN
  EXISTS_TAC `\j. if j <= k - 1 then Re((C:num->complex) j) else &0` THEN
  REWRITE_TAC[LE_REFL] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RATIONAL_NUM];
    ASM_REWRITE_TAC[RE_CX];
    ALL_TAC] THEN
  X_GEN_TAC `b:complex` THEN
  USE_THEN "rfac" (fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ] THEN
  SIMP_TAC[CPRODUCT_EQ_0; FINITE_NUMSEG; IN_NUMSEG; COMPLEX_SUB_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[] THEN USE_THEN "cfac" (fun th -> REWRITE_TAC[GSYM th]) THEN
  ASM_SMT_TAC[CPRODUCT_EQ_0; FINITE_NUMSEG; IN_NUMSEG; COMPLEX_SUB_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Step 1: all marks rational.                                              *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_BELYI_STEP1 = prove
 (`!P n (h:complex->complex) (Q:complex->complex) R.
        abc_app_ratpoly n h /\ ~(!z. h z = Cx(&0)) /\
        (?m. abc_app_ratpoly m Q) /\ ~(?w. !z. Q z = w) /\
        FINITE R /\ (!r. r IN R ==> rational r) /\
        (!z. P z \/ complex_derivative Q z = Cx(&0)
             ==> (?r. r IN R /\ Q z = Cx r) \/ h(Q z) = Cx(&0))
        ==> ?Q' R'. (?m. abc_app_ratpoly m Q') /\ ~(?w. !z. Q' z = w) /\
                    FINITE R' /\ (!r. r IN R' ==> rational r) /\
                    (!z. P z \/ complex_derivative Q' z = Cx(&0)
                         ==> ?r. r IN R' /\ Q' z = Cx r)`,
  GEN_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "IH") THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY STRIP_ASSUME_TAC (butlast ths) THEN
    LABEL_TAC "inv" (last ths)) THEN
  MP_TAC(ISPECL [`n:num`; `h:complex->complex`] ABC_APP_RATPOLY_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `c:num->real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hdef")))))) THEN
  ASM_CASES_TAC `k = 0` THENL
   [MAP_EVERY EXISTS_TAC [`Q:complex->complex`; `R:real->bool`] THEN
    ASM_SMT_TAC[VSUM_SING_NUMSEG; complex_pow];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ABC_APP_BELYI_CRITVAL) THEN
  ASM_SIMP_TAC[LE_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->real` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "hdef" (fun hdef ->
    SUBGOAL_THEN
     `~(?w. !z. (h:complex->complex) z = w) /\
      !b. complex_derivative h b = Cx(&0)
          ==> vsum(0..k-1) (\j. Cx(e j) * (h:complex->complex) b pow j) =
              Cx(&0)`
    STRIP_ASSUME_TAC THENL
     [SUBST1_TAC(GEN_REWRITE_RULE I [GSYM FUN_EQ_THM] hdef) THEN
      ASM_SIMP_TAC[ABC_APP_BELYI_CV_NONCONSTANT; LE_1; ABC_APP_POLY_DERIVATIVE];
      ALL_TAC]) THEN
  REMOVE_THEN "IH" (MP_TAC o SPEC `k - 1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\w. vsum(0..k-1) (\j. Cx(e j) * w pow j)`;
    `\z:complex. (h:complex->complex)((Q:complex->complex) z)`;
    `(&0) INSERT IMAGE (\r. Re((h:complex->complex)(Cx r))) R`]) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABC_APP_RATPOLY_POLY THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[COMPLEX_POLYFUN_EQ_0] THEN ASM_SMT_TAC[IN_NUMSEG; CX_INJ];
    EXISTS_TAC `(n:num) * (m:num)` THEN ASM_SIMP_TAC[ABC_APP_RATPOLY_COMPOSE];
    ASM_SIMP_TAC[ABC_APP_RATPOLY_NONCONSTANT_COMPOSE];
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE];
    REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE; RATIONAL_NUM] THEN
    ASM_SMT_TAC[ABC_APP_RATPOLY_VALUE; RE_CX];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN
  ASM_SIMP_TAC[ABC_APP_RATPOLY_DERIVATIVE_COMPOSE; COMPLEX_ENTIRE] THEN
  ASM_CASES_TAC `complex_derivative h ((Q:complex->complex) z) = Cx(&0)` THENL
   [ASM_SMT_TAC[];
    ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN
  REMOVE_THEN "inv" (MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN EXISTS_TAC `Re((h:complex->complex)(Cx r))` THEN
    ASM_SMT_TAC[IN_IMAGE; ABC_APP_RATPOLY_VALUE; RE_CX];
    DISJ1_TAC THEN EXISTS_TAC `&0` THEN ASM_REWRITE_TAC[IN_INSERT]]);;

(* ------------------------------------------------------------------------- *)
(* Step 2: the marks moved to 0 and 1.                                      *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_BELYI_AMGM = prove
 (`!m n r. 1 <= m /\ 1 <= n /\ &0 <= r /\ r <= &1
           ==> r pow m * (&1 - r) pow n <=
               (&m / &(m + n)) pow m * (&n / &(m + n)) pow n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &m /\ &0 < &n /\ &0 < &(m + n)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&n / &(m + n) = &1 - &m / &(m + n)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    UNDISCH_TAC `&0 < &(m + n)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC `s = &m / &(m + n)` THEN
  SUBGOAL_THEN `&0 < s /\ s < &1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_LDIV_EQ; REAL_MUL_LID; REAL_OF_NUM_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r / s) pow m * ((&1 - r) / (&1 - s)) pow n <= &1`
  MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `exp(&m * (r / s - &1)) * exp(&n * ((&1 - r) / (&1 - s) - &1))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL2; REAL_EXP_N; REAL_POW_LE; REAL_POW_LE2; REAL_LE_DIV;
       REAL_EXP_LE_X];
      REWRITE_TAC[GSYM REAL_EXP_ADD] THEN
      SUBGOAL_THEN
       `&m * (r / s - &1) + &n * ((&1 - r) / (&1 - s) - &1) = &0`
      SUBST1_TAC THENL
       [EXPAND_TAC "s" THEN
        MAP_EVERY UNDISCH_TAC [`&0 < &m`; `&0 < &n`; `&0 < &(m + n)`] THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN CONV_TAC REAL_FIELD;
        REWRITE_TAC[REAL_EXP_0; REAL_LE_REFL]]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_DIV; prove(`(a / b) * (c / d) = (a * c) / (b * d)`,
    REWRITE_TAC[real_div; REAL_INV_MUL; REAL_MUL_AC])] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID; REAL_LT_MUL; REAL_POW_LT;
    REAL_SUB_LT]);;

let ABC_APP_BELYI_STEP2_HAS_DERIVATIVE = prove
 (`!n (f:complex->complex) z.
        abc_app_ratpoly n f
        ==> (f has_complex_derivative complex_derivative f z) (at z)`,
  ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE;
    HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT; OPEN_UNIV; ABC_APP_RATPOLY_HOLOMORPHIC]);;

let ABC_APP_BELYI_STEP2_AFFINE = prove
 (`!P (Q:complex->complex) R.
        (?m. abc_app_ratpoly m Q) /\ ~(?w. !z. Q z = w) /\
        FINITE R /\ (!r. r IN R ==> rational r) /\
        (!z. P z \/ complex_derivative Q z = Cx(&0)
             ==> ?r. r IN R /\ Q z = Cx r)
        ==> ?Q' R'. (?m. abc_app_ratpoly m Q') /\ ~(?w. !z. Q' z = w) /\
                    FINITE R' /\
                    (!r. r IN R' ==> rational r /\ &0 <= r /\ r <= &1) /\
                    (!z. P z \/ complex_derivative Q' z = Cx(&0)
                         ==> ?r. r IN R' /\ Q' z = Cx r)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY STRIP_ASSUME_TAC (butlast ths) THEN
    LABEL_TAC "inv" (last ths)) THEN
  ASM_CASES_TAC `R:real->bool = {}` THENL
   [MAP_EVERY EXISTS_TAC [`Q:complex->complex`; `{}:real->bool`] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `R:real->bool` INF_FINITE) THEN
  MP_TAC(ISPEC `R:real->bool` SUP_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `r0 = inf R` THEN ABBREV_TAC `r1 = sup R` THEN
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `L = if r0 = r1 then &1 else r1 - r0` THEN
  SUBGOAL_THEN `&0 < L /\ rational L` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RATIONAL_NUM; RATIONAL_SUB];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\z. Cx(inv L) * ((Q:complex->complex) z - Cx r0)`;
    `IMAGE (\r. inv L * (r - r0)) R`] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `m:num` THEN MATCH_MP_TAC ABC_APP_RATPOLY_CMUL THEN
    ASM_SIMP_TAC[RATIONAL_INV; ABC_APP_RATPOLY_SUB; ABC_APP_RATPOLY_CONST];
    REWRITE_TAC[CX_INV] THEN ASM_MESON_TAC[CX_INJ; REAL_LT_IMP_NZ; COMPLEX_FIELD
     `~(l = Cx(&0)) /\ inv l * (q - r) = w ==> q = l * w + r`];
    ASM_SIMP_TAC[FINITE_IMAGE];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_SMT_TAC[RATIONAL_MUL; RATIONAL_INV;
      RATIONAL_SUB; REAL_LE_INV_EQ; real_div; REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN
  ASM_SIMP_TAC[COMPLEX_DERIVATIVE_LMUL; COMPLEX_DERIVATIVE_SUB;
    COMPLEX_DERIVATIVE_CONST; COMPLEX_DIFFERENTIABLE_SUB;
    COMPLEX_DIFFERENTIABLE_CONST; COMPLEX_SUB_RZERO; REWRITE_RULE
     [HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] ABC_APP_BELYI_STEP2_HAS_DERIVATIVE;
    COMPLEX_ENTIRE; CX_INJ; REAL_INV_EQ_0; REAL_LT_IMP_NZ] THEN
  ASM_SMT_TAC[IN_IMAGE; CX_MUL; CX_SUB]);;

let ABC_APP_BELYI_RATIONAL_UNIT = prove
 (`!s. rational s /\ &0 < s /\ s < &1
       ==> ?p q. 1 <= p /\ 1 <= q /\ s = &p / &(p + q)`,
  GEN_TAC THEN REWRITE_TAC[RATIONAL_ALT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `q:num`
    STRIP_ASSUME_TAC)) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `s = &p / &q` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[REAL_ARITH `&0 < s ==> abs s = s`]; ALL_TAC] THEN
  SUBGOAL_THEN `0 < q /\ 0 < p /\ p < q` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_RDIV_EQ; REAL_LT_LDIV_EQ]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `q - p:num`] THEN
  ASM_SIMP_TAC[ARITH_RULE `(p:num) < q ==> p + q - p = q`] THEN ASM_ARITH_TAC);;

let ABC_APP_BELYI_BMAP_RATPOLY = prove
 (`!kk p q. rational kk
            ==> abc_app_ratpoly (p + q)
                  (\w. Cx kk * w pow p * (Cx(&1) - w) pow q)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_APP_RATPOLY_CMUL THEN
  ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[ARITH_RULE `p + q:num = 1 * p + 1 * q`] THEN
  MATCH_MP_TAC ABC_APP_RATPOLY_MUL THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_APP_RATPOLY_POW; ABC_APP_RATPOLY_ID];
    MATCH_MP_TAC ABC_APP_RATPOLY_POW THEN
    ASM_SMT_TAC[ABC_APP_RATPOLY_SUB; ABC_APP_RATPOLY_CONST; RATIONAL_NUM;
      ABC_APP_RATPOLY_ID]]);;

let ABC_APP_BELYI_BMAP_DERIVATIVE = prove
 (`!kk p q w.
        1 <= p /\ 1 <= q
        ==> complex_derivative (\w. Cx kk * w pow p * (Cx(&1) - w) pow q) w =
            Cx kk * w pow (p - 1) * (Cx(&1) - w) pow (q - 1) *
            (Cx(&p) - Cx(&(p + q)) * w)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
  COMPLEX_DIFF_TAC THEN
  SUBGOAL_THEN `w pow p = w pow (p - 1) * w /\
                (Cx(&1) - w) pow q = (Cx(&1) - w) pow (q - 1) * (Cx(&1) - w)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SMT_TAC[complex_pow; COMPLEX_MUL_SYM];
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD; CX_ADD] THEN CONV_TAC COMPLEX_RING]);;

let ABC_APP_BELYI_BMAP_CRIT = prove
 (`!kk p q s w.
        1 <= p /\ 1 <= q /\ ~(kk = &0) /\ s = &p / &(p + q) /\
        complex_derivative (\w. Cx kk * w pow p * (Cx(&1) - w) pow q) w =
        Cx(&0)
        ==> w = Cx(&0) \/ w = Cx(&1) \/ w = Cx s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPLICATE_TAC 4 DISCH_TAC THEN
  ASM_SIMP_TAC[ABC_APP_BELYI_BMAP_DERIVATIVE; COMPLEX_ENTIRE; COMPLEX_POW_EQ_0;
    CX_INJ; COMPLEX_SUB_0] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN DISJ2_TAC THEN
  REWRITE_TAC[CX_DIV] THEN
  SUBGOAL_THEN `~(Cx(&(p + q)) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC;
    UNDISCH_TAC `Cx(&p) = Cx(&(p + q)) * w` THEN CONV_TAC COMPLEX_FIELD]);;

let ABC_APP_BELYI_BMAP_VALUES = prove
 (`!kk p q r.
        1 <= p /\ 1 <= q
        ==> Cx kk * Cx(&0) pow p * (Cx(&1) - Cx(&0)) pow q = Cx(&0) /\
            Cx kk * Cx(&1) pow p * (Cx(&1) - Cx(&1)) pow q = Cx(&0) /\
            Cx kk * Cx r pow p * (Cx(&1) - Cx r) pow q =
            Cx(kk * r pow p * (&1 - r) pow q)`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[COMPLEX_POW_ZERO; CX_MUL; CX_POW; CX_SUB]);;

let ABC_APP_BELYI_STEP2_LOOP = prove
 (`!P n (Q:complex->complex) R.
        CARD {r | r IN R /\ &0 < r /\ r < &1} = n /\
        (?m. abc_app_ratpoly m Q) /\ ~(?w. !z. Q z = w) /\
        FINITE R /\ (!r. r IN R ==> rational r /\ &0 <= r /\ r <= &1) /\
        (!z. P z \/ complex_derivative Q z = Cx(&0)
             ==> ?r. r IN R /\ Q z = Cx r)
        ==> ?Q'. (?m. abc_app_ratpoly m Q') /\ ~(?w. !z. Q' z = w) /\
                 (!z. P z \/ complex_derivative Q' z = Cx(&0)
                      ==> Q' z = Cx(&0) \/ Q' z = Cx(&1))`,
  GEN_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "IH") THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "card" (hd ths) THEN
    MAP_EVERY STRIP_ASSUME_TAC (tl(butlast ths)) THEN
    LABEL_TAC "inv" (last ths)) THEN
  ASM_CASES_TAC `?s. s IN R /\ &0 < s /\ s < &1` THENL
   [ALL_TAC;
    EXISTS_TAC `Q:complex->complex` THEN ASM_SMT_TAC[]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `s:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `s:real` ABC_APP_BELYI_RATIONAL_UNIT) THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `q:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "sdef"))))) THEN
  SUBGOAL_THEN
   `?kk. &0 < kk /\ rational kk /\ kk * s pow p * (&1 - s) pow q = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_INV_EQ; REAL_MUL_LINV; RATIONAL_INV;
      RATIONAL_MUL; RATIONAL_POW; RATIONAL_SUB; REAL_LT_MUL;
        REAL_POW_LT];
    ALL_TAC] THEN
  REMOVE_THEN "sdef" (fun sdef ->
    SUBGOAL_THEN
     `!r. &0 <= r /\ r <= &1
          ==> r pow p * (&1 - r) pow q <= s pow p * (&1 - s) pow q`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `&1 - s = &q / &(p + q)` SUBST1_TAC THENL
       [REWRITE_TAC[sdef; GSYM REAL_OF_NUM_ADD] THEN MATCH_MP_TAC(REAL_FIELD
         `&1 <= p /\ &0 <= q ==> &1 - p / (p + q) = q / (p + q)`) THEN
        ASM_REWRITE_TAC[REAL_OF_NUM_LE; LE_0];
        ASM_SIMP_TAC[sdef; ABC_APP_BELYI_AMGM]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. complex_derivative (\w. Cx kk * w pow p * (Cx(&1) - w) pow q) w =
          Cx(&0) ==> w = Cx(&0) \/ w = Cx(&1) \/ w = Cx s`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_APP_BELYI_BMAP_CRIT THEN
      MAP_EVERY EXISTS_TAC [`kk:real`; `p:num`; `q:num`] THEN
      ASM_SIMP_TAC[REAL_LT_IMP_NZ; sdef];
      ALL_TAC]) THEN
  REMOVE_THEN "IH" (MP_TAC o SPEC
   `CARD {r | r IN (&0 INSERT &1 INSERT
                    IMAGE (\r. kk * r pow p * (&1 - r) pow q) R) /\
              &0 < r /\ r < &1}`) THEN
  ANTS_TAC THENL
   [REMOVE_THEN "card" (SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `FINITE {r | r IN R /\ &0 < r /\ r < &1}` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT]; ALL_TAC] THEN
    TRANS_TAC LET_TRANS
     `CARD(IMAGE (\r. kk * r pow p * (&1 - r) pow q)
                 ({r | r IN R /\ &0 < r /\ r < &1} DELETE s))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FINITE_DELETE; SUBSET; IN_ELIM_THM; IN_INSERT;
        IN_IMAGE; IN_DELETE] THEN
      ASM_SMT_TAC[REAL_POW_ZERO];
      TRANS_TAC LET_TRANS
       `CARD({r | r IN R /\ &0 < r /\ r < &1} DELETE s)` THEN
      ASM_SMT_TAC[CARD_IMAGE_LE; FINITE_DELETE; CARD_PSUBSET; PSUBSET_ALT]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\z. Cx kk * (Q:complex->complex) z pow p * (Cx(&1) - Q z) pow q`;
    `&0 INSERT &1 INSERT IMAGE (\r. kk * r pow p * (&1 - r) pow q) R`]) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`p + q:num`; `m:num`;
                   `\w. Cx kk * w pow p * (Cx(&1) - w) pow q`;
                   `Q:complex->complex`] ABC_APP_RATPOLY_COMPOSE) THEN
    ASM_SIMP_TAC[ABC_APP_BELYI_BMAP_RATPOLY] THEN MESON_TAC[];
    MP_TAC(ISPECL [`p + q:num`; `m:num`;
                   `\w. Cx kk * w pow p * (Cx(&1) - w) pow q`;
                   `Q:complex->complex`]
      ABC_APP_RATPOLY_NONCONSTANT_COMPOSE) THEN
    ASM_SIMP_TAC[ABC_APP_BELYI_BMAP_RATPOLY] THEN
    ASM_SMT_TAC[ABC_APP_BELYI_BMAP_VALUES; CX_INJ];
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE];
    REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE; RATIONAL_NUM] THEN
    ASM_SMT_TAC[RATIONAL_MUL; RATIONAL_POW; RATIONAL_SUB; REAL_LE_MUL;
      REAL_POW_LE; REAL_LE_LMUL];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN
  MP_TAC(ISPECL [`p + q:num`; `m:num`;
                 `\w. Cx kk * w pow p * (Cx(&1) - w) pow q`;
                 `Q:complex->complex`; `z:complex`]
    ABC_APP_RATPOLY_DERIVATIVE_COMPOSE) THEN
  ASM_SIMP_TAC[ABC_APP_BELYI_BMAP_RATPOLY] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_ENTIRE] THEN
  ASM_CASES_TAC `P z \/ complex_derivative (Q:complex->complex) z = Cx(&0)` THENL
   [REMOVE_THEN "inv" (MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN DISCH_TAC THEN
    EXISTS_TAC `kk * r pow p * (&1 - r) pow q` THEN
    ASM_SIMP_TAC[ABC_APP_BELYI_BMAP_VALUES; IN_INSERT; IN_IMAGE] THEN
    DISJ2_TAC THEN DISJ2_TAC THEN EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[ABC_APP_BELYI_BMAP_VALUES] THEN
  ASM_MESON_TAC[IN_INSERT]);;

(* ------------------------------------------------------------------------- *)
(* Belyi's theorem: a Shabat polynomial over Q through the roots of f.      *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_BELYI_POLY = prove
 (`!(a:num->real) d.
        (!i. rational(a i)) /\ ~(a d = &0)
        ==> ?N (c:num->real).
              1 <= N /\ (!i. rational(c i)) /\ ~(c N = &0) /\
              (!z. vsum(1..N) (\i. Cx(&i * c i) * z pow (i - 1)) = Cx(&0)
                   ==> vsum(0..N) (\i. Cx(c i) * z pow i) = Cx(&0) \/
                       vsum(0..N) (\i. Cx(c i) * z pow i) = Cx(&1)) /\
              (!z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0)
                   ==> vsum(0..N) (\i. Cx(c i) * z pow i) = Cx(&0) \/
                       vsum(0..N) (\i. Cx(c i) * z pow i) = Cx(&1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0)`; `d:num`;
                 `\z. vsum(0..d) (\i. Cx(a i) * z pow i)`; `\z:complex. z`;
                 `{}:real->bool`]
    ABC_APP_BELYI_STEP1) THEN
  ASM_SIMP_TAC[ABC_APP_RATPOLY_POLY; FINITE_EMPTY; NOT_IN_EMPTY] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_POLYFUN_EQ_0] THEN
      ASM_MESON_TAC[IN_NUMSEG; LE_0; LE_REFL; CX_INJ];
      EXISTS_TAC `1` THEN MATCH_MP_TAC ABC_APP_RATPOLY_ID THEN ARITH_TAC;
      MESON_TAC[CX_INJ; REAL_ARITH `~(&0 = &1)`];
      ASM_SMT_TAC[COMPLEX_DERIVATIVE_ID; CX_INJ]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q1:complex->complex` (X_CHOOSE_THEN
    `R1:real->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`\z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0)`;
                 `Q1:complex->complex`; `R1:real->bool`]
    ABC_APP_BELYI_STEP2_AFFINE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q2:complex->complex` (X_CHOOSE_THEN
    `R2:real->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`\z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0)`;
                 `CARD {r | r IN R2 /\ &0 < r /\ r < &1}`;
                 `Q2:complex->complex`; `R2:real->bool`]
    ABC_APP_BELYI_STEP2_LOOP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q3:complex->complex` (CONJUNCTS_THEN2
    (X_CHOOSE_TAC `m3:num`) STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`m3:num`; `Q3:complex->complex`]
    ABC_APP_RATPOLY_DEGREE_NONCONSTANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (X_CHOOSE_THEN `c:num->real`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`N:num`; `c:num->real`] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o GEN_REWRITE_RULE I [GSYM FUN_EQ_THM]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ABC_APP_POLY_DERIVATIVE]) THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Belyi data used by the Langevin bound.                               *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_BELYI_DATA = prove
 (`!(a:num->real) d.
        (!i. rational(a i)) /\ ~(a d = &0)
        ==> ?N (c:num->real) (g:num->real).
              1 <= N /\ (!i. rational(c i)) /\ ~(c N = &0) /\
              (!i. rational(g i)) /\ ~(g(N + 1) = &0) /\
              (!z. vsum(0..N+1) (\i. Cx(g i) * z pow i) = Cx(&0) <=>
                   vsum(0..N) (\i. Cx(c i) * z pow i) = Cx(&0) \/
                   vsum(0..N) (\i. Cx(c i) * z pow i) = Cx(&1)) /\
              (!z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0)
                   ==> vsum(0..N) (\i. Cx(c i) * z pow i) = Cx(&0) \/
                       vsum(0..N) (\i. Cx(c i) * z pow i) = Cx(&1))`,
  ASM_SMT_TAC[ABC_APP_BELYI_POLY; ABC_APP_BELYI_SHABAT_RADICAL]);;
