(* ========================================================================= *)
(* Roth's theorem from the abc conjecture (Bombieri).                        *)
(*                                                                           *)
(* ABC_APP_ROTH: for a real irrational root x of a nonzero polynomial with   *)
(* integer coefficients and every e > 0 there is c > 0 with                  *)
(*   abs(x - p/q) >= c / q^(2 + e)                                           *)
(* for all integers p, q with q > 0 (the constant is ineffective).           *)
(* E. Bombieri, Roth's theorem and the abc-conjecture, preprint ETH Zurich   *)
(* (1994); M. van Frankenhuijsen, J. Number Theory 95 (2002) 289-302;        *)
(* A. Granville and T. J. Tucker, Notices AMS 49 (2002).                     *)
(*                                                                           *)
(* Proof. Let m be a nonzero rational polynomial of least degree k vanishing *)
(* at x. By division with remainder (ABC_APP_RATPOLY_DIVISION) no nonzero    *)
(* rational polynomial of degree < k vanishes at a complex root of m, so m   *)
(* has no multiple root (its derivative has degree k - 1) and no rational    *)
(* root (ABC_APP_RATPOLY_FACTOR), and k >= 2; scale it to integer            *)
(* coefficients b. For p/q in lowest terms with abs(x - p/q) < 1 the form    *)
(* M(p,q) = sum(0..k) of b i p^i q^(k-i) is a nonzero integer with           *)
(* abs M(p,q) <= C q^k abs(x - p/q), and ABC_APP_LANGEVIN_FORM gives         *)
(* rad(abs M(p,q)) >= c' max(abs p, q)^(k - 2 - e) >= c'' q^(k - 2 - e)      *)
(* (max(abs p, q) lies between q and (abs x + 1) q; both directions are      *)
(* used, as k - 2 - e may be negative). Since the radical is at most         *)
(* abs M(p,q), abs(x - p/q) >= (c''/C) q^(-2 - e).                           *)
(* Internal lemmas: ABC_APP_ROTH_LOWEST (p/q in lowest terms as a coprime    *)
(* pair of int with positive denominator), ABC_APP_ROTH_RPOW_BOUND           *)
(* (Q <= H <= A Q gives H^s >= min(1, A^s) Q^s for every real s),            *)
(* ABC_APP_ROTH_LIPSCHITZ (a real polynomial vanishing at x is at most       *)
(* C abs(t - x) near x), ABC_APP_ROTH_POLY_NONZERO, ABC_APP_ROTH_MIN_ROOT    *)
(* (minimality at the complex roots), ABC_APP_ROTH_MINPOLY (the integral     *)
(* squarefree minimal polynomial of degree >= 2 without rational root),      *)
(* ABC_APP_ROTH_FINAL (the closing chain of inequalities).                   *)
(* Conventions: ABC_APP_ROTH is stated without the antecedent abc_conjecture *)
(* (it is the theorem ABC_RATIONAL_REDUCTION, cited in ABC/abc_app_lib.ml)   *)
(* and proved from ABC/abc_app_langevin.ml, with ABC_APP_RADICAL_LE of       *)
(* Extras/abc_app_restored.ml and the two lemmas on rational polynomials of  *)
(* Extras/abc_app_restored_belyi.ml. p and q are real numbers with integer   *)
(* p, integer q.                                                             *)
(* Priority: real (the statements compare real numbers).                     *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_app_langevin.ml";;
needs "Extras/abc_app_restored.ml";;
needs "Extras/abc_app_restored_belyi.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Lowest terms, rpow and polynomial bounds.                                 *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_ROTH_LOWEST = prove
 (`!p q. integer p /\ integer q /\ &0 < q
         ==> ?x0 y0:int. coprime(x0,y0) /\ &0 < real_of_int y0 /\
                         real_of_int y0 <= q /\
                         p / q = real_of_int x0 / real_of_int y0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?u. abs p = &u` (X_CHOOSE_TAC `u:num`) THENL
   [ASM_MESON_TAC[integer]; ALL_TAC] THEN
  SUBGOAL_THEN `?v. q = &v` (X_CHOOSE_THEN `v:num` SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[INTEGER_POS; REAL_LT_IMP_LE]; ALL_TAC] THEN
  MP_TAC(SPECL [`u:num`; `v:num`] GCD_COPRIME_EXISTS) THEN
  ABBREV_TAC `g = gcd(u:num,v)` THEN
  DISCH_THEN(X_CHOOSE_THEN `u':num` (X_CHOOSE_THEN `v':num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(g = 0) /\ ~(v' = 0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < &v` THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_MUL] THEN
    REWRITE_TAC[REAL_OF_NUM_EQ] THEN
    ASM_CASES_TAC `g = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    ASM_CASES_TAC `v' = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `if &0 <= p then &u':int else -- &u'` THEN
  EXISTS_TAC `&v':int` THEN
  REWRITE_TAC[int_of_num_th] THEN REPEAT CONJ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM ABC_APP_INT_COPRIME_ABS] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_ABS_NEG; INT_ABS_NUM] THEN
    ASM_REWRITE_TAC[GSYM num_coprime];
    ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
    UNDISCH_TAC `~(g = 0)` THEN
    SPEC_TAC(`g:num`,`g:num`) THEN INDUCT_TAC THEN
    REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs p = &u' * &g /\ ~(&g = &0) /\ ~(&v' = &0)` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_EQ; REAL_OF_NUM_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `&v = &v' * &g` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_MUL]; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[int_neg_th; int_of_num_th] THEN
  STRIP_TAC THENL
   [SUBGOAL_THEN `p = &u' * &g` SUBST1_TAC;
    SUBGOAL_THEN `p = --(&u' * &g)` SUBST1_TAC] THEN
  TRY(ASM_REAL_ARITH_TAC) THEN
  UNDISCH_TAC `~(&g = &0)` THEN UNDISCH_TAC `~(&v' = &0)` THEN
  CONV_TAC REAL_FIELD);;

let ABC_APP_ROTH_RPOW_BOUND = prove
 (`!Q H A s. &0 < Q /\ Q <= H /\ H <= A * Q /\ &1 <= A
             ==> min (&1) (A rpow s) * Q rpow s <= H rpow s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < H /\ &0 < A` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `&0 <= s` THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * Q rpow s` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
      REWRITE_TAC[REAL_MUL_LID] THEN MATCH_MP_TAC RPOW_LE2 THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `s = --(--s)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `t = --s` THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[RPOW_NEG] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `inv(A rpow t) * inv(Q rpow t)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; RPOW_POS_LE; REAL_LT_IMP_LE] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_INV_MUL; GSYM RPOW_MUL] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN
  ASM_SIMP_TAC[RPOW_POS_LT] THEN
  MATCH_MP_TAC RPOW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

let ABC_APP_ROTH_LIPSCHITZ = prove
 (`!(b:num->real) k x.
        sum(0..k) (\i. b i * x pow i) = &0
        ==> ?C. &0 < C /\
                !t. abs(t - x) <= &1
                    ==> abs(sum(0..k) (\i. b i * t pow i)) <= C * abs(t - x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`Cx x`; `\i:num. Cx(b i)`; `k:num`]
    COMPLEX_POLYFUN_LINEAR_FACTOR_ROOT) THEN
  ASM_REWRITE_TAC[ABC_APP_POLY_CX] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:num->complex`) THEN
  EXISTS_TAC
   `&1 + sum(0..k-1) (\i. norm(c i:complex) * (abs x + &1) pow i)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= s ==> &0 < &1 + s`) THEN
    MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REPEAT STRIP_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[NORM_POS_LE] THEN MATCH_MP_TAC REAL_POW_LE THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Cx t`) THEN
  REWRITE_TAC[ABC_APP_POLY_CX] THEN
  DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
  REWRITE_TAC[COMPLEX_NORM_CX; COMPLEX_NORM_MUL; GSYM CX_SUB] THEN
  DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> x <= &1 + y`) THEN
  MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; COMPLEX_NORM_CX] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC);;

let ABC_APP_ROTH_FINAL = prove
 (`!c0 mu C K Tq tq Hs R dd cc.
        &0 < c0 /\ &0 < mu /\ &0 < C /\ &0 < K /\ &0 < Tq /\ Tq <= tq /\
        mu * (K / Tq) <= Hs /\ c0 * Hs <= R /\ R <= K * C * dd /\
        &0 < cc /\ cc <= c0 * mu / C
        ==> cc / tq <= dd`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `c0 * mu / Tq <= C * dd` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `K:real` REAL_LE_LCANCEL_IMP) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `c0 * Hs` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `c0 * mu * (K / Tq)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      UNDISCH_TAC `&0 < Tq` THEN CONV_TAC REAL_FIELD;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < tq` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(c0 * mu / C) / Tq <= dd` ASSUME_TAC THENL
   [SUBGOAL_THEN `(c0 * mu / C) / Tq = (c0 * mu / Tq) / C` SUBST1_TAC THENL
     [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= dd` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(c0 * mu / C) / Tq` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `c0 * mu / C` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `dd * Tq` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The minimal polynomial of a real irrational algebraic number.             *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_ROTH_POLY_NONZERO = prove
 (`!(c:num->real) k. ~(c k = &0)
        ==> ~(!w. vsum(0..k) (\i. Cx(c i) * w pow i) = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `\i:num. Cx(c i)`] COMPLEX_POLYFUN_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `k:num`) THEN
  ASM_REWRITE_TAC[IN_NUMSEG; LE_0; LE_REFL; CX_INJ]);;

let ABC_APP_ROTH_MIN_ROOT = prove
 (`!(c:num->real) k x z.
        (!i. rational(c i)) /\ ~(c k = &0) /\
        vsum(0..k) (\i. Cx(c i) * Cx x pow i) = Cx(&0) /\
        (!j f. j < k /\ abc_app_ratpoly j f /\ f(Cx x) = Cx(&0)
               ==> !w. f w = Cx(&0)) /\
        vsum(0..k) (\i. Cx(c i) * z pow i) = Cx(&0)
        ==> !j h. j < k /\ abc_app_ratpoly j h /\ h z = Cx(&0)
                  ==> !w. h w = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "kmin")
     ASSUME_TAC)))) THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `h:complex->complex`] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `\j0. ?h0. abc_app_ratpoly j0 h0 /\ h0(z:complex) = Cx(&0) /\
                         ~(!w. h0 w = Cx(&0))` num_WOP) THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN BETA_TAC THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j0:num` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `h0:complex->complex` STRIP_ASSUME_TAC)
    (LABEL_TAC "jmin"))) THEN
  SUBGOAL_THEN `(j0:num) < k` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
    USE_THEN "jmin" (MP_TAC o SPEC `j:num`) THEN
    REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ASM_MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`j0:num`; `h0:complex->complex`] ABC_APP_RATPOLY_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (X_CHOOSE_THEN `e:num->real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h0eq")))))) THEN
  SUBGOAL_THEN `vsum(0..N) (\i. Cx(e i) * z pow i) = Cx(&0)` ASSUME_TAC THENL
   [USE_THEN "h0eq" (fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= (N:num)` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= (N:num) <=> ~(N = 0)`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `vsum(0..0) (\i. Cx(e i) * z pow i) = Cx(&0)` THEN
    ASM_REWRITE_TAC[VSUM_SING_NUMSEG; complex_pow; COMPLEX_MUL_RID; CX_INJ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num`; `\w. vsum(0..k) (\i. Cx(c i) * w pow i)`;
                 `e:num->real`; `N:num`] ABC_APP_RATPOLY_DIVISION) THEN
  ASM_SIMP_TAC[ABC_APP_RATPOLY_POLY] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:complex->complex` (X_CHOOSE_THEN
    `r:complex->complex` (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     ASSUME_TAC (LABEL_TAC "div"))))) THEN
  SUBGOAL_THEN `!w. (r:complex->complex) w = Cx(&0)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(r:complex->complex) z = Cx(&0)` ASSUME_TAC THENL
     [USE_THEN "div" (MP_TAC o SPEC `z:complex`) THEN
      UNDISCH_TAC `vsum(0..N) (\i. Cx(e i) * z pow i) = Cx(&0)` THEN
      DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `vsum(0..k) (\i. Cx(c i) * z pow i) = Cx(&0)` THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    USE_THEN "jmin" (MP_TAC o SPEC `(N:num) - 1`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `r:complex->complex`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. vsum(0..k) (\i. Cx(c i) * w pow i) =
                    (h0:complex->complex) w * q w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:complex` THEN
    USE_THEN "div" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "h0eq" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[COMPLEX_ADD_RID];
    ALL_TAC] THEN
  REMOVE_THEN "h0eq" (K ALL_TAC) THEN REMOVE_THEN "div" (K ALL_TAC) THEN
  UNDISCH_TAC `vsum(0..k) (\i. Cx(c i) * Cx x pow i) = Cx(&0)` THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE] THEN STRIP_TAC THENL
   [USE_THEN "kmin" (MP_TAC o SPECL [`j0:num`; `h0:complex->complex`]) THEN
    ANTS_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "kmin" (MP_TAC o SPECL [`k - N:num`; `q:complex->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`c:num->real`; `k:num`] ABC_APP_ROTH_POLY_NONZERO) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO]]);;

let ABC_APP_ROTH_MINPOLY = prove
 (`!(a:num->real) d x.
        (!i. rational(a i)) /\ ~(a d = &0) /\
        sum(0..d) (\i. a i * x pow i) = &0 /\ ~rational x
        ==> ?b k. 2 <= k /\ (!i. integer(b i)) /\ ~(b k = &0) /\
                  sum(0..k) (\i. b i * x pow i) = &0 /\
                  ~(?z. vsum(0..k) (\i. Cx(b i) * z pow i) = Cx(&0) /\
                        vsum(1..k) (\i. Cx(&i * b i) * z pow (i - 1)) =
                        Cx(&0)) /\
                  (!r. rational r ==> ~(sum(0..k) (\i. b i * r pow i) = &0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `\k. ?f. abc_app_ratpoly k f /\ f(Cx x) = Cx(&0) /\
                        ~(!w. f w = Cx(&0))` num_WOP) THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN BETA_TAC THEN
  ANTS_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`d:num`; `\w. vsum(0..d) (\i. Cx(a i) * w pow i)`] THEN
    ASM_SIMP_TAC[ABC_APP_RATPOLY_POLY; ABC_APP_POLY_CX;
                 ABC_APP_ROTH_POLY_NONZERO];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC)
    (LABEL_TAC "kmin0"))) THEN
  SUBGOAL_THEN `!j (g:complex->complex).
                  j < k /\ abc_app_ratpoly j g /\ g(Cx x) = Cx(&0)
                  ==> !w. g w = Cx(&0)` (LABEL_TAC "kmin") THENL
   [USE_THEN "kmin0" MP_TAC THEN MESON_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "kmin0" (K ALL_TAC) THEN
  MP_TAC(SPECL [`k:num`; `f:complex->complex`] ABC_APP_RATPOLY_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (X_CHOOSE_THEN `c:num->real`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `f = \z. vsum(0..N) (\i. Cx(c i) * z pow i)`
  SUBST_ALL_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
  SUBGOAL_THEN `N:num = k` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_REWRITE_TAC[GSYM NOT_LT] THEN
    DISCH_TAC THEN
    USE_THEN "kmin" (MP_TAC o SPECL
     [`N:num`; `\z. vsum(0..N) (\i. Cx(c i) * z pow i)`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ABC_APP_RATPOLY_POLY];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= k` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= k <=> ~(k = 0)`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `vsum(0..0) (\i. Cx(c i) * Cx x pow i) = Cx(&0)` THEN
    ASM_REWRITE_TAC[VSUM_SING_NUMSEG; complex_pow; COMPLEX_MUL_RID; CX_INJ];
    ALL_TAC] THEN
  SUBGOAL_THEN `!r. rational r
                    ==> ~(vsum(0..k) (\i. Cx(c i) * Cx r pow i) = Cx(&0))`
  (LABEL_TAC "norat") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num`; `\z. vsum(0..k) (\i. Cx(c i) * z pow i)`;
                   `r:real`] ABC_APP_RATPOLY_FACTOR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
    USE_THEN "kmin" (MP_TAC o SPECL [`k - 1`; `g:complex->complex`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `vsum(0..k) (\i. Cx(c i) * Cx x pow i) = Cx(&0)` THEN
      ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_SUB_0; CX_INJ] THEN
      ASM_MESON_TAC[];
      DISCH_TAC THEN
      UNDISCH_TAC `~(!w. vsum(0..k) (\i. Cx(c i) * w pow i) = Cx(&0))` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= k` ASSUME_TAC THENL
   [ASM_CASES_TAC `k = 1` THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "norat" (MP_TAC o SPEC `--(c 0) / c 1`) THEN
    REWRITE_TAC[ABC_APP_POLY_CX; CX_INJ] THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED] THEN
    SIMP_TAC[SUM_CLAUSES_LEFT; LE_0; ARITH; SUM_TRIV_NUMSEG; real_pow;
             REAL_POW_1] THEN
    UNDISCH_TAC `~(c 1 = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(?z. vsum(0..k) (\i. Cx(c i) * z pow i) = Cx(&0) /\
          vsum(1..k) (\i. Cx(&i * c i) * z pow (i - 1)) = Cx(&0))`
  ASSUME_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`c:num->real`; `k:num`; `x:real`; `z:complex`]
      ABC_APP_ROTH_MIN_ROOT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`k - 1`;
      `complex_derivative (\w. vsum(0..k) (\i. Cx(c i) * w pow i))`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ABC_APP_POLY_DERIVATIVE; ABC_APP_RATPOLY_COMPLEX_DERIVATIVE;
                   ARITH_RULE `1 <= k ==> k - 1 < k`];
      ALL_TAC] THEN
    REWRITE_TAC[ABC_APP_POLY_DERIVATIVE] THEN DISCH_TAC THEN
    MP_TAC(REWRITE_RULE[CONVEX_UNIV; IN_UNIV; WITHIN_UNIV]
     (ISPECL [`\w. vsum(0..k) (\i. Cx(c i) * w pow i)`; `(:complex)`]
      HAS_COMPLEX_DERIVATIVE_ZERO_CONSTANT)) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `w:complex` THEN
      SUBGOAL_THEN `Cx(&0) = vsum(1..k) (\i. Cx(&i * c i) * w pow (i - 1))`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[]; REWRITE_TAC[ABC_APP_POLY_HAS_DERIVATIVE]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `u:complex`) THEN
    UNDISCH_TAC `~(!w. vsum(0..k) (\i. Cx(c i) * w pow i) = Cx(&0))` THEN
    UNDISCH_TAC `vsum(0..k) (\i. Cx(c i) * Cx x pow i) = Cx(&0)` THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:num->real`; `k:num`] ABC_APP_POLY_CLEAR_DENOMINATORS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?b:num->real. (!i. integer(b i)) /\
                              (!i. i <= k ==> b i = D * c i)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `\i:num. if i <= k then (D:real) * c i else &0` THEN
    SIMP_TAC[] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[INTEGER_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. vsum(0..k) (\i. Cx(b i) * z pow i) =
         Cx D * vsum(0..k) (\i. Cx(c i) * z pow i)) /\
    (!z. vsum(1..k) (\i. Cx(&i * b i) * z pow (i - 1)) =
         Cx D * vsum(1..k) (\i. Cx(&i * c i) * z pow (i - 1))) /\
    (!t. sum(0..k) (\i. b i * t pow i) = D * sum(0..k) (\i. c i * t pow i))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN GEN_TAC THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM SUM_LMUL; FINITE_NUMSEG] THEN
    (MATCH_MP_TAC VSUM_EQ_NUMSEG ORELSE MATCH_MP_TAC SUM_EQ_NUMSEG) THEN
    ASM_SIMP_TAC[CX_MUL] THEN REPEAT STRIP_TAC THEN
    TRY(CONV_TAC COMPLEX_RING) THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(D = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`b:num->real`; `k:num`] THEN
  ASM_SIMP_TAC[LE_REFL; REAL_ENTIRE; COMPLEX_ENTIRE; CX_INJ] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `vsum(0..k) (\i. Cx(c i) * Cx x pow i) = Cx(&0)` THEN
    REWRITE_TAC[ABC_APP_POLY_CX; CX_INJ];
    ALL_TAC] THEN
  X_GEN_TAC `r:real` THEN DISCH_TAC THEN
  USE_THEN "norat" (MP_TAC o SPEC `r:real`) THEN
  REWRITE_TAC[ABC_APP_POLY_CX; CX_INJ] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Roth's theorem from abc.                                                  *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_ROTH = prove
 (`!(a:num->real) d x e.
        (!i. integer(a i)) /\ ~(a d = &0) /\
        sum(0..d) (\i. a i * x pow i) = &0 /\ ~rational x /\ &0 < e
        ==> ?c. &0 < c /\
                !p q. integer p /\ integer q /\ &0 < q
                      ==> c / q rpow (&2 + e) <= abs(x - p / q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num->real`; `d:num`; `x:real`] ABC_APP_ROTH_MINPOLY) THEN
  ASM_SIMP_TAC[RATIONAL_INTEGER] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->real` (X_CHOOSE_THEN `k:num`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC ABC_APP_LANGEVIN_FORM THEN
  DISCH_THEN(MP_TAC o SPECL [`b:num->real`; `k:num`; `e:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "lang"))) THEN
  MP_TAC(SPECL [`b:num->real`; `k:num`; `x:real`] ABC_APP_ROTH_LIPSCHITZ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "lip"))) THEN
  ABBREV_TAC `mu = min (&1) ((abs x + &1) rpow (&k - &2 - e))` THEN
  SUBGOAL_THEN `&0 < mu` ASSUME_TAC THENL
   [EXPAND_TAC "mu" THEN REWRITE_TAC[REAL_LT_MIN; REAL_LT_01] THEN
    MATCH_MP_TAC RPOW_POS_LT THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `min (&1) (c0 * mu / C)` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_LT_MIN; REAL_LT_01] THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:real`; `q:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= q` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&0`; `q:real`] REAL_LT_INTEGERS) THEN
    ASM_REWRITE_TAC[INTEGER_CLOSED] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= q rpow (&2 + e)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM(SPEC `&2 + e` RPOW_ONE)] THEN
    MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < min (&1) (c0 * mu / C)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LT_MIN; REAL_LT_01] THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL];
    ALL_TAC] THEN
  ASM_CASES_TAC `&1 <= abs(x - p / q)` THENL
   [SUBGOAL_THEN `&0 < q rpow (&2 + e)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * &1` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_MUL_LID; REAL_MIN_LE; REAL_LE_REFL];
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:real`; `q:real`] ABC_APP_ROTH_LOWEST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:int` (X_CHOOSE_THEN `y0:int`
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ASSUME `p / q = real_of_int x0 / real_of_int y0`]) THEN
  ABBREV_TAC `P = real_of_int x0` THEN ABBREV_TAC `Q = real_of_int y0` THEN
  SUBGOAL_THEN `integer P /\ integer Q` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P"; "Q"] THEN REWRITE_TAC[INTEGER_REAL_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(P / Q - x) <= &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(sum(0..k) (\i. b i * (P / Q) pow i) = &0)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum(0..k) (\i. b i * real_of_int x0 pow i * real_of_int y0 pow (k - i)) =
    Q pow k * sum(0..k) (\i. b i * (P / Q) pow i)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ABC_APP_POLY_FORM THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?m. &m = abs(sum(0..k) (\i. b i * real_of_int x0 pow i *
                                real_of_int y0 pow (k - i)))`
  STRIP_ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN REWRITE_TAC[GSYM integer] THEN
    MATCH_MP_TAC INTEGER_SUM THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[INTEGER_MUL; INTEGER_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `&0 = abs(sum(0..k) (\i. b i * real_of_int x0 pow i *
                                       real_of_int y0 pow (k - i)))` THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    ASM_SIMP_TAC[REAL_ABS_ZERO; REAL_ENTIRE; REAL_POW_EQ_0; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  USE_THEN "lang" (MP_TAC o SPECL [`x0:int`; `y0:int`; `m:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[int_abs_th] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC ABC_APP_ROTH_FINAL THEN
  MAP_EVERY EXISTS_TAC
   [`c0:real`; `mu:real`; `C:real`; `Q pow k`; `Q rpow (&2 + e)`;
    `max (abs P) (abs Q) rpow (&k - &2 - e)`; `&(abc_radical m)`] THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN
  SUBGOAL_THEN `&0 < Q` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_POW_LT; RPOW_POS_LT] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `Q pow k / Q rpow (&2 + e) = Q rpow (&k - &2 - e)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RPOW_POW; GSYM RPOW_SUB] THEN
      AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    EXPAND_TAC "mu" THEN MATCH_MP_TAC ABC_APP_ROTH_RPOW_BOUND THEN
    SUBGOAL_THEN `abs Q = Q` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_MAX_LE; REAL_LE_MAX; REAL_LE_REFL] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_SIMP_TAC[GSYM REAL_LT_LDIV_EQ] THEN
      SUBGOAL_THEN `abs P / Q = abs(P / Q)` SUBST1_TAC THENL
       [REWRITE_TAC[REAL_ABS_DIV] THEN AP_TERM_TAC THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&m` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_OF_NUM_LE; ABC_APP_RADICAL_LE]; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW] THEN
    SUBGOAL_THEN `abs Q = Q` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [REAL_ABS_SUB] THEN
    USE_THEN "lip" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[REAL_MIN_LE; REAL_LE_REFL]]);;

prioritize_real();;
prioritize_num();;
