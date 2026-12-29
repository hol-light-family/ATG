(* ========================================================================= *)
(* Pillai's conjecture from the abc conjecture.                              *)
(*                                                                           *)
(* For every k > 0 the equation x^m = y^n + k has only finitely many         *)
(* solutions in natural numbers x, y >= 2 and m, n >= 2, all exponents at    *)
(* once (the classical consequence of abc; see e.g. A. Granville and         *)
(* T. J. Tucker, Notices AMS 49 (2002), and M. Waldschmidt, Perfect powers:  *)
(* Pillai's works and their developments, 2009).                             *)
(*                                                                           *)
(* Proof. For (m,n) = (2,2), (x - y)(x + y) = k gives x <= k. Otherwise      *)
(* 1/m + 1/n <= 5/6, so (x y)^6 <= (x^m)^5 (ABC_APP_PILLAI_EXP_BOUND), and   *)
(* abc with a gcd factor (ABC_APP_GCD, e = 1/10) on y^n + k = x^m, with      *)
(* gcd(y^n,k) <= k and rad(y^n k x^m) <= x y k, gives                        *)
(* x^m < C k (x y k)^(11/10) <= C k^(21/10) (x^m)^(11/12), so x^m is         *)
(* bounded (ABC_APP_BOUND), hence all four coordinates are.                  *)
(*                                                                           *)
(* Conventions.                                                              *)
(* - ABC_APP_PILLAI is stated without the antecedent abc_conjecture (it is   *)
(*   the theorem ABC_RATIONAL_REDUCTION, cited in ABC/abc_app_lib.ml) and    *)
(*   proved from ABC/abc_app_lib.ml and Extras/abc_app_restored.ml only.     *)
(* - For comparison, without abc, in HOL Light: Baker/apps_examples.ml       *)
(*   PILLAI_FINITE (fixed bases), Baker/perfect_powers.ml                    *)
(*   POW_PLUS_POW_FINITE (one fixed exponent), CATALAN_FINITE (k = 1).       *)
(* - Internal lemmas: ABC_APP_PILLAI_EXP_BOUND, _SQUARES, _RADICAL,          *)
(*   _ALGEBRA, _BOUND (x^m <= B on the solution set), _COORDS.               *)
(* Priority: real (the bounds compare real numbers).                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_basic.ml";;
needs "ABC/abc_app_lib.ml";;
needs "Extras/abc_app_restored.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Arithmetic of the exponents and the case (m,n) = (2,2).                   *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_PILLAI_EXP_BOUND = prove
 (`!x y m n:num.
        2 <= x /\ 2 <= m /\ 2 <= n /\ ~(m = 2 /\ n = 2) /\ y EXP n < x EXP m
        ==> (x * y) EXP 6 <= (x EXP m) EXP 5`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MULT_EXP; EXP_EXP] THEN
  ASM_CASES_TAC `3 <= n` THENL
   [TRANS_TAC LE_TRANS `x EXP 6 * x EXP (m * 2)` THEN CONJ_TAC THENL
     [REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
      TRANS_TAC LE_TRANS `(y EXP n) EXP 2` THEN CONJ_TAC THENL
       [REWRITE_TAC[EXP_EXP; LE_EXP] THEN ASM_ARITH_TAC;
        REWRITE_TAC[GSYM EXP_EXP; EXP_MONO_LE] THEN ASM_ARITH_TAC];
      REWRITE_TAC[GSYM EXP_ADD; LE_EXP] THEN ASM_ARITH_TAC];
    SUBGOAL_THEN `n = 2` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC LE_TRANS `x EXP 6 * x EXP (m * 3)` THEN CONJ_TAC THENL
     [REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
      SUBGOAL_THEN `y EXP 6 = (y EXP 2) EXP 3` SUBST1_TAC THENL
       [REWRITE_TAC[EXP_EXP] THEN ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM EXP_EXP; EXP_MONO_LE] THEN ASM_ARITH_TAC;
      REWRITE_TAC[GSYM EXP_ADD; LE_EXP] THEN ASM_ARITH_TAC]]);;

let ABC_APP_PILLAI_SQUARES = prove
 (`!x y k:num. 0 < k /\ x EXP 2 = y EXP 2 + k ==> x <= k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(y:num) < x` MP_TAC THENL
   [REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:num) EXP 2 <= y EXP 2` MP_TAC THENL
     [ASM_REWRITE_TAC[EXP_MONO_LE]; ASM_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[LT_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC) THEN
  UNDISCH_TAC `(y + SUC d) EXP 2 = y EXP 2 + k` THEN
  REWRITE_TAC[EXP_2; ADD1; LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB;
              MULT_CLAUSES] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The radical and the real inequalities.                                    *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_PILLAI_RADICAL = prove
 (`!x y k m n:num.
        ~(x = 0) /\ ~(y = 0) /\ ~(k = 0)
        ==> abc_radical(y EXP n * k * x EXP m) <= x * y * k`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_APP_RADICAL_LE_DIVISOR THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(p:num) divides y \/ p divides k \/ p divides x` MP_TAC THENL
   [ASM_MESON_TAC[PRIME_DIVPROD; PRIME_DIVEXP];
    MESON_TAC[DIVIDES_LMUL; DIVIDES_RMUL]]);;

let ABC_APP_PILLAI_ALGEBRA = prove
 (`!C X P Q G R:real.
        &0 < X /\ &0 <= P /\ &0 < Q /\ &0 < G /\ &0 < R /\
        G <= Q /\ R <= P * Q /\ P pow 6 <= X pow 5 /\
        X < C * G * R rpow (&1 + &1 / &10)
        ==> X <= (C * Q * Q rpow (&1 + &1 / &10)) rpow inv(&1 - &11 / &12)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s = &1 + &1 / &10` THEN
  SUBGOAL_THEN `&0 < Q rpow s /\ &0 <= P rpow s /\ &0 < R rpow s /\
                &0 < X rpow (&11 / &12)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT; RPOW_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < C` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < C * G * R rpow s /\ &0 < G * R rpow s` MP_TAC THENL
     [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LT_MUL]];
      MESON_TAC[REAL_LT_MUL_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `X < C * Q * (P * Q) rpow s` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `x < y ==> y <= z ==> x < z`)) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC RPOW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    EXPAND_TAC "s" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `P rpow s <= X rpow (&11 / &12)` ASSUME_TAC THENL
   [SUBGOAL_THEN `P rpow s = (P pow 6) rpow (s / &6) /\
                  X rpow (&11 / &12) = (X pow 5) rpow (s / &6)`
     (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[GSYM RPOW_POW] THEN
      ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE] THEN
      CONJ_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "s" THEN REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_LE2 THEN ASM_SIMP_TAC[REAL_POW_LE] THEN
      EXPAND_TAC "s" THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_APP_BOUND THEN
  ASM_SIMP_TAC[REAL_LT_MUL] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LT_IMP_LE THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `x < y ==> y <= z ==> x < z`)) THEN
  REWRITE_TAC[RPOW_MUL; GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* The bound on x^m and on the coordinates.                                  *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_PILLAI_BOUND = prove
 (`!k. 0 < k
       ==> ?B. !x y m n. 2 <= x /\ 2 <= y /\ 2 <= m /\ 2 <= n /\
                         x EXP m = y EXP n + k
                         ==> x EXP m <= B`,
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC `&1 / &10` ABC_APP_GCD) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_TAC `C:real`)] THEN
  X_CHOOSE_TAC `N:num`
   (SPEC `(C * &k * &k rpow (&1 + &1 / &10)) rpow inv(&1 - &11 / &12)`
     REAL_ARCH_SIMPLE) THEN
  EXISTS_TAC `N + k EXP 2` THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `y:num`; `m:num`; `n:num`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `m = 2 /\ n = 2` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    MP_TAC(SPECL [`x:num`; `y:num`; `k:num`] ABC_APP_PILLAI_SQUARES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    TRANS_TAC LE_TRANS `k EXP 2` THEN CONJ_TAC THENL
     [REWRITE_TAC[EXP_MONO_LE] THEN ASM_REWRITE_TAC[]; ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS `N:num` THEN REWRITE_TAC[LE_ADD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `a <= b ==> x <= a ==> x <= b`)) THEN
  MATCH_MP_TAC ABC_APP_PILLAI_ALGEBRA THEN
  MAP_EVERY EXISTS_TAC
   [`&(x * y):real`; `&(gcd(y EXP n,k)):real`;
    `&(abc_radical(y EXP n * k * x EXP m)):real`] THEN
  REWRITE_TAC[ABC_RADICAL_REAL_POS; REAL_POS; REAL_OF_NUM_LT; REAL_OF_NUM_LE;
              REAL_OF_NUM_POW; REAL_OF_NUM_MUL; GSYM MULT_ASSOC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[EXP_LT_0; ARITH_RULE `2 <= x ==> ~(x = 0)`];
    ASM_REWRITE_TAC[];
    REWRITE_TAC[ARITH_RULE `0 < n <=> ~(n = 0)`; GCD_ZERO] THEN ASM_ARITH_TAC;
    REWRITE_TAC[GCD_LE] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC ABC_APP_PILLAI_RADICAL THEN ASM_ARITH_TAC;
    MATCH_MP_TAC ABC_APP_PILLAI_EXP_BOUND THEN EXISTS_TAC `n:num` THEN
    ASM_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPECL [`y EXP n`; `k:num`; `x EXP m`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[EXP_LT_0; ARITH_RULE `2 <= x ==> ~(x = 0)`];
      REWRITE_TAC[]]]);;

let ABC_APP_PILLAI_COORDS = prove
 (`!x y m n k B:num.
        2 <= x /\ 2 <= y /\ 2 <= m /\ 2 <= n /\ x EXP m = y EXP n + k /\
        x EXP m <= B
        ==> x <= B /\ y <= B /\ m <= B /\ n <= B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:num) EXP n <= B` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(x:num) <= x EXP m /\ y <= y EXP n /\
                m <= x EXP m /\ n <= y EXP n`
  MP_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
    ASM_SIMP_TAC[LE_EXP; ARITH_RULE `2 <= x ==> ~(x = 0)`] THEN ASM_ARITH_TAC;
    GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
    ASM_SIMP_TAC[LE_EXP; ARITH_RULE `2 <= x ==> ~(x = 0)`] THEN ASM_ARITH_TAC;
    TRANS_TAC LE_TRANS `2 EXP m` THEN
    ASM_SIMP_TAC[LT_POW2_REFL; LT_IMP_LE; EXP_MONO_LE];
    TRANS_TAC LE_TRANS `2 EXP n` THEN
    ASM_SIMP_TAC[LT_POW2_REFL; LT_IMP_LE; EXP_MONO_LE]]);;

(* ------------------------------------------------------------------------- *)
(* Pillai's conjecture.                                                      *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_PILLAI = prove
 (`!k. 0 < k
       ==> FINITE {(x,y,m,n) | x,y,m,n |
                   2 <= x /\ 2 <= y /\ 2 <= m /\ 2 <= n /\
                   x EXP m = y EXP n + k}`,
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC `k:num` ABC_APP_PILLAI_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `B:num`) THEN
  MATCH_MP_TAC ABC_APP_FINITE_BOX4 THEN EXISTS_TAC `B:num` THEN
  REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN
  ASM_MESON_TAC[ABC_APP_PILLAI_COORDS]);;

prioritize_real();;
prioritize_num();;
