(* ========================================================================= *)
(* The weak form of the Hall conjecture from abc.                            *)
(*                                                                           *)
(* For every e > 0 there is C with x <= C abs(x^3 - y^2)^(2 + e) for all     *)
(* natural numbers x, y with x^3 <> y^2, i.e. abs(x^3 - y^2) >> x^(1/2 - d)  *)
(* (M. Hall, 1971; the abc form is in M. Langevin, C. R. Acad. Sci. Paris    *)
(* 317 (1993), and A. Granville and T. J. Tucker, Notices AMS 49 (2002)).    *)
(*                                                                           *)
(* Proof. Let k = abs(x^3 - y^2) > 0, write a + b = c with b = k and a, c    *)
(* being x^3 and y^2, and let g = gcd(a,b). abc on the coprime               *)
(* a/g + b/g = c/g, with rad <= x y (k/g), gives c <= K g (x y k/g)^(1+d),   *)
(* hence x^3 < K (x y k)^(1+d) (ABC_APP_HALL_ABC, _CUBE; the gcd is          *)
(* absorbed in the power, whereas ABC_APP_GCD would lose a factor k).        *)
(* If k >= x^3 then x <= k. Otherwise y^2 <= 2 x^3, so squaring gives        *)
(* x <= K^2 2^(1+d) k^(2+2d) x^(5d), and ABC_APP_BOUND yields                *)
(* x <= C0 k^(2(1+d)/(1-5d)) = C0 k^(2+e) for d = e/(12+5e)                  *)
(* (ABC_APP_HALL_ALGEBRA, ABC_APP_HALL_EXPONENT).                            *)
(*                                                                           *)
(* Conventions.                                                              *)
(* - ABC_APP_HALL_WEAK is stated without the antecedent abc_conjecture (it   *)
(*   is the theorem ABC_RATIONAL_REDUCTION, cited in ABC/abc_app_lib.ml) and *)
(*   proved from ABC/abc_app_lib.ml and Extras/abc_app_restored.ml only.     *)
(* - x and y are natural numbers; the difference is the real                 *)
(*   abs(&x pow 3 - &y pow 2), at least 1. The case x = 0 is included.       *)
(* - Internal lemmas: ABC_APP_HALL_EXPONENT, _SCALE, _ABC (abc with the      *)
(*   full factor b: c < K (u b w)^(1+e) when the primes of a divide u and    *)
(*   those of c divide w), _CUBE, _ALGEBRA, _DIFF.                           *)
(* Priority: real (the statements compare real numbers).                     *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_basic.ml";;
needs "ABC/abc_app_lib.ml";;
needs "Extras/abc_app_restored.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The exponent and abc with the full second summand.                        *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_HALL_EXPONENT = prove
 (`!e:real. &0 < e
            ==> &0 < e / (&12 + &5 * e) /\ &5 * e / (&12 + &5 * e) < &1 /\
                &2 * (&1 + e / (&12 + &5 * e)) *
                inv(&1 - &5 * e / (&12 + &5 * e)) = &2 + e`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &12 + &5 * e` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&5 * e / (&12 + &5 * e) = (&5 * e) / (&12 + &5 * e)`
  SUBST1_TAC THENL [REWRITE_TAC[real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_LDIV_EQ] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 - (&5 * e) / (&12 + &5 * e) = &12 / (&12 + &5 * e)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(REAL_FIELD `~(a = &0) /\ b = &1 * a - c
                              ==> &1 - c / a = b / a`) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_INV_DIV] THEN
  UNDISCH_TAC `&0 < &12 + &5 * e` THEN CONV_TAC REAL_FIELD);;

let ABC_APP_HALL_SCALE = prove
 (`!K s A R V G:real.
        &0 < K /\ &1 <= s /\ &0 < R /\ R <= V /\ &1 <= G /\
        A < K * R rpow s
        ==> A * G < K * (V * G) rpow s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RPOW_MUL] THEN
  TRANS_TAC REAL_LTE_TRANS `(K * R rpow s) * G` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
    REWRITE_TAC[GSYM RPOW_POW] THEN MATCH_MP_TAC RPOW_MONO_LE THEN
    ASM_REWRITE_TAC[]]);;

let ABC_APP_HALL_ABC = prove
 (`!e. &0 < e
       ==> ?K. &0 < K /\
               !a b c u w:num.
                 0 < a /\ 0 < b /\ a + b = c /\ ~(u = 0) /\ ~(w = 0) /\
                 (!p. prime p /\ p divides a ==> p divides u) /\
                 (!p. prime p /\ p divides c ==> p divides w)
                 ==> &c < K * &(u * b * w) rpow (&1 + e)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `e:real` ABC_APP_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `K:real` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`; `c:num`; `u:num`; `w:num`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`; `b:num`] GCD_COPRIME_EXISTS) THEN
  ABBREV_TAC `g = gcd(a,b)` THEN
  DISCH_THEN(X_CHOOSE_THEN `a':num` (X_CHOOSE_THEN `b':num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(g = 0) /\ ~(a' = 0) /\ ~(b' = 0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `0 < a` THEN UNDISCH_TAC `0 < b` THEN
    ASM_REWRITE_TAC[LT_NZ; MULT_EQ_0; DE_MORGAN_THM] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:num) = (a' + b') * g` ASSUME_TAC THENL
   [UNDISCH_TAC `a + b:num = c` THEN ASM_REWRITE_TAC[RIGHT_ADD_DISTRIB] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:num) * b * w = (u * b' * w) * g` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_RING; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o check (fun th -> lhs(concl th) = `c:num`)) THEN
  ONCE_REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  MATCH_MP_TAC ABC_APP_HALL_SCALE THEN
  EXISTS_TAC `&(abc_radical(a' * b' * (a' + b'))):real` THEN
  ASM_REWRITE_TAC[ABC_RADICAL_REAL_POS; REAL_OF_NUM_LE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC ABC_APP_RADICAL_LE_DIVISOR THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(p:num) divides u \/ p divides b' \/ p divides w` MP_TAC
    THENL
     [ALL_TAC; MESON_TAC[DIVIDES_LMUL; DIVIDES_RMUL]] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP PRIME_DIVPROD o
      CONJ (ASSUME `prime p`)) THENL
     [DISJ1_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[DIVIDES_RMUL];
      ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP PRIME_DIVPROD o
      CONJ (ASSUME `prime p`)) THEN
    ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN DISJ2_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[DIVIDES_RMUL];
    ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The bound for the cube and the real algebra.                              *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_HALL_CUBE = prove
 (`!e. &0 < e
       ==> ?K. &0 < K /\
               !x y k:num.
                 ~(x = 0) /\ ~(y = 0) /\ 0 < k /\
                 (x EXP 3 + k = y EXP 2 \/ y EXP 2 + k = x EXP 3)
                 ==> &x pow 3 < K * &(x * y * k) rpow (&1 + e)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `e:real` ABC_APP_HALL_ABC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `K:real` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `y:num`; `k:num`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM DISJ_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`x EXP 3`; `k:num`; `y EXP 2`; `x:num`; `y:num`]) THEN
    ASM_REWRITE_TAC[EXP_LT_0] THEN ANTS_TAC THENL
     [MESON_TAC[PRIME_DIVEXP]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a < b /\ u = v ==> b < u ==> a < v`) THEN
    REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LT] THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN ARITH_TAC];
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`y EXP 2`; `k:num`; `x EXP 3`; `y:num`; `x:num`]) THEN
    ASM_REWRITE_TAC[EXP_LT_0] THEN ANTS_TAC THENL
     [MESON_TAC[PRIME_DIVEXP]; ALL_TAC] THEN
    REWRITE_TAC[REAL_OF_NUM_POW] THEN
    MATCH_MP_TAC(REAL_ARITH `u = v ==> a < u ==> a < v`) THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN ARITH_TAC]);;

let ABC_APP_HALL_ALGEBRA = prove
 (`!K d X Y Z:real.
        &0 < K /\ &0 < d /\ &5 * d < &1 /\ &0 < X /\ &0 <= Y /\ &0 < Z /\
        Y pow 2 <= &2 * X pow 3 /\
        X pow 3 < K * (X * Y * Z) rpow (&1 + d)
        ==> X <= (K pow 2 * &2 rpow (&1 + d)) rpow inv(&1 - &5 * d) *
                 Z rpow (&2 * (&1 + d) * inv(&1 - &5 * d))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s = &1 + d` THEN
  SUBGOAL_THEN `&0 < s` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= X * Y * Z` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `X pow 6 < K pow 2 * ((X * Y * Z) pow 2) rpow s`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `((X * Y * Z) pow 2) rpow s = ((X * Y * Z) rpow s) pow 2`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM RPOW_POW] THEN ASM_SIMP_TAC[RPOW_RPOW] THEN
      AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_POW_MUL] THEN
    SUBGOAL_THEN `X pow 6 = (X pow 3) pow 2` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LT2 THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(X * Y * Z) pow 2 <= &2 * X pow 5 * Z pow 2` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(X * Y * Z) pow 2 = (X pow 2 * Z pow 2) * Y pow 2 /\
      &2 * X pow 5 * Z pow 2 = (X pow 2 * Z pow 2) * (&2 * X pow 3)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `((X * Y * Z) pow 2) rpow s <=
                &2 rpow s * (X pow 5 * X rpow (&5 * d)) * (Z pow 2) rpow s`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `X pow 5 * X rpow (&5 * d) = (X pow 5) rpow s` SUBST1_TAC
    THENL
     [REWRITE_TAC[GSYM RPOW_POW] THEN
      ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE; GSYM RPOW_ADD] THEN
      AP_TERM_TAC THEN EXPAND_TAC "s" THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM RPOW_MUL] THEN
    MATCH_MP_TAC RPOW_LE2 THEN
    ASM_SIMP_TAC[REAL_LE_POW_2; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `X < (K pow 2 * &2 rpow s * (Z pow 2) rpow s) * X rpow (&5 * d)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < X pow 5` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_LCANCEL_IMP THEN EXISTS_TAC `X pow 5` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LTE_TRANS `K pow 2 * ((X * Y * Z) pow 2) rpow s` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `X pow 5 * X = X pow 6` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `X pow 5 * (K pow 2 * &2 rpow s * (Z pow 2) rpow s) * X rpow (&5 * d) =
      K pow 2 * (&2 rpow s * (X pow 5 * X rpow (&5 * d)) * (Z pow 2) rpow s)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`X:real`; `K pow 2 * &2 rpow s * (Z pow 2) rpow s`;
                 `&5 * d`] ABC_APP_BOUND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC RPOW_POS_LT) THEN
    ASM_SIMP_TAC[REAL_POW_LT] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `((Z pow 2) rpow s) rpow inv(&1 - &5 * d) =
                Z rpow (&2 * s * inv(&1 - &5 * d))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RPOW_POW] THEN
    ASM_SIMP_TAC[RPOW_RPOW; RPOW_POS_LE; REAL_LT_IMP_LE] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN
  SUBGOAL_THEN `K pow 2 * &2 rpow s * (Z pow 2) rpow s =
                (K pow 2 * &2 rpow s) * (Z pow 2) rpow s` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_MUL_ASSOC]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [RPOW_MUL] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The weak Hall conjecture.                                                 *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_HALL_DIFF = prove
 (`!x y:num.
        ~(x EXP 3 = y EXP 2)
        ==> ?k. 0 < k /\ (x EXP 3 + k = y EXP 2 \/ y EXP 2 + k = x EXP 3) /\
                abs(&x pow 3 - &y pow 2) = &k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_OF_NUM_POW] THEN
  ASM_CASES_TAC `x EXP 3 < y EXP 2` THENL
   [EXISTS_TAC `y EXP 2 - x EXP 3` THEN
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; LT_IMP_LE] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `x EXP 3 < y EXP 2` THEN REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN
    REAL_ARITH_TAC;
    SUBGOAL_THEN `y EXP 2 < x EXP 3` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    EXISTS_TAC `x EXP 3 - y EXP 2` THEN
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; LT_IMP_LE] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `y EXP 2 < x EXP 3` THEN REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN
    REAL_ARITH_TAC]);;

let ABC_APP_HALL_WEAK = prove
 (`!e. &0 < e
       ==> ?C. !x y:num. ~(x EXP 3 = y EXP 2)
                         ==> &x <= C * abs(&x pow 3 - &y pow 2) rpow (&2 + e)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `e:real` ABC_APP_HALL_EXPONENT) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `d = e / (&12 + &5 * e)` THEN STRIP_TAC THEN
  MP_TAC(SPEC `d:real` ABC_APP_HALL_CUBE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `C0 = (K pow 2 * &2 rpow (&1 + d)) rpow inv(&1 - &5 * d)` THEN
  SUBGOAL_THEN `&0 < C0` ASSUME_TAC THENL
   [EXPAND_TAC "C0" THEN MATCH_MP_TAC RPOW_POS_LT THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
    MATCH_MP_TAC RPOW_POS_LT THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `&1 + C0` THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP ABC_APP_HALL_DIFF) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  SUBGOAL_THEN `&1 <= &k rpow (&2 + e)` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_LE_1 THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&x <= &k rpow (&2 + e) \/ &x <= C0 * &k rpow (&2 + e)`
  MP_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC(REAL_ARITH
     `&1 <= t /\ &0 <= c * t
      ==> (x <= t \/ x <= c * t) ==> x <= (&1 + c) * t`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REAL_ARITH_TAC] THEN
  ASM_CASES_TAC `x EXP 3 <= k` THENL
   [DISJ1_TAC THEN TRANS_TAC REAL_LE_TRANS `&k:real` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN TRANS_TAC LE_TRANS `x EXP 3` THEN
      ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
      REWRITE_TAC[LE_EXP] THEN COND_CASES_TAC THEN ARITH_TAC;
      SUBGOAL_THEN `&k = &k rpow &1` (fun th -> GEN_REWRITE_TAC LAND_CONV [th])
      THENL [REWRITE_TAC[RPOW_POW; REAL_POW_1]; ALL_TAC] THEN
      MATCH_MP_TAC RPOW_MONO_LE THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  DISJ2_TAC THEN
  SUBGOAL_THEN `~(x = 0) /\ ~(y = 0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `y EXP 2 <= 2 * x EXP 3` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  EXPAND_TAC "C0" THEN
  UNDISCH_THEN `&2 * (&1 + d) * inv(&1 - &5 * d) = &2 + e`
   (SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC ABC_APP_HALL_ALGEBRA THEN EXISTS_TAC `&y:real` THEN
  REWRITE_TAC[REAL_OF_NUM_MUL] THEN
  ASM_REWRITE_TAC[REAL_POS; REAL_OF_NUM_LT; LT_NZ] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

prioritize_real();;
prioritize_num();;
