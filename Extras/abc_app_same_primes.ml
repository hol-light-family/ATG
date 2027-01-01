(* ========================================================================= *)
(* Gaps between integers with the same prime factors, from the abc           *)
(* conjecture (Cochrane and Dressler): two such integers a < b differ by     *)
(* at least C a^(1/2 - e).                                                   *)
(*                                                                           *)
(*   ABC_APP_COCHRANE_DRESSLER                                               *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. &0 < C /\                                              *)
(*                    !a b. 0 < a /\ a < b /\                                *)
(*                          (!p. prime p ==> (p divides a <=> p divides b))  *)
(*                          ==> C * &a rpow (&1 / &2 - e) <= &b - &a         *)
(*                                                                           *)
(* In words: for every e > 0 there is a constant C > 0 such that any two     *)
(* natural numbers 0 < a < b that are divisible by the same primes satisfy   *)
(*                                                                           *)
(*   b - a >= C a^(1/2 - e).                                                 *)
(*                                                                           *)
(* The statement has no hypothesis: the abc conjecture is a theorem of this  *)
(* repository (ABC_RATIONAL_REDUCTION of ABC/abc_rational_deduction.ml),     *)
(* cited here in the form ABC_APP_COPRIME of ABC/abc_app_lib.ml. The         *)
(* constant C is only said to exist: it comes from the constant of the abc   *)
(* theorem.                                                                  *)
(*                                                                           *)
(* That the abc conjecture gives this bound is a theorem of T. Cochrane and  *)
(* R. E. Dressler, "Gaps between integers with the same prime factors",      *)
(* Mathematics of Computation 68 (1999), 395-401. The exponent 1/2 cannot be *)
(* raised: if r is the product of the primes that divide 2^k - 1, then       *)
(* a = 2 r (2^k - 1) and b = 2 r 2^k have the same prime factors, and        *)
(* b - a = 2 r <= sqrt(2 a). This remark is not proved here, and neither is  *)
(* anything on the conjecture of Dressler, the subject of that paper, that   *)
(* there is a prime between a and b.                                         *)
(*                                                                           *)
(* In the statement:                                                         *)
(*                                                                           *)
(* - a, b and p are natural numbers, & embeds them in the real numbers, e    *)
(*   and C are real numbers, x rpow t is the power of a real number x > 0    *)
(*   with a real exponent t, and &b - &a is the difference b - a as a real   *)
(*   number.                                                                 *)
(* - The hypothesis on the primes says that a and b have the same prime      *)
(*   factors, that is, the same radical. The condition 0 < a follows from    *)
(*   the other two: only 0 is divisible by all primes.                       *)
(* - For e >= 1/2 the statement says little: the exponent 1/2 - e is then    *)
(*   at most 0, and b - a >= 1.                                              *)
(*                                                                           *)
(* The route. The radical of m, the product of the primes that divide m, is  *)
(* abc_radical m (ABC/abc_basic.ml), written rad(m).                         *)
(* - The radical (ABC_APP_SAME_PRIMES_RADICAL). Let g = gcd(a,b), a = u g    *)
(*   and b = (u + w) g: then u and w are coprime, w >= 1 and b - a = g w.    *)
(*   A prime p that divides u (u + w) divides a b, hence both a and b; if    *)
(*   it did not divide g, it would divide u and u + w and so the coprime     *)
(*   numbers u and w. So every prime factor of u (u + w) divides g, and      *)
(*     rad(u w (u + w)) <= rad(u (u + w)) rad(w) <= g w = b - a.             *)
(* - The abc conjecture for the coprime numbers u and w and their sum        *)
(*   (ABC_APP_SAME_PRIMES_GAP): for every e > 0 there is C with              *)
(*     u + w < C rad(u w (u + w))^(1 + e) <= C (b - a)^(1 + e),              *)
(*   and, multiplied by g <= b - a,                                          *)
(*     b < C (b - a)^(2 + e).                                                *)
(* - The end (ABC_APP_COCHRANE_DRESSLER), with 4 e in the place of e and     *)
(*   t = 2 + 4 e: from a < b < C (b - a)^t,                                  *)
(*     a^(1/t) <= C^(1/t) (b - a),                                           *)
(*   and a^(1/2 - e) <= a^(1/t), as a >= 1 and 1/2 - e <= 1/t: indeed        *)
(*   (1/2 - e) (2 + 4 e) = 1 - 4 e^2 <= 1. The constant is C^(-1/t).         *)
(* The first lemma does not use the abc conjecture.                          *)
(*                                                                           *)
(* For comparison: ABC_APP_ERDOS_WOODS (Extras/abc_app_erdos.ml) is about    *)
(* pairs x < y such that x + i and y + i have the same prime factors for     *)
(* i = 0, 1 and 2: there are only finitely many.                             *)
(*                                                                           *)
(* The file needs the proof of the abc conjecture with the library for its   *)
(* applications (ABC/abc_basic.ml: the radical; ABC/abc_app_lib.ml:          *)
(* ABC_APP_COPRIME, ABC_APP_RADICAL_LE_DIVISOR; Extras/abc_app_restored.ml:  *)
(* ABC_APP_RADICAL_MUL_LE, ABC_APP_RADICAL_LE), and of HOL Light             *)
(* Library/prime.ml (GCD_COPRIME_EXISTS, COPRIME_PRIME, PRIME_DIVPROD_EQ,    *)
(* DIVIDES_ADD_REVR) and Multivariate/transcendentals.ml (the powers with    *)
(* real exponents). Priority: num.                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_basic.ml";;
type_invention_error := false;;
needs "ABC/abc_app_lib.ml";;
type_invention_error := false;;
needs "Extras/abc_app_restored.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The radical: if u g and (u + w) g have the same prime factors and u, w    *)
(* are coprime, then every prime factor of u (u + w) divides g, so that      *)
(* rad(u w (u + w)) <= g w.                                                  *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SAME_PRIMES_RADICAL = prove
 (`!u w g. ~(g = 0) /\ ~(w = 0) /\ coprime(u,w) /\
           (!p. prime p ==> (p divides u * g <=> p divides (u + w) * g))
           ==> abc_radical(u * w * (u + w)) <= g * w`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC LE_TRANS `abc_radical(u * (u + w)) * abc_radical w` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `u * w * (u + w) = (u * (u + w)) * w` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_AC]; REWRITE_TAC[ABC_APP_RADICAL_MUL_LE]];
    ALL_TAC] THEN
  MATCH_MP_TAC LE_MULT2 THEN ASM_SIMP_TAC[ABC_APP_RADICAL_LE] THEN
  MATCH_MP_TAC ABC_APP_RADICAL_LE_DIVISOR THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  UNDISCH_TAC `p divides u * (u + w)` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN
  MP_TAC(SPECL [`p:num`; `u:num`; `w:num`] COPRIME_PRIME) THEN
  ASM_SIMP_TAC[PRIME_DIVPROD_EQ] THEN
  MP_TAC(SPECL [`p:num`; `u:num`; `w:num`] DIVIDES_ADD_REVR) THEN
  CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* The abc conjecture for u, w and u + w: integers 0 < a < b with the same   *)
(* prime factors satisfy b < C (b - a)^(2 + e). Here a = u g and             *)
(* b = (u + w) g with u, w coprime (g is gcd(a,b); w is written SUC d).      *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SAME_PRIMES_GAP = prove
 (`!e. &0 < e
       ==> ?C. &0 < C /\
               !a b. 0 < a /\ a < b /\
                     (!p. prime p ==> (p divides a <=> p divides b))
                     ==> &b < C * (&b - &a) rpow (&2 + e)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `e:real` ABC_APP_COPRIME) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN
  MP_TAC(SPECL [`a:num`; `b:num`] GCD_COPRIME_EXISTS) THEN
  SPEC_TAC(`gcd(a:num,b)`,`g:num`) THEN GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num`
   (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THEN
  REWRITE_TAC[LT_MULT; LT_MULT_RCANCEL] THEN STRIP_TAC THEN
  UNDISCH_TAC `u:num < v` THEN REWRITE_TAC[LT_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `coprime(u,SUC d)` ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(u,u + SUC d)` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`u:num`; `SUC d`; `g:num`] ABC_APP_SAME_PRIMES_RADICAL) THEN
  ASM_REWRITE_TAC[NOT_SUC] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`u:num`; `SUC d`; `u + SUC d`]) THEN
  ASM_REWRITE_TAC[LT_0] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&((u + SUC d) * g) - &(u * g) = &(g * SUC d)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LTE_TRANS
   `(C * &(abc_radical(u * SUC d * (u + SUC d))) rpow (&1 + e)) * &g` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN MATCH_MP_TAC REAL_LT_RMUL THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&(g * SUC d)`; `&1 + e`; `&1`] RPOW_ADD) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_MULT; LT_0; RPOW_POW; REAL_POW_1;
                  REAL_ARITH `(&1 + e) + &1 = &2 + e`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  SIMP_TAC[REAL_POS; REAL_OF_NUM_LE; RPOW_POS_LE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_LE2 THEN ASM_REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE] THEN
    ASM_REAL_ARITH_TAC;
    ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The theorem of Cochrane and Dressler: b - a >= C a^(1/2 - e). With        *)
(* t = 2 + 4 e the lemma gives a < K (b - a)^t, hence                        *)
(* a^(1/t) <= K^(1/t) (b - a), and 1/2 - e <= 1/t.                           *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_COCHRANE_DRESSLER = prove
 (`!e. &0 < e
       ==> ?C. &0 < C /\
               !a b. 0 < a /\ a < b /\
                     (!p. prime p ==> (p divides a <=> p divides b))
                     ==> C * &a rpow (&1 / &2 - e) <= &b - &a`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `&4 * e` ABC_APP_SAME_PRIMES_GAP) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `t = &2 + &4 * e` THEN
  SUBGOAL_THEN `&0 < t /\ &0 < K rpow inv t` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `inv(K rpow inv t)` THEN ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:num`; `b:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= &a /\ &a < &b` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  TRANS_TAC REAL_LE_TRANS `&a rpow inv t` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ARITH `inv t = &1 / t`] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN EXPAND_TAC "t" THEN
    MP_TAC(SPEC `e:real` REAL_LE_SQUARE) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(K * (&b - &a) rpow t) rpow inv t` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_LE2 THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[RPOW_MUL] THEN
    ASM_SIMP_TAC[RPOW_RPOW; REAL_ARITH `a < b ==> &0 <= b - a`;
                 REAL_MUL_RINV; REAL_LT_IMP_NZ; RPOW_POW; REAL_POW_1] THEN
    REAL_ARITH_TAC]);;

prioritize_real();;
prioritize_num();;
