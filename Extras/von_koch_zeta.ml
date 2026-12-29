(* ========================================================================= *)
(* The logarithmic derivative of (s - 1) zeta(s) near the critical line: the *)
(* local formula with the zeros, a bound on the line Re s = 9/20, a good     *)
(* height in every interval of length one, and the zeros in a window of      *)
(* height one. For the theorem of von Koch.                                  *)
(*                                                                           *)
(* Write Z(s) = (s - 1) zeta(s), the entire function rh_zeta_continuation of *)
(* RH/rh_rational.ml; Z'/Z is rh_primes_zeta_xi_ld, and the order of Z at p  *)
(* is rh_primes_zeta_order p (RH/rh_primes_zeta.ml). This file is the second *)
(* of the four that prove the theorem of H. von Koch (1901),                 *)
(* psi(x) = x + O(sqrt(x) log(x)^2), from the Riemann hypothesis             *)
(* (RH_MAIN_RIEMANN_HYPOTHESIS of RH/riemann_hypothesis.ml):                 *)
(* Extras/von_koch_disc.ml, this file, Extras/von_koch_contour.ml, which     *)
(* proves the theorem (VON_KOCH_PSI), and Extras/von_koch.ml with its        *)
(* corollaries. This file applies the local formula for a logarithmic        *)
(* derivative, LOG_DERIVATIVE_LOCAL_DISC of Extras/von_koch_disc.ml, to Z,   *)
(* and proves the three facts that the contour integration of                *)
(* Extras/von_koch_contour.ml takes from it:                                 *)
(*                                                                           *)
(*   VK_XI_LD_LEFT                                                           *)
(*     |- ?C. !t. norm(rh_primes_zeta_xi_ld(Cx(&9 / &20) + ii * Cx t))       *)
(*                <= C * log(abs t + &2)                                     *)
(*   VK_XI_LD_GOOD_HEIGHT                                                    *)
(*     |- ?C. !T0. &0 <= T0                                                  *)
(*                 ==> ?T. T0 <= T /\ T <= T0 + &1 /\                        *)
(*                         !u. &9 / &20 <= u /\ u <= &2                      *)
(*                             ==> ~(rh_zeta_continuation                    *)
(*                                    (Cx u + ii * Cx T) = Cx(&0)) /\        *)
(*                                 norm(rh_primes_zeta_xi_ld                 *)
(*                                       (Cx u + ii * Cx T))                 *)
(*                                 <= C * log(T0 + &2) pow 2                 *)
(*   VK_XI_ZEROS_WINDOW                                                      *)
(*     |- ?C. !t0. FINITE {z | rh_zeta_continuation z = Cx(&0) /\            *)
(*                             &9 / &20 <= Re z /\                           *)
(*                             abs(Im z - t0) <= &1 / &2} /\                 *)
(*                 sum {z | rh_zeta_continuation z = Cx(&0) /\               *)
(*                          &9 / &20 <= Re z /\ abs(Im z - t0) <= &1 / &2}   *)
(*                     (\z. &(rh_primes_zeta_order z))                       *)
(*                 <= C * log(abs t0 + &2)                                   *)
(*                                                                           *)
(* On the line Re s = 9/20, to the left of the critical line, Z'/Z is at     *)
(* most C log(|t| + 2). Every interval [T0,T0 + 1] with T0 >= 0 has a height *)
(* T such that Z has no zero on the segment from 9/20 + i T to 2 + i T and   *)
(* Z'/Z is at most C log(T0 + 2)^2 on it. The zeros of Z with real part at   *)
(* least 9/20 and imaginary part within 1/2 of t0 are finitely many, and     *)
(* their orders add up to at most C log(|t0| + 2). The first statement uses  *)
(* the Riemann hypothesis, the other two do not.                             *)
(*                                                                           *)
(* All three follow from the local formula for Z about the point 2 + i t0:   *)
(*                                                                           *)
(*   VK_XI_LOCAL                                                             *)
(*     |- ?C. !t0. ?n rho.                                                   *)
(*           (!i. 1 <= i /\ i <= n                                           *)
(*                ==> rh_zeta_continuation(rho i) = Cx(&0) /\                *)
(*                    norm(rho i - (Cx(&2) + ii * Cx t0)) <= &7 / &4) /\     *)
(*           &n <= C * log(abs t0 + &2) /\                                   *)
(*           (!s. norm(s - (Cx(&2) + ii * Cx t0)) <= &7 / &4 /\              *)
(*                rh_zeta_continuation s = Cx(&0)                            *)
(*                ==> ?i. 1 <= i /\ i <= n /\ rho i = s) /\                  *)
(*           (!s. norm(s - (Cx(&2) + ii * Cx t0)) <= &33 / &20 /\            *)
(*                ~(rh_zeta_continuation s = Cx(&0))                         *)
(*                ==> norm(rh_primes_zeta_xi_ld s -                          *)
(*                         vsum(1..n) (\i. inv(s - rho i)))                  *)
(*                    <= C * log(abs t0 + &2)) /\                            *)
(*           (!p. norm(p - (Cx(&2) + ii * Cx t0)) <= &33 / &20               *)
(*                ==> rh_primes_zeta_order p =                               *)
(*                    CARD {i | 1 <= i /\ i <= n /\ rho i = p})              *)
(*                                                                           *)
(* The zeros of Z in the disc of radius 7/4 about 2 + i t0 form a list       *)
(* rho 1, ..., rho n with n <= C log(|t0| + 2); in the disc of radius 33/20  *)
(* the function Z'/Z differs from the sum of the 1/(s - rho i) by at most    *)
(* C log(|t0| + 2); and a point p of that disc is in the list as often as    *)
(* the order of Z at p says.                                                 *)
(*                                                                           *)
(* The argument. Let s0 = 2 + i t0. In the half-plane Re s >= 1/10 we have   *)
(* |Z(s)| <= 1 + 11 |s| |s - 1| (VK_XI_GROWTH, from NEARZETA_BOUND_SHARP_1), *)
(* and |Z(s0)| >= |zeta(s0)| >= 1/4 (VK_XI_LOWER, from GENZETA_BOUND with    *)
(* n = 2). The disc of radius 19/10 about s0 lies in that half-plane, so on  *)
(* its boundary |Z(s)| <= M |Z(s0)| with M = 2^8 (|t0| + 2)^2, and           *)
(* log M <= 10 log(|t0| + 2). The local formula on this disc                 *)
(* (LOG_DERIVATIVE_LOCAL_DISC of Extras/von_koch_disc.ml, which is           *)
(* LOG_DERIVATIVE_LOCAL after the change of variable z |-> s0 + (19/10) z;   *)
(* here with R = 35/38 and r = 33/38) gives the list of the zeros in the     *)
(* disc |s - s0| <= 7/4, with n log(38/35) <= log M, and for                 *)
(* |s - s0| <= 33/20 and Z(s) <> 0                                           *)
(*   |Z'/Z(s) - sum of the 1/(s - rho i)|                                    *)
(*     <= (10/19) (2888 + 1/((3/38) log(38/35))) log M.                      *)
(* As log(38/35) >= 3/38, both bounds hold with C = 16045. The formula also  *)
(* gives the limit of (z - p) Z'(z)/Z(z) at p: the number of the i with      *)
(* rho i = p. This limit is the order of Z at p (RH_PRIMES_ZETA_ORDER).      *)
(*                                                                           *)
(* The line Re s = 9/20. The point s = 9/20 + i t is at distance 31/20 from  *)
(* 2 + i t. By the Riemann hypothesis a zero of Z in the half-plane Re s > 0 *)
(* has real part 1/2 (VK_XI_ZERO_HALF); so s is no zero of Z, every rho i is *)
(* at distance at least 1/20 from s, and                                     *)
(*   |Z'/Z(s)| <= 20 n + C log(|t| + 2) <= 21 C log(|t| + 2).                *)
(*                                                                           *)
(* A good height. Take the list for t0 = T0 + 1/2. One of the n + 1 heights  *)
(* T0 + (2 k + 1)/(2 (n + 1)), k <= n, is at distance at least 1/(2 (n + 1)) *)
(* from every Im(rho i) (VK_PIGEONHOLE_GAP); let T be that one. The points   *)
(* s = u + i T with 9/20 <= u <= 2 are within 33/20 of s0, as                *)
(* (31/20)^2 + (1/2)^2 < (33/20)^2 (VK_XI_WINDOW_DISC). None of them is a    *)
(* zero of Z, since the zeros there are in the list, and                     *)
(*   |Z'/Z(s)| <= 2 n (n + 1) + C log(T0 + 5/2)                              *)
(*             <= (8 C^2 + 12 C) log(T0 + 2)^2.                              *)
(*                                                                           *)
(* A window. A zero z of Z with Re z >= 9/20 and |Im z - t0| <= 1/2 has      *)
(* Re z < 1, so it is within 33/20 of s0: it is in the list, and its order   *)
(* is the number of the i with rho i = z. For different z these sets of      *)
(* indices are disjoint parts of 1..n, so the orders add up to at most       *)
(* n <= C log(|t0| + 2).                                                     *)
(*                                                                           *)
(* The file needs LOG_DERIVATIVE_LOCAL_DISC of Extras/von_koch_disc.ml. Of   *)
(* the repository it uses rh_zeta_continuation and rh_riemann_hypothesis     *)
(* (RH/rh_rational.ml), rh_primes_zeta_xi_ld and rh_primes_zeta_order with   *)
(* RH_PRIMES_ZETA_XI_HOLOMORPHIC, RH_PRIMES_ZETA_XI_EQ,                      *)
(* RH_PRIMES_ZETA_XI_ZERO, RH_PRIMES_ZETA_XI_NONZERO and                     *)
(* RH_PRIMES_ZETA_ORDER (RH/rh_primes_zeta.ml), and                          *)
(* RH_MAIN_RIEMANN_HYPOTHESIS (RH/riemann_hypothesis.ml), the last in        *)
(* VK_XI_ZERO_HALF only. Of HOL Light it uses NEARZETA_BOUND_SHARP_1         *)
(* (Sieve/lfun.ml), GENZETA_BOUND (100/pnt.ml), LOG_2_BOUNDS                 *)
(* (Examples/mangoldt.ml) and the complex analysis of Multivariate/: the     *)
(* uniqueness of limits LIM_UNIQUE, the complex norm. All of these are read  *)
(* by the load of RH/riemann_hypothesis.ml.                                  *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/riemann_hypothesis.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "100/pnt.ml";;
type_invention_error := false;;
needs "Sieve/lfun.ml";;
type_invention_error := false;;
needs "RH/rh_rational.ml";;
needs "RH/rh_primes_zeta.ml";;
needs "Extras/von_koch_disc.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Growth of Z in the half-plane Re s >= 1/10: there                         *)
(* |Z(s) - 1| <= |s| |s - 1| (1 + 1/Re s) <= 11 |s| |s - 1|.                 *)
(* ------------------------------------------------------------------------- *)

let VK_XI_GROWTH = prove
 (`!s. &1 / &10 <= Re s
       ==> norm(rh_zeta_continuation s)
           <= &1 + &11 * norm s * norm(s - Cx(&1))`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[rh_zeta_continuation] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(a:complex) <= c /\ norm(b:complex) = &1
    ==> norm(a + b) <= &1 + c`) THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  TRANS_TAC REAL_LE_TRANS `norm(s * (s - Cx(&1))) * (&1 + &1 / Re s)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NEARZETA_BOUND_SHARP_1 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; REAL_ARITH `&11 * a * b = (a * b) * &11`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN SIMP_TAC[REAL_LE_MUL; NORM_POS_LE] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= &10 ==> &1 + x <= &11`) THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 / &10 <= x ==> &0 < x`] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A lower bound for Z on the line Re s = 2: there Z(s) = (s - 1) zeta(s)    *)
(* with |s - 1| >= 1, and |zeta(s) - 1| <= 3/4 (GENZETA_BOUND for n = 2).    *)
(* ------------------------------------------------------------------------- *)

let VK_XI_LOWER = prove
 (`!t. &1 / &4 <= norm(rh_zeta_continuation(Cx(&2) + ii * Cx t))`,
  GEN_TAC THEN ABBREV_TAC `s = Cx(&2) + ii * Cx t` THEN
  SUBGOAL_THEN `Re s = &2` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(s = Cx(&1))` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN ASM_REWRITE_TAC[RE_CX] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PRIMES_ZETA_XI_EQ; COMPLEX_NORM_MUL] THEN
  MP_TAC(SPECL [`2`; `s:complex`] GENZETA_BOUND) THEN
  ASM_REWRITE_TAC[ARITH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[VSUM_SING_NUMSEG; CPOW_1; COMPLEX_DIV_1] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[REAL_ARITH `-- &1 * x = --x`; REAL_EXP_NEG] THEN
  SIMP_TAC[EXP_LOG; REAL_ARITH `&0 < &2`] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `&1 * &1 / &4 <= a * b ==> &1 / &4 <= a * b`) THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  MP_TAC(SPEC `s - Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
  ASM_REWRITE_TAC[RE_SUB; RE_CX] THEN
  MP_TAC(ISPECL [`riemann_zeta s`; `Cx(&1)`]
   (NORM_ARITH `!z w:complex. norm w - norm(z - w) <= norm z`)) THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The local formula for Z'/Z in the disc of radius 33/20 about 2 + i t0,    *)
(* with the zeros of Z in the disc of radius 7/4: LOG_DERIVATIVE_LOCAL_DISC  *)
(* of Extras/von_koch_disc.ml for d = 19/10, r = 33/38, R = 35/38 and        *)
(* M = 2^8 (|t0| + 2)^2, for which log M <= 10 log(|t0| + 2). As             *)
(* log(38/35) >= 3/38, the constant 16045 is at least (38/3) 10 and at       *)
(* least (10/19) (2888 + (38/3)^2) 10. The last clause: that theorem and     *)
(* RH_PRIMES_ZETA_ORDER give the limit of (z - p) Z'(z)/Z(z) at p.           *)
(* ------------------------------------------------------------------------- *)

let VK_XI_LOCAL = prove
 (`?C. !t0. ?n rho.
        (!i. 1 <= i /\ i <= n
             ==> rh_zeta_continuation(rho i) = Cx(&0) /\
                 norm(rho i - (Cx(&2) + ii * Cx t0)) <= &7 / &4) /\
        &n <= C * log(abs t0 + &2) /\
        (!s. norm(s - (Cx(&2) + ii * Cx t0)) <= &7 / &4 /\
             rh_zeta_continuation s = Cx(&0)
             ==> ?i. 1 <= i /\ i <= n /\ rho i = s) /\
        (!s. norm(s - (Cx(&2) + ii * Cx t0)) <= &33 / &20 /\
             ~(rh_zeta_continuation s = Cx(&0))
             ==> norm(rh_primes_zeta_xi_ld s -
                      vsum(1..n) (\i. inv(s - rho i)))
                 <= C * log(abs t0 + &2)) /\
        (!p. norm(p - (Cx(&2) + ii * Cx t0)) <= &33 / &20
             ==> rh_primes_zeta_order p =
                 CARD {i | 1 <= i /\ i <= n /\ rho i = p})`,
  EXISTS_TAC `&16045` THEN X_GEN_TAC `t0:real` THEN
  ABBREV_TAC `s0 = Cx(&2) + ii * Cx t0` THEN
  ABBREV_TAC `A = abs t0 + &2` THEN
  SUBGOAL_THEN
   `&2 <= A /\ Re s0 = &2 /\ norm(s0:complex) <= A /\
    norm(s0 - Cx(&1)) <= A`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `s0:complex` COMPLEX_NORM_LE_RE_IM) THEN
    MP_TAC(SPEC `s0 - Cx(&1)` COMPLEX_NORM_LE_RE_IM) THEN
    MAP_EVERY EXPAND_TAC ["s0"; "A"] THEN
    REWRITE_TAC[RE_SUB; IM_SUB; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                IM_MUL_II] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `l = log A` THEN
  SUBGOAL_THEN `log(&2) <= l /\ &0 <= l` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`&2`; `A:real`] LOG_MONO_LE_IMP) THEN
    MP_TAC LOG_2_BOUNDS THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `log(&2 pow 8 * A pow 2) <= &10 * l` MP_TAC THENL
   [ASM_SIMP_TAC[LOG_MUL; LOG_POW; REAL_POW_LT; REAL_ARITH `&0 < &2`;
                 REAL_ARITH `&2 <= A ==> &0 < A`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `M = &2 pow 8 * A pow 2` THEN DISCH_TAC THEN
  MP_TAC(SPEC `t0:real` VK_XI_LOWER) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`rh_zeta_continuation`; `s0:complex`; `&19 / &10`; `M:real`;
    `&33 / &38`; `&35 / &38`] LOG_DERIVATIVE_LOCAL_DISC) THEN
  REWRITE_TAC[RH_PRIMES_ZETA_XI_HOLOMORPHIC] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [DISCH_THEN(fun th -> POP_ASSUM MP_TAC THEN REWRITE_TAC[th]) THEN
      REWRITE_TAC[COMPLEX_NORM_0] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `&1 / &10 <= Re z /\ norm(z:complex) <= &2 * A /\
      norm(z - Cx(&1)) <= &2 * A`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPEC `z - s0:complex` COMPLEX_NORM_GE_RE_IM) THEN
      REWRITE_TAC[RE_SUB] THEN REPEAT(POP_ASSUM MP_TAC) THEN
      CONV_TAC NORM_ARITH;
      ALL_TAC] THEN
    MP_TAC(SPEC `z:complex` VK_XI_GROWTH) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `norm(z:complex) * norm(z - Cx(&1)) <= (&2 * A) * (&2 * A) /\
      &1 <= A pow 2 /\
      M * &1 / &4 <= M * norm(rh_zeta_continuation s0)`
    MP_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE];
        MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "M" THEN MATCH_MP_TAC REAL_LE_MUL THEN
        REWRITE_TAC[REAL_LE_POW_2] THEN CONV_TAC REAL_RAT_REDUCE_CONV];
      EXPAND_TAC "M" THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  INTRO_TAC "@n rho. r1 r2 r3 r4 r5" THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `rho:num->complex`] THEN
  SUBGOAL_THEN `&3 / &38 <= log(&38 / &35)` MP_TAC THENL
   [MP_TAC(SPEC `-- &3 / &38` LOG_LE_STRONG) THEN
    MP_TAC(SPEC `&35 / &38` LOG_INV) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `lg = log(&38 / &35)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= &n /\ &n * &3 / &38 <= &n * lg` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[REAL_POS];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    ASM_REAL_ARITH_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
    REWRITE_TAC[rh_primes_zeta_xi_ld] THEN
    REMOVE_THEN "r4" (MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    SUBGOAL_THEN
     `(&2888 + inv(&3 / &38 * lg)) * log M <= &27436 / &9 * &10 * l`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_ADD THEN
        REWRITE_TAC[REAL_POS; REAL_LE_INV_EQ] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC(REAL_ARITH
         `x <= &1444 / &9 ==> &2888 + x <= &27436 / &9`) THEN
        GEN_REWRITE_TAC RAND_CONV
         [GSYM(REAL_RAT_REDUCE_CONV `inv(&3 / &38 * &3 / &38)`)] THEN
        MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC;
        ASM_REWRITE_TAC[]];
      ASM_REAL_ARITH_TAC];
    X_GEN_TAC `p:complex` THEN DISCH_TAC THEN
    REMOVE_THEN "r5" (MP_TAC o SPEC `p:complex`) THEN ASM_REWRITE_TAC[] THEN
    X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC
     (SPEC `p:complex` RH_PRIMES_ZETA_ORDER) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`at (p:complex)`;
      `\z. (z - p) * complex_derivative rh_zeta_continuation z /
                     rh_zeta_continuation z`;
      `Cx(&(rh_primes_zeta_order p))`;
      `Cx(&(CARD {i | 1 <= i /\ i <= n /\ (rho:num->complex) i = p}))`]
     LIM_UNIQUE) THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_AT; CX_INJ; REAL_OF_NUM_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The Riemann hypothesis in the form in which it is used here: a zero of Z  *)
(* in the half-plane Re s > 0 has real part 1/2.                             *)
(* ------------------------------------------------------------------------- *)

let VK_XI_ZERO_HALF = prove
 (`!s. rh_zeta_continuation s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2`,
  MP_TAC RH_MAIN_RIEMANN_HYPOTHESIS THEN
  REWRITE_TAC[rh_riemann_hypothesis] THEN DISCH_TAC THEN
  X_GEN_TAC `s:complex` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SMT_TAC[RH_PRIMES_ZETA_XI_NONZERO; RH_PRIMES_ZETA_XI_ZERO; RE_CX]);;

(* ------------------------------------------------------------------------- *)
(* Z'/Z on the line Re s = 9/20. The point s = 9/20 + i t is no zero of Z    *)
(* and is at distance 31/20 from 2 + i t; the zeros of the list have real    *)
(* part 1/2, so each term of the sum over them is at most 20 at s.           *)
(* ------------------------------------------------------------------------- *)

let VK_XI_LD_LEFT = prove
 (`?C. !t. norm(rh_primes_zeta_xi_ld(Cx(&9 / &20) + ii * Cx t))
           <= C * log(abs t + &2)`,
  X_CHOOSE_TAC `C:real` VK_XI_LOCAL THEN EXISTS_TAC `&21 * C` THEN
  X_GEN_TAC `t:real` THEN FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN
  INTRO_TAC "@n rho. r1 r2 r3 r4 r5" THEN
  ABBREV_TAC `s = Cx(&9 / &20) + ii * Cx t` THEN
  SUBGOAL_THEN `Re s = &9 / &20` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(s - (Cx(&2) + ii * Cx t)) <= &33 / &20` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[COMPLEX_RING `(a + b) - (c + b):complex = a - c`;
                GSYM CX_SUB; COMPLEX_NORM_CX] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(rh_zeta_continuation s = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[VK_XI_ZERO_HALF]; ALL_TAC] THEN
  REMOVE_THEN "r4" (MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `norm(vsum(1..n) (\i. inv(s - (rho:num->complex) i))) <= &n * &20`
  MP_TAC THENL
   [MP_TAC(ISPECL [`1..n`; `\i. inv(s - (rho:num->complex) i)`; `&20`]
      VSUM_NORM_BOUND) THEN
    REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG_1; IN_NUMSEG] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN
    DISCH_THEN(fun th ->
      USE_THEN "r1" (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    REWRITE_TAC[COMPLEX_NORM_INV] THEN
    GEN_REWRITE_TAC RAND_CONV
     [GSYM(REAL_RAT_REDUCE_CONV `inv(&1 / &20)`)] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MP_TAC(SPEC `s - (rho:num->complex) i` COMPLEX_NORM_GE_RE_IM) THEN
    MP_TAC(SPEC `(rho:num->complex) i` VK_XI_ZERO_HALF) THEN
    MP_TAC(SPEC `(rho:num->complex) i - (Cx(&2) + ii * Cx t)`
      COMPLEX_NORM_GE_RE_IM) THEN
    ASM_REWRITE_TAC[RE_SUB; RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "r2" MP_TAC THEN
  MP_TAC(ISPECL
   [`rh_primes_zeta_xi_ld s`;
    `vsum(1..n) (\i. inv(s - (rho:num->complex) i))`] NORM_TRIANGLE_SUB) THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The points with 9/20 <= Re z <= 2 and |Im z - t0| <= 1/2 lie in the disc  *)
(* of radius 33/20 about 2 + i t0: (31/20)^2 + (1/2)^2 < (33/20)^2.          *)
(* ------------------------------------------------------------------------- *)

let VK_XI_WINDOW_DISC = prove
 (`!z t0. &9 / &20 <= Re z /\ Re z <= &2 /\ abs(Im z - t0) <= &1 / &2
          ==> norm(z - (Cx(&2) + ii * Cx t0)) <= &33 / &20`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_LE2_REV THEN
  EXISTS_TAC `2` THEN REWRITE_TAC[COMPLEX_SQNORM; ARITH] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[RE_SUB; IM_SUB; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
              IM_MUL_II] THEN
  MATCH_MP_TAC(REAL_ARITH
   `x <= &961 / &400 /\ y <= &1 / &4 ==> x + y <= &1089 / &400`) THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV
     [GSYM(REAL_RAT_REDUCE_CONV `(&31 / &20) pow 2`)];
    GEN_REWRITE_TAC RAND_CONV
     [GSYM(REAL_RAT_REDUCE_CONV `(&1 / &2) pow 2`)]] THEN
  REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The pigeonhole principle for a good height: given real numbers y 1, ...,  *)
(* y n, some point of [a,a + 1] is at distance at least 1/(2 (n + 1)) from   *)
(* all of them. The n + 1 points a + (2 k + 1)/(2 (n + 1)), k <= n, are at   *)
(* distances at least 1/(n + 1) from one another, so no y i is at distance   *)
(* less than 1/(2 (n + 1)) from two of them.                                 *)
(* ------------------------------------------------------------------------- *)

let VK_PIGEONHOLE_GAP = prove
 (`!n (y:num->real) a.
         ?T. a <= T /\ T <= a + &1 /\
             !i. 1 <= i /\ i <= n ==> inv(&2 * (&n + &1)) <= abs(y i - T)`,
  REPEAT GEN_TAC THEN ABBREV_TAC `e = inv(&2 * (&n + &1))` THEN
  SUBGOAL_THEN `&0 < e` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN REWRITE_TAC[REAL_LT_INV_EQ] THEN
    MP_TAC(SPEC `n:num` REAL_POS) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?k. k <= n /\
        !i. 1 <= i /\ i <= n
            ==> e <= abs(y i - (a + (&2 * &k + &1) * e))`
  STRIP_ASSUME_TAC THENL
   [REFUTE_THEN(X_CHOOSE_TAC `i:num->num` o REWRITE_RULE
     [NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`; NOT_FORALL_THM;
      NOT_IMP; REAL_NOT_LE; RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    SUBGOAL_THEN
     `?k k'. k <= n /\ k' <= n /\ (i:num->num) k = i k' /\ ~(k = k')`
    STRIP_ASSUME_TAC THENL
     [REFUTE_THEN(ASSUME_TAC o REWRITE_RULE
       [NOT_EXISTS_THM;
        TAUT `~(a /\ b /\ c /\ ~d) <=> a /\ b /\ c ==> d`]) THEN
      MP_TAC(ISPECL [`IMAGE (i:num->num) (0..n)`; `1..n`] CARD_SUBSET) THEN
      MP_TAC(ISPECL [`i:num->num`; `0..n`] CARD_IMAGE_INJ) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[CARD_NUMSEG; SUBSET; FORALL_IN_IMAGE; IN_NUMSEG; LE_0] THEN
      ASM_SIMP_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `k:num` th) THEN MP_TAC(SPEC `k':num` th)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(b ==> ~d) ==> (a /\ b) ==> ~(c /\ d)`) THEN
    SUBGOAL_THEN `e <= abs((&k - &k') * e)` MP_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < e ==> abs e = e`] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      REWRITE_TAC[REAL_ARITH
       `&1 <= abs(x - y) <=> x + &1 <= y \/ y + &1 <= x`] THEN
      REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
      REAL_ARITH_TAC];
    EXISTS_TAC `a + (&2 * &k + &1) * e` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_LE_ADDR; REAL_LE_LADD] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MP_TAC(SPEC `k:num` REAL_POS) THEN REAL_ARITH_TAC;
      EXPAND_TAC "e" THEN REWRITE_TAC[GSYM real_div] THEN
      SUBGOAL_THEN `&0 < &2 * (&n + &1)`
       (fun th -> SIMP_TAC[REAL_LE_LDIV_EQ; th])
      THENL [MP_TAC(SPEC `n:num` REAL_POS) THEN REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `(k:num) <= n` THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
      REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* A good height in every interval [T0,T0 + 1]: a height T at distance at    *)
(* least 1/(2 (n + 1)) from the imaginary parts of the n zeros of the list   *)
(* of the local formula about 2 + i (T0 + 1/2). The segment from 9/20 + i T  *)
(* to 2 + i T lies in the disc of radius 33/20; there is no zero of Z on it, *)
(* each term of the sum over the zeros is at most 2 (n + 1) there, and       *)
(* n <= C log(T0 + 5/2). The lemma is the arithmetic of the last step, with  *)
(* m for n, L1 for log(T0 + 5/2) and l for log(T0 + 2).                      *)
(* ------------------------------------------------------------------------- *)

let VK_XI_LD_GOOD_HEIGHT =
  let lemma = prove
   (`!C m L1 l x v d.
          &0 < L1 /\ L1 <= &2 * l /\ &1 / &2 <= l /\ &0 <= m /\
          m <= C * L1 /\ x <= v + d /\ v <= m * &2 * (m + &1) /\ d <= C * L1
          ==> x <= (&8 * C pow 2 + &12 * C) * l pow 2`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= C` ASSUME_TAC THENL
     [ASM_MESON_TAC[REAL_LE_MUL_EQ; REAL_LE_TRANS]; ALL_TAC] THEN
    SUBGOAL_THEN `C * L1 <= C * &2 * l` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `m * &2 * (m + &1) <= (C * &2 * l) * &2 * (C * &2 * l + &1)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (C * l) * (&2 * l - &1)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC]) in
  prove
   (`?C. !T0. &0 <= T0
              ==> ?T. T0 <= T /\ T <= T0 + &1 /\
                      !u. &9 / &20 <= u /\ u <= &2
                          ==> ~(rh_zeta_continuation(Cx u + ii * Cx T) =
                                Cx(&0)) /\
                              norm(rh_primes_zeta_xi_ld(Cx u + ii * Cx T))
                              <= C * log(T0 + &2) pow 2`,
    X_CHOOSE_TAC `C:real` VK_XI_LOCAL THEN
    EXISTS_TAC `&8 * C pow 2 + &12 * C` THEN
    X_GEN_TAC `T0:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `T0 + &1 / &2`) THEN
    ASM_SIMP_TAC[REAL_ARITH
     `&0 <= T0 ==> abs(T0 + &1 / &2) + &2 = T0 + &5 / &2`] THEN
    INTRO_TAC "@n rho. r1 r2 r3 r4 r5" THEN
    X_CHOOSE_THEN `T1:real` STRIP_ASSUME_TAC
     (ISPECL [`n:num`; `\i. Im((rho:num->complex) i)`; `T0:real`]
       VK_PIGEONHOLE_GAP) THEN
    EXISTS_TAC `T1:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:real` THEN STRIP_TAC THEN
    ABBREV_TAC `s = Cx u + ii * Cx T1` THEN
    SUBGOAL_THEN `Re s = u /\ Im s = T1` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN
      REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `norm(s - (Cx(&2) + ii * Cx(T0 + &1 / &2))) <= &33 / &20`
    ASSUME_TAC THENL
     [MATCH_MP_TAC VK_XI_WINDOW_DISC THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < inv(&2 * (&n + &1))` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_LT_INV_EQ] THEN MP_TAC(SPEC `n:num` REAL_POS) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= n
          ==> inv(&2 * (&n + &1)) <= norm(s - (rho:num->complex) i)`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(SPEC `s - (rho:num->complex) i` COMPLEX_NORM_GE_RE_IM) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
      ASM_REWRITE_TAC[IM_SUB] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[COMPLEX_SUB_REFL; COMPLEX_NORM_0]; DISCH_TAC] THEN
    MATCH_MP_TAC lemma THEN
    MAP_EVERY EXISTS_TAC
     [`&n`; `log(T0 + &5 / &2)`;
      `norm(vsum(1..n) (\i. inv(s - (rho:num->complex) i)))`;
      `norm(rh_primes_zeta_xi_ld s -
            vsum(1..n) (\i. inv(s - (rho:num->complex) i)))`] THEN
    ASM_SIMP_TAC[REAL_POS; NORM_TRIANGLE_SUB] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS_LT THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[GSYM LOG_POW; REAL_ARITH `&0 <= T0 ==> &0 < T0 + &2`] THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      MP_TAC(SPEC `T0:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`&2`; `T0 + &2`] LOG_MONO_LE_IMP) THEN
      MP_TAC LOG_2_BOUNDS THEN ASM_REAL_ARITH_TAC;
      MP_TAC(ISPECL
       [`1..n`; `\i. inv(s - (rho:num->complex) i)`; `&2 * (&n + &1)`]
       VSUM_NORM_BOUND) THEN
      REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG_1; IN_NUMSEG] THEN
      DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_INV] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The zeros of Z in a window of height one, with their orders: they are in  *)
(* the list of the local formula about 2 + i t0, each as often as its order, *)
(* so the orders add up to at most the length of the list.                   *)
(* ------------------------------------------------------------------------- *)

let VK_XI_ZEROS_WINDOW = prove
 (`?C. !t0. FINITE {z | rh_zeta_continuation z = Cx(&0) /\
                        &9 / &20 <= Re z /\ abs(Im z - t0) <= &1 / &2} /\
            sum {z | rh_zeta_continuation z = Cx(&0) /\
                     &9 / &20 <= Re z /\ abs(Im z - t0) <= &1 / &2}
                (\z. &(rh_primes_zeta_order z))
            <= C * log(abs t0 + &2)`,
  X_CHOOSE_TAC `C:real` VK_XI_LOCAL THEN EXISTS_TAC `C:real` THEN
  X_GEN_TAC `t0:real` THEN FIRST_X_ASSUM(MP_TAC o SPEC `t0:real`) THEN
  INTRO_TAC "@n rho. r1 r2 r3 r4 r5" THEN
  ABBREV_TAC
   `W = {z | rh_zeta_continuation z = Cx(&0) /\
             &9 / &20 <= Re z /\ abs(Im z - t0) <= &1 / &2}` THEN
  SUBGOAL_THEN
   `!z. z IN W
        ==> norm(z - (Cx(&2) + ii * Cx t0)) <= &33 / &20 /\
            rh_zeta_continuation z = Cx(&0)`
  ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC VK_XI_WINDOW_DISC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `z:complex` RH_PRIMES_ZETA_XI_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `W SUBSET IMAGE (rho:num->complex) (1..n)` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_IMAGE; IN_NUMSEG] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(IMAGE (rho:num->complex) (1..n))` ASSUME_TAC THENL
   [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&n` THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (IMAGE (rho:num->complex) (1..n))
        (\z. &(CARD {i | 1 <= i /\ i <= n /\ rho i = z}))` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `sum W (\z. &(CARD {i | 1 <= i /\ i <= n /\
                             (rho:num->complex) i = z}))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN ASM_REWRITE_TAC[REAL_POS]];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    MP_TAC(ISPECL [`rho:num->complex`; `\i:num. &1`; `1..n`]
      SUM_IMAGE_GEN) THEN
    REWRITE_TAC[FINITE_NUMSEG; SUM_CONST_NUMSEG; ADD_SUB; REAL_MUL_RID] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SIMP_TAC[SUM_CONST; FINITE_RESTRICT; FINITE_NUMSEG; REAL_MUL_RID] THEN
    REWRITE_TAC[IN_NUMSEG; CONJ_ASSOC]]);;

prioritize_real();;
prioritize_num();;
