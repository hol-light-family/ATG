(* ========================================================================= *)
(* The zeta function to the right of the critical line: for every e > 0,     *)
(* zeta(s) and 1 / zeta(s) are O(|t|^e) in each half-plane Re s >= 1/2 + d.  *)
(*                                                                           *)
(*   RH_ZETA_HALFPLANE_BOUND                                                 *)
(*     |- !e d. &0 < e /\ &0 < d                                             *)
(*              ==> ?C. !s. &1 / &2 + d <= Re s /\ &1 <= abs(Im s)           *)
(*                          ==> norm(riemann_zeta s)                         *)
(*                              <= C * abs(Im s) rpow e                      *)
(*   RH_INV_ZETA_HALFPLANE_BOUND                                             *)
(*     |- !e d. &0 < e /\ &0 < d                                             *)
(*              ==> ?C. !s. &1 / &2 + d <= Re s /\ &1 <= abs(Im s)           *)
(*                          ==> norm(inv(riemann_zeta s))                    *)
(*                              <= C * abs(Im s) rpow e                      *)
(*                                                                           *)
(* In the usual notation, with s = sigma + i t: for all e > 0 and d > 0      *)
(* there is a constant C such that                                           *)
(*   |zeta(s)| <= C |t|^e   and   1 / |zeta(s)| <= C |t|^e                   *)
(* for sigma >= 1/2 + d and |t| >= 1. J. E. Littlewood proved in 1912 that   *)
(* the Riemann hypothesis implies these bounds ("Quelques consequences de    *)
(* l'hypothese que la fonction zeta(s) de Riemann n'a pas de zeros dans le   *)
(* demi-plan R(s) > 1/2", Comptes Rendus de l'Academie des Sciences 154,     *)
(* 263-266); see E. C. Titchmarsh, The theory of the Riemann zeta-function,  *)
(* chapter XIV, section 14.2. The Riemann hypothesis is a theorem of this    *)
(* repository (RH_MAIN_RIEMANN_HYPOTHESIS, RH/riemann_hypothesis.ml), so     *)
(* they are stated without a hypothesis. In the statements:                  *)
(*                                                                           *)
(* - riemann_zeta is the zeta function of Multivariate/zeta.ml of HOL Light, *)
(*   a function on the whole plane. The condition |t| >= 1 keeps s away      *)
(*   from the pole at 1, as t >= t0 does in the textbooks. In the            *)
(*   half-plane Re s > 1/2 the zeta function has no zero, so that            *)
(*   inv(riemann_zeta s) is 1 / zeta(s) there.                               *)
(* - norm is the absolute value of a complex number, rpow the power with a   *)
(*   real exponent, and abs(Im s) rpow e is |t|^e.                           *)
(* - The bounds are uniform in the whole half-plane sigma >= 1/2 + d: there  *)
(*   is no upper bound for sigma. (For sigma >= 2 both functions are         *)
(*   bounded.)                                                               *)
(*                                                                           *)
(* The route is that of Titchmarsh, section 14.2: the theorem of Borel and   *)
(* Caratheodory and Hadamard's three circles theorem, for a logarithm. The   *)
(* argument is made once, for a function g on the half-plane Re s > 1/2,     *)
(* a real number K >= 1 and a natural number m such that                     *)
(* - g is holomorphic and has no zero in the half-plane Re s > 1/2,          *)
(* - |g(s)| <= K (|s| + 1)^m there, and                                      *)
(* - 1/8 <= |g(s)| <= 7/4 for Re s >= 2.                                     *)
(* The half-plane is convex, so there is a holomorphic function h on it      *)
(* with g = exp h (ZH_LOG, by CONTRACTIBLE_IMP_HOLOMORPHIC_LOG). No branch   *)
(* of the logarithm has to be fixed, since only differences of values of h   *)
(* occur, and small t are not a special case. The main lemma holds for all   *)
(* real t, and its constant depends on e and d only, not on g, K or m:       *)
(*                                                                           *)
(*   ZH_HALFPLANE_BOUND                                                      *)
(*     |- !e d. &0 < e /\ &0 < d                                             *)
(*              ==> ?C. !m K g.                                              *)
(*                        g holomorphic_on {s | Re s > &1 / &2} /\           *)
(*                        &1 <= K /\                                         *)
(*                        (!s. &1 / &2 < Re s                                *)
(*                             ==> ~(g s = Cx(&0)) /\                        *)
(*                                 norm(g s)                                 *)
(*                                 <= K * (norm s + &1) pow m) /\            *)
(*                        (!s. &2 <= Re s                                    *)
(*                             ==> &1 / &8 <= norm(g s) /\                   *)
(*                                 norm(g s) <= &7 / &4)                     *)
(*                        ==> !s. &1 / &2 + d <= Re s                        *)
(*                                ==> norm(g s)                              *)
(*                                    <= C * (K * (abs(Im s) + &2)) rpow     *)
(*                                           (e * (&m + &1)) /\              *)
(*                                    norm(inv(g s))                         *)
(*                                    <= C * (K * (abs(Im s) + &2)) rpow     *)
(*                                           (e * (&m + &1))                 *)
(*                                                                           *)
(* For the zeta function the main lemma is applied to                        *)
(*   W(s) = Z(s) / s,   where Z(s) = (s - 1) zeta(s)                         *)
(* is the entire function rh_zeta_continuation of RH/rh_rational.ml: zeta    *)
(* has a pole at 1, and Z is not bounded for Re s >= 2. W is holomorphic in  *)
(* the half-plane Re s > 0, and:                                             *)
(* - W has no zero in the half-plane Re s > 1/2. This is the Riemann         *)
(*   hypothesis (ZH_XI_NONZERO, from VK_XI_ZERO_HALF of                      *)
(*   Extras/von_koch_zeta.ml), and the one place where it is used.           *)
(* - |W(s)| <= 2 + 11 |s - 1| for Re s >= 1/2 (ZH_XI_OVER_S_GROWTH, from     *)
(*   VK_XI_GROWTH of Extras/von_koch_zeta.ml), which is at most              *)
(*   13 (|s| + 1).                                                           *)
(* - 1/8 <= |W(s)| <= 7/4 for Re s >= 2 (ZH_XI_OVER_S_RIGHT): there          *)
(*   |zeta(s) - 1| <= 3/4, by GENZETA_BOUND with n = 2, and                  *)
(*   1/2 <= |s - 1| / |s| <= 1.                                              *)
(* So W is a case of the main lemma, with m = 1 and K = 13 (and e / 2 in     *)
(* the place of e):                                                          *)
(*                                                                           *)
(*   ZH_XI_OVER_S_BOUND                                                      *)
(*     |- !e d. &0 < e /\ &0 < d                                             *)
(*              ==> ?C. !s. &1 / &2 + d <= Re s                              *)
(*                          ==> norm(rh_zeta_continuation s / s)             *)
(*                              <= C * (abs(Im s) + &2) rpow e /\            *)
(*                              norm(s / rh_zeta_continuation s)             *)
(*                              <= C * (abs(Im s) + &2) rpow e               *)
(*                                                                           *)
(* The argument. Let 0 < d <= 1, t real, c = 3 + i t, A = |t| + 2 and        *)
(* L = (m + 1) log(K A), so that L >= log 2 >= 1/2.                          *)
(* (a) The disc |z - c| < 5/2 - d/4 lies in the half-plane                   *)
(*     Re s > 1/2 + d/4. On it |z| + 1 < A + 9/2 <= 4 A, so that             *)
(*     |g(z)| <= K (4 A)^m <= (K A)^(3 m + 3) / 8, as 8 K and 4 A are at     *)
(*     most (K A)^3, and |g(c)| >= 1/8: the real part of h(z) - h(c), which  *)
(*     is log(|g(z)| / |g(c)|), is at most 3 L. By the theorem of Borel and  *)
(*     Caratheodory (BOREL_CARATHEODORY_AT, ZH_LOG_DISC),                    *)
(*       |h(z) - h(c)| <= 2 (3 L) (5/2 - d/2) / (d/4) <= 60 L / d            *)
(*     on the circle |z - c| = 5/2 - d/2. This is the one place where K      *)
(*     and m enter.                                                          *)
(* (b) The disc |z - c| < 1 lies in the half-plane Re s > 2. On it           *)
(*     |g(z)| <= 7/4 <= exp(3) / 8, so that the real part of h(z) - h(c) is  *)
(*     at most 3, and                                                        *)
(*       |h(z) - h(c)| <= 2 3 (1/2) / (1 - 1/2) = 6                          *)
(*     on the circle |z - c| = 1/2.                                          *)
(* (c) Hadamard's three circles theorem (HADAMARD_THREE_CIRCLE_AT) for the   *)
(*     function h(z) - h(c) and the circles about c of the radii 1/2, r and  *)
(*     5/2 - d/2: if r = (1/2)^u (5/2 - d/2)^v with u, v >= 0 and            *)
(*     u + v = 1, then |h(z) - h(c)| <= 6^u (60 L / d)^v on the circle       *)
(*     |z - c| = r. A point s = sigma + i t with 1/2 + d <= sigma <= 5/2 is  *)
(*     at the distance r = 3 - sigma from c, and 1/2 <= r <= 5/2 - d; for    *)
(*     this radius v = log(2 r) / log(5 - d) (ZH_RPOW_INTERP), which is at   *)
(*     most th = log(5 - 2 d) / log(5 - d) < 1. As 60 L / d >= 1,            *)
(*       |h(s) - h(c)| <= 6 (60 L / d)^th       (ZH_LOG_THREE_CIRCLES).      *)
(* (d) For b >= 0, 0 <= th < 1 and e > 0 there is C0 such that               *)
(*     b y^th <= e y + C0 for all y >= 0 (ZH_SUBLINEAR). Hence               *)
(*     |h(s) - h(c)| <= e L + C0, where C0 depends on e and d only, and as   *)
(*     |g| = exp(Re h) and exp(e L) = (K A)^(e (m + 1)),                     *)
(*       |g(s)| <= |g(c)| exp(e L + C0) <= (7/4) exp(C0) (K A)^(e (m + 1)),  *)
(*       1 / |g(s)| <= exp(e L + C0) / |g(c)| <= 8 exp(C0) (K A)^(e (m + 1)) *)
(*     (ZH_CEXP_NEAR). For sigma > 5/2 the bounds 7/4 and 8 hold anyway,     *)
(*     and d > 1 is the case d = 1. This is ZH_HALFPLANE_BOUND, with         *)
(*     C = 8 exp(C0).                                                        *)
(* (e) For |t| >= 1: zeta(s) = W(s) s / (s - 1) and                          *)
(*     1 / zeta(s) = (s / Z(s)) (s - 1) / s, where |s / (s - 1)| <= 2 and    *)
(*     |(s - 1) / s| <= 2, and |t| + 2 <= 3 |t|. So both functions are at    *)
(*     most 2 C 3^e |t|^e (ZH_ZETA_HALFPLANE), with the constant C of        *)
(*     ZH_XI_OVER_S_BOUND.                                                   *)
(*                                                                           *)
(* The three circles are fixed, and the exponent th < 1 that they give is    *)
(* all that the two bounds need. Theorem 14.2 of Titchmarsh has the          *)
(* exponent 2 - 2 sigma + e for log zeta(s), from circles whose centre       *)
(* goes to infinity; it is not proved here.                                  *)
(*                                                                           *)
(* Extras/lindelof_hypothesis.ml builds on the first theorem, on ZH_LOG and  *)
(* on the main lemma, and Extras/mertens_function.ml on ZH_XI_OVER_S_BOUND   *)
(* and on ZH_XI_NONZERO. The main lemma is stated for a function g so that   *)
(* it serves other functions than W: the L-function of a non-principal       *)
(* Dirichlet character modulo q is a case with m = 2 and K = 11 q, with a    *)
(* constant C that does not depend on q (Extras/lindelof_lfunctions.ml).     *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   ZH_XI_NONZERO             Z has no zero in the half-plane Re s > 1/2    *)
(*   ZH_XI_OVER_S_RIGHT        1/8 <= |W(s)| <= 7/4 for Re s >= 2            *)
(*   ZH_XI_OVER_S_GROWTH       |W(s)| <= 2 + 11 |s - 1| for Re s >= 1/2      *)
(*   ZH_LOG                    a holomorphic logarithm on the half-plane     *)
(*                             Re s > 1/2, for a function without zero       *)
(*   BOREL_CARATHEODORY_AT     the theorem of Borel and Caratheodory about   *)
(*                             a point c                                     *)
(*   HADAMARD_THREE_CIRCLE_AT  the three circles theorem about a point c     *)
(*   ZH_RPOW_INTERP            the weights u, v for a radius between the     *)
(*                             inner and the outer circle                    *)
(*   ZH_LOG_DISC               Borel and Caratheodory for the logarithm of g *)
(*   ZH_LOG_THREE_CIRCLES      (a), (b), (c): the bound for h(s) - h(c)      *)
(*   ZH_SUBLINEAR              b y^th <= e y + C for th < 1                  *)
(*   ZH_CEXP_NEAR              the exponentials of two near points           *)
(*   ZH_HALFPLANE_BOUND        the main lemma: g and 1 / g are               *)
(*                             O((K (|t| + 2))^(e (m + 1))) for              *)
(*                             Re s >= 1/2 + d                               *)
(*   ZH_XI_OVER_S_BOUND        the case of W: W and 1 / W are                *)
(*                             O((|t| + 2)^e) for Re s >= 1/2 + d            *)
(*   ZH_ZETA_HALFPLANE         the two theorems with one constant            *)
(*                                                                           *)
(* Needs: Extras/von_koch_zeta.ml (VK_XI_ZERO_HALF, VK_XI_GROWTH) and        *)
(* Extras/von_koch_disc.ml (BOREL_CARATHEODORY). Of the repository it uses   *)
(* rh_zeta_continuation (RH/rh_rational.ml) with                             *)
(* RH_PRIMES_ZETA_XI_HOLOMORPHIC and RH_PRIMES_ZETA_XI_EQ                    *)
(* (RH/rh_primes_zeta.ml); the Riemann hypothesis enters through             *)
(* VK_XI_ZERO_HALF only. Of HOL Light it uses GENZETA_BOUND (100/pnt.ml),    *)
(* LOG_2_BOUNDS (Examples/mangoldt.ml), HADAMARD_THREE_CIRCLE_EXPLICIT       *)
(* (Multivariate/cauchy.ml), CONTRACTIBLE_IMP_HOLOMORPHIC_LOG                *)
(* (Multivariate/moretop.ml), CONVEX_IMP_CONTRACTIBLE                        *)
(* (Multivariate/paths.ml), the holomorphic functions of                     *)
(* Multivariate/canal.ml, the complex numbers of                             *)
(* Multivariate/complex_algebra.ml, and the exponential, the logarithm and   *)
(* the real powers of Multivariate/transcendentals.ml. All these files of    *)
(* HOL Light are read by the load of RH/riemann_hypothesis.ml.               *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/riemann_hypothesis.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "100/pnt.ml";;
needs "RH/rh_rational.ml";;
needs "RH/rh_primes_zeta.ml";;
needs "Extras/von_koch_disc.ml";;
needs "Extras/von_koch_zeta.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The Riemann hypothesis in the form in which it is used here: Z has no     *)
(* zero in the half-plane Re s > 1/2 (from VK_XI_ZERO_HALF of                *)
(* Extras/von_koch_zeta.ml).                                                 *)
(* ------------------------------------------------------------------------- *)

let ZH_XI_NONZERO = prove
 (`!s. &1 / &2 < Re s ==> ~(rh_zeta_continuation s = Cx(&0))`,
  SMT_TAC[VK_XI_ZERO_HALF]);;

(* ------------------------------------------------------------------------- *)
(* W is bounded above and below in the half-plane Re s >= 2. There           *)
(* Z(s) = (s - 1) zeta(s), |s - 1| <= |s| <= 2 |s - 1|, and by               *)
(* GENZETA_BOUND for n = 2                                                   *)
(*   |zeta(s) - 1| <= (1/2 + 1 / (Re s - 1)) exp((1 - Re s) log 2) <= 3/4.   *)
(* ------------------------------------------------------------------------- *)

let ZH_XI_OVER_S_RIGHT = prove
 (`!s. &2 <= Re s
       ==> &1 / &8 <= norm(rh_zeta_continuation s / s) /\
           norm(rh_zeta_continuation s / s) <= &7 / &4`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(s = Cx(&1))` ASSUME_TAC THENL
   [ASM_SMT_TAC[RE_CX]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PRIMES_ZETA_XI_EQ; COMPLEX_NORM_MUL; COMPLEX_NORM_DIV] THEN
  SUBGOAL_THEN
   `norm(s - Cx(&1)) <= norm s /\ norm s <= &2 * norm(s - Cx(&1)) /\
    &0 < norm s`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NORM_LE; GSYM NORM_POW_2; COMPLEX_SQNORM] THEN
    MP_TAC(SPEC `s:complex` COMPLEX_NORM_GE_RE_IM) THEN
    MP_TAC(SPEC `s - Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
    MP_TAC(ISPECL [`s - Cx(&1)`; `Cx(&1)`] NORM_TRIANGLE) THEN
    REWRITE_TAC[COMPLEX_RING `s - Cx(&1) + Cx(&1) = s`; COMPLEX_NORM_CX;
                RE_SUB; IM_SUB; RE_CX; IM_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(riemann_zeta s - Cx(&1)) <= &3 / &4` MP_TAC THENL
   [MP_TAC(SPECL [`2`; `s:complex`] GENZETA_BOUND) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[VSUM_SING_NUMSEG; CPOW_1; COMPLEX_DIV_1] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    TRANS_TAC REAL_LE_TRANS `(&1 / &2 + &1) * inv(&2)` THEN
    CONJ_TAC THENL [ALL_TAC; CONV_TAC REAL_RAT_REDUCE_CONV] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    ASM_SIMP_TAC[REAL_LE_LADD; REAL_LE_LDIV_EQ; REAL_LE_ADD; REAL_LE_DIV;
                 REAL_POS; REAL_ARITH `&2 <= x ==> &0 < x - &1`;
                 REAL_ARITH `&2 <= x ==> &0 <= x - &1`] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `inv(&2) = exp(--log(&2))` SUBST1_TAC THENL
     [SIMP_TAC[REAL_EXP_NEG; EXP_LOG; REAL_ARITH `&0 < &2`]; ALL_TAC] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= (x - &2) * l ==> (&1 - x) * l <= --l`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN MP_TAC LOG_2_BOUNDS THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (NORM_ARITH
   `norm(z - w:complex) <= e
    ==> norm w - e <= norm z /\ norm z <= norm w + e`)) THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ] THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `norm(s - Cx(&1)) * &1 / &4`;
    TRANS_TAC REAL_LE_TRANS `norm(s - Cx(&1)) * &7 / &4`] THEN
  ASM_SIMP_TAC[REAL_LE_LMUL; NORM_POS_LE] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The growth of W in the half-plane Re s >= 1/2: there |s| >= 1/2, and      *)
(* |Z(s)| <= 1 + 11 |s| |s - 1| by VK_XI_GROWTH of Extras/von_koch_zeta.ml.  *)
(* ------------------------------------------------------------------------- *)

let ZH_XI_OVER_S_GROWTH = prove
 (`!s. &1 / &2 <= Re s
       ==> norm(rh_zeta_continuation s / s) <= &2 + &11 * norm(s - Cx(&1))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `s:complex` VK_XI_GROWTH) THEN
  SUBGOAL_THEN `&1 / &2 <= norm(s:complex)` ASSUME_TAC THENL
   [MP_TAC(SPEC `s:complex` COMPLEX_NORM_GE_RE_IM) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_NORM_DIV; REAL_LE_LDIV_EQ;
               REAL_ARITH `&1 / &2 <= x ==> &0 < x`] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A holomorphic logarithm on the half-plane Re s > 1/2, for a function g    *)
(* that is holomorphic and has no zero there: the half-plane is convex       *)
(* (CONTRACTIBLE_IMP_HOLOMORPHIC_LOG).                                       *)
(* ------------------------------------------------------------------------- *)

let ZH_LOG = prove
 (`!g. g holomorphic_on {s | Re s > &1 / &2} /\
       (!s. &1 / &2 < Re s ==> ~(g s = Cx(&0)))
       ==> ?h. h holomorphic_on {s | Re s > &1 / &2} /\
               !s. Re s > &1 / &2 ==> g s = cexp(h s)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `{s:complex | Re s > &1 / &2}`
    CONTRACTIBLE_IMP_HOLOMORPHIC_LOG) THEN
  SIMP_TAC[CONVEX_IMP_CONTRACTIBLE; CONVEX_HALFSPACE_RE_GT] THEN
  DISCH_THEN(MP_TAC o SPEC `g:complex->complex`) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; real_gt]);;

(* ------------------------------------------------------------------------- *)
(* The theorem of Borel and Caratheodory about a point c, for h(z) - h(c):   *)
(* if h is holomorphic on the disc |z - c| < R and Re(h(w) - h(c)) <= A for  *)
(* all w in the disc, then                                                   *)
(*   |h(z) - h(c)| <= 2 A |z - c| / (R - |z - c|).                           *)
(* This is BOREL_CARATHEODORY of Extras/von_koch_disc.ml for the function    *)
(* w |-> h(c + w) - h(c).                                                    *)
(* ------------------------------------------------------------------------- *)

let BOREL_CARATHEODORY_AT = prove
 (`!h c R A z.
        &0 < R /\ h holomorphic_on ball(c,R) /\
        (!w. w IN ball(c,R) ==> Re(h w - h c) <= A) /\
        norm(z - c) < R
        ==> norm(h z - h c) <= &2 * A * norm(z - c) / (R - norm(z - c))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\w:complex. (h:complex->complex)(c + w) - h c`; `R:real`;
                 `A:real`; `z - c:complex`] BOREL_CARATHEODORY) THEN
  REWRITE_TAC[COMPLEX_ADD_RID; COMPLEX_SUB_REFL;
              COMPLEX_RING `c + z - c:complex = z`] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!w. w IN ball(Cx(&0),R) ==> c + w IN ball(c:complex,R)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_BALL; GSYM COMPLEX_VEC_0] THEN CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    ONCE_REWRITE_TAC[GSYM o_DEF] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN
    EXISTS_TAC `ball(c:complex,R)` THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_CONST;
                 HOLOMORPHIC_ON_ID];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Hadamard's three circles theorem about a point c, for a function that is  *)
(* holomorphic on a disc |z - c| < R beyond the outer circle: if |f| <= ma   *)
(* on the circle |z - c| = a and |f| <= mb on the circle |z - c| = b, then   *)
(* |f| <= ma^u mb^v on the circle |z - c| = a^u b^v, for u, v >= 0 with      *)
(* u + v = 1. This is HADAMARD_THREE_CIRCLE_EXPLICIT of                      *)
(* Multivariate/cauchy.ml for the function w |-> f(c + w).                   *)
(* ------------------------------------------------------------------------- *)

let HADAMARD_THREE_CIRCLE_AT = prove
 (`!f c a b u v ma mb R.
        &0 < a /\ a <= b /\ b < R /\ f holomorphic_on ball(c,R) /\
        (!z. norm(z - c) = a ==> norm(f z) <= ma) /\
        (!z. norm(z - c) = b ==> norm(f z) <= mb) /\
        &0 <= u /\ &0 <= v /\ u + v = &1
        ==> !z. norm(z - c) = a rpow u * b rpow v
                ==> norm(f z) <= ma rpow u * mb rpow v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\w:complex. (f:complex->complex)(c + w)`; `a:real`;
                 `b:real`; `u:real`; `v:real`; `ma:real`; `mb:real`]
        HADAMARD_THREE_CIRCLE_EXPLICIT) THEN
  ASM_REWRITE_TAC[COMPLEX_RING `(c + z) - c:complex = z`] THEN
  SUBGOAL_THEN
   `(\w:complex. (f:complex->complex)(c + w)) holomorphic_on ball(Cx(&0),R)`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM o_DEF] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN
    EXISTS_TAC `ball(c:complex,R)` THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_CONST;
                 HOLOMORPHIC_ON_ID] THEN
    REWRITE_TAC[IN_BALL; GSYM COMPLEX_VEC_0] THEN CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
       (REWRITE_RULE[IMP_CONJ] HOLOMORPHIC_ON_SUBSET));
      CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
        EXISTS_TAC `ball(Cx(&0),R)` THEN
        ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON];
        ASM_MESON_TAC[COMPLEX_RING `(c + z) - c:complex = z`]]] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_BALL; dist; COMPLEX_SUB_LZERO;
                NORM_NEG] THEN
    ASM_REAL_ARITH_TAC;
    DISCH_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z - c:complex`) THEN
    ASM_REWRITE_TAC[COMPLEX_RING `c + z - c:complex = z`]]);;

(* ------------------------------------------------------------------------- *)
(* The weights of the three circles theorem for a radius r between a and b:  *)
(* r = a^u b^v with u = 1 - v and v = log(r / a) / log(b / a).               *)
(* ------------------------------------------------------------------------- *)

let ZH_RPOW_INTERP = prove
 (`!a b r. &0 < a /\ a < b /\ a <= r /\ r <= b
           ==> ?u v. &0 <= u /\ &0 <= v /\ u + v = &1 /\
                     a rpow u * b rpow v = r /\
                     v = log(r / a) / log(b / a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < b /\ &0 < r` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < log b - log a /\ &0 <= log r - log a /\ log r <= log b`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`a:real`; `b:real`] LOG_MONO_LT_IMP) THEN
    MP_TAC(SPECL [`a:real`; `r:real`] LOG_MONO_LE_IMP) THEN
    MP_TAC(SPECL [`r:real`; `b:real`] LOG_MONO_LE_IMP) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`&1 - log(r / a) / log(b / a)`; `log(r / a) / log(b / a)`] THEN
  ASM_SIMP_TAC[LOG_DIV; rpow; GSYM REAL_EXP_ADD] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_SUB_LE; REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC;
    SUBGOAL_THEN `r = exp(log r)`
     (fun eq -> GEN_REWRITE_TAC RAND_CONV [eq])
    THENL [ASM_SIMP_TAC[EXP_LOG]; AP_TERM_TAC] THEN
    UNDISCH_TAC `&0 < log b - log a` THEN CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The theorem of Borel and Caratheodory for a logarithm h of a function g   *)
(* with |g(s)| >= 1/8 for Re s >= 2, on a disc of radius R <= 5/2 about a    *)
(* point c with Re c >= 3. The disc lies in the half-plane Re s > 1/2,       *)
(* |g(c)| >= 1/8, and exp(Re(h(w) - h(c))) is |g(w)| / |g(c)|: so if         *)
(* |g| <= exp(a) / 8 on the disc, then Re(h(w) - h(c)) <= a there.           *)
(* ------------------------------------------------------------------------- *)

let ZH_LOG_DISC = prove
 (`!g h. h holomorphic_on {s | Re s > &1 / &2} /\
         (!s. Re s > &1 / &2 ==> g s = cexp(h s)) /\
         (!s. &2 <= Re s ==> &1 / &8 <= norm(g s))
         ==> !c R a z.
               &3 <= Re c /\ &0 < R /\ R <= &5 / &2 /\
               (!w. w IN ball(c,R) ==> norm(g w) <= exp a * &1 / &8) /\
               norm(z - c) < R
               ==> norm(h z - h c)
                   <= &2 * a * norm(z - c) / (R - norm(z - c))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[real_gt] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!w. w IN ball(c:complex,R) ==> &1 / &2 < Re w` ASSUME_TAC
  THENL
   [GEN_TAC THEN REWRITE_TAC[IN_BALL; dist] THEN
    MP_TAC(SPEC `c - w:complex` COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[RE_SUB] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC BOREL_CARATHEODORY_AT THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] HOLOMORPHIC_ON_SUBSET)) THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `norm(g(w:complex):complex) = exp(Re(h w)) /\
    norm(g(c:complex):complex) = exp(Re(h c))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NORM_CEXP; REAL_ARITH `&3 <= x ==> &1 / &2 < x`];
    ALL_TAC] THEN
  REWRITE_TAC[RE_SUB] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= a + y ==> x - y <= a`) THEN
  ONCE_REWRITE_TAC[GSYM REAL_EXP_MONO_LE] THEN REWRITE_TAC[REAL_EXP_ADD] THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
  TRANS_TAC REAL_LE_TRANS `exp a * &1 / &8` THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The three circles for a logarithm h of a function g with                  *)
(* |g(s)| <= K (|s| + 1)^m for Re s > 1/2, where K >= 1, and with            *)
(* 1/8 <= |g(s)| <= 7/4 for Re s >= 2. Let c = 3 + i t, A = |t| + 2 and      *)
(* L = (m + 1) log(K A) >= 1/2, for t = Im s.                                *)
(* - On the disc of radius 5/2 - d/4 about c, |w| + 1 <= A + 9/2 <= 4 A.     *)
(*   As (K - 1) (A - 2) >= 0, the number x = K A is at least 2 K and at      *)
(*   least A, and x^3 >= 4 x as x >= 2: so 8 K <= x^3 and 4 A <= x^3, and    *)
(*   |g(w)| <= K (4 A)^m <= x^(3 m + 3) / 8 = exp(3 L) / 8. Hence            *)
(*   |h(z) - h(c)| <= 60 L / d on the circle of radius 5/2 - d/2.            *)
(* - On the disc of radius 1 about c, |g(w)| <= 7/4 <= exp(3) / 8, so that   *)
(*   |h(z) - h(c)| <= 6 on the circle of radius 1/2. (exp(3) is at least     *)
(*   (1 + 1/4)^12 > 14.)                                                     *)
(* - The point s is at the distance 3 - Re s from c, which is                *)
(*   (1/2)^u (5/2 - d/2)^v with u <= 1 and                                   *)
(*   v = log(2 (3 - Re s)) / log(5 - d) <= log(5 - 2 d) / log(5 - d).        *)
(* - The three circles theorem bounds h(s) - h(c) by 6^u (60 L / d)^v,       *)
(*   where 6^u <= 6 and, as 60 L / d >= 1, the second power is at most       *)
(*   the power with the larger exponent.                                     *)
(* The constant K and the exponent m enter through L and nowhere else.       *)
(* ------------------------------------------------------------------------- *)

let ZH_LOG_THREE_CIRCLES = prove
 (`!m K g h.
        &1 <= K /\ h holomorphic_on {s | Re s > &1 / &2} /\
        (!s. Re s > &1 / &2 ==> g s = cexp(h s)) /\
        (!s. &1 / &2 < Re s ==> norm(g s) <= K * (norm s + &1) pow m) /\
        (!s. &2 <= Re s ==> &1 / &8 <= norm(g s) /\ norm(g s) <= &7 / &4)
        ==> !d s. &0 < d /\ d <= &1 /\ &1 / &2 + d <= Re s /\ Re s <= &5 / &2
                  ==> norm(h s - h(Cx(&3) + ii * Cx(Im s)))
                      <= &6 * (&60 / d * (&m + &1) *
                               log(K * (abs(Im s) + &2))) rpow
                              (log(&5 - &2 * d) / log(&5 - d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`g:complex->complex`; `h:complex->complex`] ZH_LOG_DISC) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `c = Cx(&3) + ii * Cx(Im s)` THEN
  ABBREV_TAC `A = abs(Im s) + &2` THEN
  ABBREV_TAC `l = (&m + &1) * log(K * A)` THEN
  SUBGOAL_THEN `Re c = &3 /\ Im c = Im s` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 <= A /\ &1 / &2 <= l /\ &8 * K * (&4 * A) pow m <= exp(&3 * l)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b /\ c) ==> a /\ b /\ c`) THEN
    CONJ_TAC THENL [EXPAND_TAC "A" THEN REAL_ARITH_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `&0 <= (K - &1) * (A - &2)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&2 <= K * A` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (K * A) * (K * A - &2) * (K * A + &2)` ASSUME_TAC
    THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    EXPAND_TAC "l" THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`&m`; `log(K * A)`] REAL_LE_MUL) THEN
      MP_TAC(SPECL [`&2`; `K * A`] LOG_MONO_LE_IMP) THEN
      MP_TAC LOG_2_BOUNDS THEN REWRITE_TAC[REAL_POS] THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_OF_NUM_ADD;
                  REAL_ARITH `&3 * a * y = a * &3 * y`] THEN
      ASM_SIMP_TAC[REAL_EXP_N; EXP_LOG; REAL_ARITH `&2 <= x ==> &0 < x`] THEN
      REWRITE_TAC[GSYM ADD1; real_pow; REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
       [ALL_TAC; ALL_TAC; MATCH_MP_TAC REAL_POW_LE;
        MATCH_MP_TAC REAL_POW_LE2] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. norm(z - c) = &5 / &2 - d / &2 ==> norm(h z - h c) <= &60 / d * l`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`c:complex`; `&5 / &2 - d / &4`; `&3 * l`; `z:complex`]) THEN
    ANTS_TAC THEN ASM_REWRITE_TAC[] THENL
     [REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
      X_GEN_TAC `w:complex` THEN REWRITE_TAC[IN_BALL; dist] THEN DISCH_TAC THEN
      SUBGOAL_THEN `&1 / &2 < Re w /\ norm(w:complex) + &1 <= &4 * A`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(SPEC `c - w:complex` COMPLEX_NORM_GE_RE_IM) THEN
        MP_TAC(SPEC `c:complex` COMPLEX_NORM_LE_RE_IM) THEN
        MP_TAC(ISPECL [`w:complex`; `c:complex`] (NORM_ARITH
         `!w c:complex. norm w <= norm(c - w) + norm c`)) THEN
        ASM_REWRITE_TAC[RE_SUB] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `K * (&4 * A) pow m` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `K * (norm(w:complex) + &1) pow m` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `w:complex` NORM_POS_LE) THEN REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH
       `b = c - &12 * l /\ &0 <= l ==> a <= b ==> a <= c`) THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. norm(z - c) = &1 / &2 ==> norm(h z - h c) <= &6`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`c:complex`; `&1`; `&3`; `z:complex`]) THEN
    ANTS_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[] THEN
    X_GEN_TAC `w:complex` THEN REWRITE_TAC[IN_BALL; dist] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&2 <= Re w` ASSUME_TAC THENL
     [MP_TAC(SPEC `c - w:complex` COMPLEX_NORM_GE_RE_IM) THEN
      ASM_REWRITE_TAC[RE_SUB] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `&7 / &4` THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `&14 <= exp(&3)` MP_TAC THENL
     [SUBST1_TAC(SYM(REAL_RAT_REDUCE_CONV `&12 * &1 / &4`)) THEN
      REWRITE_TAC[REAL_EXP_N] THEN
      TRANS_TAC REAL_LE_TRANS `(&5 / &4) pow 12` THEN
      CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN MP_TAC(SPEC `&1 / &4` REAL_EXP_LE_X) THEN
      REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?u v. &0 <= u /\ u <= &1 /\ &0 <= v /\
          v <= log(&5 - &2 * d) / log(&5 - d) /\ u + v = &1 /\
          (&1 / &2) rpow u * (&5 / &2 - d / &2) rpow v = &3 - Re s`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1 / &2`; `&5 / &2 - d / &2`; `&3 - Re s`]
      ZH_RPOW_INTERP) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    REWRITE_TAC[REAL_ARITH `x / (&1 / &2) = &2 * x`;
                REAL_ARITH `&2 * (&5 / &2 - d / &2) = &5 - d`] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_REAL_ARITH_TAC; FIRST_X_ASSUM SUBST1_TAC] THEN
    SUBGOAL_THEN `&0 < log(&5 - d)` ASSUME_TAC THENL
     [MATCH_MP_TAC LOG_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= &60 / d * l` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ARITH `&60 / d * l = (&60 * l) / d`] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z:complex. (h:complex->complex) z - h c`; `c:complex`; `&1 / &2`;
    `&5 / &2 - d / &2`; `u:real`; `v:real`; `&6`; `&60 / d * l`;
    `&5 / &2 - d / &4`] HADAMARD_THREE_CIRCLE_AT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] HOLOMORPHIC_ON_SUBSET)) THEN
    REWRITE_TAC[SUBSET; IN_BALL; IN_ELIM_THM; dist] THEN
    X_GEN_TAC `w:complex` THEN
    MP_TAC(SPEC `c - w:complex` COMPLEX_NORM_GE_RE_IM) THEN
    ASM_REWRITE_TAC[RE_SUB] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `s:complex`) THEN ANTS_TAC THENL
   [SUBGOAL_THEN `s - c = Cx(Re s - &3)` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_EQ; RE_SUB; IM_SUB; RE_CX; IM_CX] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[COMPLEX_NORM_CX] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_SIMP_TAC[RPOW_POS_LE; RPOW_MONO_LE; REAL_POS;
               REAL_ARITH `&1 <= x ==> &0 <= x`] THEN
  MP_TAC(SPECL [`u:real`; `&1`; `&6`] RPOW_MONO_LE) THEN
  ASM_REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A power with an exponent th < 1 is below every linear function, up to a   *)
(* constant: K y^th <= e y + C for all y >= 0. Let B = K / e + 1 and         *)
(* y0 = B^(1 / (1 - th)), so that y0^(1 - th) = B, and C = K y0^th. For      *)
(* y <= y0 the left side is at most C. For y >= y0,                          *)
(* y = y^th y^(1 - th) >= y^th B, so that e y >= (K + e) y^th.               *)
(* ------------------------------------------------------------------------- *)

let ZH_SUBLINEAR = prove
 (`!K th e. &0 <= K /\ &0 <= th /\ th < &1 /\ &0 < e
            ==> ?C. !L. &0 <= L ==> K * L rpow th <= e * L + C`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `y = (K / e + &1) rpow inv(&1 - th)` THEN
  SUBGOAL_THEN `&0 < y /\ y rpow (&1 - th) = K / e + &1` STRIP_ASSUME_TAC
  THENL
   [EXPAND_TAC "y" THEN
    SUBGOAL_THEN `&0 < K / e + &1` ASSUME_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 < x + &1`) THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RPOW_POS_LT; RPOW_RPOW; REAL_LT_IMP_LE; REAL_MUL_LINV;
                 REAL_ARITH `th < &1 ==> ~(&1 - th = &0)`; RPOW_POW;
                 REAL_POW_1];
    ALL_TAC] THEN
  EXISTS_TAC `K * y rpow th` THEN X_GEN_TAC `L:real` THEN DISCH_TAC THEN
  ASM_CASES_TAC `L <= y` THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= e * L /\ a <= c ==> a <= e * L + c`) THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; REAL_LE_LMUL; RPOW_LE2];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= c /\ a <= b ==> a <= b + c`) THEN
  ASM_SIMP_TAC[REAL_LE_MUL; RPOW_POS_LE; REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN `&0 < L` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `L = L rpow th * L rpow (&1 - th)`
   (fun eq -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [eq])
  THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD; REAL_ARITH `th + &1 - th = &1`; RPOW_POW;
                 REAL_POW_1];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `e * L rpow th * (K / e + &1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `&0 <= e * x /\ e * x * (k / e + &1) = k * x + e * x
      ==> k * x <= e * x * (k / e + &1)`) THEN
    ASM_SIMP_TAC[REAL_LE_MUL; RPOW_POS_LE; REAL_LT_IMP_LE] THEN
    UNDISCH_TAC `&0 < e` THEN CONV_TAC REAL_FIELD;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RPOW_LE2 THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The exponentials of two near points: if |z - w| <= m, then                *)
(* |exp z| <= |exp w| exp m and 1 / |exp z| <= exp m / |exp w|.              *)
(* ------------------------------------------------------------------------- *)

let ZH_CEXP_NEAR = prove
 (`!z w m. norm(z - w) <= m
           ==> norm(cexp z) <= norm(cexp w) * exp m /\
               inv(norm(cexp z)) <= inv(norm(cexp w)) * exp m`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[NORM_CEXP; GSYM REAL_EXP_NEG; GSYM REAL_EXP_ADD;
              REAL_EXP_MONO_LE] THEN
  MP_TAC(SPEC `z - w:complex` COMPLEX_NORM_GE_RE_IM) THEN
  REWRITE_TAC[RE_SUB] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The main lemma, for a function g on the half-plane Re s > 1/2: let g be   *)
(* holomorphic and without a zero there, with |g(s)| <= K (|s| + 1)^m,       *)
(* where K >= 1, and with 1/8 <= |g(s)| <= 7/4 for Re s >= 2. Then g and     *)
(* 1 / g are O((K (|t| + 2))^(e (m + 1))) in the half-plane                  *)
(* Re s >= 1/2 + d, for all real t, with a constant C that depends on e and  *)
(* d only. Let d1 = min d 1 and th = log(5 - 2 d1) / log(5 - d1) < 1. By     *)
(* ZH_SUBLINEAR there is C0 such that 6 (60 / d1)^th y^th <= e y + C0 for    *)
(* all y >= 0, and C = 8 exp(C0). Now let h be a logarithm of g (ZH_LOG),    *)
(* and for a point s let t = Im s and L = (m + 1) log(K (|t| + 2)). By       *)
(* ZH_LOG_THREE_CIRCLES, |h(s) - h(3 + i t)| <= M = e L + C0 for             *)
(* 1/2 + d1 <= Re s <= 5/2. So every s of the half-plane has a point c with  *)
(* Re c >= 2 and |h(s) - h(c)| <= M: the point 3 + i t if Re s <= 5/2, and   *)
(* s itself otherwise. As 1/8 <= |g(c)| <= 7/4, both |g(s)| and 1 / |g(s)|   *)
(* are at most 8 exp M = 8 exp(C0) (K (|t| + 2))^(e (m + 1))                 *)
(* (ZH_CEXP_NEAR).                                                           *)
(* ------------------------------------------------------------------------- *)

let ZH_HALFPLANE_BOUND = prove
 (`!e d. &0 < e /\ &0 < d
         ==> ?C. !m K g.
                   g holomorphic_on {s | Re s > &1 / &2} /\ &1 <= K /\
                   (!s. &1 / &2 < Re s
                        ==> ~(g s = Cx(&0)) /\
                            norm(g s) <= K * (norm s + &1) pow m) /\
                   (!s. &2 <= Re s
                        ==> &1 / &8 <= norm(g s) /\ norm(g s) <= &7 / &4)
                   ==> !s. &1 / &2 + d <= Re s
                           ==> norm(g s)
                               <= C * (K * (abs(Im s) + &2)) rpow
                                      (e * (&m + &1)) /\
                               norm(inv(g s))
                               <= C * (K * (abs(Im s) + &2)) rpow
                                      (e * (&m + &1))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `d1 = min d (&1)` THEN
  SUBGOAL_THEN `&0 < d1 /\ d1 <= &1 /\ d1 <= d` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d1" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= log(&5 - &2 * d1) / log(&5 - d1) /\
    log(&5 - &2 * d1) / log(&5 - d1) < &1`
  MP_TAC THENL
   [SUBGOAL_THEN `&0 < log(&5 - d1)` ASSUME_TAC THENL
     [MATCH_MP_TAC LOG_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ; REAL_MUL_LZERO;
                 REAL_MUL_LID] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS; MATCH_MP_TAC LOG_MONO_LT_IMP] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `th = log(&5 - &2 * d1) / log(&5 - d1)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= &6 * (&60 / d1) rpow th` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC RPOW_POS_LE THEN MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`&6 * (&60 / d1) rpow th`; `th:real`; `e:real`]
    ZH_SUBLINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C0:real`) THEN
  EXISTS_TAC `&8 * exp C0` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `g:complex->complex` ZH_LOG) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "exp"))) THEN
  MP_TAC(SPECL [`m:num`; `K:real`; `g:complex->complex`;
                `h:complex->complex`] ZH_LOG_THREE_CIRCLES) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[]; DISCH_THEN(LABEL_TAC "circ" o SPEC `d1:real`)] THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  ABBREV_TAC `l = (&m + &1) * log(K * (abs(Im s) + &2))` THEN
  SUBGOAL_THEN
   `&0 <= l /\ (K * (abs(Im s) + &2)) rpow (e * (&m + &1)) = exp(e * l)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&1 <= K * (abs(Im s) + &2)` ASSUME_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    EXPAND_TAC "l" THEN
    ASM_SIMP_TAC[rpow; REAL_MUL_ASSOC; REAL_LE_MUL; LOG_POS; REAL_POS;
                 REAL_LE_ADD; REAL_ARITH `&1 <= x ==> &0 < x`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_INV; REAL_ARITH `(&8 * c) * x = &8 * x * c`;
                  GSYM REAL_EXP_ADD] THEN
  SUBGOAL_THEN `&0 <= (&6 * (&60 / d1) rpow th) * l rpow th` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; RPOW_POS_LE]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:real`) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `M = e * l + C0` THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `?c. &2 <= Re c /\ norm(h(s:complex) - h c:complex) <= M`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `Re s <= &5 / &2` THENL
     [EXISTS_TAC `Cx(&3) + ii * Cx(Im s)` THEN CONJ_TAC THENL
       [REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC;
        REMOVE_THEN "circ" (MP_TAC o SPEC `s:complex`) THEN
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[RPOW_MUL; REAL_MUL_ASSOC] THEN
        ASM_REAL_ARITH_TAC];
      EXISTS_TAC `s:complex` THEN
      REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_NORM_0] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(h:complex->complex) s`; `(h:complex->complex) c`;
                 `M:real`] ZH_CEXP_NEAR) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `cexp(h(s:complex)) = g s /\ cexp(h(c:complex)) = g c`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [CONJ_TAC THEN CONV_TAC SYM_CONV THEN USE_THEN "exp" MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `inv(norm(g(c:complex):complex)) <= &8` ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM(REAL_RAT_REDUCE_CONV `inv(&1 / &8)`)] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `a * x <= &7 / &4 * x /\ b * x <= &8 * x /\ &0 <= x
    ==> n <= a * x /\ i <= b * x ==> n <= &8 * x /\ i <= &8 * x`) THEN
  ASM_SIMP_TAC[REAL_LE_RMUL; REAL_EXP_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* The case of W, with m = 1 and K = 13. W is holomorphic and has no zero    *)
(* in the half-plane Re s > 1/2 (ZH_XI_NONZERO), there                       *)
(*   |W(s)| <= 2 + 11 |s - 1| <= 13 (|s| + 1)                                *)
(* (ZH_XI_OVER_S_GROWTH), and 1/8 <= |W(s)| <= 7/4 for Re s >= 2             *)
(* (ZH_XI_OVER_S_RIGHT). The main lemma with e / 2 for e gives the bound     *)
(* C (13 (|t| + 2))^e = C 13^e (|t| + 2)^e for W and for 1 / W.              *)
(* ------------------------------------------------------------------------- *)

let ZH_XI_OVER_S_BOUND = prove
 (`!e d. &0 < e /\ &0 < d
         ==> ?C. !s. &1 / &2 + d <= Re s
                     ==> norm(rh_zeta_continuation s / s)
                         <= C * (abs(Im s) + &2) rpow e /\
                         norm(s / rh_zeta_continuation s)
                         <= C * (abs(Im s) + &2) rpow e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`e / &2`; `d:real`] ZH_HALFPLANE_BOUND) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN DISCH_THEN(X_CHOOSE_THEN `C:real`
   (MP_TAC o SPECL [`1`; `&13`; `\s. rh_zeta_continuation s / s`])) THEN
  REWRITE_TAC[ZH_XI_OVER_S_RIGHT; REAL_ARITH `&1 <= &13`; REAL_POW_1;
              COMPLEX_INV_DIV; RPOW_MUL; REAL_MUL_ASSOC;
              REAL_ARITH `e / &2 * (&1 + &1) = e`] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
      REWRITE_TAC[HOLOMORPHIC_ON_ID; IN_ELIM_THM; ETA_AX] THEN CONJ_TAC THENL
       [MESON_TAC[RH_PRIMES_ZETA_XI_HOLOMORPHIC; HOLOMORPHIC_ON_SUBSET;
                  SUBSET_UNIV];
        SMT_TAC[RE_CX]];
      X_GEN_TAC `s:complex` THEN DISCH_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[COMPLEX_DIV_EQ_0; DE_MORGAN_THM] THEN
        ASM_SMT_TAC[ZH_XI_NONZERO; RE_CX];
        MP_TAC(SPEC `s:complex` ZH_XI_OVER_S_GROWTH) THEN
        MP_TAC(ISPECL [`s:complex`; `--Cx(&1)`] NORM_TRIANGLE) THEN
        MP_TAC(ISPEC `s:complex` NORM_POS_LE) THEN
        REWRITE_TAC[NORM_NEG; COMPLEX_NORM_CX; GSYM complex_sub] THEN
        ASM_REAL_ARITH_TAC]];
    DISCH_TAC THEN EXISTS_TAC `C * &13 rpow e` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The bounds for zeta and 1 / zeta in the half-plane, with one constant     *)
(* for both. For |t| >= 1 the point s is neither 0 nor 1, so that            *)
(*   zeta(s) = W(s) (s / (s - 1)),   1 / zeta(s) = (s / Z(s)) ((s - 1) / s), *)
(* as Z(s) = (s - 1) zeta(s). Here |s / (s - 1)| <= 2 and                    *)
(* |(s - 1) / s| <= 2, and (|t| + 2)^e <= 3^e |t|^e. The constant C of       *)
(* ZH_XI_OVER_S_BOUND is replaced by its absolute value B.                   *)
(* ------------------------------------------------------------------------- *)

let ZH_ZETA_HALFPLANE = prove
 (`!e d. &0 < e /\ &0 < d
         ==> ?C. !s. &1 / &2 + d <= Re s /\ &1 <= abs(Im s)
                     ==> norm(riemann_zeta s) <= C * abs(Im s) rpow e /\
                         norm(inv(riemann_zeta s)) <= C * abs(Im s) rpow e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`e:real`; `d:real`] ZH_XI_OVER_S_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  EXISTS_TAC `&2 * abs C * &3 rpow e` THEN
  MP_TAC(SPEC `C:real` REAL_ABS_LE) THEN
  MP_TAC(SPEC `C:real` REAL_ABS_POS) THEN
  SPEC_TAC(`abs C`,`B:real`) THEN GEN_TAC THEN REPEAT DISCH_TAC THEN
  X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(s = Cx(&1)) /\ ~(s = Cx(&0))` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IM_CX; REAL_ABS_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `inv(riemann_zeta s) = s / rh_zeta_continuation s * (s - Cx(&1)) / s /\
    riemann_zeta s = rh_zeta_continuation s / s * s / (s - Cx(&1))`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [ASM_SIMP_TAC[RH_PRIMES_ZETA_XI_EQ; complex_div; COMPLEX_INV_MUL] THEN
    MAP_EVERY UNDISCH_TAC [`~(s = Cx(&0))`; `~(s = Cx(&1))`] THEN
    SPEC_TAC(`inv(riemann_zeta s)`,`w:complex`) THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  SUBGOAL_THEN
   `norm(s / (s - Cx(&1))) <= &2 /\ norm((s - Cx(&1)) / s) <= &2`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < norm s /\ &0 < norm(s - Cx(&1))` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_NORM_NZ; COMPLEX_SUB_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_NORM_DIV; REAL_LE_LDIV_EQ] THEN
    MP_TAC(SPEC `s:complex` COMPLEX_NORM_GE_RE_IM) THEN
    MP_TAC(SPEC `s - Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
    MP_TAC(ISPECL [`s:complex`; `Cx(&1)`] (NORM_ARITH
     `!s a:complex. norm s <= norm(s - a) + norm a /\
                    norm(s - a) <= norm s + norm a`)) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; IM_SUB; IM_CX] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `C * (abs(Im s) + &2) rpow e <= B * &3 rpow e * abs(Im s) rpow e`
  MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `B * (abs(Im s) + &2) rpow e` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RPOW_POS_LE THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[GSYM RPOW_MUL] THEN
      MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `(&2 * b * t) * y = (b * t * y) * &2`] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_REWRITE_TAC[NORM_POS_LE] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The two theorems: each bound of ZH_ZETA_HALFPLANE by itself.              *)
(* ------------------------------------------------------------------------- *)

let RH_ZETA_HALFPLANE_BOUND = prove
 (`!e d. &0 < e /\ &0 < d
         ==> ?C. !s. &1 / &2 + d <= Re s /\ &1 <= abs(Im s)
                     ==> norm(riemann_zeta s) <= C * abs(Im s) rpow e`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP ZH_ZETA_HALFPLANE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]);;

let RH_INV_ZETA_HALFPLANE_BOUND = prove
 (`!e d. &0 < e /\ &0 < d
         ==> ?C. !s. &1 / &2 + d <= Re s /\ &1 <= abs(Im s)
                     ==> norm(inv(riemann_zeta s)) <= C * abs(Im s) rpow e`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP ZH_ZETA_HALFPLANE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]);;

prioritize_real();;
prioritize_num();;
