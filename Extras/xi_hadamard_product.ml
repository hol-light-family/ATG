(* ========================================================================= *)
(* Hadamard's product for Riemann's function xi, over the zeros of the zeta  *)
(* function on the critical line: xi(s) is xi(0) = 1/2 times the product of  *)
(* the factors 1 - s/rho, the zeros rho taken up to a height on both sides   *)
(* of the real axis.                                                         *)
(*                                                                           *)
(*   XI_HADAMARD_PRODUCT                                                     *)
(*     |- !s. ((\T. cproduct                                                 *)
(*                   {g | abs g <= T /\                                      *)
(*                        riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}    *)
(*                   (\g. (Cx(&1) - s / (Cx(&1 / &2) + ii * Cx g)) pow       *)
(*                        (minimal k.                                        *)
(*                            ~(higher_complex_derivative k riemann_zeta     *)
(*                                (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))))     *)
(*             --> Cx(&2) * riemann_xi s) at_posinfinity                     *)
(*                                                                           *)
(* In the usual notation. As in Extras/zero_counting.ml, the real numbers g  *)
(* with zeta(1/2 + i g) = 0 are called ordinates, rho = 1/2 + i g is the     *)
(* zero, and its order m(g) is written out as the least k such that the k-th *)
(* derivative of zeta at rho is not 0. For every complex number s,           *)
(*   the product of the (1 - s/rho)^m(g) over the ordinates |g| <= T         *)
(*   tends to 2 xi(s) as T tends to infinity.                                *)
(* As xi(0) = 1/2, this is xi(s) = xi(0) prod (1 - s/rho), the product over  *)
(* the zeros in the sense of that limit.                                     *)
(*                                                                           *)
(* This is the product of J. Hadamard (1893) for xi; see E. C. Titchmarsh,   *)
(* The theory of the Riemann zeta-function, and H. Davenport, Multiplicative *)
(* number theory. In the books the product is over all the zeros rho of zeta *)
(* in the critical strip, with factors exp(s/rho) that make it converge      *)
(* absolutely, and the theorem needs no hypothesis. What is proved here is   *)
(* its form for the zeros on the critical line. The product of the factors   *)
(* 1 - s/rho alone does not converge absolutely (the sum of the 1/|rho|      *)
(* diverges): the cut matters, and it is the symmetric one, |g| <= T, which  *)
(* takes the zeros 1/2 + i g and 1/2 - i g together.                         *)
(*                                                                           *)
(* The Riemann hypothesis is a theorem of this repository                    *)
(* (RH_MAIN_RIEMANN_HYPOTHESIS, RH/riemann_hypothesis.ml), so the statement  *)
(* has no hypothesis. It is about the zeros on the critical line, which by   *)
(* that theorem are all the zeros of xi (RH_XI_ZEROS of                      *)
(* Extras/riemann_hypothesis_forms.ml, with RH_XI_EQ_0 of that file, which   *)
(* needs no hypothesis). The hypothesis enters the proof in two places: in   *)
(* the rate of the partial fractions of xi'/xi (XI_PARTIAL_FRACTIONS_RATE of *)
(* Extras/xi_partial_fractions.ml, where the zeros of xi in a disc about 1   *)
(* are those up to a height), and here in the form RH_XI_ZEROS: the          *)
(* half-planes Re s < 1/2 and Re s > 1/2 contain no zero of xi, and a zero   *)
(* of xi is one of the points 1/2 + i g. Not proved here: the classical      *)
(* theorem for the zeros of the strip without the hypothesis, the product    *)
(* with the factors exp(s/rho) and its constants, and the products for       *)
(* L-functions. In the statement:                                            *)
(*                                                                           *)
(* - riemann_xi is Riemann's entire function xi of HOL Light                 *)
(*   (Multivariate/zeta_functional_equation.ml): xi(s) = (s/2) pi^(-s/2)     *)
(*   Gamma(s/2) (s - 1) zeta(s) for Re s > 0, xi(1 - s) = xi(s), and         *)
(*   xi(0) = 1/2 (RIEMANN_XI_RE_POS, RIEMANN_XI_REFLECT, RIEMANN_XI_0).      *)
(*   riemann_zeta is the zeta function of Multivariate/zeta.ml, Cx embeds    *)
(*   the real numbers in the complex numbers and ii is the imaginary unit.   *)
(* - The set of the ordinates g with |g| <= T is finite (CM_ORDINATES_FINITE *)
(*   of Extras/zero_pair_sums.ml), and cproduct k f is the product of the    *)
(*   complex numbers f(g) over the g in the finite set k                     *)
(*   (Multivariate/complex_algebra.ml); the product over the empty set is 1. *)
(* - minimal k. P k is the least natural number k with P k, and              *)
(*   higher_complex_derivative k f z is the k-th derivative of f at z: the   *)
(*   exponent is the order of the zero 1/2 + i g of zeta.                    *)
(* - (f --> l) at_posinfinity says that f(T) tends to l as the real number T *)
(*   tends to infinity (Multivariate/topology.ml).                           *)
(*                                                                           *)
(* The proof. Write P(T,s) for the product and F(T,s) for the sum of the     *)
(* m(g) / (s - rho) over the ordinates |g| <= T, the partial fractions of    *)
(* Extras/xi_partial_fractions.ml. At a point z that is no zero of xi,       *)
(* P(T,z) is not 0 and the derivative of P(T,.) is P(T,z) F(T,z)             *)
(* (XI_HADAMARD_PARTIAL). On a convex open set u without zero of xi, the     *)
(* functions xi and P(T,.) have logarithms, and the difference of these has  *)
(* the derivative F(T,.) - xi'/xi, which by the rate is at most K log T / T  *)
(* on the segment from a to b in u, with a number K for the segment, as soon *)
(* as T is large. So by the mean value theorem                               *)
(*   P(T,b) / xi(b) = exp(w(T)) P(T,a) / xi(a),                              *)
(*   |w(T)| <= K |b - a| log T / T                                           *)
(* (XI_LOG_DERIVATIVE_COMPARE, a lemma without the zeta function), and w(T)  *)
(* tends to 0: if P(T,a) tends to 2 xi(a), then P(T,b) tends to 2 xi(b)      *)
(* (XI_HADAMARD_STEP). Now P(T,0) = 1 = 2 xi(0) for every T, and the theorem *)
(* spreads from 0 by that step: to the half-plane Re s < 1/2, which is       *)
(* convex and has no zero of xi; to a disc about every point p with          *)
(* Re p <= 1/2 that is no zero, from a point of the disc to the left of p    *)
(* (XI_HADAMARD_LEFT); and to the half-plane Re s > 1/2, which has no zero   *)
(* of xi either, from a point to the right of the line in the disc about a   *)
(* point of the critical line that is no zero. There is such a point,        *)
(* because the ordinates g with |g| <= 1 are finitely many                   *)
(* (XI_LINE_NONZERO); no value of zeta on the critical line is needed. At a  *)
(* zero s of xi, Re s = 1/2 and zeta(s) = 0, and for T >= |Im s| the product *)
(* has the factor of g = Im s, which is 0^m with the order m >= 1 of the     *)
(* zero: both sides are 0.                                                   *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   XI_CPRODUCT_LOG_DERIVATIVE   the derivative of a finite product         *)
(*   XI_HADAMARD_FACTOR           the derivative of (1 - z/w)^m              *)
(*   XI_HADAMARD_FACTORS          a finite product of such factors: no zero  *)
(*                                and its derivative, off the points w       *)
(*   XI_LOG_DERIVATIVE_COMPARE    p(b)/f(b) = exp(w) p(a)/f(a) with          *)
(*                                |w| <= B |b - a|                           *)
(*   XI_HADAMARD_PARTIAL          P(T,z) is not 0 and P' = P F at a point z  *)
(*                                that is no zero of xi                      *)
(*   XI_HADAMARD_STEP             from a to b in a convex open set without   *)
(*                                zero of xi                                 *)
(*   XI_HADAMARD_LEFT             the theorem on a disc about a point p,     *)
(*                                Re p <= 1/2, that is no zero of xi         *)
(*   XI_LINE_NONZERO              a point of the critical line that is no    *)
(*                                zero of xi                                 *)
(* and the constant xi_hadamard_partial, which serves the proofs:            *)
(* xi_hadamard_partial t s is the product P(t,s).                            *)
(*                                                                           *)
(* Needs: Extras/xi_partial_fractions.ml (XI_PARTIAL_FRACTIONS_RATE,         *)
(* XI_LIM_LOG_RATE), Extras/zero_pair_sums.ml (CM_ORDINATES_FINITE),         *)
(* Extras/zero_counting.ml (RVM_ORDER_DERIVATIVE),                           *)
(* Extras/riemann_hypothesis_forms.ml (RH_XI_EQ_0, RH_XI_ZEROS),             *)
(* Extras/lindelof_hypothesis.ml (LH_LOG_DERIV), RH/rh_primes_zeta.ml        *)
(* (RH_PRIMES_ZETA_ORDER, RH_PRIMES_ZETA_XI_ZERO) and                        *)
(* Extras/von_koch_disc.ml (VK_CPRODUCT_LOG_DERIVATIVE), which stands on HOL *)
(* Light's library alone. Of HOL Light, all in that load:                    *)
(* Multivariate/zeta_functional_equation.ml (riemann_xi),                    *)
(* Multivariate/moretop.ml (CONTRACTIBLE_IMP_HOLOMORPHIC_LOG),               *)
(* Multivariate/canal.ml (COMPLEX_DIFFERENTIABLE_BOUND, COMPLEX_DIFF_TAC),   *)
(* Multivariate/complex_algebra.ml (cproduct), Multivariate/convex.ml        *)
(* (SEGMENT_BOUND), Multivariate/topology.ml (the limits at_posinfinity,     *)
(* LIM_CONTINUOUS_FUNCTION, CONTINUOUS_ON_OPEN_AVOID),                       *)
(* Multivariate/transcendentals.ml (cexp, log) and the core                  *)
(* (FINITE_INDEX_NUMSEG, FINITE_REAL_INTERVAL). Priority: complex.           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/xi_partial_fractions.ml";;
type_invention_error := false;;
needs "Extras/zero_pair_sums.ml";;
type_invention_error := false;;
needs "Extras/zero_counting.ml";;
type_invention_error := false;;
needs "Extras/riemann_hypothesis_forms.ml";;
type_invention_error := false;;
needs "Extras/lindelof_hypothesis.ml";;
type_invention_error := false;;
needs "RH/rh_primes_zeta.ml";;
type_invention_error := false;;
needs "Extras/von_koch_disc.ml";;
type_invention_error := false;;
needs "Multivariate/zeta_functional_equation.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The derivative of a finite product. If b i has the derivative b i z * c i *)
(* at z for every i of a finite set k, the product of the b i over k has the *)
(* derivative (the product at z) times (the sum of the c i) there. This is   *)
(* VK_CPRODUCT_LOG_DERIVATIVE of Extras/von_koch_disc.ml, which has the      *)
(* products over 1..n, for a finite set of any type: the set is enumerated   *)
(* without repetition (FINITE_INDEX_NUMSEG), so that the product and the sum *)
(* over it are those over 1..CARD k (CPRODUCT_IMAGE, VSUM_IMAGE).            *)
(* ------------------------------------------------------------------------- *)

let XI_CPRODUCT_LOG_DERIVATIVE = prove
 (`!k:A->bool b c z.
       FINITE k /\
       (!i. i IN k ==> (b i has_complex_derivative b i z * c i) (at z))
       ==> ((\z. cproduct k (\i. b i z)) has_complex_derivative
            cproduct k (\i. b i z) * vsum k c) (at z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  GEN_REWRITE_TAC LAND_CONV [FINITE_INDEX_NUMSEG] THEN
  SPEC_TAC(`CARD(k:A->bool)`,`n:num`) THEN GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->A` (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THEN
  DISCH_THEN(fun th -> REWRITE_TAC
   [MATCH_MP CPRODUCT_IMAGE th;
    MATCH_MP VSUM_IMAGE (CONJ (SPECL [`1`; `n:num`] FINITE_NUMSEG) th)]) THEN
  REWRITE_TAC[FORALL_IN_IMAGE; IN_NUMSEG; o_DEF] THEN
  MATCH_ACCEPT_TAC(REWRITE_RULE[] (ISPECL
   [`\i:num. (b:A->complex->complex)(f i)`; `\i:num. (c:A->complex)(f i)`]
   VK_CPRODUCT_LOG_DERIVATIVE)));;

(* ------------------------------------------------------------------------- *)
(* The factors of the product. If w is not 0 and z is not w, the function    *)
(* (1 - z/w)^m has the derivative (1 - z/w)^m m / (z - w) at z. So a finite  *)
(* product of such factors, for points w i that are not 0, is not 0 at a     *)
(* point z other than the w i, and has the derivative (the product) times    *)
(* (the sum of the m i / (z - w i)) there.                                   *)
(* ------------------------------------------------------------------------- *)

let XI_HADAMARD_FACTOR = prove
 (`!w m z. ~(w = Cx(&0)) /\ ~(z = w)
           ==> ((\z. (Cx(&1) - z / w) pow m) has_complex_derivative
                (Cx(&1) - z / w) pow m * Cx(&m) / (z - w)) (at z)`,
  REPEAT STRIP_TAC THEN COMPLEX_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
  STRUCT_CASES_TAC(SPEC `m:num` num_CASES) THEN
  REWRITE_TAC[SUC_SUB1; complex_pow; complex_div; COMPLEX_MUL_LZERO;
              COMPLEX_MUL_RZERO] THEN
  MAP_EVERY UNDISCH_TAC [`~(z:complex = w)`; `~(w = Cx(&0))`] THEN
  CONV_TAC COMPLEX_FIELD);;

let XI_HADAMARD_FACTORS = prove
 (`!k:A->bool w m z.
      FINITE k /\ (!i. i IN k ==> ~(w i = Cx(&0)) /\ ~(z = w i))
      ==> ~(cproduct k (\i. (Cx(&1) - z / w i) pow m i) = Cx(&0)) /\
          ((\z. cproduct k (\i. (Cx(&1) - z / w i) pow m i))
           has_complex_derivative
           cproduct k (\i. (Cx(&1) - z / w i) pow m i) *
           vsum k (\i. Cx(&(m i)) / (z - w i))) (at z)`,
  REPEAT STRIP_TAC THENL
   [POP_ASSUM MP_TAC THEN ASM_SIMP_TAC[CPRODUCT_EQ_0; COMPLEX_POW_EQ_0] THEN
    ASM_MESON_TAC[COMPLEX_FIELD
     `~(w = Cx(&0)) /\ ~(z = w) ==> ~(Cx(&1) - z / w = Cx(&0))`];
    MP_TAC(ISPECL
     [`k:A->bool`; `\i z. (Cx(&1) - z / (w:A->complex) i) pow m i`;
      `\i. Cx(&((m:A->num) i)) / (z - w i)`; `z:complex`]
     XI_CPRODUCT_LOG_DERIVATIVE) THEN
    ASM_SIMP_TAC[XI_HADAMARD_FACTOR]]);;

(* ------------------------------------------------------------------------- *)
(* Two functions whose logarithmic derivatives are close. Let u be convex    *)
(* and open, f and p holomorphic and without zero on u, and                  *)
(* norm(p'(z)/p(z) - f'(z)/f(z)) <= B on the segment from a to b in u. Then  *)
(* p(b)/f(b) = exp(w) p(a)/f(a) for a number w with norm w <= B norm(b - a). *)
(* For f = exp(h) and p = exp(k) on u with h and k holomorphic               *)
(* (CONTRACTIBLE_IMP_HOLOMORPHIC_LOG), k - h has the derivative p'/p - f'/f  *)
(* on u (LH_LOG_DERIV of Extras/lindelof_hypothesis.ml), and                 *)
(* w = (k b - h b) - (k a - h a) is bounded by the mean value theorem on the *)
(* segment (COMPLEX_DIFFERENTIABLE_BOUND).                                   *)
(* ------------------------------------------------------------------------- *)

let XI_LOG_DERIVATIVE_COMPARE = prove
 (`!f p u a b B.
      convex u /\ open u /\ f holomorphic_on u /\ p holomorphic_on u /\
      a IN u /\ b IN u /\
      (!z. z IN u ==> ~(f z = Cx(&0)) /\ ~(p z = Cx(&0))) /\
      (!z. z IN segment[a,b]
           ==> norm(complex_derivative p z / p z -
                    complex_derivative f z / f z) <= B)
      ==> ?w. norm w <= B * norm(b - a) /\
              p b / f b = cexp w * p a / f a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `u:complex->bool` CONTRACTIBLE_IMP_HOLOMORPHIC_LOG) THEN
  ASM_SIMP_TAC[CONVEX_IMP_CONTRACTIBLE] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `f:complex->complex` th) THEN
    MP_TAC(SPEC `p:complex->complex` th)) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:complex->complex` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `((k:complex->complex) b - h b) - (k a - h a)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\z. (k:complex->complex) z - h z`;
      `\z. complex_derivative p z / p z - complex_derivative f z / f z`;
      `segment[a:complex,b]`; `B:real`] COMPLEX_DIFFERENTIABLE_BOUND) THEN
    REWRITE_TAC[CONVEX_SEGMENT] THEN ANTS_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN
      ASM_MESON_TAC[LH_LOG_DERIV; CONVEX_CONTAINS_SEGMENT; SUBSET];
      DISCH_THEN(MP_TAC o SPECL [`b:complex`; `a:complex`]) THEN
      REWRITE_TAC[ENDS_IN_SEGMENT]];
    ASM_SIMP_TAC[CEXP_SUB; CEXP_NZ; COMPLEX_FIELD
     `~(z = Cx(&0)) /\ ~(w = Cx(&0))
      ==> (x / y) / (z / w) * z / w = x / y`]]);;

(* ------------------------------------------------------------------------- *)
(* The products over the ordinates up to a height t, as a constant that      *)
(* serves the proofs. At a point z that is no zero of xi the product is not  *)
(* 0, and its derivative is the product times the sum of the partial         *)
(* fractions of Extras/xi_partial_fractions.ml: XI_HADAMARD_FACTORS for the  *)
(* ordinates g with abs g <= t, which are finitely many (CM_ORDINATES_FINITE *)
(* of Extras/zero_pair_sums.ml), and the points 1/2 + i g, which are not 0   *)
(* and are zeros of xi (RH_XI_EQ_0 of Extras/riemann_hypothesis_forms.ml),   *)
(* so that z is none of them.                                                *)
(* ------------------------------------------------------------------------- *)

let xi_hadamard_partial = new_definition
 `xi_hadamard_partial t s =
    cproduct {g | abs g <= t /\
                  riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
             (\g. (Cx(&1) - s / (Cx(&1 / &2) + ii * Cx g)) pow
                  (minimal k. ~(higher_complex_derivative k riemann_zeta
                                  (Cx(&1 / &2) + ii * Cx g) = Cx(&0))))`;;

let XI_HADAMARD_PARTIAL = prove
 (`!t z. ~(riemann_xi z = Cx(&0))
         ==> ~(xi_hadamard_partial t z = Cx(&0)) /\
             (xi_hadamard_partial t has_complex_derivative
              xi_hadamard_partial t z *
              vsum {g | abs g <= t /\
                        riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
                   (\g. Cx(&(minimal k.
                               ~(higher_complex_derivative k riemann_zeta
                                   (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))) /
                        (z - (Cx(&1 / &2) + ii * Cx g)))) (at z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`{g | abs g <= t /\ riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}`;
    `\g. Cx(&1 / &2) + ii * Cx g`;
    `\g. minimal k. ~(higher_complex_derivative k riemann_zeta
                        (Cx(&1 / &2) + ii * Cx g) = Cx(&0))`;
    `z:complex`] XI_HADAMARD_FACTORS) THEN
  REWRITE_TAC[CM_ORDINATES_FINITE; IN_ELIM_THM; GSYM xi_hadamard_partial;
              ETA_AX] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `g:real` THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC;
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(riemann_xi(Cx(&1 / &2) + ii * Cx g) = Cx(&0))` THEN
    ASM_REWRITE_TAC[RH_XI_EQ_0; RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* The step. Let u be convex and open without a zero of xi, and a and b      *)
(* points of u. If the products at a tend to 2 xi(a), the products at b tend *)
(* to 2 xi(b). With M = norm a + norm(b - a), the points z of the segment    *)
(* from a to b have norm z <= M (SEGMENT_BOUND), and for t >= 8 M + 8 the    *)
(* rate XI_PARTIAL_FRACTIONS_RATE of Extras/xi_partial_fractions.ml, with    *)
(* its constant C, bounds the difference of the logarithmic derivatives of   *)
(* the product and of xi on the segment by abs C (2 M + 1) log t / t. So by  *)
(* XI_LOG_DERIVATIVE_COMPARE the product at b over xi(b) is exp(w t) times   *)
(* the product at a over xi(a), for a function w that tends to 0             *)
(* (XI_LIM_LOG_RATE of Extras/xi_partial_fractions.ml), and the exponential  *)
(* function is continuous.                                                   *)
(* ------------------------------------------------------------------------- *)

let XI_HADAMARD_STEP = prove
 (`!u a b.
      convex u /\ open u /\ a IN u /\ b IN u /\
      (!z. z IN u ==> ~(riemann_xi z = Cx(&0))) /\
      ((\t. xi_hadamard_partial t a) --> Cx(&2) * riemann_xi a) at_posinfinity
      ==> ((\t. xi_hadamard_partial t b) --> Cx(&2) * riemann_xi b)
          at_posinfinity`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_TAC `C:real` XI_PARTIAL_FRACTIONS_RATE THEN
  ABBREV_TAC `M = norm(a:complex) + norm(b - a:complex)` THEN
  SUBGOAL_THEN `&0 <= M` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN CONV_TAC NORM_ARITH; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. &8 * M + &8 <= t
        ==> ?w. norm w
                <= (abs C * (&2 * M + &1) * log t / t) * norm(b - a) /\
                xi_hadamard_partial t b / riemann_xi b =
                cexp w * xi_hadamard_partial t a / riemann_xi a`
  MP_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= log t / t` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV; LOG_POS; REAL_ARITH
       `&0 <= M /\ &8 * M + &8 <= t ==> &1 <= t /\ &0 <= t`];
      ALL_TAC] THEN
    MATCH_MP_TAC XI_LOG_DERIVATIVE_COMPARE THEN
    EXISTS_TAC `u:complex->bool` THEN
    ASM_SIMP_TAC[XI_HADAMARD_PARTIAL; ETA_AX] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; HOLOMORPHIC_ON_RIEMANN_XI;
                    SUBSET_UNIV];
      ASM_SIMP_TAC[HOLOMORPHIC_ON_OPEN] THEN
      ASM_MESON_TAC[XI_HADAMARD_PARTIAL];
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(z:complex) IN u /\ norm z <= M` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_MESON_TAC[CONVEX_CONTAINS_SEGMENT; SUBSET]; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP SEGMENT_BOUND) THEN
      EXPAND_TAC "M" THEN CONV_TAC NORM_ARITH;
      ALL_TAC] THEN
    MP_TAC(SPECL [`t:real`; `z:complex`] XI_HADAMARD_PARTIAL) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_DERIVATIVE) THEN
    ASM_SIMP_TAC[COMPLEX_FIELD `~(p = Cx(&0)) ==> (p * c) / p = c`] THEN
    ONCE_REWRITE_TAC[NORM_SUB] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`z:complex`; `t:real`]) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `abs a <= b ==> x <= a ==> x <= b`) THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NORM] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(x:complex) <= &2 * m /\ norm(y:complex) = &1
      ==> norm(x - y) <= &2 * m + &1`) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `w:real->complex`) THEN
  SUBGOAL_THEN `~(riemann_xi a = Cx(&0)) /\ ~(riemann_xi b = Cx(&0))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\t. cexp(w t) *
        xi_hadamard_partial t a * riemann_xi b / riemann_xi a` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN
    EXISTS_TAC `&8 * M + &8` THEN X_GEN_TAC `t:real` THEN
    DISCH_THEN(ANTE_RES_THEN (MP_TAC o CONJUNCT2)) THEN
    MAP_EVERY UNDISCH_TAC
     [`~(riemann_xi b = Cx(&0))`; `~(riemann_xi a = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&2) * riemann_xi b =
    cexp(Cx(&0)) * (Cx(&2) * riemann_xi a) * riemann_xi b / riemann_xi a`
  SUBST1_TAC THENL
   [REWRITE_TAC[CEXP_0] THEN UNDISCH_TAC `~(riemann_xi a = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC LIM_COMPLEX_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC LIM_CONTINUOUS_FUNCTION THEN
    REWRITE_TAC[CONTINUOUS_AT_CEXP] THEN MATCH_MP_TAC XI_LIM_LOG_RATE THEN
    MAP_EVERY EXISTS_TAC
     [`abs C * (&2 * M + &1) * norm(b - a:complex)`; `&8 * M + &8`] THEN
    X_GEN_TAC `t:real` THEN
    DISCH_THEN(ANTE_RES_THEN (MP_TAC o CONJUNCT1)) THEN
    REWRITE_TAC[COMPLEX_SUB_RZERO] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC LIM_COMPLEX_RMUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The closed half-plane Re s <= 1/2. About a point p of it that is no zero  *)
(* of xi there is a disc on which the theorem holds. A disc of some radius d *)
(* about p has no zero of xi (CONTINUOUS_ON_OPEN_AVOID), and in it the step  *)
(* leads from p - d/2 to every point. The theorem holds at p - d/2 by the    *)
(* step from 0 in the half-plane Re s < 1/2, which has no zero of xi         *)
(* (RH_XI_ZEROS of Extras/riemann_hypothesis_forms.ml): at 0 every factor of *)
(* the product is 1, and 2 xi(0) = 1 (RIEMANN_XI_0).                         *)
(* ------------------------------------------------------------------------- *)

let XI_HADAMARD_LEFT = prove
 (`!p. ~(riemann_xi p = Cx(&0)) /\ Re p <= &1 / &2
       ==> ?d. &0 < d /\
               !s. dist(p,s) < d
                   ==> ((\t. xi_hadamard_partial t s) -->
                        Cx(&2) * riemann_xi s) at_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`riemann_xi`; `p:complex`; `(:complex)`; `Cx(&0)`]
    CONTINUOUS_ON_OPEN_AVOID) THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; HOLOMORPHIC_ON_RIEMANN_XI;
               OPEN_UNIV; IN_UNIV] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC XI_HADAMARD_STEP THEN
  MAP_EVERY EXISTS_TAC [`ball(p:complex,d)`; `p - Cx(d / &2)`] THEN
  ASM_REWRITE_TAC[CONVEX_BALL; OPEN_BALL; IN_BALL] THEN CONJ_TAC THENL
   [REWRITE_TAC[dist; COMPLEX_RING `p - (p - z) = z`; COMPLEX_NORM_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC XI_HADAMARD_STEP THEN
  MAP_EVERY EXISTS_TAC [`{z | Re z < &1 / &2}`; `Cx(&0)`] THEN
  REWRITE_TAC[CONVEX_HALFSPACE_RE_LT; OPEN_HALFSPACE_RE_LT; IN_ELIM_THM;
              RE_CX; RE_SUB] THEN
  REPEAT CONJ_TAC THENL
   [REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    MESON_TAC[RH_XI_ZEROS; REAL_LT_REFL];
    REWRITE_TAC[xi_hadamard_partial; complex_div; COMPLEX_MUL_LZERO;
                COMPLEX_SUB_RZERO; COMPLEX_POW_ONE; CPRODUCT_1;
                RIEMANN_XI_0; GSYM CX_MUL] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[LIM_CONST]]);;

(* ------------------------------------------------------------------------- *)
(* A point of the critical line that is no zero of xi. If every point        *)
(* 1/2 + i g with abs g <= 1 were a zero of zeta, the set of                 *)
(* CM_ORDINATES_FINITE for the height 1 would be the interval [-1,1], which  *)
(* is not finite (FINITE_REAL_INTERVAL).                                     *)
(* ------------------------------------------------------------------------- *)

let XI_LINE_NONZERO = prove
 (`?g. ~(riemann_xi(Cx(&1 / &2) + ii * Cx g) = Cx(&0))`,
  REWRITE_TAC[RH_XI_EQ_0; RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[] THEN
  MP_TAC(SPEC `&1` CM_ORDINATES_FINITE) THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_ARITH `abs g <= &1 <=> -- &1 <= g /\ g <= &1`;
              FINITE_REAL_INTERVAL] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Hadamard's product. At a zero s of xi, Re s = 1/2 and zeta(s) = 0         *)
(* (RH_XI_ZEROS, RH_XI_EQ_0), and for t >= abs(Im s) the product has the     *)
(* factor of the ordinate Im s, which is 0 pow m for the order m of the      *)
(* zero, and m is not 0 (RVM_ORDER_DERIVATIVE of Extras/zero_counting.ml;    *)
(* RH_PRIMES_ZETA_ORDER and RH_PRIMES_ZETA_XI_ZERO of RH/rh_primes_zeta.ml): *)
(* both sides are 0. At a point s with Re s <= 1/2 that is no zero:          *)
(* XI_HADAMARD_LEFT. For Re s > 1/2: the disc of XI_HADAMARD_LEFT about a    *)
(* point p of the critical line that is no zero (XI_LINE_NONZERO) contains   *)
(* p + d/2, and the step leads from there to s in the half-plane Re s > 1/2, *)
(* which has no zero of xi.                                                  *)
(* ------------------------------------------------------------------------- *)

let XI_HADAMARD_PRODUCT = prove
 (`!s. ((\T. cproduct {g | abs g <= T /\
                           riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
                      (\g. (Cx(&1) - s / (Cx(&1 / &2) + ii * Cx g)) pow
                           (minimal k.
                               ~(higher_complex_derivative k riemann_zeta
                                   (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))))
        --> Cx(&2) * riemann_xi s) at_posinfinity`,
  REWRITE_TAC[GSYM xi_hadamard_partial] THEN X_GEN_TAC `s:complex` THEN
  ASM_CASES_TAC `riemann_xi s = Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN MATCH_MP_TAC LIM_EVENTUALLY THEN
    REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN
    EXISTS_TAC `abs(Im s)` THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    REWRITE_TAC[xi_hadamard_partial] THEN
    SIMP_TAC[CPRODUCT_EQ_0; CM_ORDINATES_FINITE] THEN
    EXISTS_TAC `Im s` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN `Cx(&1 / &2) + ii * Cx(Im s) = s` SUBST1_TAC THENL
     [ASM_MESON_TAC[COMPLEX_EXPAND; RH_XI_ZEROS]; ALL_TAC] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RH_XI_EQ_0]) THEN
    SUBGOAL_THEN `~(s = Cx(&0)) /\ ~(s = Cx(&1))` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RE_CX; REAL_LT_REFL]; ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_POW_EQ_0; COMPLEX_DIV_REFL; COMPLEX_SUB_REFL;
                 GSYM RVM_ORDER_DERIVATIVE] THEN
    MP_TAC(SPEC `s:complex` RH_PRIMES_ZETA_ORDER) THEN
    ASM_SIMP_TAC[RH_PRIMES_ZETA_XI_ZERO] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `Re s <= &1 / &2` THENL
   [MP_TAC(SPEC `s:complex` XI_HADAMARD_LEFT) THEN
    ASM_MESON_TAC[DIST_REFL];
    ALL_TAC] THEN
  X_CHOOSE_TAC `g:real` XI_LINE_NONZERO THEN
  MP_TAC(SPEC `Cx(&1 / &2) + ii * Cx g` XI_HADAMARD_LEFT) THEN
  ASM_REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC XI_HADAMARD_STEP THEN
  MAP_EVERY EXISTS_TAC
   [`{z | Re z > &1 / &2}`; `(Cx(&1 / &2) + ii * Cx g) + Cx(d / &2)`] THEN
  REWRITE_TAC[CONVEX_HALFSPACE_RE_GT; OPEN_HALFSPACE_RE_GT; IN_ELIM_THM;
              real_gt; RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    MESON_TAC[RH_XI_ZEROS; REAL_LT_REFL];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[dist; COMPLEX_RING `p - (p + z) = --z`; NORM_NEG;
                COMPLEX_NORM_CX] THEN
    ASM_REAL_ARITH_TAC]);;

prioritize_real();;
prioritize_num();;
