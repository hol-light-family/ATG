(* ========================================================================= *)
(* The functional equation of the Riemann zeta function in the form of the   *)
(* logarithmic derivative, and the derivative of the logarithm of the gamma  *)
(* factor; with three lemmas on integrals over segments.                     *)
(*                                                                           *)
(*   LF_LOGDERIV_REFLECT                                                     *)
(*     |- !s. &0 < Re s /\ Re s < &1 / &2                                    *)
(*            ==> complex_derivative rh_zeta_continuation s /                *)
(*                rh_zeta_continuation s =                                   *)
(*                --(complex_derivative rh_zeta_continuation (Cx(&1) - s) /  *)
(*                   rh_zeta_continuation (Cx(&1) - s)) -                    *)
(*                complex_derivative rvm_gamma_log (Cx(&1) - s) -            *)
(*                complex_derivative rvm_gamma_log s                         *)
(*   LF_GAMMA_FACTOR_DERIV                                                   *)
(*     |- ?C. !x t. &0 < x /\ x < &1 /\ &2 <= abs t                          *)
(*                  ==> norm(complex_derivative rvm_gamma_log                *)
(*                             (Cx x + ii * Cx t) +                          *)
(*                           complex_derivative rvm_gamma_log                *)
(*                             (Cx(&1 - x) - ii * Cx t) -                    *)
(*                           Cx(log(abs t / (&2 * pi))))                     *)
(*                      <= C / abs t                                         *)
(*                                                                           *)
(* In the usual notation. Z(s) = (s - 1) zeta(s) is the entire function      *)
(* rh_zeta_continuation of RH/rh_rational.ml, and A(s) = rvm_gamma_log s is  *)
(* the logarithm clog(s/2) - (s/2) log pi + lgamma(s/2) of the factor        *)
(* G(s) = (s/2) pi^(-s/2) Gamma(s/2) of Extras/zero_counting.ml, which is    *)
(* holomorphic in the half-plane Re s > 0; the functional equation of zeta   *)
(* is G(s) Z(s) = G(1 - s) Z(1 - s) for 0 < Re s < 1 (RVM_XI_REFLECT of that *)
(* file). The first statement is its logarithmic derivative in the left half *)
(* of the critical strip,                                                    *)
(*   Z'/Z(s) = -Z'/Z(1 - s) - A'(1 - s) - A'(s)   for 0 < Re s < 1/2,        *)
(* where 1 - s lies to the right of the critical line. The second is the     *)
(* size of the two terms of the gamma factor: there is a constant C such     *)
(* that for 0 < x < 1 and every real t with |t| >= 2                         *)
(*   |A'(x + i t) + A'(1 - x - i t) - log(|t| / 2 pi)| <= C / |t|.           *)
(* So Z'/Z at a point s = x + i t of the left half of the strip is           *)
(* -Z'/Z(1 - s) - log(|t| / 2 pi) up to C / |t|. Two files cite these        *)
(* statements, each for the left side of a contour that lies in the left     *)
(* half of the strip: Extras/landau_formula.ml (Landau's formula) and        *)
(* Extras/explicit_formula.ml (the explicit formula for psi with the sum     *)
(* over the zeros cut at a height).                                          *)
(*                                                                           *)
(* The statements have no hypothesis. The second is a fact on the gamma      *)
(* function and uses none. For the first see E. C. Titchmarsh, The theory of *)
(* the Riemann zeta-function, chapter II; in the books it holds at every     *)
(* point of the strip 0 < Re s < 1 that is no zero of zeta, and needs no     *)
(* hypothesis. The proof here uses the Riemann hypothesis, which is a        *)
(* theorem of this repository (RH_MAIN_RIEMANN_HYPOTHESIS,                   *)
(* RH/riemann_hypothesis.ml), in the form VK_XI_ZERO_HALF of                 *)
(* Extras/von_koch_zeta.ml: a zero of Z in the half-plane Re s > 0 has the   *)
(* real part 1/2. So Z has a logarithm in the half-plane Re s > 1/2 (LH_LOG  *)
(* of Extras/lindelof_hypothesis.ml), and the identity is the derivative of  *)
(* a logarithm of Z in the strip 0 < Re s < 1/2 (RVM_LEFT_LOG of             *)
(* Extras/zero_counting.ml). In the statements:                              *)
(*                                                                           *)
(* - Cx embeds the real numbers in the complex numbers, ii is the imaginary  *)
(*   unit, and complex_derivative f s is the derivative of f at s            *)
(*   (Multivariate/canal.ml of HOL Light).                                   *)
(* - rvm_gamma_log is a constant of Extras/zero_counting.ml that serves the  *)
(*   proofs; lgamma is HOL Light's logarithm of the gamma function           *)
(*   (Multivariate/gamma.ml) and clog the principal logarithm.               *)
(* - The constant C of the second statement is only said to exist; the proof *)
(*   gives 2 |C'| + 3 with the constant C' of LF_DIGAMMA                     *)
(*   (Extras/digamma_bound.ml).                                              *)
(*                                                                           *)
(* The first statement is the case of zeta of a lemma for two entire         *)
(* functions f and g that a functional equation ties together, as in         *)
(* RVM_COUNT_GENERAL of Extras/zero_counting.ml:                             *)
(*                                                                           *)
(*   LF_LOGDERIV_REFLECT_GENERAL                                             *)
(*     |- !f g A w.                                                          *)
(*             f holomorphic_on (:complex) /\ g holomorphic_on (:complex) /\ *)
(*             (!s. g s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\         *)
(*             A holomorphic_on {s | Re s > &0} /\ ~(w = Cx(&0)) /\          *)
(*             (!s. &0 < Re s /\ Re s < &1                                   *)
(*                  ==> cexp(A s) * f s =                                    *)
(*                      w * cexp(A(Cx(&1) - s)) * g(Cx(&1) - s))             *)
(*             ==> !s. &0 < Re s /\ Re s < &1 / &2                           *)
(*                     ==> complex_derivative f s / f s =                    *)
(*                         --(complex_derivative g (Cx(&1) - s) /            *)
(*                            g(Cx(&1) - s)) -                               *)
(*                         complex_derivative A (Cx(&1) - s) -               *)
(*                         complex_derivative A s                            *)
(*                                                                           *)
(* The three lemmas on integrals, where linepath(a,b) is the segment from a  *)
(* to b and (f has_path_integral i) g says that the integral of f over the   *)
(* path g is i (Multivariate/cauchy.ml of HOL Light):                        *)
(*                                                                           *)
(*   LF_PATH_INTEGRAL_REFLECT                                                *)
(*     |- !f i w a b.                                                        *)
(*             (f has_path_integral i) (linepath(a,b))                       *)
(*             ==> ((\s. f(w - s)) has_path_integral --i)                    *)
(*                 (linepath(w - a,w - b))                                   *)
(*   LF_VERTICAL_LOG_BOUND                                                   *)
(*     |- !f i u c d B.                                                      *)
(*             (f has_path_integral i)                                       *)
(*             (linepath(Cx u + ii * Cx c,Cx u + ii * Cx d)) /\              *)
(*             &0 < c * d /\                                                 *)
(*             (!t. (c <= t /\ t <= d \/ d <= t /\ t <= c)                   *)
(*                  ==> norm(f(Cx u + ii * Cx t)) * abs t <= B)              *)
(*             ==> norm i <= B * abs(log(d / c))                             *)
(*   LF_CONVEX_PRIMITIVE_SEGMENT                                             *)
(*     |- !f u. convex u /\ f holomorphic_on u                               *)
(*              ==> ?g. !a b. a IN u /\ b IN u                               *)
(*                            ==> (f has_path_integral (g b - g a))          *)
(*                                (linepath(a,b))                            *)
(*                                                                           *)
(* In words: the point reflection s |-> w - s carries the integral of f over *)
(* a segment to the negative of the integral of f(w - s) over the reflected  *)
(* segment; the integral over a vertical segment that does not meet the real *)
(* axis, of a function that is at most B / |Im s| in absolute value on it,   *)
(* is at most B |log(d / c)|, where c and d are the heights of the ends; and *)
(* the integrals of a holomorphic function over the segments in a convex     *)
(* set are the differences of one function, which is Cauchy's theorem for    *)
(* the polygons in that set.                                                 *)
(*                                                                           *)
(* The proofs, in the order of the file.                                     *)
(*                                                                           *)
(* The segments. The reflection is read off from the definition of the       *)
(* integral over a segment (HAS_PATH_INTEGRAL_LINEPATH). For the vertical    *)
(* segment, with r = d / c > 0, the point of parameter t has the height      *)
(* c (1 + t (r - 1)); the integrand times the length of the segment is at    *)
(* most B |r - 1| / (1 + t (r - 1)) there, which is the derivative of        *)
(* B log(1 + t (r - 1)) or of its negative, and VK_LINE_INTEGRAL_BOUND of    *)
(* Extras/von_koch_contour.ml compares the integrals. A holomorphic function *)
(* on a convex set has a primitive there (HOLOMORPHIC_CONVEX_PRIMITIVE), and *)
(* the integral of a derivative over a path is the difference of the values  *)
(* at its ends (PATH_INTEGRAL_PRIMITIVE).                                    *)
(*                                                                           *)
(* The functional equation. Let h be a logarithm of g in the half-plane      *)
(* Re s > 1/2 (LH_LOG); then h' = g'/g there (LH_LOG_DERIV), and             *)
(* F(s) = clog w + h(1 - s) + A(1 - s) - A(s) has the derivative f'/f in the *)
(* strip 0 < Re s < 1/2 (RVM_LEFT_LOG). The chain rule gives the derivative  *)
(* of F once more, as -g'/g(1 - s) - A'(1 - s) - A'(s), and a derivative is  *)
(* unique. For zeta, f = g = Z, w = 1 and A = rvm_gamma_log                  *)
(* (RVM_ZETA_HYPOTHESES of Extras/zero_counting.ml).                         *)
(*                                                                           *)
(* The gamma factor. By the chain rule                                       *)
(*   A'(s) = 1/s - log(pi) / 2 + psi(s/2) / 2                                *)
(* off the real numbers s <= 0, where psi is the derivative of lgamma, the   *)
(* digamma function (LF_GAMMA_LOG_DERIV). By LF_DIGAMMA of                   *)
(* Extras/digamma_bound.ml, psi(v) = log v - 1/(2 v) + O(1 / Im(v)^2) for    *)
(* |Im v| >= 1. At s = x + i t and 1 - s, with z = s/2 and                   *)
(* (1 - s)/2 = 1/2 - z, the two logarithms add up to                         *)
(*   log z + log(1/2 - z) = 2 log(|t| / 2) + O(1 / |t|)                      *)
(* (LF_CLOG_PAIR): the real parts are log |z| and log |1/2 - z|, each        *)
(* log(|t| / 2) up to 1 / |t| (LF_LOG_NORM_IM), and the two arguments cancel *)
(* up to 1 / |t| (ZO_ARG_PAIR of Extras/zeta_strip_order.ml). The terms 1/s, *)
(* 1/(1 - s) and those with 1/(2 v) are at most 1 / |t| each.                *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   LF_PATH_INTEGRAL_REFLECT     the point reflection of an integral over a *)
(*                                segment                                    *)
(*   LF_VERTICAL_LOG_BOUND        the integral over a vertical segment of a  *)
(*                                function that is at most B / |Im s|        *)
(*   LF_CONVEX_PRIMITIVE_SEGMENT  the integrals over the segments in a       *)
(*                                convex set as differences of one function  *)
(*   LF_LOGDERIV_REFLECT_GENERAL  the functional equation for f'/f           *)
(*   LF_GAMMA_LOG_DERIV           the derivative of the logarithm A of the   *)
(*                                gamma factor                               *)
(*   LF_LOG_NORM_IM               log |u| is log |Im u| up to (1/2) / |Im u| *)
(*                                for |Re u| <= 1/2                          *)
(*   LF_CLOG_PAIR                 log z + log(1/2 - z) is 2 log |Im z| up to *)
(*                                (3/2) / |Im z| for 0 <= Re z <= 1/2        *)
(*                                                                           *)
(* Needs: Extras/zero_counting.ml (rvm_gamma_log, RVM_LEFT_LOG,              *)
(* RVM_ZETA_HYPOTHESES, RVM_GAMMA_LOG_HOLOMORPHIC),                          *)
(* Extras/zeta_strip_order.ml (ZO_ARG_PAIR), Extras/lindelof_hypothesis.ml   *)
(* (LH_LOG, LH_LOG_DERIV), Extras/von_koch_contour.ml                        *)
(* (VK_LINE_INTEGRAL_BOUND), Extras/von_koch_zeta.ml (VK_XI_ZERO_HALF),      *)
(* RH/rh_primes_zeta.ml (RH_PRIMES_ZETA_XI_HOLOMORPHIC), RH/rh_rational.ml   *)
(* (rh_zeta_continuation), and Extras/digamma_bound.ml (LF_DIGAMMA), which   *)
(* stands on HOL Light's library. Of HOL Light: Multivariate/cauchy.ml       *)
(* (HAS_PATH_INTEGRAL_LINEPATH, HOLOMORPHIC_CONVEX_PRIMITIVE,                *)
(* PATH_INTEGRAL_PRIMITIVE, HAS_PATH_INTEGRAL_INTEGRABLE,                    *)
(* PATH_INTEGRAL_UNIQUE),                                                    *)
(* Multivariate/canal.ml (COMPLEX_DIFF_TAC, COMPLEX_DIFF_CHAIN_AT,           *)
(* COMPLEX_DERIVATIVE_UNIQUE_AT, HAS_COMPLEX_DERIVATIVE_DERIVATIVE,          *)
(* HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE, HAS_COMPLEX_DERIVATIVE_ADD,        *)
(* HAS_COMPLEX_DERIVATIVE_SUB, HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT),        *)
(* Multivariate/gamma.ml (lgamma, COMPLEX_DIFFERENTIABLE_AT_LGAMMA),         *)
(* Multivariate/transcendentals.ml (clog with HAS_COMPLEX_DERIVATIVE_CLOG    *)
(* and RE_CLOG; LOG_POS, LOG_MONO_LE_IMP, LOG_MUL, LOG_DIV, LOG_LE, PI_POS), *)
(* Multivariate/integration.ml (HAS_INTEGRAL_NEG),                           *)
(* Multivariate/realanalysis.ml (REAL_DIFF_TAC),                             *)
(* Multivariate/complex_algebra.ml (COMPLEX_NORM_GE_RE_IM,                   *)
(* COMPLEX_NORM_LE_RE_IM, RE_DIV_CX, IM_DIV_CX) and Multivariate/vectors.ml  *)
(* (NORM_ARITH).                                                             *)
(* Priority: complex.                                                        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/zero_counting.ml";;
type_invention_error := false;;
needs "Extras/zeta_strip_order.ml";;
type_invention_error := false;;
needs "Extras/lindelof_hypothesis.ml";;
type_invention_error := false;;
needs "Extras/von_koch_contour.ml";;
type_invention_error := false;;
needs "Extras/von_koch_zeta.ml";;
type_invention_error := false;;
needs "RH/rh_primes_zeta.ml";;
type_invention_error := false;;
needs "RH/rh_rational.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Multivariate/gamma.ml";;
type_invention_error := false;;
needs "Extras/digamma_bound.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The point reflection s |-> w - s of an integral over a segment: if f has  *)
(* the integral i over the segment from a to b, then s |-> f(w - s) has the  *)
(* integral -i over the segment from w - a to w - b. The point of parameter  *)
(* t of the second segment is w less the point of parameter t of the first,  *)
(* and its direction is the negative of the direction of the first           *)
(* (HAS_PATH_INTEGRAL_LINEPATH).                                             *)
(* ------------------------------------------------------------------------- *)

let LF_PATH_INTEGRAL_REFLECT = prove
 (`!f i w a b.
        (f has_path_integral i) (linepath(a,b))
        ==> ((\s. f(w - s)) has_path_integral --i) (linepath(w - a,w - b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_PATH_INTEGRAL_LINEPATH] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_INTEGRAL_NEG) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; linepath; COMPLEX_CMUL] THEN
  X_GEN_TAC `x:real^1` THEN
  SUBGOAL_THEN
   `w - (Cx(&1 - drop x) * (w - a) + Cx(drop x) * (w - b)) =
    Cx(&1 - drop x) * a + Cx(drop x) * b`
  SUBST1_TAC THENL [REWRITE_TAC[CX_SUB]; ALL_TAC] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The integral over a vertical segment that does not meet the real axis,    *)
(* of a function that is at most B / |Im s| in absolute value on it: it is   *)
(* at most B |log(d / c)|, where c and d are the heights of the ends. With   *)
(* r = d / c > 0 the point of parameter t has the height c (1 + t (r - 1)),  *)
(* the integrand times the length |c| |r - 1| of the segment is at most      *)
(* B |r - 1| / (1 + t (r - 1)) there, and this is the derivative of          *)
(* B log(1 + t (r - 1)) if r >= 1, and of its negative if r <= 1             *)
(* (VK_LINE_INTEGRAL_BOUND of Extras/von_koch_contour.ml).                   *)
(* ------------------------------------------------------------------------- *)

let LF_VERTICAL_LOG_BOUND = prove
 (`!f i u c d B.
        (f has_path_integral i)
        (linepath(Cx u + ii * Cx c,Cx u + ii * Cx d)) /\
        &0 < c * d /\
        (!t. (c <= t /\ t <= d \/ d <= t /\ t <= c)
             ==> norm(f(Cx u + ii * Cx t)) * abs t <= B)
        ==> norm i <= B * abs(log(d / c))`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `c = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_LT_REFL]; ALL_TAC] THEN
  ABBREV_TAC `r:real = d / c` THEN
  SUBGOAL_THEN `d:real = c * r` SUBST_ALL_TAC THENL
   [EXPAND_TAC "r" THEN UNDISCH_TAC `~(c = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN
  ASM_SIMP_TAC[REAL_LT_MUL_EQ; REAL_LT_SQUARE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bd"))) THEN
  SUBGOAL_THEN
   `?e. e * (r - &1) = abs(r - &1) /\ e * log r = abs(log r)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `&1 <= r` THENL
     [EXISTS_TAC `&1` THEN MP_TAC(SPEC `r:real` LOG_POS) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      EXISTS_TAC `-- &1` THEN
      MP_TAC(SPECL [`r:real`; `&1`] LOG_MONO_LE_IMP) THEN
      ASM_REWRITE_TAC[LOG_1] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. &0 <= t /\ t <= &1
        ==> &0 < &1 + t * (r - &1) /\
            (c <= c * (&1 + t * (r - &1)) /\
             c * (&1 + t * (r - &1)) <= c * r \/
             c * r <= c * (&1 + t * (r - &1)) /\
             c * (&1 + t * (r - &1)) <= c)`
  (LABEL_TAC "pos") THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN CONJ_TAC THENL
     [DISJ_CASES_TAC(REAL_ARITH `&1 <= r \/ r <= &1`) THENL
       [MP_TAC(SPECL [`t:real`; `r - &1`] REAL_LE_MUL);
        MP_TAC(SPECL [`&1 - t`; `&1 - r`] REAL_LE_MUL)] THEN
      ASM_REAL_ARITH_TAC;
      DISJ_CASES_TAC(REAL_ARITH
       `&0 <= c * (r - &1) \/ &0 <= --(c * (r - &1))`) THENL
       [DISJ1_TAC THEN
        MP_TAC(SPECL [`t:real`; `c * (r - &1)`] REAL_LE_MUL) THEN
        MP_TAC(SPECL [`&1 - t`; `c * (r - &1)`] REAL_LE_MUL);
        DISJ2_TAC THEN
        MP_TAC(SPECL [`t:real`; `--(c * (r - &1))`] REAL_LE_MUL) THEN
        MP_TAC(SPECL [`&1 - t`; `--(c * (r - &1))`] REAL_LE_MUL)] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HAS_PATH_INTEGRAL_INTEGRABLE) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o MATCH_MP PATH_INTEGRAL_UNIQUE) THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `Cx u + ii * Cx c`; `Cx u + ii * Cx(c * r)`;
    `\t. B * (e * (r - &1)) / (&1 + t * (r - &1))`;
    `\t. B * e * log(&1 + t * (r - &1))`] VK_LINE_INTEGRAL_BOUND) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    USE_THEN "pos" (MP_TAC o SPEC `t:real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `linepath(Cx u + ii * Cx c,Cx u + ii * Cx(c * r)) (lift t) =
        Cx u + ii * Cx(c * (&1 + t * (r - &1)))`
      SUBST1_TAC THENL
       [REWRITE_TAC[linepath; LIFT_DROP; COMPLEX_CMUL; CX_SUB; CX_MUL;
                    CX_ADD] THEN
        CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      USE_THEN "bd" (MP_TAC o SPEC `c * (&1 + t * (r - &1))`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_RING `(a + ii * p) - (a + ii * q) = ii * (p - q)`;
                  GSYM CX_SUB; COMPLEX_NORM_MUL; COMPLEX_NORM_II;
                  COMPLEX_NORM_CX; REAL_MUL_LID;
                  REAL_ARITH `c * r - c = c * (r - &1)`; REAL_ABS_MUL] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < p ==> abs p = p`] THEN DISCH_TAC THEN
      REWRITE_TAC[REAL_ARITH `(b:real) * a / p = b / p * a`;
                  REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
      REAL_DIFF_TAC THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `e * (r - &1) = abs(r - &1)` THEN
      UNDISCH_TAC `&0 < &1 + t * (r - &1)` THEN CONV_TAC REAL_FIELD];
    REWRITE_TAC[REAL_MUL_LID; REAL_MUL_LZERO; REAL_ADD_RID; LOG_1;
                REAL_MUL_RZERO; REAL_SUB_RZERO;
                REAL_ARITH `&1 + (r - &1) = r`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A function that is holomorphic on a convex set has a primitive there      *)
(* (HOLOMORPHIC_CONVEX_PRIMITIVE), so that its integral over a segment in    *)
(* the set is the difference of the values of one function g at the ends     *)
(* (PATH_INTEGRAL_PRIMITIVE): Cauchy's theorem for the polygons in the set.  *)
(* ------------------------------------------------------------------------- *)

let LF_CONVEX_PRIMITIVE_SEGMENT = prove
 (`!f u. convex u /\ f holomorphic_on u
         ==> ?g. !a b. a IN u /\ b IN u
                       ==> (f has_path_integral (g b - g a)) (linepath(a,b))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `u:complex->bool`; `{}:complex->bool`]
    HOLOMORPHIC_CONVEX_PRIMITIVE) THEN
  ASM_SIMP_TAC[FINITE_EMPTY; HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; DIFF_EMPTY] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `interior u:complex->bool` THEN
    ASM_REWRITE_TAC[OPEN_INTERIOR] THEN
    ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; INTERIOR_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:complex->complex` THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`a:complex`; `b:complex`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`g:complex->complex`; `f:complex->complex`; `linepath(a:complex,b)`;
    `u:complex->bool`] PATH_INTEGRAL_PRIMITIVE) THEN
  ASM_REWRITE_TAC[VALID_PATH_LINEPATH; PATH_IMAGE_LINEPATH;
                  PATHSTART_LINEPATH; PATHFINISH_LINEPATH] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[CONVEX_CONTAINS_SEGMENT]);;

(* ------------------------------------------------------------------------- *)
(* The functional equation for the logarithmic derivative. Let f and g be    *)
(* entire functions tied by                                                  *)
(*   exp(A(s)) f(s) = w exp(A(1 - s)) g(1 - s)   for 0 < Re s < 1,           *)
(* with a number w other than 0 and a function A that is holomorphic in the  *)
(* half-plane Re s > 0, and let the zeros of g in that half-plane lie on the *)
(* line Re s = 1/2. Then in the strip 0 < Re s < 1/2                         *)
(*   f'/f(s) = -g'/g(1 - s) - A'(1 - s) - A'(s).                             *)
(* For g has a logarithm h in the half-plane Re s > 1/2 (LH_LOG of           *)
(* Extras/lindelof_hypothesis.ml), h' = g'/g there (LH_LOG_DERIV), and       *)
(* F(s) = clog w + h(1 - s) + A(1 - s) - A(s) has the derivative f'/f in the *)
(* strip (RVM_LEFT_LOG of Extras/zero_counting.ml); the chain rule gives the *)
(* derivative of F once more.                                                *)
(* ------------------------------------------------------------------------- *)

let LF_LOGDERIV_REFLECT_GENERAL = prove
 (`!f g A w.
        f holomorphic_on (:complex) /\ g holomorphic_on (:complex) /\
        (!s. g s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
        A holomorphic_on {s | Re s > &0} /\ ~(w = Cx(&0)) /\
        (!s. &0 < Re s /\ Re s < &1
             ==> cexp(A s) * f s =
                 w * cexp(A(Cx(&1) - s)) * g(Cx(&1) - s))
        ==> !s. &0 < Re s /\ Re s < &1 / &2
                ==> complex_derivative f s / f s =
                    --(complex_derivative g (Cx(&1) - s) / g(Cx(&1) - s)) -
                    complex_derivative A (Cx(&1) - s) -
                    complex_derivative A s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `g:complex->complex` LH_LOG) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
  MATCH_MP_TAC COMPLEX_DERIVATIVE_UNIQUE_AT THEN
  MAP_EVERY EXISTS_TAC
   [`\s. clog w + h(Cx(&1) - s) + A(Cx(&1) - s) - A s`; `s:complex`] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`f:complex->complex`; `g:complex->complex`; `A:complex->complex`;
      `w:complex`; `h:complex->complex`] RVM_LEFT_LOG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h has_complex_derivative
     complex_derivative g (Cx(&1) - s) / g(Cx(&1) - s)) (at(Cx(&1) - s)) /\
    (A has_complex_derivative complex_derivative A (Cx(&1) - s))
    (at(Cx(&1) - s)) /\
    (A has_complex_derivative complex_derivative A s) (at s) /\
    ((\s. Cx(&1) - s) has_complex_derivative --Cx(&1)) (at s)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`g:complex->complex`; `h:complex->complex`;
                     `{s | Re s > &1 / &2}`] LH_LOG_DERIV) THEN
      ASM_REWRITE_TAC[OPEN_HALFSPACE_RE_GT; IN_ELIM_THM] THEN
      ANTS_TAC THENL
       [ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; SUBSET_UNIV];
        DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[RE_SUB; RE_CX] THEN
        ASM_REAL_ARITH_TAC];
      REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `{s | Re s > &0}` THEN
      ASM_REWRITE_TAC[OPEN_HALFSPACE_RE_GT; IN_ELIM_THM; RE_SUB; RE_CX] THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `{s | Re s > &0}` THEN
      ASM_REWRITE_TAC[OPEN_HALFSPACE_RE_GT; IN_ELIM_THM] THEN
      ASM_REAL_ARITH_TAC;
      COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\s:complex. Cx(&1) - s`; `h:complex->complex`; `--Cx(&1)`;
    `complex_derivative g (Cx(&1) - s) / g(Cx(&1) - s)`; `s:complex`]
   COMPLEX_DIFF_CHAIN_AT) THEN
  MP_TAC(ISPECL
   [`\s:complex. Cx(&1) - s`; `A:complex->complex`; `--Cx(&1)`;
    `complex_derivative A (Cx(&1) - s)`; `s:complex`]
   COMPLEX_DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[o_DEF] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `((\s. clog w + h(Cx(&1) - s) + A(Cx(&1) - s) - A s)
     has_complex_derivative
     Cx(&0) +
     complex_derivative g (Cx(&1) - s) / g(Cx(&1) - s) * --Cx(&1) +
     complex_derivative A (Cx(&1) - s) * --Cx(&1) -
     complex_derivative A s) (at s)`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN
    REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CONST] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The case of the Riemann zeta function: f = g = Z, where                   *)
(* Z(s) = (s - 1) zeta(s) is the entire function rh_zeta_continuation, with  *)
(* w = 1 and the logarithm A = rvm_gamma_log of the factor                   *)
(* (s/2) pi^(-s/2) Gamma(s/2) (RVM_ZETA_HYPOTHESES of                        *)
(* Extras/zero_counting.ml; the zeros of Z in the half-plane Re s > 0 lie on *)
(* the line Re s = 1/2 by the Riemann hypothesis, VK_XI_ZERO_HALF).          *)
(* ------------------------------------------------------------------------- *)

let LF_LOGDERIV_REFLECT = prove
 (`!s. &0 < Re s /\ Re s < &1 / &2
       ==> complex_derivative rh_zeta_continuation s /
           rh_zeta_continuation s =
           --(complex_derivative rh_zeta_continuation (Cx(&1) - s) /
              rh_zeta_continuation (Cx(&1) - s)) -
           complex_derivative rvm_gamma_log (Cx(&1) - s) -
           complex_derivative rvm_gamma_log s`,
  MATCH_MP_TAC LF_LOGDERIV_REFLECT_GENERAL THEN EXISTS_TAC `Cx(&1)` THEN
  REWRITE_TAC[RH_PRIMES_ZETA_XI_HOLOMORPHIC; VK_XI_ZERO_HALF;
              RVM_GAMMA_LOG_HOLOMORPHIC; COMPLEX_MUL_LID; CX_INJ;
              REAL_OF_NUM_EQ; ARITH_EQ; RVM_ZETA_HYPOTHESES]);;

(* ------------------------------------------------------------------------- *)
(* The derivative of the logarithm A = rvm_gamma_log of the gamma factor     *)
(* (Extras/zero_counting.ml). As                                             *)
(*   A(s) = clog(s/2) - (s/2) log pi + lgamma(s/2),                          *)
(* the chain rule gives, for every s off the real numbers s <= 0,            *)
(*   A'(s) = 1/s - log(pi) / 2 + psi(s/2) / 2,                               *)
(* where psi = complex_derivative lgamma is the digamma function             *)
(* (HAS_COMPLEX_DERIVATIVE_CLOG through COMPLEX_DIFF_TAC;                    *)
(* COMPLEX_DIFFERENTIABLE_AT_LGAMMA and COMPLEX_DIFF_CHAIN_AT for the last   *)
(* term).                                                                    *)
(* ------------------------------------------------------------------------- *)

let LF_GAMMA_LOG_DERIV = prove
 (`!s. (Im s = &0 ==> &0 < Re s)
       ==> complex_derivative rvm_gamma_log s =
           inv s - Cx(log pi / &2) +
           complex_derivative lgamma (s / Cx(&2)) / Cx(&2)`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
  GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV) [GSYM ETA_AX] THEN
  REWRITE_TAC[rvm_gamma_log] THEN
  SUBGOAL_THEN `Im(s / Cx(&2)) = &0 ==> &0 < Re(s / Cx(&2))` ASSUME_TAC THENL
   [REWRITE_TAC[RE_DIV_CX; IM_DIV_CX] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN CONJ_TAC THENL
   [COMPLEX_DIFF_TAC THEN ASM_REWRITE_TAC[CX_DIV] THEN
    SUBGOAL_THEN `~(s = Cx(&0))` MP_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
      REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; RE_CX; IM_CX; REAL_LT_REFL];
      CONV_TAC COMPLEX_FIELD];
    MP_TAC(ISPECL
     [`\s:complex. s / Cx(&2)`; `lgamma`; `inv(Cx(&2))`;
      `complex_derivative lgamma (s / Cx(&2))`; `s:complex`]
     COMPLEX_DIFF_CHAIN_AT) THEN
    REWRITE_TAC[o_DEF; HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_FIELD;
        MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_AT_LGAMMA THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[complex_div; COMPLEX_MUL_SYM]]]);;

(* ------------------------------------------------------------------------- *)
(* The logarithm of the absolute value of a point u off the real axis with   *)
(* |Re u| <= 1/2. As |Im u| <= |u| <= |Im u| + 1/2 (COMPLEX_NORM_GE_RE_IM,   *)
(* COMPLEX_NORM_LE_RE_IM),                                                   *)
(*   log |Im u| <= log |u| <= log |Im u| + log(1 + (1/2) / |Im u|)           *)
(*              <= log |Im u| + (1/2) / |Im u|                               *)
(* (LOG_MONO_LE_IMP, LOG_MUL, LOG_LE).                                       *)
(* ------------------------------------------------------------------------- *)

let LF_LOG_NORM_IM = prove
 (`!u. abs(Re u) <= &1 / &2 /\ ~(Im u = &0)
       ==> log(abs(Im u)) <= log(norm u) /\
           log(norm u) <= log(abs(Im u)) + &1 / &2 / abs(Im u)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `u:complex` COMPLEX_NORM_GE_RE_IM) THEN
  MP_TAC(SPEC `u:complex` COMPLEX_NORM_LE_RE_IM) THEN
  DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < abs(Im u) /\ &0 <= &1 / &2 / abs(Im u)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_POS]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `log(abs(Im u) * (&1 + &1 / &2 / abs(Im u)))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_SIMP_TAC[REAL_ADD_LDISTRIB; REAL_DIV_LMUL; REAL_LT_IMP_NZ] THEN
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[LOG_MUL; REAL_ARITH `&0 <= d ==> &0 < &1 + d`;
                 REAL_LE_LADD; LOG_LE]]);;

(* ------------------------------------------------------------------------- *)
(* The principal logarithms of z and 1/2 - z for z = a + i y with            *)
(* 0 <= a <= 1/2 and y /= 0: their sum is 2 log |y| up to (3/2) / |y|.       *)
(* The real part of the sum is log |z| + log |1/2 - z| (RE_CLOG), which      *)
(* lies between 2 log |y| and 2 log |y| + 1 / |y| by LF_LOG_NORM_IM at z     *)
(* and at 1/2 - z; the imaginary part is the sum of the two arguments,       *)
(* which is at most (1/2) / |y| in absolute value by ZO_ARG_PAIR of          *)
(* Extras/zeta_strip_order.ml. And |v| <= |Re v| + |Im v|                    *)
(* (COMPLEX_NORM_LE_RE_IM).                                                  *)
(* ------------------------------------------------------------------------- *)

let LF_CLOG_PAIR = prove
 (`!z. &0 <= Re z /\ Re z <= &1 / &2 /\ ~(Im z = &0)
       ==> norm(clog z + clog(Cx(&1 / &2) - z) - Cx(&2 * log(abs(Im z))))
           <= &3 / &2 / abs(Im z)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `z:complex` ZO_ARG_PAIR) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `Cx(&1 / &2) - z` LF_LOG_NORM_IM) THEN
  MP_TAC(SPEC `z:complex` LF_LOG_NORM_IM) THEN
  ABBREV_TAC `w = Cx(&1 / &2) - z` THEN
  SUBGOAL_THEN `Re w = &1 / &2 - Re z /\ Im w = --(Im z)` STRIP_ASSUME_TAC
  THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[RE_SUB; IM_SUB; RE_CX; IM_CX] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z = Cx(&0)) /\ ~(w = Cx(&0))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `Im`) THEN
    ASM_REWRITE_TAC[IM_CX] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_ABS_NEG; REAL_NEG_EQ_0] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < abs(Im z)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_MUL; GSYM REAL_LE_RDIV_EQ;
               ONCE_REWRITE_RULE[REAL_MUL_SYM] (GSYM REAL_LE_RDIV_EQ)] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `clog z + clog w - Cx(&2 * log(abs(Im z)))`
    COMPLEX_NORM_LE_RE_IM) THEN
  ASM_SIMP_TAC[RE_ADD; RE_SUB; IM_ADD; IM_SUB; RE_CX; IM_CX; RE_CLOG;
               REAL_SUB_RZERO] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The derivative of the logarithm A of the gamma factor at the points       *)
(* s = x + i t and 1 - s, for 0 < x < 1 and |t| >= 2:                        *)
(*   A'(s) + A'(1 - s) = log(|t| / 2 pi) + O(1 / |t|).                       *)
(* Let z = s/2, so that (1 - s)/2 = 1/2 - z, and let C be the constant of    *)
(* LF_DIGAMMA (Extras/digamma_bound.ml): for |Im v| >= 1                     *)
(*   psi(v) = log v - 1 / (2 v) + E(v),                                      *)
(*   |E(v)| <= C / Im(v)^2 <= |C| / |Im v|.                                  *)
(* By LF_GAMMA_LOG_DERIV at s = 2 z and at 1 - s = 2 (1/2 - z), where the    *)
(* imaginary parts of z and 1/2 - z are t/2 and -t/2,                        *)
(*   A'(s) + A'(1 - s) - log(|t| / 2 pi)                                     *)
(*     = (1/2) (E(z) + E(1/2 - z)                                            *)
(*              + (log z + log(1/2 - z) - 2 log(|t| / 2))                    *)
(*              + 1/s + 1/(1 - s)),                                          *)
(* as log(|t| / 2 pi) = log(|t| / 2) - log pi (LOG_DIV). The five terms in   *)
(* the bracket are at most 2 |C| / |t|, 2 |C| / |t|, 3 / |t|                 *)
(* (LF_CLOG_PAIR with |Im z| = |t| / 2), 1 / |t| and 1 / |t| (as |s| and     *)
(* |1 - s| are at least |t|) in absolute value: so 2 |C| + 3 serves.         *)
(* ------------------------------------------------------------------------- *)

let LF_GAMMA_FACTOR_DERIV = prove
 (`?C. !x t. &0 < x /\ x < &1 /\ &2 <= abs t
             ==> norm(complex_derivative rvm_gamma_log (Cx x + ii * Cx t) +
                      complex_derivative rvm_gamma_log
                        (Cx(&1 - x) - ii * Cx t) -
                      Cx(log(abs t / (&2 * pi))))
                 <= C / abs t`,
  X_CHOOSE_THEN `C:real` (LABEL_TAC "dg") LF_DIGAMMA THEN
  EXISTS_TAC `&2 * abs C + &3` THEN
  SUBGOAL_THEN
   `!v. &1 <= abs(Im v)
        ==> norm(complex_derivative lgamma v - (clog v - inv(Cx(&2) * v)))
            <= abs C / abs(Im v)`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:complex` THEN DISCH_TAC THEN
    REMOVE_THEN "dg" (MP_TAC o SPEC `v:complex`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= (b:real)`) THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs C * inv(abs(Im v) pow 2)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[REAL_LE_INV_EQ; REAL_LE_POW_2] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`1`; `2`; `abs(Im v)`] REAL_POW_MONO) THEN
      ASM_REWRITE_TAC[REAL_POW_1] THEN DISCH_THEN MATCH_MP_TAC THEN
      ARITH_TAC];
    REMOVE_THEN "dg" (K ALL_TAC)] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `t:real`] THEN STRIP_TAC THEN
  ABBREV_TAC `z = Cx(x / &2) + ii * Cx(t / &2)` THEN
  ABBREV_TAC `w = Cx(&1 / &2) - z` THEN
  SUBGOAL_THEN
   `Re z = x / &2 /\ Im z = t / &2 /\ Im w = --(t / &2) /\
    Cx x + ii * Cx t = Cx(&2) * z /\
    Cx(&1 - x) - ii * Cx t = Cx(&2) * w`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["w"; "z"] THEN
    REWRITE_TAC[RE_ADD; IM_ADD; RE_SUB; IM_SUB; RE_CX; IM_CX; RE_MUL_II;
                IM_MUL_II; REAL_NEG_0; REAL_ADD_LID; REAL_ADD_RID;
                REAL_SUB_LZERO; CX_SUB; CX_DIV] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `Cx(&2) * w` LF_GAMMA_LOG_DERIV) THEN
  MP_TAC(SPEC `Cx(&2) * z` LF_GAMMA_LOG_DERIV) THEN
  ASM_REWRITE_TAC[IM_MUL_CX; RE_MUL_CX;
                  COMPLEX_FIELD `(Cx(&2) * z) / Cx(&2) = z`] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `w:complex` th) THEN MP_TAC(SPEC `z:complex` th)) THEN
  MP_TAC(SPEC `z:complex` LF_CLOG_PAIR) THEN
  MP_TAC(SPEC `Cx(&2) * z` COMPLEX_NORM_GE_RE_IM) THEN
  MP_TAC(SPEC `Cx(&2) * w` COMPLEX_NORM_GE_RE_IM) THEN
  ASM_REWRITE_TAC[IM_MUL_CX; REAL_ABS_NEG] THEN
  SUBGOAL_THEN
   `&0 < abs t /\ abs(&2 * t / &2) = abs t /\
    abs(&2 * --(t / &2)) = abs t /\ abs(t / &2) = abs t / &2 /\
    ~(t / &2 = &0) /\ &1 <= abs t / &2 /\
    &0 <= x / &2 /\ x / &2 <= &1 / &2`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `norm(inv(Cx(&2) * z)) <= inv(abs t) /\
    norm(inv(Cx(&2) * w)) <= inv(abs t)`
  MP_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_INV] THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `log(abs t / (&2 * pi)) = log(abs t / &2) - log pi`
  SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_INV_MUL; REAL_MUL_ASSOC] THEN
    REWRITE_TAC[GSYM real_div] THEN MATCH_MP_TAC LOG_DIV THEN
    REWRITE_TAC[PI_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun (a,b) -> SPEC_TAC(a,b))
   [`inv(Cx(&2) * z)`,`u1:complex`; `inv(Cx(&2) * w)`,`u2:complex`;
    `complex_derivative lgamma z`,`d1:complex`;
    `complex_derivative lgamma w`,`d2:complex`;
    `clog z`,`c1:complex`; `clog w`,`c2:complex`] THEN
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `(u1 - Cx(log pi / &2) + d1 / Cx(&2)) +
    (u2 - Cx(log pi / &2) + d2 / Cx(&2)) -
    Cx(log(abs t / &2) - log pi) =
    inv(Cx(&2)) *
    ((d1 - (c1 - u1)) + (d2 - (c2 - u2)) +
     (c1 + c2 - Cx(&2 * log(abs t / &2))) + u1 + u2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_SUB; CX_DIV; CX_MUL] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_INV; COMPLEX_NORM_CX;
              REAL_ABS_NUM;
              REAL_ARITH `inv(&2) * n <= b <=> n <= &2 * b`] THEN
  SUBGOAL_THEN
   `abs C / (abs t / &2) + abs C / (abs t / &2) +
    &3 / &2 / (abs t / &2) + inv(abs t) + inv(abs t)
    <= &2 * (&2 * abs C + &3) / abs t`
  MP_TAC THENL
   [MP_TAC(SPEC `abs t` REAL_LT_INV_EQ) THEN
    ASM_REWRITE_TAC[real_div; REAL_INV_MUL; REAL_INV_INV] THEN
    SPEC_TAC(`inv(abs t)`,`i:real`) THEN SPEC_TAC(`abs C`,`k:real`) THEN
    REAL_ARITH_TAC;
    MAP_EVERY (fun (a,b) -> SPEC_TAC(a,b))
     [`&2 * (&2 * abs C + &3) / abs t`,`m:real`;
      `abs C / (abs t / &2)`,`k:real`; `&3 / &2 / (abs t / &2)`,`q:real`;
      `inv(abs t)`,`i:real`; `Cx(&2 * log(abs t / &2))`,`l:complex`] THEN
    CONV_TAC NORM_ARITH]);;

prioritize_real();;
prioritize_num();;
