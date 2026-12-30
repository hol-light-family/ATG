(* ========================================================================= *)
(* The growth of the Dedekind zeta function of a number field, uniformly in  *)
(* the field: its entire continuation is admissible for von Koch's theorem.  *)
(*                                                                           *)
(*   DEDEKIND_ZETA_ADMISSIBLE                                                *)
(*     |- ?C. !(k:A ring) g.                                                 *)
(*            number_field k /\ g holomorphic_on (:complex) /\               *)
(*            (!s. &1 < Re s ==> g s = (s - Cx(&1)) * dedekind_zeta k s)     *)
(*            ==> vk_admissible (n + 1) (d * C pow n)                        *)
(*                              (\s. Cx(exp(&n)) * g s)                      *)
(*   DEDEKIND_ZETA_GROWTH                                                    *)
(*     |- ?C. !(k:A ring) g.                                                 *)
(*            number_field k /\ g holomorphic_on (:complex) /\               *)
(*            (!s. &1 < Re s ==> g s = (s - Cx(&1)) * dedekind_zeta k s)     *)
(*            ==> !s. --(&1 / &2) <= Re s                                    *)
(*                    ==> norm(g s) <=                                       *)
(*                        d * C pow n * (norm s + &1) pow (n + 1)            *)
(*   DEDEKIND_ZETA_LOWER                                                     *)
(*     |- !(k:A ring) g t.                                                   *)
(*            number_field k /\ g holomorphic_on (:complex) /\               *)
(*            (!s. &1 < Re s ==> g s = (s - Cx(&1)) * dedekind_zeta k s)     *)
(*            ==> exp(--(&n)) <= norm(g(Cx(&2) + ii * Cx t))                 *)
(*   DEDEKIND_ZETA_ZERO_HALF                                                 *)
(*     |- !(k:A ring) g s.                                                   *)
(*            number_field k /\ g holomorphic_on (:complex) /\               *)
(*            (!s. &1 < Re s ==> g s = (s - Cx(&1)) * dedekind_zeta k s) /\  *)
(*            g s = Cx(&0) /\ &0 < Re s                                      *)
(*            ==> Re s = &1 / &2                                             *)
(*                                                                           *)
(* In this comment n stands for                                              *)
(* extension_degree (subfield_generated k {},k) I and d for                  *)
(* abs(real_of_int(number_field_discriminant k)); the theorems have these    *)
(* terms written out.                                                        *)
(*                                                                           *)
(* In the usual notation: k is a number field of degree n over Q with the    *)
(* discriminant d_k, zeta_k is its Dedekind zeta function, and g is the      *)
(* entire function with g(s) = (s - 1) zeta_k(s) for Re s > 1. Then, with a  *)
(* constant C that depends on nothing,                                       *)
(*                                                                           *)
(*   |g(s)| <= |d_k| C^n (|s| + 1)^(n + 1)       for Re s >= -1/2,           *)
(*   |g(2 + i t)| >= exp(-n)                     for all real t,             *)
(*   every zero of g with Re s > 0 has Re s = 1/2.                           *)
(*                                                                           *)
(* The first is the convexity bound for zeta_k in the form that shows how it *)
(* depends on the field: the discriminant to the first power and a constant  *)
(* to the power n. The third is the extended Riemann hypothesis, a theorem   *)
(* of this repository (ERH_GRH_DEDEKIND_ZETA_ZEROS of RH/grh_strong_erh.ml), *)
(* so the statements have no hypothesis. Together they are what the general  *)
(* form of von Koch's theorem asks of an entire function                     *)
(* (Extras/von_koch_contour.ml, Extras/von_koch_cesaro.ml): the function     *)
(* f = exp(n) g is admissible with the exponent n + 1 and the constant       *)
(* K = |d_k| C^n, and its zeros in Re s > 0 lie on the critical line. The    *)
(* factor exp(n) is there because the general theorems ask for               *)
(* |f(2 + i t)| >= 1/4, which g itself need not satisfy when n is large; it  *)
(* does not change the logarithmic derivative. The error terms of the        *)
(* theorems on prime ideals that follow from this are uniform in the field   *)
(* because C is. In the statements:                                          *)
(*                                                                           *)
(* - k:A ring with number_field k (ANT/numfield.ml of HOL Light) is a number *)
(*   field; its degree is extension_degree (subfield_generated k {},k) I,    *)
(*   the degree over the prime subfield, and number_field_discriminant k     *)
(*   (ANT/discriminant.ml) is its discriminant, an integer other than 0.     *)
(*                                                                           *)
(* - dedekind_zeta k s (ANT/dedekind_zeta.ml) is the sum over m >= 1 of      *)
(*   (the number of ideals of norm m of the ring of integers) / m^s, for     *)
(*   Re s > 1. No constant is defined for its continuation: the theorems     *)
(*   speak of every entire g that agrees with (s - 1) dedekind_zeta k s on   *)
(*   Re s > 1. There is one (ERH_HECKE_EXISTS_CONTINUATION of                *)
(*   RH/erh_hecke_zeta.ml) and only one.                                     *)
(*                                                                           *)
(* - vk_admissible m K f (Extras/von_koch_zeta.ml) says that f is entire,    *)
(*   K >= 1, norm(f s) <= K * (norm s + &1) pow m for Re s >= 1/10 and       *)
(*   norm(f(Cx(&2) + ii * Cx t)) >= 1/4 for all real t.                      *)
(*                                                                           *)
(* The route is the classical one: the functional equation gives the bound   *)
(* on a line to the left of the critical strip, the Euler product gives it   *)
(* on a line to the right, and the Phragmen-Lindelof principle carries it    *)
(* into the strip. The continuation and the functional equation of zeta_k    *)
(* are due to E. Hecke (1917); here they come from J. Tate's thesis (1950)   *)
(* for the trivial character, as RH/erh_tate_polar.ml has it. The convexity  *)
(* bound with this dependence on the discriminant and the degree is in       *)
(* H. Rademacher, On the Phragmen-Lindelof theorem and some applications     *)
(* (1959); the same dependence, log |d_k| + O(n) for the logarithm of the    *)
(* constant, is that of the estimates of J. C. Lagarias and A. M. Odlyzko,   *)
(* Effective versions of the Chebotarev density theorem (1977). The steps,   *)
(* with G the Gamma factor of k,                                             *)
(*                                                                           *)
(*   G(s) = (pi^(-s/2) Gamma(s/2))^r1 ((2 pi)^(-s) Gamma(s))^r2,             *)
(*                                                                           *)
(* r1 the number of real embeddings and r2 the number of complex places      *)
(* (erh_tate_arch_gamma k {} of RH/erh_tate_arch.ml):                        *)
(*                                                                           *)
(* - The continuation. RH/erh_tate_polar.ml constructs an entire h with      *)
(*   h(s) / (s - 1) the Euler product, as a product h = Q Zt with            *)
(*   Q(s) = 1 / (c0 s G(s)) and an entire Zt that satisfies                  *)
(*   cv Zt(1 - s) = cd |d_k|^s Zt(s) and is O((|s| + 1)^2) in every          *)
(*   vertical strip (ERH_TATE_POLAR_TRIVIAL_DATA_GROWTH). Every g as above   *)
(*   is this h, by the identity theorem (DZG_CONTINUATION_DATA).             *)
(*                                                                           *)
(* - The functional equation in absolute value. The constants c0, cv, cd     *)
(*   are not evaluated by the construction. They are not needed: c0          *)
(*   cancels, and the equation at s = 2 and at s = -1 gives                  *)
(*   cv^2 = cd^2 |d_k|, that is |cv| = |cd| sqrt |d_k| (DZG_FE_MODULUS;      *)
(*   Zt(2) is not 0 because zeta_k(2) is not). So, for Re s > 0, s not 1,    *)
(*                                                                           *)
(*     |g(1 - s)| |1 - s|                                                    *)
(*       = |d_k|^(Re s - 1/2) |s| |G(s)| |1/G(1 - s)| |g(s)|                 *)
(*                                                                           *)
(*   (DEDEKIND_ZETA_FE_NORM). In HOL Light cgamma is 0 at the poles of the   *)
(*   Gamma function and inv(Cx(&0)) = Cx(&0); at the points where 1 - s is   *)
(*   a pole of G both sides are 0.                                           *)
(*                                                                           *)
(* - The Gamma factor on the line Re w = 3/2. A real place contributes       *)
(*   pi^(-3/2) 2^(-1/2) |Gamma(w)| |sin(pi (1 - w) / 2)| to                  *)
(*   |G(w)| |1/G(1 - w)|, by the reflection formula at (1 - w) / 2 and the   *)
(*   duplication formula at w / 2, and a complex place contributes           *)
(*   (2 pi)^(-2) |Gamma(w)|^2 |sin(pi (1 - w))| / pi, by the reflection      *)
(*   formula at 1 - w. With |Gamma(w)| <= 3 |w| exp(-pi |Im w| / 2) on this  *)
(*   line (from the line Re z = 1/2, where the absolute value of Gamma is    *)
(*   known exactly) and |sin z| <= exp(|Im z|) these are at most |w| and     *)
(*   |w|^2 (DZG_GAMMA_RATIO_REAL, DZG_GAMMA_RATIO_COMPLEX), and              *)
(*   r1 + 2 r2 = n: |G(w)| |1/G(1 - w)| <= |w|^n (DEDEKIND_GAMMA_RATIO).     *)
(*   No Stirling formula is used.                                            *)
(*                                                                           *)
(* - The Euler product. For Re s > 1 every partial product of zeta_k(s) is   *)
(*   between exp(-S) and exp(2 S), S the sum of N(P)^(-Re s) over its prime  *)
(*   ideals P (DZG_EULER_FACTOR). At most n prime ideals lie over a          *)
(*   rational prime p, and their norms are at least p, so S is at most n     *)
(*   times the sum of m^(-Re s) over m >= 2 (DZG_PRIME_IDEAL_SUM,            *)
(*   DZG_EULER_BOUNDS). That sum is at most 2 for Re s >= 3/2 and at most 1  *)
(*   for Re s = 2: |zeta_k(s)| <= exp(4)^n for Re s >= 3/2                   *)
(*   (DZG_ZETA_RIGHT, DEDEKIND_ZETA_RIGHT) and                               *)
(*   |zeta_k(2 + i t)| >= exp(-n) (DZG_ZETA_LOWER).                          *)
(*                                                                           *)
(* - The bound in the strip -1/2 <= Re s <= 3/2 that the Phragmen-Lindelof   *)
(*   principle needs to begin with: |g(s)| <= A exp(D |Im s|), with A and D  *)
(*   that depend on k (DEDEKIND_ZETA_APRIORI). It comes from the growth of   *)
(*   Zt and from 1 / Gamma(z) = Gamma(2 - z) sin(pi (z - 1)) / (pi (z - 1))  *)
(*   with |sin z| <= |z| exp(|Im z|) (DZG_RECIP_CGAMMA_LEFT,                 *)
(*   DZG_GAMMA_INV_STRIP); near s = 0, where Q is not given by its formula,  *)
(*   g is bounded because it is continuous.                                  *)
(*                                                                           *)
(* - The growth. On the line Re s = -1/2 the functional equation at          *)
(*   w = 1 - s and the two bounds on the line Re w = 3/2 give                *)
(*   |g(s)| <= |d_k| exp(4)^n |1 - s|^(n + 1), and there |1 - s| = |s + 2|.  *)
(*   So g(s) / (s + 2)^(n + 1) is at most |d_k| exp(4)^n on both lines       *)
(*   Re s = -1/2 and Re s = 3/2, hence in the strip between them             *)
(*   (PHRAGMEN_LINDELOF_VERTICAL_STRIP of Multivariate/mellin.ml), and       *)
(*   |s + 2| <= 2 (|s| + 1). To the right of the strip the Euler product     *)
(*   bounds g. This is DZG_GROWTH_EXPLICIT, with C = 4 exp(4).               *)
(*                                                                           *)
(* - Admissible: |d_k| >= 1 because the discriminant is an integer other     *)
(*   than 0 (DZG_DISCRIMINANT_GE_1), and exp(n) exp(-n) = 1 >= 1/4. The      *)
(*   constant of DEDEKIND_ZETA_ADMISSIBLE is 4 exp(5).                       *)
(*                                                                           *)
(* For k = Q, in any encoding, n = 1 and |d_k| = 1, and the first bound is   *)
(* |(s - 1) zeta(s)| <= C (|s| + 1)^2.                                       *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*                                                                           *)
(*   DZG_NORM_CSIN_LE          |sin z| <= exp(|Im z|)                        *)
(*   DZG_NORM_CSIN_LE_MUL      |sin z| <= exp(|Im z|) |z|                    *)
(*   DZG_CGAMMA_LINE           |Gamma(w)| exp(pi |Im w| / 2) <= 3 |w| on the *)
(*                             line Re w = 3/2                               *)
(*   DZG_RECIP_CGAMMA          1 / Gamma(z) = Gamma(1 - z) sin(pi z) / pi    *)
(*                             for Re z < 1                                  *)
(*   DZG_GAMMA_RATIO_REAL      a real place on the line Re w = 3/2           *)
(*   DZG_GAMMA_RATIO_COMPLEX   a complex place on that line                  *)
(*   DZG_PLACES_DEGREE         r1 + 2 r2 = n                                 *)
(*   DZG_GAMMA_FACTOR          G as a product of two powers                  *)
(*   DEDEKIND_GAMMA_RATIO      |G(w)| |1/G(1 - w)| <= |w|^n for Re w = 3/2   *)
(*   DZG_RECIP_CGAMMA_LEFT     |1 / Gamma(z)| <= A exp(pi |Im z|) for        *)
(*                             a <= Re z <= 3/2                              *)
(*   DZG_GAMMA_INV_STRIP       |1 / G(s)| <= A exp(D |Im s|) for             *)
(*                             -1/2 <= Re s <= 3/2                           *)
(*   DZG_EULER_FACTOR          exp(-|x|) <= |1 / (1 - x)| <= exp(2 |x|) for  *)
(*                             |x| <= 1/2                                    *)
(*   DZG_PRIME_IDEALS_BOUNDED  the prime ideals of norm at most N and the    *)
(*                             rational primes below them                    *)
(*   DZG_PRIME_IDEAL_SUM       a sum of f(N(P)) over these is at most n      *)
(*                             times the sum of f over 2..N, for a           *)
(*                             decreasing f >= 0                             *)
(*   DZG_EULER_TERM            DZG_EULER_FACTOR for x = m^(-s)               *)
(*   DZG_EULER_BOUNDS          zeta_k(s) between exp(-n B) and exp(2 n B)    *)
(*   DZG_ZETA_RIGHT            |zeta_k(s)| <= exp(4)^n for Re s >= 3/2       *)
(*   DEDEKIND_ZETA_RIGHT       the same with a constant C                    *)
(*   DZG_ZETA_LOWER            |zeta_k(2 + i t)| >= exp(-n)                  *)
(*   DZG_DISCRIMINANT_GE_1     |d_k| >= 1                                    *)
(*   DZG_FE_MODULUS            the absolute value of the constant of a       *)
(*                             functional equation cv Zt(1 - s) =            *)
(*                             cd N^s Zt(s)                                  *)
(*   DZG_CONTINUATION_DATA     every continuation is Q Zt                    *)
(*   DEDEKIND_ZETA_FE_NORM     the functional equation in absolute value     *)
(*   DEDEKIND_ZETA_APRIORI     |g(s)| <= A exp(D |Im s|) in the strip        *)
(*   DZG_SHIFT                 |s + 2| >= 1 for Re s >= -1/2                 *)
(*   DZG_GROWTH_EXPLICIT       the growth with C = 4 exp(4)                  *)
(*                                                                           *)
(* Needs: RH/erh_tate_polar.ml (ERH_TATE_POLAR_TRIVIAL_DATA_GROWTH,          *)
(* ERH_TATE_POLAR_EULER_DEDEKIND), RH/erh_dedekind_zeta.ml                   *)
(* (ERH_IS_CONTINUATION_EQ_OF_AGREES), RH/erh_tate_arch.ml (the Gamma        *)
(* factor, ERH_TATE_ARCH_GAMMA_NONZERO), RH/erh_hecke_prime.ml               *)
(* (ERH_HECKE_PRIME_NORM_FACTS), RH/grh_strong_erh.ml                        *)
(* (ERH_GRH_DEDEKIND_ZETA_ZEROS), RH/grh_sharp_zero.ml                       *)
(* (ERH_GRH_SHARP_CARD_PLACES), Tensor/tr_arith_place_value.ml and           *)
(* Tensor/tr_arith_place_below.ml (the finite places over a rational prime:  *)
(* TR_ARITH_FIN_PLACE_FINITE_RES_PRIME, TR_ARITH_CARD_P_PLACES_LE), and      *)
(* Extras/von_koch_zeta.ml (vk_admissible). Of HOL Light:                    *)
(* Multivariate/gamma.ml and Multivariate/mellin.ml (the Gamma function,     *)
(* PHRAGMEN_LINDELOF_VERTICAL_STRIP), ANT/numfield.ml,                       *)
(* ANT/complex_embeddings.ml and ANT/infinite_places.ml (the degree and the  *)
(* embeddings), ANT/discriminant.ml (NUMBER_FIELD_DISCRIMINANT_NONZERO),     *)
(* ANT/classgroup.ml (NUMBER_FIELD_FINITE_PRIME_IDEALS_BOUNDED_NORM),        *)
(* ANT/dedekind_zeta.ml (DEDEKIND_ZETA_EULER_PRODUCT), Sieve/nt.ml           *)
(* (SUM_INV_SQUARE_TAIL) and Sieve/dseries.ml (SUM_RPOW_TAIL).               *)
(* Priority: complex.                                                        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/grh_strong_erh.ml";;
type_invention_error := false;;
needs "RH/grh_sharp_zero.ml";;
needs "RH/erh_dedekind_zeta.ml";;
needs "RH/erh_tate_arch.ml";;
needs "RH/erh_tate_polar.ml";;
needs "RH/erh_hecke_prime.ml";;
needs "Tensor/tr_arith_place_value.ml";;
needs "Tensor/tr_arith_place_below.ml";;
type_invention_error := false;;
needs "Multivariate/gamma.ml";;
needs "Multivariate/mellin.ml";;
needs "ANT/numfield.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "Sieve/nt.ml";;
needs "Sieve/dseries.ml";;
type_invention_error := false;;
needs "Extras/von_koch_zeta.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The sine and the Gamma function.                                          *)
(*                                                                           *)
(* DZG_NORM_CSIN_LE, DZG_NORM_CSIN_LE_MUL: from the exponential form of the  *)
(* sine and from the first term of its Taylor series (TAYLOR_CSIN_RAW).      *)
(* DZG_CGAMMA_LINE: Gamma(w) = (w - 1) Gamma(w - 1), and w - 1 is on the     *)
(* line Re z = 1/2 (NORM_CGAMMA_HALF_LINE_BOUND).                            *)
(* DZG_RECIP_CGAMMA: the reflection formula CGAMMA_REFLECTION, read as a     *)
(* formula for 1 / Gamma(z). For Re z < 1 it holds at the poles of Gamma as  *)
(* well: there cgamma z = Cx(&0), and sin(pi z) = 0.                         *)
(* ------------------------------------------------------------------------- *)

let DZG_NORM_CSIN_LE = prove
 (`!z. norm(csin z) <= exp(abs(Im z))`,
  GEN_TAC THEN
  REWRITE_TAC[csin; COMPLEX_NORM_DIV; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
              COMPLEX_NORM_II; REAL_ABS_NUM; REAL_MUL_RID] THEN
  MP_TAC(NORM_ARITH
   `norm(cexp(ii * z) - cexp(--ii * z)) <=
    norm(cexp(ii * z)) + norm(cexp(--ii * z))`) THEN
  REWRITE_TAC[NORM_CEXP; COMPLEX_MUL_LNEG; RE_NEG; RE_MUL_II;
              REAL_NEG_NEG] THEN
  MP_TAC(SPECL [`--Im z`; `abs(Im z)`] REAL_EXP_MONO_LE) THEN
  MP_TAC(SPECL [`Im z`; `abs(Im z)`] REAL_EXP_MONO_LE) THEN
  REAL_ARITH_TAC);;

let DZG_NORM_CSIN_LE_MUL = prove
 (`!z. norm(csin z) <= exp(abs(Im z)) * norm z`,
  GEN_TAC THEN MP_TAC(SPECL [`0`; `z:complex`] TAYLOR_CSIN_RAW) THEN
  REWRITE_TAC[VSUM_SING_NUMSEG; ODD; COMPLEX_SUB_RZERO; FACT; ADD_CLAUSES;
              REAL_POW_1; REAL_DIV_1]);;

let DZG_CGAMMA_LINE = prove
 (`!w. Re w = &3 / &2
       ==> norm(cgamma w) * exp(pi / &2 * abs(Im w)) <= &3 * norm w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(w - Cx(&1) = Cx(&0))` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    ASM_REWRITE_TAC[RE_SUB; RE_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `w - Cx(&1)` CGAMMA_RECURRENCE) THEN
  ASM_REWRITE_TAC[COMPLEX_RING `w - Cx(&1) + Cx(&1) = w`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  MP_TAC(SPEC `w - Cx(&1)` NORM_CGAMMA_HALF_LINE_BOUND) THEN
  ASM_REWRITE_TAC[RE_SUB; RE_CX; IM_SUB; IM_CX; REAL_SUB_RZERO] THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_LNEG; REAL_EXP_NEG; GSYM real_div] THEN
  SIMP_TAC[REAL_LE_RDIV_EQ; REAL_EXP_POS_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `norm(w - Cx(&1)) <= norm w` ASSUME_TAC THENL
   [REWRITE_TAC[complex_norm] THEN MATCH_MP_TAC SQRT_MONO_LE THEN
    ASM_REWRITE_TAC[RE_SUB; IM_SUB; RE_CX; IM_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_SIMP_TAC[NORM_POS_LE; REAL_LE_MUL; REAL_EXP_POS_LE]);;

let DZG_RECIP_CGAMMA = prove
 (`!z. Re z < &1
       ==> inv(cgamma z) = cgamma(Cx(&1) - z) * csin(Cx pi * z) / Cx pi`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `z:complex` CGAMMA_REFLECTION) THEN
  MP_TAC(SPEC `Cx(&1) - z` CGAMMA_NONZERO_RE_POS) THEN
  ASM_REWRITE_TAC[RE_SUB; RE_CX; REAL_SUB_LT] THEN
  SUBGOAL_THEN `~(Cx pi = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ; PI_NZ]; ALL_TAC] THEN
  ASM_CASES_TAC `csin(Cx pi * z) = Cx(&0)` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[complex_div; COMPLEX_INV_0; COMPLEX_MUL_RZERO;
                COMPLEX_MUL_LZERO; COMPLEX_ENTIRE; COMPLEX_INV_EQ_0] THEN
    CONV_TAC TAUT;
    POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The Gamma factor on the line Re w = 3/2.                                  *)
(*                                                                           *)
(* DZG_GAMMA_RATIO_REAL: for g(s) = pi^(-s/2) Gamma(s/2),                    *)
(*   g(w) / g(1 - w) = pi^(-w - 1/2) 2^(1 - w) sqrt(pi) Gamma(w)             *)
(*                     sin(pi (1 - w) / 2)                                   *)
(* by DZG_RECIP_CGAMMA at (1 - w) / 2 and CGAMMA_LEGENDRE at w / 2; its      *)
(* absolute value is at most (1/pi)^2 sqrt(pi) 3 |w| <= |w|.                 *)
(* DZG_GAMMA_RATIO_COMPLEX: for g(s) = (2 pi)^(-s) Gamma(s),                 *)
(*   g(w) / g(1 - w) = (2 pi)^(1 - 2 w) Gamma(w)^2 sin(pi (1 - w)) / pi,     *)
(* of absolute value at most (2 pi)^(-2) 9 |w|^2 / pi <= |w|^2.              *)
(* DZG_GAMMA_FACTOR: G(s) is the r1-th power of the factor of a real place   *)
(* times the r2-th power of the factor of a complex place.                   *)
(* DEDEKIND_GAMMA_RATIO: the product over the places, with r1 + 2 r2 = n     *)
(* (DZG_PLACES_DEGREE, from CARD_INFINITE_PLACES of ANT/infinite_places.ml   *)
(* and ERH_GRH_SHARP_CARD_PLACES).                                           *)
(* ------------------------------------------------------------------------- *)

let DZG_GAMMA_RATIO_REAL = prove
 (`!w. Re w = &3 / &2
       ==> norm(erh_tate_arch_gamma_r 0 w) *
           norm(inv(erh_tate_arch_gamma_r 0 (Cx(&1) - w))) <= norm w`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[erh_tate_arch_gamma_r; COMPLEX_ADD_RID] THEN
  SUBGOAL_THEN
   `(Cx pi cpow (--(w / Cx(&2))) * cgamma(w / Cx(&2))) *
    inv(Cx pi cpow (--((Cx(&1) - w) / Cx(&2))) *
        cgamma((Cx(&1) - w) / Cx(&2))) =
    Cx pi cpow (--(w / Cx(&2)) + (Cx(&1) - w) / Cx(&2)) * inv(Cx pi) *
    Cx(&2) cpow (Cx(&1) - w) * Cx(sqrt pi) *
    cgamma w * csin(Cx pi * (Cx(&1) - w) / Cx(&2))`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `(Cx(&1) - w) / Cx(&2)` DZG_RECIP_CGAMMA) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RE_DIV_CX; RE_SUB; RE_CX] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_FIELD
     `Cx(&1) - (Cx(&1) - w) / Cx(&2) = w / Cx(&2) + Cx(&1) / Cx(&2)`] THEN
    DISCH_TAC THEN
    MP_TAC(SPEC `w / Cx(&2)` CGAMMA_LEGENDRE) THEN
    REWRITE_TAC[COMPLEX_FIELD `Cx(&2) * w / Cx(&2) = w`] THEN
    ASM_REWRITE_TAC[COMPLEX_INV_MUL; CPOW_ADD; CPOW_NEG; COMPLEX_INV_INV] THEN
    REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM COMPLEX_NORM_MUL] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_INV; COMPLEX_NORM_CX] THEN
  SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; PI_POS; REAL_OF_NUM_LT; ARITH] THEN
  ASM_REWRITE_TAC[RE_ADD; RE_NEG; RE_DIV_CX; RE_SUB; RE_CX] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  ABBREV_TAC `tt = abs(Im w)` THEN
  MP_TAC(SPEC `w:complex` DZG_CGAMMA_LINE) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `Cx pi * (Cx(&1) - w) / Cx(&2)` DZG_NORM_CSIN_LE) THEN
  REWRITE_TAC[IM_MUL_CX; IM_DIV_CX; IM_SUB; IM_CX; REAL_ABS_MUL;
              REAL_ABS_DIV; REAL_ABS_NUM; REAL_SUB_LZERO; REAL_ABS_NEG] THEN
  ASM_REWRITE_TAC[MATCH_MP (REAL_ARITH `&0 < x ==> abs x = x`) PI_POS;
                  REAL_MUL_LNEG; REAL_MUL_LID; REAL_EXP_NEG] THEN
  SIMP_TAC[EXP_LOG; PI_POS] THEN
  REWRITE_TAC[REAL_ARITH `pi * tt / &2 = pi / &2 * tt`] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `norm(cgamma w) * norm(csin(Cx pi * (Cx(&1) - w) / Cx(&2))) <=
    &3 * norm w`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `norm(cgamma w) * exp(pi / &2 * tt)` THEN
    ASM_SIMP_TAC[REAL_LE_LMUL; NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `inv pi <= &1 / &3 /\ &0 <= inv pi /\
    exp(-- &1 / &2 * log(&2)) <= &1 /\ abs(sqrt pi) <= &2`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_INV_EQ; PI_POS_LE] THEN REPEAT CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `inv(&3)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_INV2 THEN MP_TAC PI_APPROX_32 THEN
        REAL_ARITH_TAC;
        CONV_TAC REAL_RAT_REDUCE_CONV];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
      REWRITE_TAC[REAL_EXP_MONO_LE] THEN
      MP_TAC(SPEC `&2` LOG_POS) THEN REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `&0 <= s /\ s <= &2 ==> abs s <= &2`) THEN
      SIMP_TAC[SQRT_POS_LE; PI_POS_LE] THEN
      MATCH_MP_TAC REAL_LE_LSQRT THEN MP_TAC PI_APPROX_32 THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `(g * n) * i * i * x * s <= (&3 * a) * &1 / &3 * &1 / &3 * &1 * &2 /\
    &0 <= a
    ==> i * i * x * s * g * n <= a`) THEN
  REWRITE_TAC[NORM_POS_LE] THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
         REPEAT CONJ_TAC) THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
  ASM_REWRITE_TAC[NORM_POS_LE; REAL_EXP_POS_LE; REAL_ABS_POS]);;

let DZG_GAMMA_RATIO_COMPLEX = prove
 (`!w. Re w = &3 / &2
       ==> norm(Cx(&2 * pi) cpow (--w) * cgamma w) *
           norm(inv(Cx(&2 * pi) cpow (--(Cx(&1) - w)) *
                    cgamma(Cx(&1) - w))) <= norm w pow 2`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(Cx(&2 * pi) cpow (--w) * cgamma w) *
    inv(Cx(&2 * pi) cpow (--(Cx(&1) - w)) * cgamma(Cx(&1) - w)) =
    Cx(&2 * pi) cpow (--w + (Cx(&1) - w)) * inv(Cx pi) *
    cgamma w * cgamma w * csin(Cx pi * (Cx(&1) - w))`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `Cx(&1) - w` DZG_RECIP_CGAMMA) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RE_SUB; RE_CX] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_RING `Cx(&1) - (Cx(&1) - w) = w`] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_INV_MUL; CPOW_ADD; CPOW_NEG; COMPLEX_INV_INV] THEN
    REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * pi /\ &3 <= &2 * pi` STRIP_ASSUME_TAC THENL
   [MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM COMPLEX_NORM_MUL] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_INV; COMPLEX_NORM_CX] THEN
  ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX] THEN
  ASM_REWRITE_TAC[RE_ADD; RE_NEG; RE_SUB; RE_CX] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  ABBREV_TAC `tt = abs(Im w)` THEN
  MP_TAC(SPEC `w:complex` DZG_CGAMMA_LINE) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `Cx pi * (Cx(&1) - w)` DZG_NORM_CSIN_LE) THEN
  REWRITE_TAC[IM_MUL_CX; IM_SUB; IM_CX; REAL_ABS_MUL;
              REAL_SUB_LZERO; REAL_ABS_NEG] THEN
  ASM_REWRITE_TAC[MATCH_MP (REAL_ARITH `&0 < x ==> abs x = x`) PI_POS] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `norm(cgamma w) * norm(cgamma w) * norm(csin(Cx pi * (Cx(&1) - w))) <=
    (&3 * norm w) * &3 * norm w`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(SPEC `exp(pi / &2 * tt)` (REAL_ARITH
     `!e. g * g * n <= g * g * e * e /\
          (g * e) * (g * e) <= (&3 * a) * &3 * a
          ==> g * g * n <= (&3 * a) * &3 * a`)) THEN
    CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE]) THEN
      REWRITE_TAC[GSYM REAL_EXP_ADD;
                  REAL_ARITH `pi / &2 * tt + pi / &2 * tt = pi * tt`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE; REAL_EXP_POS_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `exp(-- &2 * log(&2 * pi)) <= &1 / &3 /\
    inv pi <= &1 / &3 /\ &0 <= inv pi`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_INV_EQ; PI_POS_LE] THEN CONJ_TAC THEN
    TRANS_TAC REAL_LE_TRANS `inv(&3)` THEN
    (CONJ_TAC THENL [ALL_TAC; CONV_TAC REAL_RAT_REDUCE_CONV]) THENL
     [TRANS_TAC REAL_LE_TRANS `exp(--(log(&2 * pi)))` THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_EXP_MONO_LE] THEN
        MP_TAC(SPEC `&2 * pi` LOG_POS) THEN ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[REAL_EXP_NEG; EXP_LOG] THEN
        MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_INV2 THEN MP_TAC PI_APPROX_32 THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `(g * g * n) * x * i <= ((&3 * a) * &3 * a) * &1 / &3 * &1 / &3
    ==> x * i * g * g * n <= a pow 2`) THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
         REPEAT CONJ_TAC) THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
  ASM_REWRITE_TAC[NORM_POS_LE; REAL_EXP_POS_LE]);;

let DZG_PLACES_DEGREE = prove
 (`!k:A ring.
        number_field k
        ==> CARD(real_embeddings k) + 2 * CARD(complex_infinite_places k) =
            extension_degree (subfield_generated k {},k) I`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CARD_INFINITE_PLACES) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ERH_GRH_SHARP_CARD_PLACES) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  REWRITE_TAC[HAS_SIZE] THEN REPEAT STRIP_TAC THEN ASM_ARITH_TAC);;

let DZG_GAMMA_FACTOR = prove
 (`!(k:A ring) s.
        number_field k
        ==> erh_tate_arch_gamma k {} s =
            erh_tate_arch_gamma_r 0 s pow CARD(real_embeddings k) *
            (Cx(&2 * pi) cpow (--s) * cgamma s) pow
            CARD(complex_infinite_places k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ERH_TATE_ARCH_REAL_EMBEDDINGS) THEN
  ASM_SIMP_TAC[erh_tate_arch_gamma; NOT_IN_EMPTY; CPRODUCT_CONST]);;

let DEDEKIND_GAMMA_RATIO = prove
 (`!(k:A ring) w.
        number_field k /\ Re w = &3 / &2
        ==> norm(erh_tate_arch_gamma k {} w) *
            norm(inv(erh_tate_arch_gamma k {} (Cx(&1) - w)))
            <= norm w pow (extension_degree (subfield_generated k {},k) I)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP DZG_PLACES_DEGREE) THEN
  ASM_SIMP_TAC[DZG_GAMMA_FACTOR] THEN
  MP_TAC(SPEC `w:complex` DZG_GAMMA_RATIO_COMPLEX) THEN
  MP_TAC(SPEC `w:complex` DZG_GAMMA_RATIO_REAL) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
   [`Cx(&2 * pi) cpow (--(Cx(&1) - w)) * cgamma(Cx(&1) - w)`,`c2:complex`;
    `Cx(&2 * pi) cpow (--w) * cgamma w`,`c1:complex`;
    `erh_tate_arch_gamma_r 0 (Cx(&1) - w)`,`r2:complex`;
    `erh_tate_arch_gamma_r 0 w`,`r1:complex`] THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_INV_MUL; COMPLEX_NORM_MUL; GSYM COMPLEX_POW_INV;
              COMPLEX_NORM_POW; REAL_POW_ADD; GSYM REAL_POW_POW] THEN
  ONCE_REWRITE_TAC[REAL_ARITH
   `((a:real) * b) * (c * d) = (a * c) * (b * d)`] THEN
  REWRITE_TAC[GSYM REAL_POW_MUL] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THEN
  (MATCH_MP_TAC REAL_POW_LE ORELSE MATCH_MP_TAC REAL_POW_LE2) THEN
  ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* The reciprocal of the Gamma factor in a vertical strip.                   *)
(*                                                                           *)
(* DZG_RECIP_CGAMMA_LEFT: for z other than 1,                                *)
(*   1 / Gamma(z) = Gamma(2 - z) sin(pi (z - 1)) / (pi (z - 1)),             *)
(* by the recurrence and DZG_RECIP_CGAMMA at z - 1; Gamma(2 - z) is bounded  *)
(* for 1/2 <= Re(2 - z) <= 2 - a (NORM_CGAMMA_VERTICAL_STRIP) and            *)
(* |sin(pi (z - 1))| <= exp(pi |Im z|) pi |z - 1|.                           *)
(* DZG_GAMMA_INV_STRIP: each of the r1 + r2 factors of 1 / G(s) is at most   *)
(* K exp(pi |Im s|) in the strip -1/2 <= Re s <= 3/2.                        *)
(* ------------------------------------------------------------------------- *)

let DZG_RECIP_CGAMMA_LEFT = prove
 (`!a. ?A. &0 <= A /\
           !z. a <= Re z /\ Re z <= &3 / &2
               ==> norm(inv(cgamma z)) <= A * exp(pi * abs(Im z))`,
  GEN_TAC THEN EXISTS_TAC `&1 + gamma(&1 / &2) + abs(gamma(&2 - a))` THEN
  MP_TAC(SPEC `&1 / &2` GAMMA_POS_LT) THEN
  CONV_TAC(LAND_CONV(LAND_CONV REAL_RAT_REDUCE_CONV)) THEN REWRITE_TAC[] THEN
  DISCH_TAC THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
  ASM_CASES_TAC `z = Cx(&1)` THENL
   [ASM_REWRITE_TAC[CGAMMA_1; COMPLEX_INV_1; COMPLEX_NORM_CX; IM_CX;
                    REAL_ABS_NUM; REAL_MUL_RZERO; REAL_EXP_0;
                    REAL_MUL_RID] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z - Cx(&1) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_SUB_0]; ALL_TAC] THEN
  MP_TAC(SPEC `z - Cx(&1)` CGAMMA_RECURRENCE) THEN
  ASM_REWRITE_TAC[COMPLEX_RING `z - Cx(&1) + Cx(&1) = z`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC `z - Cx(&1)` DZG_RECIP_CGAMMA) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RE_SUB; RE_CX] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_INV_MUL;
              COMPLEX_RING `Cx(&1) - (z - Cx(&1)) = Cx(&2) - z`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_DIV; COMPLEX_NORM_INV;
              COMPLEX_NORM_CX] THEN
  MP_TAC(SPEC `Cx pi * (z - Cx(&1))` DZG_NORM_CSIN_LE_MUL) THEN
  REWRITE_TAC[IM_MUL_CX; IM_SUB; IM_CX; REAL_SUB_RZERO; REAL_ABS_MUL;
              COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  REWRITE_TAC[MATCH_MP (REAL_ARITH `&0 < x ==> abs x = x`) PI_POS] THEN
  MP_TAC(SPECL [`&1 / &2`; `&2 - a`; `Cx(&2) - z`]
    NORM_CGAMMA_VERTICAL_STRIP) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RE_SUB; RE_CX] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `~(pi = &0) /\ ~(norm(z - Cx(&1)) = &0)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[PI_NZ; COMPLEX_NORM_ZERO]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `(gamma(&1 / &2) + gamma(&2 - a)) * exp(pi * abs(Im z))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    ASM_REAL_ARITH_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `inv(norm(z - Cx(&1))) * norm(cgamma(Cx(&2) - z)) *
    (exp(pi * abs(Im z)) * pi * norm(z - Cx(&1))) / pi` THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN
           REWRITE_TAC[REAL_LE_INV_EQ; NORM_POS_LE]) THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ; PI_POS];
    MATCH_MP_TAC(REAL_ARITH
     `i * g * (e * p * u) / p = g * e /\ g * e <= b * e
      ==> i * g * (e * p * u) / p <= b * e`) THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `~(norm(z - Cx(&1)) = &0)` THEN
      UNDISCH_TAC `~(pi = &0)` THEN CONV_TAC REAL_FIELD;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE]]]);;

let DZG_GAMMA_INV_STRIP = prove
 (`!k:A ring.
        number_field k
        ==> ?A D. &0 <= A /\ &0 <= D /\
                  !s. --(&1 / &2) <= Re s /\ Re s <= &3 / &2
                      ==> norm(inv(erh_tate_arch_gamma k {} s)) <=
                          A * exp(D * abs(Im s))`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `A1:real` STRIP_ASSUME_TAC
   (SPEC `--(&1 / &2)` DZG_RECIP_CGAMMA_LEFT) THEN
  ABBREV_TAC `K = exp(&2 * log(&2 * pi)) * A1` THEN
  ABBREV_TAC
   `m = CARD(real_embeddings (k:A ring)) +
        CARD(complex_infinite_places k)` THEN
  MAP_EVERY EXISTS_TAC [`(K:real) pow m`; `&m * pi`] THEN
  SUBGOAL_THEN `&0 <= K` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_POW_LE; REAL_LE_MUL; REAL_POS; PI_POS_LE] THEN
  X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < pi /\ &0 < &2 * pi /\ &0 <= log pi /\ log pi <= log(&2 * pi)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[PI_POS] THEN REPEAT CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC LOG_POS; MATCH_MP_TAC LOG_MONO_LE_IMP] THEN
    MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(inv(erh_tate_arch_gamma_r 0 s)) <= K * exp(pi * abs(Im s)) /\
    norm(inv(Cx(&2 * pi) cpow (--s) * cgamma s)) <= K * exp(pi * abs(Im s))`
  MP_TAC THENL
   [REWRITE_TAC[erh_tate_arch_gamma_r; COMPLEX_ADD_RID; COMPLEX_INV_MUL;
                CPOW_NEG; COMPLEX_INV_INV; COMPLEX_NORM_MUL] THEN
    ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; RE_DIV_CX] THEN
    EXPAND_TAC "K" THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_EXP_POS_LE; NORM_POS_LE; REAL_EXP_MONO_LE] THENL
     [CONJ_TAC THENL
       [MP_TAC(SPECL [`Re s / &2`; `&3 / &4`; `log pi`] REAL_LE_RMUL) THEN
        ASM_REAL_ARITH_TAC;
        TRANS_TAC REAL_LE_TRANS `A1 * exp(pi * abs(Im(s / Cx(&2))))` THEN
        CONJ_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[RE_DIV_CX] THEN
          ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_LMUL THEN
          ASM_REWRITE_TAC[REAL_EXP_MONO_LE; IM_DIV_CX] THEN
          MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[PI_POS_LE] THEN
          REAL_ARITH_TAC]];
      CONJ_TAC THENL
       [MP_TAC(SPECL [`Re s`; `&2`; `log(&2 * pi)`] REAL_LE_RMUL) THEN
        ASM_REAL_ARITH_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DZG_GAMMA_FACTOR] THEN
  SPEC_TAC(`Cx(&2 * pi) cpow (--s) * cgamma s`,`c1:complex`) THEN
  SPEC_TAC(`erh_tate_arch_gamma_r 0 s`,`r1:complex`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC; REAL_EXP_N; GSYM REAL_POW_MUL] THEN
  REWRITE_TAC[COMPLEX_INV_MUL; COMPLEX_NORM_MUL; GSYM COMPLEX_POW_INV;
              COMPLEX_NORM_POW] THEN
  EXPAND_TAC "m" THEN REWRITE_TAC[REAL_POW_ADD] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THEN
  (MATCH_MP_TAC REAL_POW_LE ORELSE MATCH_MP_TAC REAL_POW_LE2) THEN
  ASM_REWRITE_TAC[NORM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* The Euler product of the Dedekind zeta function.                          *)
(*                                                                           *)
(* DZG_EULER_FACTOR: 1 - |x| <= |1 - x| <= 1 + |x|, 1 + t <= exp(t), and     *)
(* 1 / (1 - t) <= 1 + 2 t for 0 <= t <= 1/2.                                 *)
(* DZG_PRIME_IDEALS_BOUNDED: the nonzero prime ideals P of norm at most N    *)
(* are finitely many; each lies over a rational prime                        *)
(* p = tr_arith_fin_place_res_prime k P with 2 <= p <= N(P)                  *)
(* (ERH_HECKE_PRIME_NORM_FACTS).                                             *)
(* DZG_PRIME_IDEAL_SUM: the sum is grouped by p (SUM_GROUP); at most n prime *)
(* ideals lie over p (TR_ARITH_CARD_P_PLACES_LE).                            *)
(* DZG_EULER_TERM: DZG_EULER_FACTOR at x = m^(-s), where                     *)
(* |x| = m^(-Re s) <= 1/2 for m >= 2 and Re s > 1.                           *)
(* DZG_EULER_BOUNDS: the bounds hold for every partial product of            *)
(* DEDEKIND_ZETA_EULER_PRODUCT, hence for the limit.                         *)
(* DZG_ZETA_RIGHT: the sum of m^(-3/2) over m >= 2 is at most 2              *)
(* (SUM_RPOW_TAIL); DEDEKIND_ZETA_RIGHT is the same with a constant chosen   *)
(* before the field. DZG_ZETA_LOWER: the sum of m^(-2) over m >= 2 is at     *)
(* most 1 (SUM_INV_SQUARE_TAIL).                                             *)
(* ------------------------------------------------------------------------- *)

let DZG_EULER_FACTOR = prove
 (`!x. norm x <= &1 / &2
       ==> exp(--(norm x)) <= norm(inv(Cx(&1) - x)) /\
           norm(inv(Cx(&1) - x)) <= exp(&2 * norm x)`,
  GEN_TAC THEN REWRITE_TAC[COMPLEX_NORM_INV] THEN
  MP_TAC(NORM_ARITH
   `norm(Cx(&1)) - norm x <= norm(Cx(&1) - x) /\
    norm(Cx(&1) - x) <= norm(Cx(&1)) + norm(x:complex)`) THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  MP_TAC(ISPEC `x:complex` NORM_POS_LE) THEN
  SPEC_TAC(`norm(Cx(&1) - x)`,`d:real`) THEN
  SPEC_TAC(`norm(x:complex)`,`t:real`) THEN
  REPEAT GEN_TAC THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[REAL_EXP_NEG] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    MP_TAC(SPEC `t:real` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC;
    TRANS_TAC REAL_LE_TRANS `&1 + &2 * t` THEN
    REWRITE_TAC[REAL_EXP_LE_X] THEN
    TRANS_TAC REAL_LE_TRANS `inv(&1 - t)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ;
                 REAL_ARITH `t <= &1 / &2 ==> &0 < &1 - t`] THEN
    MP_TAC(SPECL [`t:real`; `&1 - &2 * t`] REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC]);;

let DZG_PRIME_IDEALS_BOUNDED = prove
 (`!(k:A ring) N.
        number_field k
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\
                        ideal_norm (ring_of_integers k) P <= N} /\
            !P. P IN {P | prime_ideal (ring_of_integers k) P /\
                          ~(P = {ring_0 k}) /\
                          ideal_norm (ring_of_integers k) P <= N}
                ==> P IN tr_arith_fin_place k /\
                    prime(tr_arith_fin_place_res_prime k P) /\
                    2 <= tr_arith_fin_place_res_prime k P /\
                    tr_arith_fin_place_res_prime k P <=
                    ideal_norm (ring_of_integers k) P /\
                    2 <= ideal_norm (ring_of_integers k) P /\
                    ideal_norm (ring_of_integers k) P <= N`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[NUMBER_FIELD_FINITE_PRIME_IDEALS_BOUNDED_NORM] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] ERH_HECKE_PRIME_NORM_FACTS) THEN
  ASM_REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let DZG_PRIME_IDEAL_SUM = prove
 (`!(k:A ring) (f:num->real) N.
        number_field k /\ (!a. &0 <= f a) /\
        (!a b. 2 <= a /\ a <= b ==> f b <= f a)
        ==> sum {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\
                     ideal_norm (ring_of_integers k) P <= N}
                (\P. f(ideal_norm (ring_of_integers k) P))
            <= &(extension_degree (subfield_generated k {},k) I) *
               sum (2..N) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] DZG_PRIME_IDEALS_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `S = {P | prime_ideal (ring_of_integers (k:A ring)) P /\
             ~(P = {ring_0 k}) /\
             ideal_norm (ring_of_integers k) P <= N}` THEN
  STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum S (\P:A->bool. (f:num->real)(tr_arith_fin_place_res_prime k P))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`tr_arith_fin_place_res_prime (k:A ring)`;
    `\P:A->bool. (f:num->real)(tr_arith_fin_place_res_prime k P)`;
    `S:(A->bool)->bool`; `2..N`] SUM_GROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_NUMSEG] THEN
    ASM_MESON_TAC[LE_TRANS];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE_NUMSEG THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {P | P IN S /\ tr_arith_fin_place_res_prime (k:A ring) P = p}
        (\P:A->bool. (f:num->real) p)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_CONST; FINITE_RESTRICT] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
  ASM_CASES_TAC `prime p` THENL
   [TRANS_TAC LE_TRANS `CARD(tr_arith_p_place (k:A ring) p)` THEN
    ASM_SIMP_TAC[TR_ARITH_CARD_P_PLACES_LE] THEN
    MATCH_MP_TAC CARD_SUBSET THEN
    ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_FINITE_RES_PRIME] THEN
    ASM_SIMP_TAC[SUBSET; IN_ELIM_THM; tr_arith_p_place];
    SUBGOAL_THEN
     `{P | P IN S /\ tr_arith_fin_place_res_prime (k:A ring) P = p} = {}`
     (fun th -> REWRITE_TAC[th; CARD_CLAUSES; LE_0]) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[]]);;

let DZG_EULER_TERM = prove
 (`!m s. 2 <= m /\ &1 < Re s
         ==> exp(--(inv(&m rpow Re s))) <=
             norm(inv(Cx(&1) - inv(Cx(&m) cpow s))) /\
             norm(inv(Cx(&1) - inv(Cx(&m) cpow s))) <=
             exp(&2 * inv(&m rpow Re s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &m /\ &2 <= &m` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(inv(Cx(&m) cpow s)) = inv(&m rpow Re s)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_NORM_INV; NORM_CPOW; REAL_CX; RE_CX;
                 COMPLEX_NORM_CX; REAL_ABS_NUM];
    ALL_TAC] THEN
  MP_TAC(SPEC `inv(Cx(&m) cpow s)` DZG_EULER_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[real_div; REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
  TRANS_TAC REAL_LE_TRANS `&2 rpow Re s` THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`&1`; `Re s`; `&2`] RPOW_MONO_LE) THEN
    REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC]);;

let DZG_EULER_BOUNDS = prove
 (`!(k:A ring) s B.
        number_field k /\ &1 < Re s /\
        (!N. sum (2..N) (\m. inv(&m rpow Re s)) <= B)
        ==> exp(--(&(extension_degree (subfield_generated k {},k) I) * B))
            <= norm(dedekind_zeta k s) /\
            norm(dedekind_zeta k s)
            <= exp(&2 * &(extension_degree (subfield_generated k {},k) I) *
                   B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `n = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  SUBGOAL_THEN
   `!N. exp(--(&n * B)) <=
        norm(cproduct {P | prime_ideal (ring_of_integers (k:A ring)) P /\
                           ~(P = {ring_0 k}) /\
                           ideal_norm (ring_of_integers k) P <= N}
              (\P. inv(Cx(&1) -
                       inv(Cx(&(ideal_norm (ring_of_integers k) P))
                           cpow s)))) /\
        norm(cproduct {P | prime_ideal (ring_of_integers (k:A ring)) P /\
                           ~(P = {ring_0 k}) /\
                           ideal_norm (ring_of_integers k) P <= N}
              (\P. inv(Cx(&1) -
                       inv(Cx(&(ideal_norm (ring_of_integers k) P))
                           cpow s)))) <=
        exp(&2 * &n * B)`
  (STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM]) THENL
   [X_GEN_TAC `N:num` THEN
    MP_TAC(ISPECL [`k:A ring`; `N:num`] DZG_PRIME_IDEALS_BOUNDED) THEN
    MP_TAC(ISPECL [`k:A ring`; `\m:num. inv(&m rpow Re s)`; `N:num`]
      DZG_PRIME_IDEAL_SUM) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `S = {P | prime_ideal (ring_of_integers (k:A ring)) P /\
               ~(P = {ring_0 k}) /\
               ideal_norm (ring_of_integers k) P <= N}` THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [GEN_TAC THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN
        MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[REAL_POS];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
         [MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
          ASM_ARITH_TAC;
          MATCH_MP_TAC RPOW_LE2 THEN
          ASM_REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC]];
      ALL_TAC] THEN
    DISCH_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `sum S (\P:A->bool. inv(&(ideal_norm (ring_of_integers k) P)
                             rpow Re s)) <= &n * B`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
       `x <= y ==> y <= z ==> x <= z`)) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS];
      ALL_TAC] THEN
    ASM_SIMP_TAC[NORM_CPRODUCT] THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS
       `exp(sum S (\P:A->bool. --(inv(&(ideal_norm (ring_of_integers k) P)
                                      rpow Re s))))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[REAL_EXP_MONO_LE; SUM_NEG] THEN ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[REAL_EXP_SUM] THEN MATCH_MP_TAC PRODUCT_LE THEN
        ASM_REWRITE_TAC[REAL_EXP_POS_LE] THEN
        ASM_MESON_TAC[DZG_EULER_TERM]];
      TRANS_TAC REAL_LE_TRANS
       `exp(sum S (\P:A->bool. &2 * inv(&(ideal_norm (ring_of_integers k) P)
                                        rpow Re s)))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_EXP_SUM] THEN MATCH_MP_TAC PRODUCT_LE THEN
        ASM_REWRITE_TAC[NORM_POS_LE] THEN
        ASM_MESON_TAC[DZG_EULER_TERM];
        REWRITE_TAC[REAL_EXP_MONO_LE; SUM_LMUL] THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_LBOUND);
    MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND)] THEN
  EXISTS_TAC
   `\N. cproduct {P | prime_ideal (ring_of_integers (k:A ring)) P /\
                      ~(P = {ring_0 k}) /\
                      ideal_norm (ring_of_integers k) P <= N}
         (\P. inv(Cx(&1) -
                  inv(Cx(&(ideal_norm (ring_of_integers k) P)) cpow s)))` THEN
  ASM_SIMP_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; DEDEKIND_ZETA_EULER_PRODUCT] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN ASM_REWRITE_TAC[]);;

let DZG_ZETA_RIGHT = prove
 (`!(k:A ring) s.
        number_field k /\ &3 / &2 <= Re s
        ==> norm(dedekind_zeta k s) <=
            exp(&4) pow (extension_degree (subfield_generated k {},k) I)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:complex`; `&2`] DZG_EULER_BOUNDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `N:num` THEN
    TRANS_TAC REAL_LE_TRANS
     `sum (1 + 1..N) (\n. &n rpow (--(&1 / &2 + &1)))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE `1 + 1 = 2`] THEN MATCH_MP_TAC SUM_LE_NUMSEG THEN
      X_GEN_TAC `m:num` THEN STRIP_TAC THEN REWRITE_TAC[RPOW_NEG] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
        ASM_ARITH_TAC;
        MATCH_MP_TAC RPOW_MONO_LE THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
        CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC]];
      MP_TAC(SPECL [`1`; `N:num`; `&1 / &2`] SUM_RPOW_TAIL) THEN
      REWRITE_TAC[RPOW_ONE; LE_REFL] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[GSYM REAL_EXP_N;
                REAL_ARITH `&2 * (n:real) * &2 = n * &4`]]);;

let DEDEKIND_ZETA_RIGHT = prove
 (`?C. !(k:A ring) s.
        number_field k /\ &3 / &2 <= Re s
        ==> norm(dedekind_zeta k s) <=
            C pow (extension_degree (subfield_generated k {},k) I)`,
  EXISTS_TAC `exp(&4)` THEN REWRITE_TAC[DZG_ZETA_RIGHT]);;

let DZG_ZETA_LOWER = prove
 (`!(k:A ring) t.
        number_field k
        ==> exp(--(&(extension_degree (subfield_generated k {},k) I))) <=
            norm(dedekind_zeta k (Cx(&2) + ii * Cx t))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `Cx(&2) + ii * Cx t`; `&1`]
    DZG_EULER_BOUNDS) THEN
  ASM_REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
                  REAL_ADD_RID; REAL_MUL_RID] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN X_GEN_TAC `N:num` THEN
    MP_TAC(SPECL [`1`; `N:num`] SUM_INV_SQUARE_TAIL) THEN
    REWRITE_TAC[LE_REFL; ARITH_RULE `1 + 1 = 2`; REAL_INV_1; RPOW_POW];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The continuation and its functional equation in absolute value.           *)
(*                                                                           *)
(* DZG_DISCRIMINANT_GE_1: the discriminant is an integer other than 0        *)
(* (NUMBER_FIELD_DISCRIMINANT_NONZERO).                                      *)
(* DZG_FE_MODULUS: the equation at s = 2 and at s = -1 gives                 *)
(* cv^2 Zt(-1) Zt(2) = cd^2 N Zt(2) Zt(-1); and if Zt(-1) = 0 then cd = 0    *)
(* and cv = 0, as Zt(2) is not 0.                                            *)
(* DZG_CONTINUATION_DATA: the data of ERH_TATE_POLAR_TRIVIAL_DATA_GROWTH for *)
(* an arbitrary continuation g: the h of that theorem is a continuation      *)
(* with h(1) not 0 (ERH_TATE_POLAR_EULER_DEDEKIND), and two continuations    *)
(* are equal (ERH_IS_CONTINUATION_EQ_OF_AGREES).                             *)
(* DEDEKIND_ZETA_FE_NORM: Zt(s) = c0 s G(s) g(s) for Re s > 0 and            *)
(* g(1 - s) (1 - s) = Zt(1 - s) / (c0 G(1 - s)), so                          *)
(* cv g(1 - s) (1 - s) = cd |d_k|^s s G(s) (1 / G(1 - s)) g(s).              *)
(* ------------------------------------------------------------------------- *)

let DZG_DISCRIMINANT_GE_1 = prove
 (`!k:A ring.
        number_field k
        ==> &1 <= abs(real_of_int(number_field_discriminant k))`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP NUMBER_FIELD_DISCRIMINANT_NONZERO) THEN
  REWRITE_TAC[GSYM int_abs_th; GSYM int_of_num_th; GSYM int_le] THEN
  INT_ARITH_TAC);;

let DZG_FE_MODULUS = prove
 (`!(Zt:complex->complex) cv cd N.
        &0 < N /\ ~(Zt(Cx(&2)) = Cx(&0)) /\
        (!s. cv * Zt(Cx(&1) - s) = cd * Cx N cpow s * Zt s)
        ==> norm cv = norm cd * sqrt N`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `Cx(&2)` th) THEN MP_TAC(SPEC `--Cx(&1)` th)) THEN
  REWRITE_TAC[COMPLEX_RING `Cx(&1) - Cx(&2) = --Cx(&1)`;
              COMPLEX_RING `Cx(&1) - --Cx(&1) = Cx(&2)`] THEN
  SUBGOAL_THEN `~(Cx N = Cx(&0))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  ASM_SIMP_TAC[CPOW_NEG; CPOW_N] THEN REWRITE_TAC[COMPLEX_POW_1] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `cv pow 2 = cd pow 2 * Cx N` MP_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check
      (fun th -> is_eq(concl th) || is_neg(concl th)))) THEN
    CONV_TAC COMPLEX_FIELD;
    DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; COMPLEX_NORM_CX] THEN
    DISCH_THEN(MP_TAC o AP_TERM `sqrt`) THEN
    ASM_SIMP_TAC[SQRT_MUL; POW_2_SQRT; NORM_POS_LE;
                 REAL_ARITH `&0 < N ==> abs N = N`]]);;

let DZG_CONTINUATION_DATA = prove
 (`!(k:A ring) g.
        number_field k /\ g holomorphic_on (:complex) /\
        (!s. &1 < Re s ==> g s = (s - Cx(&1)) * dedekind_zeta k s)
        ==> ?Q Zt cv cd c0.
              Q holomorphic_on (:complex) /\
              Zt holomorphic_on (:complex) /\
              (!s. g s = Q s * Zt s) /\
              (!s. &0 < Re s ==> ~(Q s = Cx(&0))) /\
              &0 < c0 /\
              (!s. ~(s = Cx(&0))
                   ==> Q s = inv(Cx c0 * erh_tate_arch_gamma k {} s) / s) /\
              ~(cv = Cx(&0)) /\
              (!s. cv * Zt(Cx(&1) - s) =
                   cd * Cx(abs(real_of_int(number_field_discriminant k)))
                        cpow s * Zt s) /\
              (!b. ?B. !s. abs(Re s) <= b
                           ==> norm(Zt s) <= B * (norm s + &1) pow 2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ERH_TATE_POLAR_TRIVIAL_DATA_GROWTH) THEN
  DISCH_THEN(X_CHOOSE_THEN `h:complex->complex` MP_TAC) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  SUBGOAL_THEN `h:complex->complex = g` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC ERH_IS_CONTINUATION_EQ_OF_AGREES THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[erh_is_continuation] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:complex`;
                   `(h:complex->complex) w / (w - Cx(&1))`]
      ERH_TATE_POLAR_EULER_DEDEKIND) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `~(w - Cx(&1) = Cx(&0))` MP_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
      REWRITE_TAC[RE_SUB; RE_CX] THEN ASM_REAL_ARITH_TAC;
      CONV_TAC COMPLEX_FIELD];
    ASM_REWRITE_TAC[]]);;

let DEDEKIND_ZETA_FE_NORM = prove
 (`!(k:A ring) g s.
        number_field k /\ g holomorphic_on (:complex) /\
        (!s. &1 < Re s ==> g s = (s - Cx(&1)) * dedekind_zeta k s) /\
        &0 < Re s /\ ~(s = Cx(&1))
        ==> norm(g(Cx(&1) - s)) * norm(Cx(&1) - s) =
            abs(real_of_int(number_field_discriminant k)) rpow
            (Re s - &1 / &2) *
            norm s * norm(erh_tate_arch_gamma k {} s) *
            norm(inv(erh_tate_arch_gamma k {} (Cx(&1) - s))) * norm(g s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g:complex->complex`] DZG_CONTINUATION_DATA) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP DZG_DISCRIMINANT_GE_1) THEN
  ABBREV_TAC `d = abs(real_of_int(number_field_discriminant (k:A ring)))` THEN
  DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:complex->complex`
   (X_CHOOSE_THEN `Zt:complex->complex` (X_CHOOSE_THEN `cv:complex`
   (X_CHOOSE_THEN `cd:complex` (X_CHOOSE_THEN `c0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "gq") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "qf")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fe")
     (K ALL_TAC)))))))))))))) THEN
  SUBGOAL_THEN `&0 < d /\ &0 < sqrt d` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC SQRT_POS_LT] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* The modulus of the constant of the functional equation. *)
  SUBGOAL_THEN `norm(cv:complex) = norm(cd:complex) * sqrt d`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DZG_FE_MODULUS THEN EXISTS_TAC `Zt:complex->complex` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `&0`] DZG_ZETA_LOWER) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID; REAL_NOT_LE] THEN
    SUBGOAL_THEN `dedekind_zeta (k:A ring) (Cx(&2)) = Cx(&0)`
    SUBST1_TAC THENL
     [UNDISCH_TAC
       `!s. &1 < Re s ==> g s = (s - Cx(&1)) * dedekind_zeta (k:A ring) s` THEN
      DISCH_THEN(MP_TAC o SPEC `Cx(&2)`) THEN
      ASM_REWRITE_TAC[RE_CX; COMPLEX_MUL_RZERO] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[COMPLEX_NORM_0; REAL_EXP_POS_LT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(s = Cx(&0)) /\ ~(Cx(&1) - s = Cx(&0)) /\ ~(Cx c0 = Cx(&0)) /\
    ~(erh_tate_arch_gamma (k:A ring) {} s = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ERH_TATE_ARCH_GAMMA_NONZERO; CX_INJ; REAL_LT_IMP_NZ] THEN
    CONJ_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN REWRITE_TAC[RE_CX] THEN
      ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `~(s = Cx(&1))` THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  (* The functional equation of g, before the absolute values. *)
  SUBGOAL_THEN
   `cv * (g(Cx(&1) - s) * (Cx(&1) - s)) =
    (cd * Cx d cpow s) *
    (s * erh_tate_arch_gamma (k:A ring) {} s *
     inv(erh_tate_arch_gamma k {} (Cx(&1) - s)) * g s)`
  MP_TAC THENL
   [USE_THEN "gq" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "qf" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "fe" (MP_TAC o SPEC `s:complex`) THEN
    REWRITE_TAC[COMPLEX_INV_MUL] THEN
    SPEC_TAC(`inv(erh_tate_arch_gamma (k:A ring) {} (Cx(&1) - s))`,
             `gi:complex`) THEN
    GEN_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`~(erh_tate_arch_gamma (k:A ring) {} s = Cx(&0))`;
      `~(Cx c0 = Cx(&0))`; `~(Cx(&1) - s = Cx(&0))`; `~(s = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  ASM_SIMP_TAC[NORM_CPOW; REAL_CX; RE_CX; COMPLEX_NORM_CX;
               REAL_ARITH `&0 < d ==> abs d = d`] THEN
  ASM_SIMP_TAC[real_sub; RPOW_ADD; RPOW_NEG; RPOW_SQRT; REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN `~(norm(cd:complex) = &0) /\ ~(sqrt d = &0)` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN DISCH_TAC THEN
    UNDISCH_TAC `norm(cv:complex) = norm(cd:complex) * sqrt d` THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; COMPLEX_NORM_ZERO];
    CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* A bound in the strip -1/2 <= Re s <= 3/2, with constants that depend on   *)
(* the field: on the disc |s| <= 1 the continuous function g is bounded; off *)
(* it g = Q Zt with |Q(s)| <= |1 / G(s)| / c0 (DZG_GAMMA_INV_STRIP) and      *)
(* |Zt(s)| <= B (|s| + 1)^2 <= B (25/4) exp(2 |Im s|).                       *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_ZETA_APRIORI = prove
 (`!(k:A ring) g.
        number_field k /\ g holomorphic_on (:complex) /\
        (!s. &1 < Re s ==> g s = (s - Cx(&1)) * dedekind_zeta k s)
        ==> ?A D. !s. --(&1 / &2) <= Re s /\ Re s <= &3 / &2
                      ==> norm(g s) <= A * exp(D * abs(Im s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g:complex->complex`] DZG_CONTINUATION_DATA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:complex->complex`
   (X_CHOOSE_THEN `Zt:complex->complex` (X_CHOOSE_THEN `cv:complex`
   (X_CHOOSE_THEN `cd:complex` (X_CHOOSE_THEN `c0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "gq") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "qf")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (X_CHOOSE_THEN `B:real` (LABEL_TAC "zt") o
      SPEC `&3 / &2`)))))))))))))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP DZG_GAMMA_INV_STRIP) THEN
  DISCH_THEN(X_CHOOSE_THEN `A1:real` (X_CHOOSE_THEN `D1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "gi"))))) THEN
  (* g is bounded on the unit disc. *)
  SUBGOAL_THEN `?B0. !s. norm s <= &1 ==> norm((g:complex->complex) s) <= B0`
  (X_CHOOSE_THEN `B0:real` (LABEL_TAC "b0")) THENL
   [MP_TAC(ISPECL [`g:complex->complex`; `cball(Cx(&0),&1)`]
      COMPACT_CONTINUOUS_IMAGE) THEN
    REWRITE_TAC[COMPACT_CBALL] THEN ANTS_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `(:complex)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[bounded; FORALL_IN_IMAGE; IN_CBALL; dist;
                COMPLEX_SUB_LZERO; NORM_NEG];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`abs B0 + inv c0 * A1 * abs B * &25 / &4`; `D1 + &2`] THEN
  X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
  ABBREV_TAC `t = abs(Im s)` THEN
  SUBGOAL_THEN
   `&0 <= t /\ &1 <= exp((D1 + &2) * t) /\ &0 <= inv c0 /\
    &0 <= inv c0 * A1 * abs B * &25 / &4`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT
     `a /\ c /\ (a ==> b) /\ (c ==> d) ==> a /\ b /\ c /\ d`) THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "t" THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
      DISCH_TAC THEN
      MP_TAC(SPEC `(D1 + &2) * t` REAL_EXP_LE_X) THEN
      MP_TAC(SPECL [`D1 + &2`; `t:real`] REAL_LE_MUL) THEN
      ASM_REAL_ARITH_TAC;
      DISCH_TAC THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `norm(s:complex) <= &1` THENL
   [REMOVE_THEN "b0" (MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH
     `n <= b0 /\ &0 <= x /\ (abs b0 + x) * &1 <= (abs b0 + x) * e
      ==> n <= (abs b0 + x) * e`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(s = Cx(&0)) /\ &0 < norm s /\ &1 <= norm s`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  (* The two factors. *)
  SUBGOAL_THEN
   `norm((Q:complex->complex) s) <= inv c0 * A1 * exp(D1 * t) /\
    norm((Zt:complex->complex) s) <= abs B * &25 / &4 * exp(&2 * t)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REMOVE_THEN "qf" (MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_INV_MUL; GSYM CX_INV; COMPLEX_NORM_DIV;
                  COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
      REMOVE_THEN "gi" (MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS
       `inv c0 * norm(inv(erh_tate_arch_gamma (k:A ring) {} s))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE];
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
      USE_THEN "zt" (MP_TAC o SPEC `s:complex`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
      SUBGOAL_THEN `(norm(s:complex) + &1) pow 2 <= &25 / &4 * exp(&2 * t)`
      ASSUME_TAC THENL
       [REWRITE_TAC[REAL_EXP_N] THEN
        TRANS_TAC REAL_LE_TRANS `(&5 / &2 * exp t) pow 2` THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_POW_LE2 THEN
          MP_TAC(SPEC `t:real` REAL_EXP_LE_X) THEN
          MP_TAC(SPEC `s:complex` COMPLEX_NORM_LE_RE_IM) THEN
          ASM_REAL_ARITH_TAC;
          REWRITE_TAC[REAL_POW_MUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
          REWRITE_TAC[REAL_LE_REFL]];
        ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `abs B * (norm(s:complex) + &1) pow 2` THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
         `n <= b * p ==> b * p <= abs b * p ==> n <= abs b * p`)) THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
        REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]]];
    ALL_TAC] THEN
  USE_THEN "gq" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; REAL_ADD_RDISTRIB; REAL_EXP_ADD] THEN
  MATCH_MP_TAC(REAL_ARITH
   `nq * nz <= (i * a * e1) * (b * &25 / &4 * e2) /\ &0 <= b0 * e1 * e2
    ==> nq * nz <= b0 * e1 * e2 + (i * a * b * &25 / &4) * e1 * e2`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE];
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    REWRITE_TAC[REAL_ABS_POS; REAL_EXP_POS_LE]]);;

(* ------------------------------------------------------------------------- *)
(* The growth of the continuation in the half-plane Re s >= -1/2.            *)
(*                                                                           *)
(* DZG_GROWTH_EXPLICIT, with c = exp(4)^n: |g(s)| <= |s - 1| c for           *)
(* Re s >= 3/2 (DZG_ZETA_RIGHT); |g(1 - w)| <= |d_k| c |w|^(n + 1) for       *)
(* Re w = 3/2 (DEDEKIND_ZETA_FE_NORM, DEDEKIND_GAMMA_RATIO and the first     *)
(* bound at w); and the Phragmen-Lindelof principle for                      *)
(* g(z) / (z + 2)^(n + 1) in the strip between the lines Re z = -1/2, where  *)
(* |1 - z| = |z + 2|, and Re z = 3/2, where |z - 1| <= |z + 2|. At the end   *)
(* |s + 2|^(n + 1) <= 2^(n + 1) (|s| + 1)^(n + 1) and                        *)
(* c 2^(n + 1) <= (4 exp(4))^n, as n >= 1.                                   *)
(* DZG_SHIFT: for Re z >= -1/2 the powers of z + 2 are at least 1 in         *)
(* absolute value. DEDEKIND_ZETA_GROWTH is DZG_GROWTH_EXPLICIT with a        *)
(* constant chosen before the field.                                         *)
(* ------------------------------------------------------------------------- *)

let DZG_SHIFT = prove
 (`!z n. --(&1 / &2) <= Re z
         ==> &1 <= norm(z + Cx(&2)) /\
             &0 < norm(z + Cx(&2)) pow n /\ &1 <= norm(z + Cx(&2)) pow n /\
             ~((z + Cx(&2)) pow n = Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= norm(z + Cx(&2))` ASSUME_TAC THENL
   [MP_TAC(SPEC `z + Cx(&2)` COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[RE_ADD; RE_CX] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_POW_LE_1; REAL_POW_LT;
               REAL_ARITH `&1 <= x ==> &0 < x`] THEN
  REWRITE_TAC[COMPLEX_POW_EQ_0; GSYM COMPLEX_NORM_ZERO] THEN
  ASM_REAL_ARITH_TAC);;

let DZG_GROWTH_EXPLICIT = prove
 (`!(k:A ring) g.
        number_field k /\ g holomorphic_on (:complex) /\
        (!s. &1 < Re s ==> g s = (s - Cx(&1)) * dedekind_zeta k s)
        ==> !s. --(&1 / &2) <= Re s
                ==> norm(g s) <=
                    abs(real_of_int(number_field_discriminant k)) *
                    (&4 * exp(&4)) pow
                    (extension_degree (subfield_generated k {},k) I) *
                    (norm s + &1) pow
                    (extension_degree (subfield_generated k {},k) I + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DZG_DISCRIMINANT_GE_1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_DEGREE_POS) THEN
  MP_TAC(ISPECL [`k:A ring`; `g:complex->complex`] DEDEKIND_ZETA_APRIORI) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:real` (X_CHOOSE_THEN `D:real`
    (LABEL_TAC "apriori"))) THEN
  SUBGOAL_THEN
   `!w. Re w = &3 / &2
        ==> norm((g:complex->complex)(Cx(&1) - w)) * norm(Cx(&1) - w) =
            abs(real_of_int(number_field_discriminant (k:A ring))) *
            norm w *
            norm(erh_tate_arch_gamma k {} w) *
            norm(inv(erh_tate_arch_gamma k {} (Cx(&1) - w))) * norm(g w) /\
            norm(erh_tate_arch_gamma k {} w) *
            norm(inv(erh_tate_arch_gamma k {} (Cx(&1) - w))) <=
            norm w pow (extension_degree (subfield_generated k {},k) I)`
  (LABEL_TAC "fe") THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[DEDEKIND_GAMMA_RATIO] THEN
    MP_TAC(ISPECL [`k:A ring`; `g:complex->complex`; `w:complex`]
      DEDEKIND_ZETA_FE_NORM) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN DISCH_THEN MATCH_MP_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN ASM_REWRITE_TAC[RE_CX] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  ABBREV_TAC `d = abs(real_of_int(number_field_discriminant (k:A ring)))` THEN
  ABBREV_TAC
   `n = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  ABBREV_TAC `c = exp(&4) pow n` THEN
  SUBGOAL_THEN `&1 <= c /\ &0 <= c` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&1 <= c ==> &1 <= c /\ &0 <= c`) THEN
    EXPAND_TAC "c" THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
    MP_TAC(SPEC `&4` REAL_EXP_LE_X) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* To the right of the line Re s = 3/2. *)
  SUBGOAL_THEN
   `!s. &3 / &2 <= Re s
        ==> norm((g:complex->complex) s) <= norm(s - Cx(&1)) * c`
  (LABEL_TAC "right") THENL
   [X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&1 < Re s` (fun th -> ASM_SIMP_TAC[th]) THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[NORM_POS_LE] THEN MAP_EVERY EXPAND_TAC ["c"; "n"] THEN
    MATCH_MP_TAC DZG_ZETA_RIGHT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* On the line Re s = -1/2, by the functional equation. *)
  SUBGOAL_THEN
   `!w. Re w = &3 / &2
        ==> norm((g:complex->complex)(Cx(&1) - w)) <=
            (d * c) * norm w pow (n + 1)`
  (LABEL_TAC "left") THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    REMOVE_THEN "fe" (MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    USE_THEN "right" (MP_TAC o SPEC `w:complex`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [NORM_SUB] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN
    EXISTS_TAC `norm(Cx(&1) - w)` THEN CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_NORM_NZ] THEN DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
      ASM_REWRITE_TAC[RE_SUB; RE_CX] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN
    MATCH_MP_TAC(REAL_ARITH
     `d * nw * ((ng * ngi) * gw) <= d * nw * (pn * (p * c))
      ==> d * nw * ng * ngi * gw <= ((d * c) * pn * nw) * p`) THEN
    REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [REWRITE_TAC[NORM_POS_LE] THEN ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE];
    ALL_TAC] THEN
  (* The constants. *)
  SUBGOAL_THEN `c * &2 pow (n + 1) <= (&4 * exp(&4)) pow n` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[REAL_POW_MUL] THEN
    MATCH_MP_TAC(REAL_ARITH
     `(e:real) * a <= e * b ==> e * a <= b * e`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    SIMP_TAC[REAL_POW_LE; REAL_EXP_POS_LE] THEN
    TRANS_TAC REAL_LE_TRANS `&2 pow (2 * n)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; ASM_ARITH_TAC];
      REWRITE_TAC[GSYM REAL_POW_POW] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REWRITE_TAC[REAL_LE_REFL]];
    ALL_TAC] THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  ASM_CASES_TAC `&3 / &2 <= Re s` THENL
   [USE_THEN "right" (MP_TAC o SPEC `s:complex`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `c * x <= cn * p /\ &1 * (cn * p) <= d * (cn * p)
      ==> g <= x * c ==> g <= d * cn * p`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
      CONJ_TAC THENL
       [TRANS_TAC REAL_LE_TRANS `c * &2 pow (n + 1)` THEN
        ASM_REWRITE_TAC[] THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC;
        TRANS_TAC REAL_LE_TRANS `(norm(s:complex) + &1) pow 1` THEN
        CONJ_TAC THENL
         [REWRITE_TAC[REAL_POW_1] THEN
          MP_TAC(NORM_ARITH `norm(s - Cx(&1)) <= norm s + norm(Cx(&1))`) THEN
          REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_POW_MONO THEN
          MP_TAC(ISPEC `s:complex` NORM_POS_LE) THEN
          REWRITE_TAC[ARITH_RULE `1 <= n + 1`] THEN REAL_ARITH_TAC]];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN
      MATCH_MP_TAC REAL_POW_LE THEN
      MP_TAC(ISPEC `s:complex` NORM_POS_LE) THEN
      MP_TAC(SPEC `&4` REAL_EXP_POS_LE) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* The strip, by the Phragmen-Lindelof principle. *)
  MP_TAC(ISPECL
   [`\z. (g:complex->complex) z / (z + Cx(&2)) pow (n + 1)`;
    `--(&1 / &2)`; `&3 / &2`; `(d:real) * c`; `A:real`; `D:real`]
   PHRAGMEN_LINDELOF_VERTICAL_STRIP) THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_POW] THEN ANTS_TAC THENL
   [SUBGOAL_THEN
     `(\z. (g:complex->complex) z / (z + Cx(&2)) pow (n + 1)) holomorphic_on
      {z | --(&1 / &2) <= Re z /\ Re z <= &3 / &2}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `(:complex)` THEN
        ASM_REWRITE_TAC[SUBSET_UNIV];
        MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
        SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST];
        SIMP_TAC[IN_ELIM_THM; DZG_SHIFT]];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        HOLOMORPHIC_ON_SUBSET)) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC;
      X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; DZG_SHIFT] THEN
      USE_THEN "apriori" (MP_TAC o SPEC `z:complex`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`z:complex`; `n + 1`] DZG_SHIFT) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= g /\ (g <= a ==> a * &1 <= a * p)
        ==> g <= a ==> g <= a * p`) THEN
      REWRITE_TAC[NORM_POS_LE] THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `(g:complex->complex) z` NORM_POS_LE) THEN
      ASM_REAL_ARITH_TAC;
      X_GEN_TAC `z:complex` THEN STRIP_TAC THENL
       [SUBGOAL_THEN `--(&1 / &2) <= Re z` ASSUME_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_LE_LDIV_EQ; DZG_SHIFT] THEN
        USE_THEN "left" (MP_TAC o SPEC `Cx(&1) - z`) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[RE_SUB; RE_CX] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[COMPLEX_RING `Cx(&1) - (Cx(&1) - z) = z`] THEN
        MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[complex_norm] THEN AP_TERM_TAC THEN
        ASM_REWRITE_TAC[RE_SUB; RE_ADD; IM_SUB; IM_ADD; RE_CX; IM_CX] THEN
        REAL_ARITH_TAC;
        SUBGOAL_THEN `--(&1 / &2) <= Re z /\ &3 / &2 <= Re z`
        STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_LE_LDIV_EQ; DZG_SHIFT] THEN
        USE_THEN "right" (MP_TAC o SPEC `z:complex`) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC(REAL_ARITH
         `x * c <= p * (d * c) ==> g <= x * c ==> g <= (d * c) * p`) THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
        CONJ_TAC THENL
         [TRANS_TAC REAL_LE_TRANS `norm(z + Cx(&2)) pow 1` THEN
          CONJ_TAC THENL
           [REWRITE_TAC[REAL_POW_1; complex_norm] THEN
            MATCH_MP_TAC SQRT_MONO_LE THEN
            ASM_REWRITE_TAC[RE_SUB; RE_ADD; IM_SUB; IM_ADD; RE_CX; IM_CX] THEN
            REAL_ARITH_TAC;
            MATCH_MP_TAC REAL_POW_MONO THEN
            ASM_SIMP_TAC[DZG_SHIFT; ARITH_RULE `1 <= n + 1`]];
          GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
          MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]]]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `s:complex`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; DZG_SHIFT] THEN
  MATCH_MP_TAC(SPEC `&2 pow (n + 1)` (REAL_ARITH
   `!t. (d * c) * q <= d * (c * t) * p /\ d * (c * t) * p <= d * cn * p
        ==> g <= (d * c) * q ==> g <= d * cn * p`)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `(d * c) * q <= (d * c) * (t * p)
      ==> (d * c) * q <= d * (c * t) * p`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    REWRITE_TAC[NORM_POS_LE] THEN
    MP_TAC(NORM_ARITH `norm(s + Cx(&2)) <= norm s + norm(Cx(&2))`) THEN
    REWRITE_TAC[COMPLEX_NORM_CX] THEN
    MP_TAC(ISPEC `s:complex` NORM_POS_LE) THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE THEN
    MP_TAC(ISPEC `s:complex` NORM_POS_LE) THEN REAL_ARITH_TAC]);;

let DEDEKIND_ZETA_GROWTH = prove
 (`?C. !(k:A ring) g.
        number_field k /\ g holomorphic_on (:complex) /\
        (!s. &1 < Re s ==> g s = (s - Cx(&1)) * dedekind_zeta k s)
        ==> !s. --(&1 / &2) <= Re s
                ==> norm(g s) <=
                    abs(real_of_int(number_field_discriminant k)) *
                    C pow (extension_degree (subfield_generated k {},k) I) *
                    (norm s + &1) pow
                    (extension_degree (subfield_generated k {},k) I + 1)`,
  EXISTS_TAC `&4 * exp(&4)` THEN MATCH_ACCEPT_TAC DZG_GROWTH_EXPLICIT);;

(* ------------------------------------------------------------------------- *)
(* The continuation is admissible, and its zeros in the half-plane Re s > 0  *)
(* are on the critical line.                                                 *)
(*                                                                           *)
(* DEDEKIND_ZETA_LOWER: g(2 + i t) = (1 + i t) zeta_k(2 + i t) and           *)
(* |1 + i t| >= 1.                                                           *)
(* DEDEKIND_ZETA_ADMISSIBLE: the function exp(n) g, with the constant        *)
(* C = exp(1) 4 exp(4).                                                      *)
(* DEDEKIND_ZETA_ZERO_HALF: by ERH_GRH_DEDEKIND_ZETA_ZEROS a zero of g has   *)
(* the real part 1/2 or is one of the points 0, -1, -2, .. .                 *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_ZETA_LOWER = prove
 (`!(k:A ring) g t.
        number_field k /\ g holomorphic_on (:complex) /\
        (!s. &1 < Re s ==> g s = (s - Cx(&1)) * dedekind_zeta k s)
        ==> exp(--(&(extension_degree (subfield_generated k {},k) I)))
            <= norm(g(Cx(&2) + ii * Cx t))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 < Re(Cx(&2) + ii * Cx t)` ASSUME_TAC THENL
   [REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_NORM_MUL] THEN
  MP_TAC(ISPECL [`k:A ring`; `t:real`] DZG_ZETA_LOWER) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&1 * z <= n * z ==> e <= z ==> e <= n * z`) THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  MP_TAC(SPEC `(Cx(&2) + ii * Cx t) - Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
  REWRITE_TAC[RE_ADD; RE_SUB; RE_CX; RE_MUL_II; IM_CX] THEN
  REAL_ARITH_TAC);;

let DEDEKIND_ZETA_ADMISSIBLE = prove
 (`?C. !(k:A ring) g.
        number_field k /\ g holomorphic_on (:complex) /\
        (!s. &1 < Re s ==> g s = (s - Cx(&1)) * dedekind_zeta k s)
        ==> vk_admissible
              (extension_degree (subfield_generated k {},k) I + 1)
              (abs(real_of_int(number_field_discriminant k)) *
               C pow (extension_degree (subfield_generated k {},k) I))
              (\s. Cx(exp(&(extension_degree
                              (subfield_generated k {},k) I))) * g s)`,
  EXISTS_TAC `exp(&1) * &4 * exp(&4)` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DZG_DISCRIMINANT_GE_1) THEN
  MP_TAC(ISPECL [`k:A ring`; `g:complex->complex`] DZG_GROWTH_EXPLICIT) THEN
  MP_TAC(ISPECL [`k:A ring`; `g:complex->complex`] DEDEKIND_ZETA_LOWER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `d = abs(real_of_int(number_field_discriminant (k:A ring)))` THEN
  ABBREV_TAC
   `n = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(exp(&1) * &4 * exp(&4)) pow n = exp(&n) * (&4 * exp(&4)) pow n`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_MUL; GSYM REAL_EXP_N; REAL_MUL_RID]; ALL_TAC] THEN
  REWRITE_TAC[vk_admissible; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
              REAL_ABS_EXP] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
    ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST];
    MATCH_MP_TAC(REAL_ARITH
     `&1 * &1 * &1 <= d * e * x ==> &1 <= d * e * x`) THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC) THEN
    ASM_REWRITE_TAC[REAL_POS; REAL_MUL_LID] THEN
    TRY(MATCH_MP_TAC REAL_POW_LE_1) THEN
    MP_TAC(SPEC `&n` REAL_EXP_LE_X) THEN MP_TAC(SPEC `&4` REAL_EXP_LE_X) THEN
    MP_TAC(SPEC `n:num` REAL_POS) THEN REAL_ARITH_TAC;
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH
     `e * g <= e * (d * cn * p) ==> e * g <= (d * e * cn) * p`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `t:real` THEN
    TRANS_TAC REAL_LE_TRANS `exp(&n) * exp(--(&n))` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_EXP_NEG_MUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE]]]);;

let DEDEKIND_ZETA_ZERO_HALF = prove
 (`!(k:A ring) g s.
        number_field k /\ g holomorphic_on (:complex) /\
        (!s. &1 < Re s ==> g s = (s - Cx(&1)) * dedekind_zeta k s) /\
        g s = Cx(&0) /\ &0 < Re s
        ==> Re s = &1 / &2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g:complex->complex`]
    ERH_GRH_DEDEKIND_ZETA_ZEROS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `s:complex`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `&0 < Re s` THEN ASM_REWRITE_TAC[RE_NEG; RE_CX] THEN
  MP_TAC(SPEC `n:num` REAL_POS) THEN REAL_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
