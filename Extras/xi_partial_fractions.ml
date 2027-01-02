(* ========================================================================= *)
(* The partial fractions of xi'/xi over the zeros of the Riemann zeta        *)
(* function, after Hadamard and von Mangoldt: for Riemann's function xi, the *)
(* sums of m(rho) / (s - rho) over the zeros rho up to a height T tend to    *)
(* xi'(s) / xi(s) as T tends to infinity; with a rate, and with the          *)
(* derivatives of every order.                                               *)
(*                                                                           *)
(*   XI_PARTIAL_FRACTIONS                                                    *)
(*     |- !s. ~(riemann_xi s = Cx(&0))                                       *)
(*            ==> ((\T. vsum {g | abs g <= T /\                              *)
(*                                riemann_zeta(Cx(&1 / &2) + ii * Cx g) =    *)
(*                                Cx(&0)}                                    *)
(*                           (\g. Cx(&(minimal k.                            *)
(*                                       ~(higher_complex_derivative k       *)
(*                                           riemann_zeta                    *)
(*                                           (Cx(&1 / &2) + ii * Cx g) =     *)
(*                                         Cx(&0)))) /                       *)
(*                                (s - (Cx(&1 / &2) + ii * Cx g))))          *)
(*                 --> complex_derivative riemann_xi s / riemann_xi s)       *)
(*                at_posinfinity                                             *)
(*   XI_PARTIAL_FRACTIONS_RATE                                               *)
(*     |- ?C. !s T.                                                          *)
(*              ~(riemann_xi s = Cx(&0)) /\ &8 * norm s + &8 <= T            *)
(*              ==> norm(complex_derivative riemann_xi s / riemann_xi s -    *)
(*                       vsum {g | abs g <= T /\                             *)
(*                                 riemann_zeta(Cx(&1 / &2) + ii * Cx g) =   *)
(*                                 Cx(&0)}                                   *)
(*                            (\g. Cx(&(minimal k.                           *)
(*                                        ~(higher_complex_derivative k      *)
(*                                            riemann_zeta                   *)
(*                                            (Cx(&1 / &2) + ii * Cx g) =    *)
(*                                          Cx(&0)))) /                      *)
(*                                 (s - (Cx(&1 / &2) + ii * Cx g))))         *)
(*                  <= C * norm(Cx(&2) * s - Cx(&1)) * log T / T             *)
(*   XI_LOGDERIV_DERIVATIVES                                                 *)
(*     |- !k s. ~(riemann_xi s = Cx(&0))                                     *)
(*              ==> ((\T. vsum {g | abs g <= T /\                            *)
(*                                  riemann_zeta(Cx(&1 / &2) + ii * Cx g) =  *)
(*                                  Cx(&0)}                                  *)
(*                             (\g. Cx(&(minimal k.                          *)
(*                                         ~(higher_complex_derivative k     *)
(*                                             riemann_zeta                  *)
(*                                             (Cx(&1 / &2) + ii * Cx g) =   *)
(*                                           Cx(&0)))) /                     *)
(*                                  (s - (Cx(&1 / &2) + ii * Cx g)) pow      *)
(*                                  (k + 1)))                                *)
(*                   --> (--Cx(&1)) pow k / Cx(&(FACT k)) *                  *)
(*                       higher_complex_derivative k                         *)
(*                         (\z. complex_derivative riemann_xi z /            *)
(*                              riemann_xi z) s)                             *)
(*                  at_posinfinity                                           *)
(*                                                                           *)
(* In the usual notation. Riemann's function                                 *)
(*   xi(s) = (1/2) s (s - 1) pi^(-s/2) Gamma(s/2) zeta(s)                    *)
(* is entire, xi(1 - s) = xi(s), and its zeros are the zeros of zeta in the  *)
(* critical strip 0 < Re s < 1. By the Riemann hypothesis these are the      *)
(* points rho = 1/2 + i g for the real numbers g with zeta(1/2 + i g) = 0,   *)
(* which are called ordinates as in Extras/zero_ordinates.ml; m(g), the      *)
(* order of the zero, is written out in the statements as the least k such   *)
(* that the k-th derivative of zeta at 1/2 + i g is not 0. For every s that  *)
(* is no zero of xi                                                          *)
(*   xi'(s) / xi(s) = lim sum m(g) / (s - rho)   as T tends to infinity,     *)
(* the sum over the ordinates g with |g| <= T. There is a constant C such    *)
(* that for every s that is no zero of xi and every T >= 8 |s| + 8           *)
(*   |xi'(s) / xi(s) - sum m(g) / (s - rho)| <= C |2 s - 1| log T / T,       *)
(* so that the convergence is uniform on every bounded set of such points.   *)
(* And for every k >= 0, with the k-th derivative of the function xi'/xi,    *)
(*   ((-1)^k / k!) (xi'/xi)^(k)(s) = lim sum m(g) / (s - rho)^(k+1).         *)
(* The sums are cut at the height T on both sides of the real axis, and      *)
(* that matters: the terms of g and of -g together are                       *)
(* m(g) (2 s - 1) / ((s - 1/2)^2 + g^2), and it is in this sense that the    *)
(* sum over all the zeros converges for k = 0; it does not converge          *)
(* absolutely, as the series of the m(g) / |rho| diverges.                   *)
(*                                                                           *)
(* This is the formula of the classical theory for the logarithmic           *)
(* derivative of xi, which goes back to J. Hadamard (1893) and H. von        *)
(* Mangoldt: see H. von Mangoldt, "Zu Riemanns Abhandlung 'Ueber die Anzahl  *)
(* der Primzahlen unter einer gegebenen Groesse'", Journal fuer die reine    *)
(* und angewandte Mathematik 114 (1895), 255-305, and the books of           *)
(* H. Davenport, Multiplicative number theory, and E. C. Titchmarsh, The     *)
(* theory of the Riemann zeta-function. In the books it reads                *)
(*   xi'(s) / xi(s) = B + sum (1 / (s - rho) + 1 / rho)                      *)
(* over all the zeros rho of xi, with a constant B that is the negative of   *)
(* the sum of the 1 / rho, a zero and its complex conjugate taken together;  *)
(* the limit over the symmetric cuts has both in one.                        *)
(*                                                                           *)
(* The statements have no hypothesis. The classical theorems need none       *)
(* either and are about all the zeros of the critical strip; what is proved  *)
(* here is their form for the zeros on the critical line, which by the       *)
(* Riemann hypothesis are all the zeros. That hypothesis is a theorem of     *)
(* this repository (RH_MAIN_RIEMANN_HYPOTHESIS, RH/riemann_hypothesis.ml),   *)
(* and it enters through XI_LOCAL_REMAINDER of Extras/xi_local_formula.ml:   *)
(* the zeros of xi in the closed disc of radius sqrt(T^2 + 1/4) about the    *)
(* point 1 are exactly the points 1/2 + i g with |g| <= T, so that the discs *)
(* about 1 cut the zeros at a height, symmetrically. Not proved here: the    *)
(* formula for the zeros of the strip without the hypothesis, a value of the *)
(* constant C, and anything for the L-functions of the Dirichlet characters. *)
(* Extras/li_criterion.ml cites the third statement at the point s = 1, for  *)
(* the numbers of Li. The second, with one constant for all s, is what a     *)
(* proof of Hadamard's product for xi needs, and the first at s = 1 says     *)
(* that the sum of the m(g) / |rho|^2 over the zeros, in the same sense, is  *)
(* 2 xi'(1) / xi(1). In the statements:                                      *)
(*                                                                           *)
(* - riemann_xi is the function xi of HOL Light                              *)
(*   (Multivariate/zeta_functional_equation.ml) and riemann_zeta its zeta    *)
(*   function (Multivariate/zeta.ml), which occurs at the points of the      *)
(*   critical line only; Cx embeds the real numbers in the complex numbers   *)
(*   and ii is the imaginary unit; minimal k. P k is the least natural       *)
(*   number k with P k; complex_derivative f s is the derivative of f at s   *)
(*   and higher_complex_derivative k f s the k-th derivative.                *)
(* - vsum is the sum over a finite set. The set of the ordinates g with      *)
(*   |g| <= T is finite (CM_ORDINATES_FINITE of Extras/zero_pair_sums.ml),   *)
(*   and empty for T < 0; (f --> l) at_posinfinity says that f(T) tends to l *)
(*   as T tends to infinity.                                                 *)
(* - The hypothesis ~(riemann_xi s = Cx(&0)) says that s is no zero of xi;   *)
(*   the point s may lie on the critical line. In the third statement the    *)
(*   function z |-> xi'(z) / xi(z) is differentiated at such a point, and    *)
(*   the statement for k = 0 is the first one.                               *)
(* - The constant C of the second statement is only said to exist, and it is *)
(*   one constant for all s; the proof gives 2 |B| for a constant B of       *)
(*   XI_LOCAL_REMAINDER.                                                     *)
(*                                                                           *)
(* Two lemmas on the symmetry of the ordinates, which Extras/li_criterion.ml *)
(* cites as well:                                                            *)
(*                                                                           *)
(*   XI_ORDINATES_SYMMETRIC                                                  *)
(*     |- !g. (riemann_zeta(Cx(&1 / &2) + ii * Cx(--g)) = Cx(&0) <=>         *)
(*             riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)) /\            *)
(*            (minimal k. ~(higher_complex_derivative k riemann_zeta         *)
(*                            (Cx(&1 / &2) + ii * Cx(--g)) = Cx(&0))) =      *)
(*            (minimal k. ~(higher_complex_derivative k riemann_zeta         *)
(*                            (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))           *)
(*   XI_SUM_REFLECT                                                          *)
(*     |- !h T. vsum {g | abs g <= T /\                                      *)
(*                        riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}    *)
(*                   (\g. h(--g)) =                                          *)
(*              vsum {g | abs g <= T /\                                      *)
(*                        riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)} h  *)
(*                                                                           *)
(* The proofs, in the order of the file. Write F_T(s) for the sum of the     *)
(* m(g) / (s - rho) over the ordinates g with |g| <= T.                      *)
(*                                                                           *)
(* The symmetry. xi'(1 - s) = -xi'(s), by the chain rule from                *)
(* xi(1 - s) = xi(s) (XI_DERIV_REFLECT). The point 1/2 - i g is the complex  *)
(* conjugate of 1/2 + i g, so that g and -g are ordinates together, with the *)
(* same order (XI_ORDINATES_SYMMETRIC); a sum over the ordinates g with      *)
(* |g| <= T does not change if g is replaced by -g in the summand            *)
(* (XI_SUM_REFLECT), and F_T(1 - s) = -F_T(s) (XI_FT_REFLECT).               *)
(*                                                                           *)
(* The remainder. Let e be holomorphic on the open disc of radius T about a  *)
(* point a, and |e| <= B on the closed disc of radius T / 2. By Cauchy's     *)
(* inequality on the discs of radius T / 4 about the points x with           *)
(* |x - a| <= T / 4, the k-th derivative of e is at most k! B / (T / 4)^k at *)
(* these points (XI_REMAINDER_DERIVATIVES); for k = 1 this makes             *)
(* |e(x) - e(y)| <= (4 B / T) |x - y| on the closed disc of radius T / 4,    *)
(* which is convex (XI_REMAINDER_LIPSCHITZ).                                 *)
(*                                                                           *)
(* The rate. XI_LOCAL_REMAINDER gives a constant B and, for every T >= 2, a  *)
(* function e_T that is holomorphic on the open disc of radius T about the   *)
(* point 1 and at most B log T in absolute value on the closed disc of       *)
(* radius T / 2, such that xi'/xi = F_T + e_T at the points of the open disc *)
(* that are no zeros of xi. Let s be no zero of xi and T >= 8 |s| + 8. Then  *)
(* s and 1 - s lie in the disc of radius T / 4 about 1, neither is a zero,   *)
(* and xi'/xi and F_T are odd about the point 1/2. So                        *)
(* e_T(1 - s) = -e_T(s) and                                                  *)
(*   xi'/xi(s) - F_T(s) = (e_T(s) - e_T(1 - s)) / 2,                         *)
(* which is at most (4 |B| log T / T) |2 s - 1| / 2 in absolute value. The   *)
(* factor 1 / T is the gain of Cauchy's inequality on discs that contain     *)
(* zeros of xi: this is why the remainder of the local formula has to be     *)
(* one holomorphic function on the whole disc. No bound for e_T better than  *)
(* O(log T) is needed, and of the functional equation only                   *)
(* xi(1 - s) = xi(s).                                                        *)
(*                                                                           *)
(* The limit. log T / T tends to 0 (LIM_LOG_OVER_X of HOL Light), so that a  *)
(* function f with |f(T) - l| <= K log T / T for all large T tends to l      *)
(* (XI_LIM_LOG_RATE). With the rate this is XI_PARTIAL_FRACTIONS.            *)
(*                                                                           *)
(* The derivatives. For a finite set of points w(a) and z different from     *)
(* all of them, the k-th derivative at z of the sum of the c(a) / (z - w(a)) *)
(* is (-1)^k k! times the sum of the c(a) / (z - w(a))^(k+1), by induction   *)
(* on k (XI_DERIVATIVE_INV_SHIFT). Let e and B be as above, let v be a       *)
(* closed set that contains the points w(a), and let f be the sum of the     *)
(* c(a) / (x - w(a)) plus e(x) at the points x of the open disc that are not *)
(* in v. These points form an open set, on which the k-th derivative of f is *)
(* the sum of the k-th derivatives of the two parts; so for every z with     *)
(* |z - a| <= T / 4 that is not in v                                         *)
(*   |sum c(a) / (z - w(a))^(k+1) - ((-1)^k / k!) f^(k)(z)| <= B / (T / 4)^k *)
(* (XI_FORMULA_DERIVATIVES). For f = xi'/xi, the closed set of the zeros of  *)
(* xi and the remainder e_T, with s and T as for the rate: the sum of the    *)
(* m(g) / (s - rho)^(k+1) differs from ((-1)^k / k!) (xi'/xi)^(k)(s) by at   *)
(* most |B| log T / (T / 4)^k, which is at most 4^k |B| log T / T for        *)
(* k >= 1. The case k = 0 is XI_PARTIAL_FRACTIONS.                           *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   XI_DERIV_REFLECT            xi'(1 - s) = -xi'(s)                        *)
(*   XI_FT_REFLECT               the sum of the m(g) / (s - rho) over the    *)
(*                               ordinates g with |g| <= T is odd about 1/2  *)
(*   XI_REMAINDER_DERIVATIVES    the derivatives of a holomorphic function   *)
(*                               that is bounded on a disc                   *)
(*   XI_REMAINDER_LIPSCHITZ      such a function is Lipschitz on a smaller   *)
(*                               disc                                        *)
(*   XI_LIM_LOG_RATE             a limit at infinity from a bound            *)
(*                               K log t / t                                 *)
(*   XI_DERIVATIVE_INV_SHIFT     the k-th derivative of a finite sum of the  *)
(*                               c(a) / (z - w(a))                           *)
(*   XI_FORMULA_DERIVATIVES      the derivatives of such a sum plus a        *)
(*                               bounded holomorphic function                *)
(*                                                                           *)
(* Needs: Extras/xi_local_formula.ml (XI_LOCAL_REMAINDER),                   *)
(* Extras/zero_pair_sums.ml (CM_ORDINATES_FINITE, CM_LINE_POINT),            *)
(* Extras/zero_counting.ml (RVM_ORDER_DERIVATIVE),                           *)
(* Extras/riemann_hypothesis_forms.ml (RH_XI_EQ_0) and RH/rh_primes_zeta.ml  *)
(* (RH_PRIMES_ZETA_ORDER_CNJ). Of HOL Light, all in that load:               *)
(* Multivariate/zeta_functional_equation.ml (riemann_xi with                 *)
(* HOLOMORPHIC_ON_RIEMANN_XI and RIEMANN_XI_REFLECT), Multivariate/zeta.ml   *)
(* (CNJ_RIEMANN_ZETA), Multivariate/cauchy.ml (CAUCHY_INEQUALITY,            *)
(* HIGHER_COMPLEX_DERIVATIVE_ADD,                                            *)
(* HIGHER_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN), Multivariate/canal.ml   *)
(* (higher_complex_derivative, COMPLEX_DIFFERENTIABLE_BOUND,                 *)
(* COMPLEX_DIFF_CHAIN_AT, HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN,      *)
(* HAS_COMPLEX_DERIVATIVE_VSUM, HOLOMORPHIC_ON_VSUM, HOLOMORPHIC_TRANSFORM,  *)
(* LIM_NULL_COMPARISON_COMPLEX), Multivariate/transcendentals.ml             *)
(* (LIM_LOG_OVER_X, CX_LOG, LOG_POS), Multivariate/topology.ml               *)
(* (CONTINUOUS_CLOSED_PREIMAGE_CONSTANT, OPEN_DIFF, FINITE_IMP_CLOSED,       *)
(* EVENTUALLY_AT_POSINFINITY, LIM_NULL) and Multivariate/vectors.ml          *)
(* (VSUM_IMAGE, VSUM_EQ, VSUM_NEG).                                          *)
(* Priority: complex.                                                        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/xi_local_formula.ml";;
type_invention_error := false;;
needs "Extras/zero_pair_sums.ml";;
type_invention_error := false;;
needs "Extras/zero_counting.ml";;
type_invention_error := false;;
needs "Extras/riemann_hypothesis_forms.ml";;
type_invention_error := false;;
needs "RH/rh_primes_zeta.ml";;
type_invention_error := false;;
needs "Multivariate/zeta_functional_equation.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Multivariate/canal.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The derivative of xi at the reflected point: xi'(1 - s) = -xi'(s). The    *)
(* function s |-> xi(1 - s) is xi itself (RIEMANN_XI_REFLECT), and by the    *)
(* chain rule its derivative at s is -xi'(1 - s).                            *)
(* ------------------------------------------------------------------------- *)

let XI_DERIV_REFLECT = prove
 (`!s. complex_derivative riemann_xi (Cx(&1) - s) =
       --complex_derivative riemann_xi s`,
  GEN_TAC THEN
  MP_TAC(ISPECL
   [`\s:complex. Cx(&1) - s`; `riemann_xi`; `--Cx(&1)`;
    `complex_derivative riemann_xi (Cx(&1) - s)`; `s:complex`]
   COMPLEX_DIFF_CHAIN_AT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:complex)` THEN
      REWRITE_TAC[HOLOMORPHIC_ON_RIEMANN_XI; OPEN_UNIV; IN_UNIV]];
    REWRITE_TAC[o_DEF; RIEMANN_XI_REFLECT; ETA_AX] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_DERIVATIVE) THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The ordinates and the orders are symmetric. The point 1/2 - i g is the    *)
(* complex conjugate of 1/2 + i g. Zeta takes conjugate values at conjugate  *)
(* points (CNJ_RIEMANN_ZETA), and its order is the same at both: for the     *)
(* order of Z(s) = (s - 1) zeta(s) this is RH_PRIMES_ZETA_ORDER_CNJ of       *)
(* RH/rh_primes_zeta.ml, and off the point 1 that order is the least k such  *)
(* that the k-th derivative of zeta is not 0 (RVM_ORDER_DERIVATIVE of        *)
(* Extras/zero_counting.ml; CM_LINE_POINT of Extras/zero_pair_sums.ml).      *)
(* ------------------------------------------------------------------------- *)

let XI_ORDINATES_SYMMETRIC = prove
 (`!g. (riemann_zeta(Cx(&1 / &2) + ii * Cx(--g)) = Cx(&0) <=>
        riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)) /\
       (minimal k. ~(higher_complex_derivative k riemann_zeta
                       (Cx(&1 / &2) + ii * Cx(--g)) = Cx(&0))) =
       (minimal k. ~(higher_complex_derivative k riemann_zeta
                       (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `Cx(&1 / &2) + ii * Cx(--g) = cnj(Cx(&1 / &2) + ii * Cx g)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_II; CNJ_CX; CX_NEG] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM CNJ_RIEMANN_ZETA; CNJ_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(cnj(Cx(&1 / &2) + ii * Cx g) = Cx(&1))` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    REWRITE_TAC[RE_CNJ; RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RVM_ORDER_DERIVATIVE; CM_LINE_POINT;
               RH_PRIMES_ZETA_ORDER_CNJ]);;

(* ------------------------------------------------------------------------- *)
(* So a sum over the ordinates g with |g| <= T does not change if g is       *)
(* replaced by -g in the summand: the set of these ordinates is finite       *)
(* (CM_ORDINATES_FINITE of Extras/zero_pair_sums.ml), and it is its own      *)
(* image under the injective map g |-> -g (VSUM_IMAGE).                      *)
(* ------------------------------------------------------------------------- *)

let XI_SUM_REFLECT = prove
 (`!h:real->complex T.
        vsum {g | abs g <= T /\
                  riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
             (\g. h(--g)) =
        vsum {g | abs g <= T /\
                  riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)} h`,
  MAP_EVERY X_GEN_TAC [`h:real->complex`; `t:real`] THEN
  SUBGOAL_THEN
   `{g | abs g <= t /\ riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)} =
    IMAGE (--)
     {g | abs g <= t /\ riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}`
   (fun th -> GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RAND_CONV) [th])
  THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real` THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `--x:real` THEN
      ASM_REWRITE_TAC[REAL_NEG_NEG; REAL_ABS_NEG; XI_ORDINATES_SYMMETRIC];
      DISCH_THEN(X_CHOOSE_THEN `g:real` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[REAL_ABS_NEG; XI_ORDINATES_SYMMETRIC]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[CM_ORDINATES_FINITE; REAL_EQ_NEG2] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;

(* ------------------------------------------------------------------------- *)
(* The sum F(s) of the m(g) / (s - rho) over the ordinates g with |g| <= T,  *)
(* rho = 1/2 + i g, is odd about the point 1/2: F(1 - s) = -F(s). With g     *)
(* replaced by -g (XI_SUM_REFLECT) the order is the same                     *)
(* (XI_ORDINATES_SYMMETRIC), and the denominator (1 - s) - (1/2 - i g) is    *)
(* -(s - (1/2 + i g)).                                                       *)
(* ------------------------------------------------------------------------- *)

let XI_FT_REFLECT = prove
 (`!s T. vsum {g | abs g <= T /\
                   riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
              (\g. Cx(&(minimal k.
                          ~(higher_complex_derivative k riemann_zeta
                              (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))) /
                   ((Cx(&1) - s) - (Cx(&1 / &2) + ii * Cx g))) =
         --vsum {g | abs g <= T /\
                     riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
                (\g. Cx(&(minimal k.
                            ~(higher_complex_derivative k riemann_zeta
                                (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))) /
                     (s - (Cx(&1 / &2) + ii * Cx g)))`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM XI_SUM_REFLECT] THEN
  REWRITE_TAC[GSYM VSUM_NEG] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `g:real` THEN DISCH_TAC THEN
  REWRITE_TAC[XI_ORDINATES_SYMMETRIC; CX_NEG] THEN
  REWRITE_TAC[complex_div; GSYM COMPLEX_MUL_RNEG; GSYM COMPLEX_INV_NEG] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The derivatives of a bounded holomorphic function. Let e be holomorphic   *)
(* on the open disc of radius T about a, and |e| <= B on the closed disc of  *)
(* radius T / 2. Then for every x with |x - a| <= T / 4 and every k          *)
(*   |e^(k)(x)| <= k! B / (T / 4)^k.                                         *)
(* This is Cauchy's inequality (CAUCHY_INEQUALITY) on the disc of radius     *)
(* T / 4 about x, which lies in the closed disc of radius T / 2 about a.     *)
(* ------------------------------------------------------------------------- *)

let XI_REMAINDER_DERIVATIVES = prove
 (`!e a T B k.
        &0 < T /\ e holomorphic_on ball(a,T) /\
        (!z. norm(z - a) <= T / &2 ==> norm(e z) <= B)
        ==> !x. norm(x - a) <= T / &4
                ==> norm(higher_complex_derivative k e x)
                    <= &(FACT k) * B / (T / &4) pow k`,
  MAP_EVERY X_GEN_TAC
   [`e:complex->complex`; `a:complex`; `t:real`; `B:real`; `k:num`] THEN
  STRIP_TAC THEN X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `e holomorphic_on cball(x:complex,t / &4)` ASSUME_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
    EXISTS_TAC `ball(a:complex,t)` THEN
    ASM_REWRITE_TAC[SUBSET; IN_CBALL; IN_BALL] THEN
    UNDISCH_TAC `norm(x - a:complex) <= t / &4` THEN
    UNDISCH_TAC `&0 < t` THEN CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  MATCH_MP_TAC CAUCHY_INEQUALITY THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
               REAL_ARITH `&0 < t ==> &0 < t / &4`] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; BALL_SUBSET_CBALL]; ALL_TAC] THEN
  X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN POP_ASSUM MP_TAC THEN
  UNDISCH_TAC `norm(x - a:complex) <= t / &4` THEN CONV_TAC NORM_ARITH);;

(* ------------------------------------------------------------------------- *)
(* Such a function satisfies |e(x) - e(y)| <= (4 B / T) |x - y| for x and y  *)
(* in the closed disc of radius T / 4 about a: by the case k = 1 its         *)
(* derivative is at most 4 B / T there, and the disc is convex               *)
(* (COMPLEX_DIFFERENTIABLE_BOUND).                                           *)
(* ------------------------------------------------------------------------- *)

let XI_REMAINDER_LIPSCHITZ = prove
 (`!e a T B.
        &0 < T /\ e holomorphic_on ball(a,T) /\
        (!z. norm(z - a) <= T / &2 ==> norm(e z) <= B)
        ==> !x y. norm(x - a) <= T / &4 /\ norm(y - a) <= T / &4
                  ==> norm(e x - e y) <= (&4 * B / T) * norm(x - y)`,
  MAP_EVERY X_GEN_TAC
   [`e:complex->complex`; `a:complex`; `t:real`; `B:real`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`e:complex->complex`; `complex_derivative e`;
    `cball(a:complex,t / &4)`; `&4 * B / t`]
   COMPLEX_DIFFERENTIABLE_BOUND) THEN
  REWRITE_TAC[CONVEX_CBALL; IN_CBALL; ONCE_REWRITE_RULE[DIST_SYM] dist] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `x:complex` THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
    REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `ball(a:complex,t)` THEN
    ASM_REWRITE_TAC[OPEN_BALL; IN_BALL; ONCE_REWRITE_RULE[DIST_SYM] dist] THEN
    ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL
     [`e:complex->complex`; `a:complex`; `t:real`; `B:real`; `1`]
     XI_REMAINDER_DERIVATIVES) THEN
    ASM_REWRITE_TAC[HIGHER_COMPLEX_DERIVATIVE_1] THEN
    DISCH_THEN(MP_TAC o SPEC `x:complex`) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[REAL_POW_1; REAL_MUL_LID; real_div; REAL_INV_MUL;
                REAL_INV_INV] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The partial fractions with a rate. Let B be a constant of                 *)
(* XI_LOCAL_REMAINDER (Extras/xi_local_formula.ml), s no zero of xi and      *)
(* T >= 8 |s| + 8, and let e be the remainder on the disc of radius T about  *)
(* the point 1: it is holomorphic there, at most B log T in absolute value   *)
(* on the closed disc of radius T / 2, and xi'/xi = F + e at the points of   *)
(* the open disc that are no zeros of xi, F being the sum of XI_FT_REFLECT.  *)
(* The points s and 1 - s lie in the disc of radius T / 4 about 1, and       *)
(* neither is a zero of xi (RIEMANN_XI_REFLECT). So                          *)
(*   xi'/xi(s) = F(s) + e(s)   and   -xi'/xi(s) = -F(s) + e(1 - s)           *)
(* (XI_DERIV_REFLECT, XI_FT_REFLECT), that is,                               *)
(*   xi'/xi(s) - F(s) = (e(s) - e(1 - s)) / 2,                               *)
(* which is at most (4 |B| log T / T) |2 s - 1| / 2 in absolute value        *)
(* (XI_REMAINDER_LIPSCHITZ with the bound |B| log T; s - (1 - s) = 2 s - 1). *)
(* The constant is 2 |B|.                                                    *)
(* ------------------------------------------------------------------------- *)

let XI_PARTIAL_FRACTIONS_RATE = prove
 (`?C. !s T. ~(riemann_xi s = Cx(&0)) /\ &8 * norm s + &8 <= T
             ==> norm(complex_derivative riemann_xi s / riemann_xi s -
                      vsum {g | abs g <= T /\
                                riemann_zeta(Cx(&1 / &2) + ii * Cx g) =
                                Cx(&0)}
                           (\g. Cx(&(minimal k.
                                       ~(higher_complex_derivative k
                                           riemann_zeta
                                           (Cx(&1 / &2) + ii * Cx g) =
                                         Cx(&0)))) /
                                (s - (Cx(&1 / &2) + ii * Cx g))))
                 <= C * norm(Cx(&2) * s - Cx(&1)) * log T / T`,
  X_CHOOSE_TAC `B:real` XI_LOCAL_REMAINDER THEN EXISTS_TAC `&2 * abs B` THEN
  MAP_EVERY X_GEN_TAC [`s:complex`; `t:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&8 <= t /\ norm(s:complex) <= t / &4 /\ norm(s - Cx(&1)) <= t / &4`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `s:complex` NORM_POS_LE) THEN
    MP_TAC(ISPECL [`s:complex`; `Cx(&1)`]
     (NORM_ARITH `!s c:complex. norm(s - c) <= norm s + norm c`)) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "bd") (LABEL_TAC "fm")))) THEN
  USE_THEN "fm" (MP_TAC o SPEC `s:complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  USE_THEN "fm" (MP_TAC o SPEC `Cx(&1) - s`) THEN
  REWRITE_TAC[RIEMANN_XI_REFLECT; XI_DERIV_REFLECT; XI_FT_REFLECT;
              COMPLEX_RING `(Cx(&1) - s) - Cx(&1) = --s`; NORM_NEG] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`e:complex->complex`; `Cx(&1)`; `t:real`;
                 `abs B * log t`] XI_REMAINDER_LIPSCHITZ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `B * log t` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
    MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPECL [`s:complex`; `Cx(&1) - s`])] THEN
  REWRITE_TAC[COMPLEX_RING `(Cx(&1) - s) - Cx(&1) = --s`; NORM_NEG;
              COMPLEX_RING `s - (Cx(&1) - s) = Cx(&2) * s - Cx(&1)`] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `complex_derivative riemann_xi s / riemann_xi s -
    vsum {g | abs g <= t /\
              riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
         (\g. Cx(&(minimal k.
                     ~(higher_complex_derivative k riemann_zeta
                         (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))) /
              (s - (Cx(&1 / &2) + ii * Cx g))) =
    (e s - e(Cx(&1) - s)) / Cx(&2)`
  SUBST1_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    REWRITE_TAC[complex_div; COMPLEX_MUL_LNEG] THEN
    MATCH_ACCEPT_TAC(COMPLEX_FIELD
     `l = f + a ==> --l = --f + b ==> l - f = (a - b) * inv(Cx(&2))`);
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A limit at infinity from a rate: if |f(t) - l| <= K log t / t for all     *)
(* t >= b, then f(t) tends to l as t tends to infinity. For t >= 1 the       *)
(* bound is at most |K log t / t|, and log t / t tends to 0 (LIM_LOG_OVER_X  *)
(* of Multivariate/transcendentals.ml, where the logarithm is clog at the    *)
(* real point t; LIM_NULL_COMPARISON_COMPLEX).                               *)
(* ------------------------------------------------------------------------- *)

let XI_LIM_LOG_RATE = prove
 (`!f:real->complex l K b.
        (!t. b <= t ==> norm(f t - l) <= K * log t / t)
        ==> (f --> l) at_posinfinity`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [LIM_NULL] THEN
  REWRITE_TAC[COMPLEX_VEC_0] THEN
  MATCH_MP_TAC LIM_NULL_COMPARISON_COMPLEX THEN
  EXISTS_TAC `\t. Cx K * clog(Cx t) / Cx t` THEN CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN
    EXISTS_TAC `max b (&1)` THEN X_GEN_TAC `t:real` THEN
    REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM CX_LOG; REAL_ARITH `&1 <= t ==> &0 < t`; GSYM CX_DIV;
                 GSYM CX_MUL; COMPLEX_NORM_CX] THEN
    TRANS_TAC REAL_LE_TRANS `K * log t / t` THEN
    ASM_SIMP_TAC[REAL_ABS_LE];
    MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL THEN REWRITE_TAC[LIM_LOG_OVER_X]]);;

(* ------------------------------------------------------------------------- *)
(* The partial fractions of xi'/xi: for every s that is no zero of xi, the   *)
(* sums of the m(g) / (s - rho) over the ordinates g with |g| <= T tend to   *)
(* xi'(s) / xi(s) as T tends to infinity. This is XI_PARTIAL_FRACTIONS_RATE  *)
(* with XI_LIM_LOG_RATE, for K = C |2 s - 1| and b = 8 |s| + 8.              *)
(* ------------------------------------------------------------------------- *)

let XI_PARTIAL_FRACTIONS = prove
 (`!s. ~(riemann_xi s = Cx(&0))
       ==> ((\T. vsum {g | abs g <= T /\
                           riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
                      (\g. Cx(&(minimal k.
                                  ~(higher_complex_derivative k riemann_zeta
                                      (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))) /
                           (s - (Cx(&1 / &2) + ii * Cx g))))
            --> complex_derivative riemann_xi s / riemann_xi s)
           at_posinfinity`,
  X_CHOOSE_TAC `C:real` XI_PARTIAL_FRACTIONS_RATE THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC XI_LIM_LOG_RATE THEN
  MAP_EVERY EXISTS_TAC
   [`C * norm(Cx(&2) * s - Cx(&1))`; `&8 * norm(s:complex) + &8`] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [NORM_SUB] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The derivatives of a finite sum of simple poles. Let s be a finite set    *)
(* and z a point different from all the w(a), a in s. Then the k-th          *)
(* derivative at z of the sum over s of the c(a) / (z - w(a)) is             *)
(*   (-1)^k k! times the sum over s of the c(a) / (z - w(a))^(k+1).          *)
(* By induction on k. The points different from all the w(a) form an open    *)
(* set, on which the k-th derivative is the function on the right; so its    *)
(* derivative at z is the derivative of that function                        *)
(* (HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN), which is found term by    *)
(* term (HAS_COMPLEX_DERIVATIVE_VSUM): the derivative of c / (z - w)^(k+1)   *)
(* is -(k + 1) c / (z - w)^(k+2). For one point w and c = 1 this is the k-th *)
(* derivative of 1 / (z - w). (HOL Light has the k-th derivative of a finite *)
(* sum and of a constant multiple of holomorphic functions,                  *)
(* HIGHER_COMPLEX_DERIVATIVE_VSUM and HIGHER_COMPLEX_DERIVATIVE_LMUL, in     *)
(* Baker/extrap.ml and Baker/delta.ml, which the load of this file does not  *)
(* read; the induction here needs neither.)                                  *)
(* ------------------------------------------------------------------------- *)

let XI_DERIVATIVE_INV_SHIFT = prove
 (`!k s (c:A->complex) w z.
        FINITE s /\ (!a. a IN s ==> ~(z = w a))
        ==> higher_complex_derivative k
              (\z. vsum s (\a. c a / (z - w a))) z =
            (--Cx(&1)) pow k * Cx(&(FACT k)) *
            vsum s (\a. c a / (z - w a) pow (k + 1))`,
  INDUCT_TAC THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[higher_complex_derivative; complex_pow; FACT; ADD_CLAUSES;
                COMPLEX_POW_1; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[higher_complex_derivative] THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  EXISTS_TAC
   `\z. (--Cx(&1)) pow k * Cx(&(FACT k)) *
        vsum s (\a:A. c a / (z - w a) pow (k + 1))` THEN
  EXISTS_TAC `(:complex) DIFF IMAGE (w:A->complex) s` THEN
  ASM_SIMP_TAC[OPEN_DIFF; OPEN_UNIV; FINITE_IMP_CLOSED; FINITE_IMAGE] THEN
  REWRITE_TAC[IN_DIFF; IN_UNIV; IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    X_GEN_TAC `y:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(--Cx(&1)) pow (SUC k) * Cx(&(FACT(SUC k))) *
    vsum s (\a:A. c a / (z - w a) pow (SUC k + 1)) =
    (--Cx(&1)) pow k * Cx(&(FACT k)) *
    vsum s (\a. --Cx(&(k + 1)) * c a / (z - w a) pow (k + 2))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN
    REWRITE_TAC[complex_pow; FACT; ADD1; GSYM REAL_OF_NUM_MUL; CX_MUL;
                ARITH_RULE `(k + 1) + 1 = k + 2`] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT) THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_VSUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(z - (w:A->complex) a = Cx(&0))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_SUB_0]; ALL_TAC] THEN
  COMPLEX_DIFF_TAC THEN
  REWRITE_TAC[ADD_SUB; COMPLEX_POW_ADD; COMPLEX_POW_1; COMPLEX_POW_2] THEN
  SUBGOAL_THEN `~((z - (w:A->complex) a) pow k = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The derivatives of a function that is a finite sum of simple poles plus   *)
(* a bounded holomorphic remainder. Let e be holomorphic on the open disc of *)
(* radius T about a with |e| <= B on the closed disc of radius T / 2, let v  *)
(* be a closed set that contains the points w(i), i in the finite set s, and *)
(* let                                                                       *)
(*   f(x) = the sum over s of the c(i) / (x - w(i)), plus e(x)               *)
(* at the points x of the open disc that are not in v. Then for every z      *)
(* with |z - a| <= T / 4 that is not in v, and every k,                      *)
(*   |sum over s of c(i) / (z - w(i))^(k+1) - ((-1)^k / k!) f^(k)(z)|        *)
(*     <= B / (T / 4)^k.                                                     *)
(* The points of the open disc that are not in v form an open set u, which   *)
(* contains z and none of the w(i). On u the function f is the sum of two    *)
(* holomorphic functions, so that its k-th derivative at z is the sum of     *)
(* theirs (HIGHER_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN,                  *)
(* HIGHER_COMPLEX_DERIVATIVE_ADD). The first is (-1)^k k! times the sum on   *)
(* the left (XI_DERIVATIVE_INV_SHIFT), and the second is at most             *)
(* k! B / (T / 4)^k in absolute value (XI_REMAINDER_DERIVATIVES).            *)
(* ------------------------------------------------------------------------- *)

let XI_FORMULA_DERIVATIVES = prove
 (`!f (c:A->complex) w s e a T B v k z.
        FINITE s /\ &0 < T /\ e holomorphic_on ball(a,T) /\
        (!x. norm(x - a) <= T / &2 ==> norm(e x) <= B) /\
        closed v /\ (!i. i IN s ==> w i IN v) /\
        (!x. norm(x - a) < T /\ ~(x IN v)
             ==> f x = vsum s (\i. c i / (x - w i)) + e x) /\
        norm(z - a) <= T / &4 /\ ~(z IN v)
        ==> norm(vsum s (\i. c i / (z - w i) pow (k + 1)) -
                 (--Cx(&1)) pow k / Cx(&(FACT k)) *
                 higher_complex_derivative k f z)
            <= B / (T / &4) pow k`,
  MAP_EVERY X_GEN_TAC
   [`f:complex->complex`; `c:A->complex`; `w:A->complex`; `s:A->bool`;
    `e:complex->complex`; `a:complex`; `t:real`; `B:real`;
    `v:complex->bool`; `k:num`; `z:complex`] THEN
  STRIP_TAC THEN ABBREV_TAC `u = ball(a:complex,t) DIFF v` THEN
  SUBGOAL_THEN
   `open(u:complex->bool) /\ z IN u /\ e holomorphic_on u /\
    (!x i. x IN u /\ i IN s ==> ~(x = (w:A->complex) i)) /\
    (!x. x IN u
         ==> (f:complex->complex) x =
             vsum s (\i:A. c i / (x - w i)) + e x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    ASM_SIMP_TAC[OPEN_DIFF; OPEN_BALL; IN_DIFF; IN_BALL;
                 ONCE_REWRITE_RULE[DIST_SYM] dist] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      EXPAND_TAC "u" THEN MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
      EXISTS_TAC `ball(a:complex,t)` THEN ASM_REWRITE_TAC[SUBSET_DIFF];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x. vsum s (\i:A. c i / (x - w i))) holomorphic_on u`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_SUB;
                 HOLOMORPHIC_ON_ID; COMPLEX_SUB_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `\x. vsum s (\i:A. c i / (x - w i)) + e x`;
    `u:complex->bool`; `k:num`; `z:complex`]
   HIGHER_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN) THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_ADD] THEN ANTS_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
    EXISTS_TAC `\x. vsum s (\i:A. c i / (x - w i)) + e x` THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_ADD];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`\x. vsum s (\i:A. c i / (x - w i))`; `e:complex->complex`;
    `u:complex->bool`; `k:num`; `z:complex`]
   HIGHER_COMPLEX_DERIVATIVE_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:num`; `s:A->bool`; `c:A->complex`; `w:A->complex`; `z:complex`]
   XI_DERIVATIVE_INV_SHIFT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`e:complex->complex`; `a:complex`; `t:real`; `B:real`; `k:num`]
   XI_REMAINDER_DERIVATIVES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!p q x y. p * p = Cx(&1) /\ ~(q = Cx(&0))
              ==> x - p / q * (p * q * x + y) = --(p / q * y)`
   (fun th -> SIMP_TAC[th; GSYM COMPLEX_POW_MUL; COMPLEX_NEG_MUL2;
                       COMPLEX_MUL_LID; COMPLEX_POW_ONE; CX_INJ;
                       REAL_OF_NUM_EQ; FACT_NZ])
  THENL [CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  REWRITE_TAC[NORM_NEG; COMPLEX_NORM_MUL; COMPLEX_NORM_DIV;
              COMPLEX_NORM_POW; COMPLEX_NORM_CX; REAL_ABS_NUM;
              REAL_POW_ONE; REAL_ARITH `&1 / n * x = x / n`] THEN
  SIMP_TAC[REAL_LE_LDIV_EQ; REAL_OF_NUM_LT; FACT_LT] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The derivatives of xi'/xi of every order as sums over the zeros: for      *)
(* every s that is no zero of xi and every k, the sums of the                *)
(* m(g) / (s - rho)^(k+1) over the ordinates g with |g| <= T tend to         *)
(* (-1)^k / k! times the k-th derivative of xi'/xi at s. For k = 0 this is   *)
(* XI_PARTIAL_FRACTIONS. Let k >= 1, B a constant of XI_LOCAL_REMAINDER,     *)
(* T >= 8 |s| + 8 and e the remainder on the disc of radius T about the      *)
(* point 1, as for the rate. The zeros of xi form a closed set, which        *)
(* contains the points 1/2 + i g of the ordinates (RH_XI_EQ_0 of             *)
(* Extras/riemann_hypothesis_forms.ml) and not s. So by                      *)
(* XI_FORMULA_DERIVATIVES with the bound |B| log T the difference is at most *)
(*   |B| log T / (T / 4)^k <= 4^k |B| log T / T,                             *)
(* as T^k >= T, and XI_LIM_LOG_RATE gives the limit.                         *)
(* ------------------------------------------------------------------------- *)

let XI_LOGDERIV_DERIVATIVES = prove
 (`!k s. ~(riemann_xi s = Cx(&0))
         ==> ((\T. vsum {g | abs g <= T /\
                             riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
                        (\g. Cx(&(minimal k.
                                    ~(higher_complex_derivative k
                                        riemann_zeta
                                        (Cx(&1 / &2) + ii * Cx g) =
                                      Cx(&0)))) /
                             (s - (Cx(&1 / &2) + ii * Cx g)) pow (k + 1)))
              --> (--Cx(&1)) pow k / Cx(&(FACT k)) *
                  higher_complex_derivative k
                    (\z. complex_derivative riemann_xi z / riemann_xi z) s)
             at_posinfinity`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `k = 0` THENL
   [ASM_REWRITE_TAC[ADD_CLAUSES; COMPLEX_POW_1; complex_pow; FACT;
                    higher_complex_derivative; COMPLEX_DIV_1;
                    COMPLEX_MUL_LID] THEN
    MATCH_MP_TAC XI_PARTIAL_FRACTIONS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_CHOOSE_TAC `B:real` XI_LOCAL_REMAINDER THEN
  MATCH_MP_TAC XI_LIM_LOG_RATE THEN
  MAP_EVERY EXISTS_TAC
   [`&4 pow k * abs B`; `&8 * norm(s:complex) + &8`] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `&8 <= t /\ norm(s - Cx(&1)) <= t / &4`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `s:complex` NORM_POS_LE) THEN
    MP_TAC(ISPECL [`s:complex`; `Cx(&1)`]
     (NORM_ARITH `!s c:complex. norm(s - c) <= norm s + norm c`)) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:complex->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 <= log t /\ &0 < t /\ t <= t pow k` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`1`; `k:num`; `t:real`] REAL_POW_MONO) THEN
      REWRITE_TAC[REAL_POW_1] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_ARITH_TAC]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(abs B * log t) / (t / &4) pow k` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC XI_FORMULA_DERIVATIVES THEN
    MAP_EVERY EXISTS_TAC
     [`e:complex->complex`; `Cx(&1)`; `{z | riemann_xi z = Cx(&0)}`] THEN
    ASM_REWRITE_TAC[CM_ORDINATES_FINITE; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS `B * log t` THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_LE];
      MATCH_MP_TAC(REWRITE_RULE[IN_UNIV]
       (ISPECL [`riemann_xi`; `(:complex)`]
         CONTINUOUS_CLOSED_PREIMAGE_CONSTANT)) THEN
      SIMP_TAC[CLOSED_UNIV; HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
               HOLOMORPHIC_ON_RIEMANN_XI];
      SIMP_TAC[RH_XI_EQ_0; RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[]];
    REWRITE_TAC[REAL_POW_DIV; real_div; REAL_INV_MUL; REAL_INV_INV] THEN
    MATCH_MP_TAC(REAL_ARITH
     `(p * b * l) * i <= (p * b * l) * j
      ==> (b * l) * i * p <= (p * b) * l * j`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LE_INV2; REAL_LE_MUL; REAL_POW_LE; REAL_POS;
                 REAL_ABS_POS]]);;

prioritize_real();;
prioritize_num();;
