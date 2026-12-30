(* ========================================================================= *)
(* The prime ideal theorem with the error term of the extended Riemann       *)
(* hypothesis, with one constant for all number fields.                      *)
(*                                                                           *)
(*   PRIME_IDEAL_THEOREM                                                     *)
(*     |- ?C. !(k:A ring) x.                                                 *)
(*            number_field k /\ &2 <= x                                      *)
(*            ==> abs(&(CARD {P | prime_ideal (ring_of_integers k) P /\      *)
(*                                ~(P = {ring_0 k}) /\                       *)
(*                                &(ideal_norm (ring_of_integers k) P)       *)
(*                                <= x}) -                                   *)
(*                    real_integral (real_interval[&2,x])                    *)
(*                                  (\t. inv(log t)))                        *)
(*                <= C * sqrt x *                                            *)
(*                   log(abs(real_of_int(number_field_discriminant k)) *     *)
(*                       x pow extension_degree                              *)
(*                               (subfield_generated k {},k) I)              *)
(*   PRIME_IDEAL_THEOREM_THETA                                               *)
(*     |- ?C. !(k:A ring) x.                                                 *)
(*            number_field k /\ &2 <= x                                      *)
(*            ==> abs(sum {P | prime_ideal (ring_of_integers k) P /\         *)
(*                             ~(P = {ring_0 k}) /\                          *)
(*                             &(ideal_norm (ring_of_integers k) P) <= x}    *)
(*                        (\P. log(&(ideal_norm (ring_of_integers k) P))) -  *)
(*                    x)                                                     *)
(*                <= C * sqrt x * log x *                                    *)
(*                   log(abs(real_of_int(number_field_discriminant k)) *     *)
(*                       x pow extension_degree                              *)
(*                               (subfield_generated k {},k) I)              *)
(*   PRIME_IDEAL_THEOREM_PSI                                                 *)
(*     |- ?C. !(k:A ring) x.                                                 *)
(*            number_field k /\ &2 <= x                                      *)
(*            ==> abs(sum {(P,j) | prime_ideal (ring_of_integers k) P /\     *)
(*                                 ~(P = {ring_0 k}) /\ 1 <= j /\            *)
(*                                 &(ideal_norm (ring_of_integers k) P       *)
(*                                   EXP j) <= x}                            *)
(*                        (\(P,j). log(&(ideal_norm (ring_of_integers k)     *)
(*                                                  P))) -                   *)
(*                    x)                                                     *)
(*                <= C * sqrt x * log x *                                    *)
(*                   log(abs(real_of_int(number_field_discriminant k)) *     *)
(*                       x pow extension_degree                              *)
(*                               (subfield_generated k {},k) I)              *)
(*   PRIME_IDEAL_CESARO                                                      *)
(*     |- ?C. !(k:A ring) x.                                                 *)
(*            number_field k /\ &1 <= x                                      *)
(*            ==> abs(sum {(P,j) | prime_ideal (ring_of_integers k) P /\     *)
(*                                 ~(P = {ring_0 k}) /\ 1 <= j /\            *)
(*                                 &(ideal_norm (ring_of_integers k) P       *)
(*                                   EXP j) <= x}                            *)
(*                        (\(P,j). log(&(ideal_norm (ring_of_integers k)     *)
(*                                                  P)) *                    *)
(*                                 (&1 -                                     *)
(*                                  &(ideal_norm (ring_of_integers k) P      *)
(*                                    EXP j) / x)) -                         *)
(*                    x / &2)                                                *)
(*                <= C * sqrt x *                                            *)
(*                   (log(abs(real_of_int(number_field_discriminant k))) +   *)
(*                    &(extension_degree (subfield_generated k {},k) I))     *)
(*   PRIME_IDEAL_THEOREM_FIELD                                               *)
(*     |- !k:A ring.                                                         *)
(*            number_field k                                                 *)
(*            ==> ?C. !x. &2 <= x                                            *)
(*                        ==> abs(&(CARD {P | prime_ideal                    *)
(*                                              (ring_of_integers k) P /\    *)
(*                                            ~(P = {ring_0 k}) /\           *)
(*                                            &(ideal_norm                   *)
(*                                               (ring_of_integers k) P)     *)
(*                                            <= x}) -                       *)
(*                                real_integral (real_interval[&2,x])        *)
(*                                              (\t. inv(log t)))            *)
(*                            <= C * sqrt x * log x                          *)
(*   PRIME_IDEAL_THEOREM_PSI_FIELD                                           *)
(*     |- !k:A ring.                                                         *)
(*            number_field k                                                 *)
(*            ==> ?C. !x. &2 <= x                                            *)
(*                        ==> abs(sum {(P,j) | prime_ideal                   *)
(*                                               (ring_of_integers k) P /\   *)
(*                                             ~(P = {ring_0 k}) /\          *)
(*                                             1 <= j /\                     *)
(*                                             &(ideal_norm                  *)
(*                                                (ring_of_integers k) P     *)
(*                                               EXP j) <= x}                *)
(*                                    (\(P,j). log(&(ideal_norm              *)
(*                                                    (ring_of_integers k)   *)
(*                                                    P))) -                 *)
(*                                x)                                         *)
(*                            <= C * sqrt x * log x pow 2                    *)
(*                                                                           *)
(* In the usual notation. Let k be a number field of degree n over the       *)
(* rational numbers, d the absolute value of its discriminant, P the nonzero *)
(* prime ideals of its ring of integers and N P the norm of P. Let pi_k(x)   *)
(* be the number of the P with N P <= x, theta_k(x) the sum of log N P over  *)
(* these P, and psi_k(x) the sum of log N P over the powers P^j, j >= 1,     *)
(* with N P^j <= x. Then, for x >= 2,                                        *)
(*                                                                           *)
(*   pi_k(x)    = Li(x) + O(sqrt(x) log(d x^n)),                             *)
(*   theta_k(x) = x + O(sqrt(x) log(x) log(d x^n)),                          *)
(*   psi_k(x)   = x + O(sqrt(x) log(x) log(d x^n)),                          *)
(*                                                                           *)
(* and, for x >= 1,                                                          *)
(*                                                                           *)
(*   sum of log(N P) (1 - N P^j / x) over the P^j with N P^j <= x            *)
(*              = x / 2 + O(sqrt(x) (log d + n)),                            *)
(*                                                                           *)
(* where the constants depend on nothing: not on the field, and not on its   *)
(* degree. Here log(d x^n) = log d + n log x. For one field this gives       *)
(* pi_k(x) = Li(x) + O(sqrt(x) log x) and psi_k(x) = x + O(sqrt(x) log(x)^2) *)
(* with constants that depend on k (the last two theorems). The prime ideal  *)
(* theorem, pi_k(x) ~ x / log x, is due to E. Landau ("Neuer Beweis des      *)
(* Primzahlsatzes und Beweis des Primidealsatzes", Math. Ann. 56 (1903),     *)
(* 645-670). The error terms above are those that the extended Riemann       *)
(* hypothesis gives, in the form that is uniform in the field: they are the  *)
(* case of the trivial extension in the effective form of Chebotarev's       *)
(* density theorem of J. C. Lagarias and A. M. Odlyzko ("Effective versions  *)
(* of the Chebotarev density theorem", in: Algebraic number fields, ed. A.   *)
(* Froehlich, Academic Press 1977, 409-464), as J.-P. Serre states it        *)
(* ("Quelques applications du theoreme de densite de Chebotarev", Publ.      *)
(* Math. IHES 54 (1981), 123-201). The hypothesis, that the zeros of the     *)
(* Dedekind zeta function of k in the half-plane Re s > 0 lie on the line    *)
(* Re s = 1/2, is a theorem of this repository for every number field        *)
(* (ERH_GRH_DEDEKIND_ZETA_ZEROS of RH/grh_strong_erh.ml), so the statements  *)
(* have no hypothesis. For the field of the rational numbers, where n = 1    *)
(* and d = 1, they are the statements of von Koch's theorems (VON_KOCH_PSI   *)
(* of Extras/von_koch_contour.ml, VON_KOCH_THETA and VON_KOCH_PI of          *)
(* Extras/von_koch.ml; RH_PSI_CESARO of Extras/von_koch_cesaro.ml is the     *)
(* fourth statement times x). In the statements:                             *)
(*                                                                           *)
(* - k is a number field in the sense of ANT/numfield.ml of HOL Light:       *)
(*   number_field k says that k:A ring is a field of characteristic 0 of     *)
(*   finite degree over its prime field subfield_generated k {}, for any     *)
(*   type A of its elements. extension_degree (subfield_generated k {},k) I  *)
(*   is that degree, and number_field_discriminant k (ANT/discriminant.ml)   *)
(*   is the discriminant, an integer other than 0.                           *)
(* - ring_of_integers k is the ring of integers of k. The P with             *)
(*   prime_ideal (ring_of_integers k) P other than {ring_0 k} are its        *)
(*   nonzero prime ideals, and ideal_norm (ring_of_integers k) P             *)
(*   (ANT/ideal_norm.ml) is the number of the residues modulo P, at least 2. *)
(*   The sets of the P with N P <= x and of the pairs (P,j) with             *)
(*   N P^j <= x are finite; CARD is the number of the elements of a set,     *)
(*   and sum is the sum over a finite set.                                   *)
(* - x is a real number, & embeds the natural numbers in the real numbers,   *)
(*   and Li(x) is the integral of 1 / log t from 2 to x, written out with    *)
(*   the integral of Multivariate/realanalysis.ml as in Extras/von_koch.ml.  *)
(* - C is chosen before the field. (The elements of k have a type A, and     *)
(*   the logic states the theorem for each type; the proof gives one number  *)
(*   for all of them.)                                                       *)
(*                                                                           *)
(* The route. Let zeta_k be the Dedekind zeta function of k (dedekind_zeta   *)
(* of ANT/dedekind_zeta.ml: the sum of 1 / N(a)^s over the nonzero ideals a, *)
(* for Re s > 1). There is an entire function g with                         *)
(* g(s) = (s - 1) zeta_k(s) for Re s > 1 (ERH_HECKE_EXISTS_CONTINUATION of   *)
(* RH/erh_hecke_zeta.ml).                                                    *)
(* Extras/von_koch_contour.ml and Extras/von_koch_cesaro.ml prove von Koch's *)
(* theorem for an entire function f in the place of (s - 1) zeta(s) with     *)
(*                                                                           *)
(*   (1) |f(s)| <= K (|s| + 1)^m in the half-plane Re s >= 1/10;             *)
(*   (2) |f(2 + i t)| >= 1/4 for all real t;                                 *)
(*   (3) every zero of f in the half-plane Re s > 0 has the real part 1/2;   *)
(*   (4) for Re s > 1, e / (s - 1) - f'(s) / f(s) is the Dirichlet series of *)
(*       a sequence a(i) with |a(i)| <= (m + 1) Lambda(i), where |e| <= 1, m *)
(*       is the exponent of (1) and Lambda is von Mangoldt's function        *)
(*       (mangoldt of Examples/mangoldt.ml),                                 *)
(*                                                                           *)
(* and then, with a constant C that depends on nothing,                      *)
(*                                                                           *)
(*   | sum of a(i) over i <= x  -  e x |                                     *)
(*       <= C sqrt(x) log(x) (log K + (m + 1) log x)                         *)
(*                                          (VON_KOCH_GENERAL_SHARP),        *)
(*   | sum of a(i) (1 - i/x) over i <= x  -  e x / 2 |                       *)
(*       <= C sqrt(x) (log K + m + 1)       (VON_KOCH_GENERAL_CESARO_SHARP). *)
(*                                                                           *)
(* Here f = exp(n) g, e = 1, the exponent is n + 1, and K = d C0^n with a    *)
(* constant C0:                                                              *)
(*                                                                           *)
(* - (1) and (2) are DEDEKIND_ZETA_ADMISSIBLE of                             *)
(*   Extras/dedekind_zeta_growth.ml: the growth of g comes from the          *)
(*   functional equation of zeta_k, in which the discriminant stands, and    *)
(*   the constant C0 is the same for all fields. This is where the           *)
(*   uniformity comes from: log K <= log d + n B with B = log(|C0| + 1).     *)
(* - (3) is the extended Riemann hypothesis, in the form                     *)
(*   DEDEKIND_ZETA_ZERO_HALF of the same file.                               *)
(* - (4) The sequence is the von Mangoldt function of k,                     *)
(*                                                                           *)
(*     Lambda_k(m) = the sum of log N P over the P with N P^j = m            *)
(*                   for some j >= 1,                                        *)
(*                                                                           *)
(*   written out in the statements as a sum over a set of prime ideals. For  *)
(*   Re s > 1,                                                               *)
(*                                                                           *)
(*     1 / (s - 1) - g'(s) / g(s) = the sum of Lambda_k(m) / m^s over m >= 1 *)
(*                                                                           *)
(*   (DEDEKIND_ZETA_LOGDERIV). The left side is -zeta_k'(s) / zeta_k(s), and *)
(*   RH/erh_hecke_prime.ml has it as a series over the rational primes p:    *)
(*   the sum over the P above p of log(N P) N P^-s / (1 - N P^-s)            *)
(*   (ERH_HECKE_PRIME_LOGDERIV for the trivial character, whose L-function   *)
(*   is zeta_k: ERH_HECKE_TRIVIAL_L_EQ_DEDEKIND_ZETA). Each term is a        *)
(*   geometric series, the sum over j >= 1 of log(N P) / (N P^j)^s           *)
(*   (PIT_PRIME_LD). The numbers log(N P) / (N P^j)^s, over the pairs (P,j), *)
(*   are a summable family in the sense of Multivariate/family_sums.ml (the  *)
(*   sums of the absolute values over finite sets of pairs are bounded), so  *)
(*   the terms can be grouped in any way: by m = N P^j, which gives the      *)
(*   Dirichlet series, and by P and then by the rational prime below P,      *)
(*   which gives the series over the primes (PIT_PAIR_FAMILY,                *)
(*   PIT_PAIR_REGROUP, PIT_LOGDERIV_SERIES).                                 *)
(*   And 0 <= Lambda_k(m) <= n Lambda(m) (DEDEKIND_MANGOLDT_BOUND): the P    *)
(*   with N P^j = m lie above one prime p, of which m is a power; for them   *)
(*   log N P = f(P) log p with the residue degree f(P), and the sum of the   *)
(*   f(P) over the P above p is at most n, by the fundamental identity       *)
(*   (NUMBER_FIELD_FUNDAMENTAL_IDENTITY_Q of ANT/prime_split.ml). The bound  *)
(*   is attained at the primes that split completely, which is why the       *)
(*   general theorems take n + 2 = (n + 1) + 1 as the factor in (4).         *)
(*                                                                           *)
(* The statements follow:                                                    *)
(*                                                                           *)
(* - psi. The pairs (P,j) with N P^j <= x are grouped by m = N P^j: psi_k(x) *)
(*   is the sum of Lambda_k(m) over m <= x (DEDEKIND_PSI_SUM), and the same  *)
(*   holds with a weight w(m) (PIT_PSI_SUM_WEIGHT; the weight 1 - m/x gives  *)
(*   the Cesaro sums). The general theorems bound these sums by              *)
(*   C sqrt(x) log(x) (log K + (n + 2) log x) and C sqrt(x) (log K + n + 2), *)
(*   and log K + (n + 2) log x <= (B / log 2 + 3) (log d + n log x) for      *)
(*   x >= 2, and log K + n + 2 <= (B + 3) (log d + n), as n >= 1 and d >= 1. *)
(* - theta. For every m the sum of log N P over the P of norm m is at most   *)
(*   Lambda_k(m), with equality if m is a prime, and Lambda_k(m) is at most  *)
(*   n Lambda(m) (PIT_MANGOLDT_PRIME). So psi_k(x) - theta_k(x) lies between *)
(*   0 and n times the sum of Lambda over the m <= x that are not primes,    *)
(*   which is at most n sqrt(x) log(x)^2 (PIT_PSI_THETA, from VK_PSI_THETA   *)
(*   of Extras/von_koch.ml) and so at most sqrt(x) log(x) log(d x^n).        *)
(* - pi, by partial summation. VK_PI_OF_THETA_WEIGHT of Extras/von_koch.ml   *)
(*   takes a weight w(m) and a number M with                                 *)
(*   |sum of w(m) log m over 2 <= m <= t  -  t| <= M sqrt(t) for 2 <= t <= x *)
(*   and gives |sum of w(m) over 2 <= m <= x  -  Li(x)| <=                   *)
(*   A (M + 1) sqrt(x) / log x. Here w(m) is the number of the P of norm m   *)
(*   (PIT_THETA_SUM, PIT_PI_SUM) and M = C log(x) log(d x^n).                *)
(* - One field: log(d x^n) <= (log d / log 2 + n) log x for x >= 2           *)
(*   (PIT_LOG_FIELD). So a bound C s(x) log(d x^n) for the x >= 2, with a    *)
(*   factor s(x) >= 0, gives the bound |C| (log d / log 2 + n) s(x) log x    *)
(*   (PIT_FIELD_BOUND); the factor is sqrt(x) for pi and sqrt(x) log(x) for  *)
(*   psi.                                                                    *)
(*                                                                           *)
(* The inequalities between real numbers with which these estimates end are  *)
(* lemmas of their own (PIT_LOG_PSI, PIT_LOG_CESARO, PIT_LOG_MONO,           *)
(* PIT_LOG_PI).                                                              *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*                                                                           *)
(*   PIT_EXP_BOUNDS               1, a and j are at most a^j for a >= 2 and  *)
(*                                j >= 1                                     *)
(*   PIT_PAIRS_FINITE             the pairs (P,j) with N P^j <= x are        *)
(*                                finitely many                              *)
(*   PIT_FIBRE                    the pairs with N P^j = m are finitely many *)
(*                                and correspond to the P with N P^j = m for *)
(*                                some j                                     *)
(*   PIT_PAIR_SUM                 a sum over the pairs with N P^j <= x,      *)
(*                                grouped by m = N P^j                       *)
(*   PIT_NORM_SUM                 a sum over the P with N P <= x, grouped by *)
(*                                the norm                                   *)
(*   PIT_PAIR_FAMILY              the family over all pairs is summable, and *)
(*                                its sum is the sum of the series over m    *)
(*   PIT_PAIR_REGROUP             that sum is also the sum of a series over  *)
(*                                classes of the P                           *)
(*   PIT_DSERIES_FAMILY_SUMMABLE  the terms of a Dirichlet series with       *)
(*                                coefficients of logarithmic growth are a   *)
(*                                summable family for Re s > 1               *)
(*   PIT_PRIME_IDEALS             N P >= 2, and finitely many P have a norm  *)
(*                                up to c                                    *)
(*   PIT_RESIDUE_DEGREE_SUM       the sum of the residue degrees of the P    *)
(*                                above a prime p is at most n               *)
(*   PIT_NORM_POWER               N P^j = m: m is a power of the prime p     *)
(*                                below P, Lambda(m) = log p and             *)
(*                                log N P = f(P) log p                       *)
(*   DEDEKIND_MANGOLDT_BOUND      0 <= Lambda_k(m) <= n Lambda(m)            *)
(*   PIT_MANGOLDT_PRIME           Lambda_k(m) against the sum of log N P     *)
(*                                over the P of norm m                       *)
(*   PIT_PSI_SUM_WEIGHT           the sum of log(N P) w(N P^j) over the      *)
(*                                pairs with N P^j <= x as a sum over m      *)
(*   DEDEKIND_PSI_SUM             psi_k(x) is the sum of Lambda_k(m) over    *)
(*                                m <= x                                     *)
(*   PIT_THETA_SUM                a sum of h(N P) over the P with N P <= x   *)
(*                                as a sum over m                            *)
(*   PIT_PI_SUM                   pi_k(x) as a sum over m                    *)
(*   PIT_PSI_THETA                0 <= psi_k(x) - theta_k(x) <=              *)
(*                                n sqrt(x) log(x)^2                         *)
(*   PIT_PRIME_LD                 the geometric series of one prime ideal    *)
(*   PIT_LOGDERIV_SERIES          the Dirichlet series of Lambda_k is        *)
(*                                -zeta_k' / zeta_k                          *)
(*   DEDEKIND_ZETA_LOGDERIV       the same for an entire g with              *)
(*                                g(s) = (s - 1) zeta_k(s)                   *)
(*   PIT_LOG_DISCRIMINANT         log d >= 0, n >= 1 and                     *)
(*                                log(d x^n) = log d + n log x               *)
(*   PIT_HYPOTHESES               the hypotheses (1) to (4) for a function f *)
(*                                and a number K with log K <= log d + n B   *)
(*   PIT_LOG_PSI, PIT_LOG_CESARO, PIT_LOG_MONO, PIT_LOG_PI, PIT_LOG_FIELD    *)
(*                                inequalities between real numbers for the  *)
(*                                error terms                                *)
(*   PIT_FIELD_BOUND              from a bound C s(x) log(d x^n) for x >= 2  *)
(*                                to a bound K s(x) log x, for one field     *)
(*                                                                           *)
(* Needs: Extras/dedekind_zeta_growth.ml (DEDEKIND_ZETA_ADMISSIBLE,          *)
(* DEDEKIND_ZETA_ZERO_HALF, DZG_DISCRIMINANT_GE_1);                          *)
(* Extras/von_koch_cesaro.ml                                                 *)
(* (VON_KOCH_GENERAL_CESARO_SHARP), which loads Extras/von_koch_contour.ml   *)
(* (VON_KOCH_GENERAL_SHARP) and Extras/von_koch_zeta.ml (vk_admissible);     *)
(* Extras/von_koch.ml (VK_PSI_THETA, VK_PI_OF_THETA_WEIGHT);                 *)
(* RH/erh_hecke_prime.ml (erh_hecke_prime_ld, erh_hecke_prime_nld,           *)
(* ERH_HECKE_PRIME_LOGDERIV, ERH_HECKE_PRIME_X_ONE, ERH_HECKE_PRIME_DEN_EQ)  *)
(* and RH/erh_hecke_zeta.ml (ERH_HECKE_EXISTS_CONTINUATION,                  *)
(* ERH_HECKE_TRIVIAL_L_EQ_DEDEKIND_ZETA), which load RH/erh_hecke_l.ml       *)
(* (erh_hecke_euler_den), RH/erh_hecke_defs.ml (ERH_HECKE_FINITE_ORDER_ONE,  *)
(* ERH_HECKE_EULER_ONE, ERH_HECKE_IDEAL_NORM_GE_2), RH/erh_dedekind_zeta.ml  *)
(* (erh_is_continuation) and Tensor/tr_arith_place_below.ml                  *)
(* (TR_ARITH_MEM_P_PLACES) with Tensor/tr_arith_place_product.ml             *)
(* (TR_ARITH_FIN_PLACE_P_PLACE_EQ), Tensor/tr_arith_place_value.ml           *)
(* (TR_ARITH_FIN_PLACE_FINITE_RES_PRIME) and Tensor/tr_arith_place_defs.ml   *)
(* (tr_arith_fin_place, tr_arith_p_place and the lemmas on the residue       *)
(* prime, the residue degree and the ramification index of a place). Of HOL  *)
(* Light: ANT/numfield.ml (number_field, ring_of_integers,                   *)
(* NUMBER_FIELD_DEGREE_POS), ANT/ideal_norm.ml (ideal_norm),                 *)
(* ANT/discriminant.ml (number_field_discriminant), ANT/dedekind_zeta.ml     *)
(* (dedekind_zeta), ANT/prime_split.ml                                       *)
(* (NUMBER_FIELD_FUNDAMENTAL_IDENTITY_Q), ANT/classgroup.ml                  *)
(* (NUMBER_FIELD_FINITE_PRIME_IDEALS_BOUNDED_NORM), ANT/algmisc.ml           *)
(* (REAL_LE_LMUL_ABS), Multivariate/family_sums.ml (the summable families),  *)
(* Multivariate/canal.ml (SUMS_GP and the complex derivatives),              *)
(* Multivariate/transcendentals.ml (CPOW_NUM_EXP and the logarithm),         *)
(* Multivariate/realanalysis.ml (REAL_SUMMABLE_ZETA), Sieve/dseries.ml       *)
(* (dseries, DSERIES_DOMINATION), Sieve/nt.ml (MANGOLDT_LE_LOG,              *)
(* FINITE_NUM_RANGE_LE), Examples/mangoldt.ml (mangoldt, MANGOLDT_PRIMEPOW,  *)
(* MANGOLDT_POS_LE, LOG_2_BOUNDS) and Library/prime.ml (PRIME_EXP,           *)
(* EQ_PRIME_EXP, PRIME_GE_2), with the files below them.                     *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/dedekind_zeta_growth.ml";;
type_invention_error := false;;
needs "Extras/von_koch_cesaro.ml";;
type_invention_error := false;;
needs "Extras/von_koch.ml";;
type_invention_error := false;;
needs "RH/erh_hecke_prime.ml";;
type_invention_error := false;;
needs "RH/erh_hecke_zeta.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
needs "Examples/mangoldt.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/family_sums.ml";;
needs "Sieve/nt.ml";;
needs "Sieve/dseries.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/dedekind_zeta.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Pairs (P,j) of an element P of a set A and an exponent j >= 1, for a      *)
(* function N on A with values >= 2 that takes the values up to any c only   *)
(* finitely often: below, A is the set of the nonzero prime ideals of a ring *)
(* of integers and N the norm.                                               *)
(*                                                                           *)
(* PIT_EXP_BOUNDS: for a >= 2 and j >= 1 the numbers 1, a and j are at most  *)
(* a^j (j < 2^j).                                                            *)
(* PIT_PAIRS_FINITE: the pairs with N P^j <= x are finitely many: N P and j  *)
(* are at most a natural number c >= x.                                      *)
(* PIT_FIBRE: the pairs with N P^j = m are finitely many; on them the first  *)
(* component is injective, as N P >= 2, and its values are the P with        *)
(* N P^j = m for some j >= 1.                                                *)
(* ------------------------------------------------------------------------- *)

let PIT_EXP_BOUNDS = prove
 (`!a j. 2 <= a /\ 1 <= j ==> 1 <= a EXP j /\ a <= a EXP j /\ j <= a EXP j`,
  SMT_TAC[LE_EXP; LT_POW2_REFL; EXP_MONO_LE; EXP_1]);;

let PIT_PAIRS_FINITE = prove
 (`!(A:X->bool) N x.
        (!P. P IN A ==> 2 <= N P) /\ (!c. FINITE {P | P IN A /\ N P <= c})
        ==> FINITE {y | y IN A CROSS (from 1) /\ &(N(FST y) EXP SND y) <= x}`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_TAC `c:num` (SPEC `x:real` REAL_ARCH_SIMPLE) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{P:X | P IN A /\ N P <= c} CROSS (1..c)` THEN
  ASM_REWRITE_TAC[FINITE_CROSS_EQ; FINITE_NUMSEG] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; IN_FROM;
              IN_NUMSEG] THEN
  ASM_SMT_TAC[PIT_EXP_BOUNDS; LE_TRANS; REAL_LE_TRANS; REAL_OF_NUM_LE]);;

let PIT_FIBRE = prove
 (`!(A:X->bool) N m.
        (!P. P IN A ==> 2 <= N P) /\ (!c. FINITE {P | P IN A /\ N P <= c})
        ==> FINITE {y | y IN A CROSS (from 1) /\ N(FST y) EXP SND y = m} /\
            (!y z. y IN {y | y IN A CROSS (from 1) /\
                             N(FST y) EXP SND y = m} /\
                   z IN {y | y IN A CROSS (from 1) /\
                             N(FST y) EXP SND y = m} /\
                   FST y = FST z
                   ==> y = z) /\
            IMAGE FST {y | y IN A CROSS (from 1) /\ N(FST y) EXP SND y = m} =
            {P | P IN A /\ ?j. 1 <= j /\ N P EXP j = m}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{y | y IN (A:X->bool) CROSS (from 1) /\
                     &((N:X->num)(FST y) EXP SND y) <= &m}` THEN
    ASM_SIMP_TAC[PIT_PAIRS_FINITE] THEN
    SIMP_TAC[SUBSET; IN_ELIM_THM; REAL_LE_REFL];
    REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; FORALL_PAIR_THM;
                IN_ELIM_THM; IN_CROSS; IN_FROM; PAIR_EQ] THEN
    ASM_SMT_TAC[EQ_EXP]]);;

(* ------------------------------------------------------------------------- *)
(* Finite sums, grouped by the value of N (SUM_GROUP).                       *)
(*                                                                           *)
(* PIT_PAIR_SUM: the sum of u(P) w(N P^j) over the pairs with N P^j <= x is  *)
(* the sum over m <= x of w(m) times the sum of u(P) over the P with         *)
(* N P^j = m for some j >= 1.                                                *)
(* PIT_NORM_SUM: the P with N P <= x are finitely many, and the sum of       *)
(* h(N P) over them is the sum over the m <= x of h(m) times the number of   *)
(* the P with N P = m; the m can be taken from any b <= 2 on, as N P >= 2.   *)
(* ------------------------------------------------------------------------- *)

let PIT_PAIR_SUM = prove
 (`!(A:X->bool) N u w x.
        (!P. P IN A ==> 2 <= N P) /\ (!c. FINITE {P | P IN A /\ N P <= c})
        ==> sum {(P,j) | P IN A /\ 1 <= j /\ &(N P EXP j) <= x}
                (\(P,j). u P * w(N P EXP j)) =
            sum {m | 1 <= m /\ &m <= x}
                (\m. sum {P | P IN A /\ ?j. 1 <= j /\ N P EXP j = m} u *
                     w m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{(P,j) | P IN A /\ 1 <= j /\ &((N:X->num) P EXP j) <= x} =
    {y | y IN A CROSS (from 1) /\ &(N(FST y) EXP SND y) <= x}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_ELIM_THM;
                IN_CROSS; IN_FROM; CONJ_ASSOC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\y:X#num. (N:X->num) (FST y) EXP SND y`;
    `\(P:X,j:num). (u:X->real) P * w((N:X->num) P EXP j)`;
    `{y | y IN (A:X->bool) CROSS (from 1) /\
          &((N:X->num) (FST y) EXP SND y) <= x}`;
    `{m | 1 <= m /\ &m <= x}`] SUM_GROUP) THEN
  ASM_SIMP_TAC[PIT_PAIRS_FINITE] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_ELIM_THM;
                IN_CROSS; IN_FROM] THEN
    ASM_MESON_TAC[PIT_EXP_BOUNDS];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `m:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`A:X->bool`; `N:X->num`; `m:num`] PIT_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP SUM_IMAGE th]) THEN
  REWRITE_TAC[GSYM SUM_RMUL] THEN
  MATCH_MP_TAC(MESON[SUM_EQ]
   `s = t /\ (!x:X#num. x IN t ==> f x = g x) ==> sum s f = sum t g`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    SIMP_TAC[FORALL_PAIR_THM; IN_ELIM_THM; o_THM]]);;

let PIT_NORM_SUM = prove
 (`!(A:X->bool) N h b x.
        (!P. P IN A ==> 2 <= N P) /\ (!c. FINITE {P | P IN A /\ N P <= c}) /\
        b <= 2
        ==> FINITE {P | P IN A /\ &(N P) <= x} /\
            sum {P | P IN A /\ &(N P) <= x} (\P. h(N P)) =
            sum {n | b <= n /\ &n <= x}
                (\n. &(CARD {P | P IN A /\ N P = n}) * h n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_CHOOSE_TAC `c:num` (SPEC `x:real` REAL_ARCH_SIMPLE) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{P:X | P IN A /\ (N:X->num) P <= c}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; GSYM REAL_OF_NUM_LE] THEN
    ASM_MESON_TAC[REAL_LE_TRANS];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`N:X->num`; `\P:X. (h:num->real) (N P)`;
    `{P:X | P IN A /\ &((N:X->num) P) <= x}`;
    `{n | b <= n /\ &n <= x}`] SUM_GROUP) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LE_TRANS]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{P:X | P IN A /\ (N:X->num) P = n} =
    {P | P IN {P | P IN A /\ &(N P) <= x} /\ N P = n}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SUM_CONST; FINITE_RESTRICT] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC SUM_EQ THEN
  SIMP_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The family u(P) d(N P^j) over all pairs, for u >= 0 and a complex         *)
(* sequence d. The sums of a family and of a series are those of             *)
(* Multivariate/family_sums.ml: a family is summable if the sums of the      *)
(* absolute values over the finite sets are bounded, and then its terms can  *)
(* be grouped by the fibres of any map (FAMILY_SUMS_PARTITION).              *)
(*                                                                           *)
(* PIT_PAIR_FAMILY: if the numbers c(m) d(m), with c(m) the sum of u(P) over *)
(* the P with N P^j = m for some j >= 1, are a summable family, then so is   *)
(* the family over the pairs, with the same sum. A finite set of pairs with  *)
(* N P^j = m contributes at most c(m) |d(m)| to the sum of the absolute      *)
(* values, and all pairs with N P^j = m contribute c(m) d(m) to the sum.     *)
(* PIT_PAIR_REGROUP: if moreover, for every P, the series of u(P) d(N P^j)   *)
(* over j >= 1 has the sum b(P), and r is a map from A to a set R of numbers *)
(* with finite fibres, then the series over q in R of the sum of b(P) over   *)
(* the P with r(P) = q converges to the sum of the c(m) d(m). The family is  *)
(* grouped by P (FAMILY_SUMS_FST) and then by r(P).                          *)
(* ------------------------------------------------------------------------- *)

let PIT_PAIR_FAMILY = prove
 (`!(A:X->bool) N u (d:num->complex).
        (!P. P IN A ==> 2 <= N P) /\ (!c. FINITE {P | P IN A /\ N P <= c}) /\
        (!P. P IN A ==> &0 <= u P) /\
        family_summable (from 1)
          (\m. Cx(sum {P | P IN A /\ ?j. 1 <= j /\ N P EXP j = m} u) * d m)
        ==> ((\y. Cx(u(FST y)) * d(N(FST y) EXP SND y)) family_sums
             infsum (from 1)
               (\m. Cx(sum {P | P IN A /\ ?j. 1 <= j /\ N P EXP j = m} u) *
                    d m))
            (A CROSS (from 1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. FINITE {y | y IN (A:X->bool) CROSS (from 1) /\
                    (N:X->num)(FST y) EXP SND y = m} /\
        (!t. t SUBSET {y | y IN A CROSS (from 1) /\ N(FST y) EXP SND y = m}
             ==> sum t (\y. norm(Cx(u(FST y)) *
                                 (d:num->complex)(N(FST y) EXP SND y)))
                 <= norm(Cx(sum {P | P IN A /\ ?j. 1 <= j /\ N P EXP j = m}
                                u) * d m)) /\
        vsum {y | y IN A CROSS (from 1) /\ N(FST y) EXP SND y = m}
             (\y. Cx(u(FST y)) * d(N(FST y) EXP SND y)) =
        Cx(sum {P | P IN A /\ ?j. 1 <= j /\ N P EXP j = m} u) * d m`
  (LABEL_TAC "fib") THENL
   [X_GEN_TAC `m:num` THEN
    MP_TAC(ISPECL [`A:X->bool`; `N:X->num`; `m:num`] PIT_FIBRE) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!y. y IN {y | y IN (A:X->bool) CROSS (from 1) /\
                    (N:X->num)(FST y) EXP SND y = m}
          ==> FST y IN A /\ N(FST y) EXP SND y = m`
    MP_TAC THENL
     [SIMP_TAC[IN_ELIM_THM; FORALL_PAIR_THM; IN_CROSS]; ALL_TAC] THEN
    ABBREV_TAC
     `fib = {y | y IN (A:X->bool) CROSS (from 1) /\
                 (N:X->num)(FST y) EXP SND y = m}` THEN
    DISCH_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP SUM_IMAGE th]) THEN
    REWRITE_TAC[o_DEF] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:X#num->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `&0 <= sum fib (\y:X#num. (u:X->real)(FST y))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC SUM_POS_LE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
                   REAL_ARITH `&0 <= x ==> abs x = x`] THEN
      TRANS_TAC REAL_LE_TRANS
       `sum t (\y:X#num. (u:X->real)(FST y)) * norm((d:num->complex) m)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[GSYM SUM_RMUL] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
        MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `y:X#num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(y:X#num) IN fib` ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`];
        MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
        MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN ASM_SIMP_TAC[IN_DIFF]];
      ASM_SIMP_TAC[GSYM VSUM_CX; GSYM VSUM_COMPLEX_RMUL] THEN
      MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN (A:X->bool) CROSS (from 1)
        ==> (\y. (N:X->num)(FST y) EXP SND y) y IN from 1`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_FROM] THEN
    ASM_MESON_TAC[PIT_EXP_BOUNDS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `family_summable ((A:X->bool) CROSS (from 1))
      (\y. Cx(u(FST y)) * (d:num->complex)((N:X->num)(FST y) EXP SND y))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `\y:X#num. (N:X->num)(FST y) EXP SND y`
      FAMILY_SUMMABLE_PARTITION) THEN
    MAP_EVERY EXISTS_TAC
     [`from 1`;
      `\m. norm(Cx(sum {P:X | P IN A /\ ?j. 1 <= j /\ N P EXP j = m} u) *
                (d:num->complex) m)`; `B:real`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\y:X#num. (N:X->num)(FST y) EXP SND y`; `(A:X->bool) CROSS (from 1)`;
    `from 1`;
    `\y:X#num. Cx(u(FST y)) * (d:num->complex)((N:X->num)(FST y) EXP SND y)`]
   FAMILY_SUMS_PARTITION) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[FAMILY_SUM_FINITE] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP INFSUM_UNIQUE) THEN
  ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM]);;

let PIT_PAIR_REGROUP = prove
 (`!(A:X->bool) N u (d:num->complex) (r:X->num) b R.
        (!P. P IN A ==> 2 <= N P) /\ (!c. FINITE {P | P IN A /\ N P <= c}) /\
        (!P. P IN A ==> &0 <= u P) /\
        family_summable (from 1)
          (\m. Cx(sum {P | P IN A /\ ?j. 1 <= j /\ N P EXP j = m} u) * d m) /\
        (!P. P IN A ==> ((\j. Cx(u P) * d(N P EXP j)) sums b P) (from 1)) /\
        (!P. P IN A ==> r P IN R) /\ (!q. FINITE {P | P IN A /\ r P = q})
        ==> ((\q. vsum {P | P IN A /\ r P = q} b) sums
             infsum (from 1)
               (\m. Cx(sum {P | P IN A /\ ?j. 1 <= j /\ N P EXP j = m} u) *
                    d m)) R`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`A:X->bool`; `N:X->num`; `u:X->real`; `d:num->complex`]
    PIT_PAIR_FAMILY) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `l = infsum (from 1)
         (\m. Cx(sum {P:X | P IN A /\ ?j. 1 <= j /\ N P EXP j = m} u) *
              (d:num->complex) m)` THEN
  ABBREV_TAC
   `a = \y:X#num. Cx(u(FST y)) *
                  (d:num->complex)((N:X->num)(FST y) EXP SND y)` THEN
  DISCH_TAC THEN MATCH_MP_TAC FAMILY_SUMS_SERIES THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FAMILY_SUMS_SUMMABLE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FAMILY_SUM_UNIQUE) THEN
  SUBGOAL_THEN `((b:X->complex) family_sums l) A` ASSUME_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMS_EQ THEN
    EXISTS_TAC `\P:X. family_sum (from 1) (\j. (a:X#num->complex)(P,j))` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `P:X` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`A:X->bool`; `from 1`; `a:X#num->complex`; `P:X`]
        FAMILY_SUMMABLE_ROW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o MATCH_MP FAMILY_SUM_INFSUM) THEN
      MATCH_MP_TAC INFSUM_UNIQUE THEN EXPAND_TAC "a" THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`A:X->bool`; `from 1`; `a:X#num->complex`]
        FAMILY_SUMS_FST) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:X->num`; `A:X->bool`; `R:num->bool`; `b:X->complex`]
    FAMILY_SUMS_PARTITION) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[FAMILY_SUMS_SUMMABLE]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP FAMILY_SUM_UNIQUE) THEN
  ASM_SIMP_TAC[FAMILY_SUM_FINITE]);;

(* ------------------------------------------------------------------------- *)
(* PIT_DSERIES_FAMILY_SUMMABLE: for coefficients a(n) with                   *)
(* |a(n)| <= B (1 + log n)^k and Re s > 1 the terms a(n) / n^s are a         *)
(* summable family: they are dominated by a multiple of 1 / n^((Re s + 1)/2) *)
(* (DSERIES_DOMINATION of Sieve/dseries.ml).                                 *)
(* ------------------------------------------------------------------------- *)

let PIT_DSERIES_FAMILY_SUMMABLE = prove
 (`!a B k s.
        (!n. 1 <= n ==> norm(a n) <= B * (&1 + log(&n)) pow k) /\ &1 < Re s
        ==> family_summable (from 1) (\n. a n / Cx(&n) cpow s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_COMPARISON_SERIES THEN
  EXISTS_TAC
   `\n. B * (&k / ((Re s - &1) / &2)) pow k * exp((Re s - &1) / &2) *
        inv(&n rpow ((Re s + &1) / &2))` THEN
  REWRITE_TAC[IN_FROM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`1`; `(Re s + &1) / &2`] REAL_SUMMABLE_ZETA) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `exp((Re s - &1) / &2)` o
      MATCH_MP REAL_SUMMABLE_LMUL) THEN
    DISCH_THEN(MP_TAC o SPEC `(&k / ((Re s - &1) / &2)) pow k` o
      MATCH_MP REAL_SUMMABLE_LMUL) THEN
    DISCH_THEN(MP_TAC o SPEC `B:real` o MATCH_MP REAL_SUMMABLE_LMUL) THEN
    REWRITE_TAC[REAL_SUMMABLE; o_DEF];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC DSERIES_DOMINATION THEN
    ASM_REWRITE_TAC[REAL_LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The nonzero prime ideals of the ring of integers of a number field k. In  *)
(* the proofs their set is tr_arith_fin_place k of                           *)
(* Tensor/tr_arith_place_defs.ml, and the set of those above a rational      *)
(* prime p is tr_arith_p_place k p: P lies above its residue prime           *)
(* p = tr_arith_fin_place_res_prime k P, and N P = p^f with the residue      *)
(* degree f = tr_arith_fin_place_f k P >= 1                                  *)
(* (TR_ARITH_FIN_PLACE_ABS_NORM_EQ).                                         *)
(*                                                                           *)
(* PIT_PRIME_IDEALS: N P >= 2, and the P with N P <= c are finitely many     *)
(* (NUMBER_FIELD_FINITE_PRIME_IDEALS_BOUNDED_NORM of ANT/classgroup.ml).     *)
(* PIT_RESIDUE_DEGREE_SUM: the sum of the residue degrees of the P above p   *)
(* is at most the degree n of k: the sum of e(P) f(P) is n                   *)
(* (NUMBER_FIELD_FUNDAMENTAL_IDENTITY_Q), and e(P) >= 1.                     *)
(* ------------------------------------------------------------------------- *)

let PIT_PRIME_IDEALS = prove
 (`!k:A ring.
        number_field k
        ==> (!P. P IN tr_arith_fin_place k
                 ==> 2 <= ideal_norm (ring_of_integers k) P) /\
            (!c. FINITE {P | P IN tr_arith_fin_place k /\
                             ideal_norm (ring_of_integers k) P <= c})`,
  SIMP_TAC[ERH_HECKE_IDEAL_NORM_GE_2] THEN
  REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  SIMP_TAC[NUMBER_FIELD_FINITE_PRIME_IDEALS_BOUNDED_NORM]);;

let PIT_RESIDUE_DEGREE_SUM = prove
 (`!(k:A ring) p.
        number_field k /\ prime p
        ==> sum (tr_arith_p_place k p) (\P. &(tr_arith_fin_place_f k P))
            <= &(extension_degree (subfield_generated k {},k) I)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (tr_arith_p_place (k:A ring) p)
        (\P. &(tr_arith_fin_place_e k P * tr_arith_fin_place_f k P))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN
    ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_FINITE_RES_PRIME; TR_ARITH_MEM_P_PLACES;
                 REAL_OF_NUM_LE] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `P:A->bool`] TR_ARITH_FIN_PLACE_E_POS) THEN
    ASM_REWRITE_TAC[ARITH_RULE `0 < e <=> 1 <= e`] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `f = 1 * f`] THEN
    ASM_REWRITE_TAC[LE_MULT_RCANCEL];
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUM; TR_ARITH_FIN_PLACE_FINITE_RES_PRIME;
                 REAL_OF_NUM_LE; TR_ARITH_FIN_PLACE_P_PLACE_EQ;
                 tr_arith_fin_place_e; tr_arith_fin_place_f;
                 NUMBER_FIELD_FUNDAMENTAL_IDENTITY_Q; LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The von Mangoldt function of k: Lambda_k(m) is the sum of log N P over    *)
(* the P with N P^j = m for some j >= 1.                                     *)
(*                                                                           *)
(* PIT_NORM_POWER: if N P^j = m with j >= 1 and p is the residue prime of P, *)
(* then m = p^i with i >= 1 (as N P = p^f), mangoldt(m) = log p and          *)
(* log N P = f(P) log p.                                                     *)
(* DEDEKIND_MANGOLDT_BOUND: 0 <= Lambda_k(m) <= n mangoldt(m). If some P0    *)
(* has N P0^j0 = m, with the residue prime p, then mangoldt(m) = log p, and  *)
(* every P of the sum has the residue prime p, as m is a power of both       *)
(* primes (EQ_PRIME_EXP): P lies above p, and log N P = f(P) log p. So the   *)
(* sum is at most log p times the sum of the f(P) over the P above p.        *)
(* PIT_MANGOLDT_PRIME: the sum of log N P over the P of norm m, which is     *)
(* log m times their number, is at most Lambda_k(m); they are equal if m is  *)
(* a prime (then N P^j = m only for j = 1), and Lambda_k(m) <= n mangoldt(m) *)
(* bounds the difference otherwise.                                          *)
(* ------------------------------------------------------------------------- *)

let PIT_NORM_POWER = prove
 (`!(k:A ring) P j m.
        number_field k /\ P IN tr_arith_fin_place k /\ 1 <= j /\
        ideal_norm (ring_of_integers k) P EXP j = m
        ==> prime(tr_arith_fin_place_res_prime k P) /\
            mangoldt m = log(&(tr_arith_fin_place_res_prime k P)) /\
            log(&(ideal_norm (ring_of_integers k) P)) =
            &(tr_arith_fin_place_f k P) *
            log(&(tr_arith_fin_place_res_prime k P)) /\
            ?i. 1 <= i /\ m = tr_arith_fin_place_res_prime k P EXP i`,
  SMT_TAC[TR_ARITH_FIN_PLACE_ABS_NORM_EQ; TR_ARITH_FIN_PLACE_RES_PRIME;
          TR_ARITH_FIN_PLACE_F_POS; EXP_EXP; MULT_EQ_0; MANGOLDT_PRIMEPOW;
          PRIME_GE_2; REAL_OF_NUM_POW; LOG_POW; REAL_OF_NUM_LT;
          ARITH_RULE `1 <= n <=> ~(n = 0)`; ARITH_RULE `0 < n <=> ~(n = 0)`]);;

let DEDEKIND_MANGOLDT_BOUND = prove
 (`!(k:A ring) m.
        number_field k /\ 1 <= m
        ==> &0 <= sum {P | prime_ideal (ring_of_integers k) P /\
                           ~(P = {ring_0 k}) /\
                           ?j. 1 <= j /\
                               ideal_norm (ring_of_integers k) P EXP j = m}
                      (\P. log(&(ideal_norm (ring_of_integers k) P))) /\
            sum {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\
                     ?j. 1 <= j /\
                         ideal_norm (ring_of_integers k) P EXP j = m}
                (\P. log(&(ideal_norm (ring_of_integers k) P)))
            <= &(extension_degree (subfield_generated k {},k) I) *
               mangoldt m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `S = {P | prime_ideal (ring_of_integers k) P /\
             ~(P = {ring_0 (k:A ring)}) /\
             ?j. 1 <= j /\ ideal_norm (ring_of_integers k) P EXP j = m}` THEN
  SUBGOAL_THEN
   `!P:A->bool.
        P IN S
        ==> P IN tr_arith_fin_place k /\
            ?j. 1 <= j /\ ideal_norm (ring_of_integers k) P EXP j = m`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM; tr_arith_fin_place] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `S:(A->bool)->bool = {}` THENL
   [ASM_SIMP_TAC[SUM_CLAUSES; REAL_LE_REFL; REAL_LE_MUL; REAL_POS;
                 MANGOLDT_POS_LE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `P0:A->bool` o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime k (P0:A->bool)` THEN
  SUBGOAL_THEN
   `prime p /\ &0 <= log(&p) /\ mangoldt m = log(&p) /\
    !P:A->bool.
        P IN S
        ==> P IN tr_arith_p_place k p /\
            log(&(ideal_norm (ring_of_integers k) P)) =
            &(tr_arith_fin_place_f k P) * log(&p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PIT_NORM_POWER; EQ_PRIME_EXP; TR_ARITH_MEM_P_PLACES;
                PRIME_GE_2; LOG_POS; REAL_OF_NUM_LE;
                ARITH_RULE `1 <= n <=> ~(n = 0)`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `sum S (\P:A->bool. log(&(ideal_norm (ring_of_integers k) P))) =
    sum S (\P. &(tr_arith_fin_place_f k P) * log(&p))`
  SUBST1_TAC THENL [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (tr_arith_p_place (k:A ring) p)
        (\P. &(tr_arith_fin_place_f k P) * log(&p))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_FINITE_RES_PRIME; SUBSET; REAL_LE_MUL;
                 REAL_POS];
    REWRITE_TAC[SUM_RMUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[PIT_RESIDUE_DEGREE_SUM]]);;

let PIT_MANGOLDT_PRIME = prove
 (`!(k:A ring) m.
        number_field k /\ 1 <= m
        ==> &(CARD {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\
                        ideal_norm (ring_of_integers k) P = m}) * log(&m)
            <= sum {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\
                        ?j. 1 <= j /\
                            ideal_norm (ring_of_integers k) P EXP j = m}
                   (\P. log(&(ideal_norm (ring_of_integers k) P))) /\
            sum {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\
                     ?j. 1 <= j /\
                         ideal_norm (ring_of_integers k) P EXP j = m}
                (\P. log(&(ideal_norm (ring_of_integers k) P)))
            <= &(CARD {P | prime_ideal (ring_of_integers k) P /\
                           ~(P = {ring_0 k}) /\
                           ideal_norm (ring_of_integers k) P = m}) * log(&m) +
               &(extension_degree (subfield_generated k {},k) I) *
               (if prime m then &0 else mangoldt m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:num`] DEDEKIND_MANGOLDT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `S = {P | prime_ideal (ring_of_integers k) P /\
             ~(P = {ring_0 (k:A ring)}) /\
             ?j. 1 <= j /\ ideal_norm (ring_of_integers k) P EXP j = m}` THEN
  ABBREV_TAC
   `D = {P | prime_ideal (ring_of_integers k) P /\
             ~(P = {ring_0 (k:A ring)}) /\
             ideal_norm (ring_of_integers k) P = m}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(!P:A->bool.
        P IN S
        ==> P IN tr_arith_fin_place k /\
            ?j. 1 <= j /\ ideal_norm (ring_of_integers k) P EXP j = m) /\
    (!P. P IN D <=> P IN S /\ ideal_norm (ring_of_integers k) P = m)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["S"; "D"] THEN
    REWRITE_TAC[IN_ELIM_THM; tr_arith_fin_place] THEN
    MESON_TAC[EXP_1; LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P:A->bool.
        P IN S
        ==> &0 <= log(&(ideal_norm (ring_of_integers k) P)) /\
            ideal_norm (ring_of_integers k) P <= m /\
            (prime m ==> ideal_norm (ring_of_integers k) P = m)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_HECKE_IDEAL_NORM_GE_2; PIT_EXP_BOUNDS; LOG_POS;
                REAL_OF_NUM_LE; PRIME_EXP; EXP_1; LE_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(S:(A->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{P | P IN tr_arith_fin_place (k:A ring) /\
                     ideal_norm (ring_of_integers k) P <= m}` THEN
    ASM_SIMP_TAC[PIT_PRIME_IDEALS; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(CARD(D:(A->bool)->bool)) * log(&m) =
    sum D (\P. log(&(ideal_norm (ring_of_integers k) P)))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `FINITE(D:(A->bool)->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `S:(A->bool)->bool` THEN
      ASM_SIMP_TAC[SUBSET];
      ASM_SIMP_TAC[GSYM SUM_CONST] THEN MATCH_MP_TAC SUM_EQ THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN ASM_SIMP_TAC[IN_DIFF; SUBSET];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `S:(A->bool)->bool = D` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION] THEN ASM_MESON_TAC[]; REAL_ARITH_TAC];
    MATCH_MP_TAC(REAL_ARITH `s <= b /\ &0 <= t ==> s <= t + b`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUM_POS_LE THEN
    ASM_SIMP_TAC[LOG_POS; REAL_OF_NUM_LE]]);;

(* ------------------------------------------------------------------------- *)
(* The counting functions as sums over the natural numbers.                  *)
(*                                                                           *)
(* PIT_PSI_SUM_WEIGHT: the sum of log(N P) w(N P^j) over the pairs with      *)
(* N P^j <= x is the sum of Lambda_k(m) w(m) over m <= x (PIT_PAIR_SUM).     *)
(* DEDEKIND_PSI_SUM: the case w = 1, psi_k(x) as the sum of Lambda_k.        *)
(* PIT_THETA_SUM: the sum of h(N P) over the P with N P <= x is the sum over *)
(* the m <= x, from any b <= 2 on, of h(m) times the number of the P of      *)
(* norm m (PIT_NORM_SUM); h = log gives theta_k(x).                          *)
(* PIT_PI_SUM: the case h = 1 and b = 2, the number pi_k(x) of the P with    *)
(* N P <= x, which are finitely many.                                        *)
(* PIT_PSI_THETA: theta_k(x) <= psi_k(x) <= theta_k(x) + n sqrt(x) log(x)^2  *)
(* for x >= 1. Term by term (PIT_MANGOLDT_PRIME), psi_k(x) - theta_k(x) lies *)
(* between 0 and n times the sum of mangoldt over the m <= x that are not    *)
(* primes, and VK_PSI_THETA of Extras/von_koch.ml for the set of these m     *)
(* bounds that sum by sqrt(x) log(x)^2.                                      *)
(* ------------------------------------------------------------------------- *)

let PIT_PSI_SUM_WEIGHT = prove
 (`!(k:A ring) w x.
        number_field k
        ==> sum {(P,j) | prime_ideal (ring_of_integers k) P /\
                         ~(P = {ring_0 k}) /\ 1 <= j /\
                         &(ideal_norm (ring_of_integers k) P EXP j) <= x}
                (\(P,j). log(&(ideal_norm (ring_of_integers k) P)) *
                         w(ideal_norm (ring_of_integers k) P EXP j)) =
            sum {m | 1 <= m /\ &m <= x}
                (\m. sum {P | prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k}) /\
                              ?j. 1 <= j /\
                                  ideal_norm (ring_of_integers k) P EXP j = m}
                         (\P. log(&(ideal_norm (ring_of_integers k) P))) *
                     w m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`tr_arith_fin_place (k:A ring)`;
    `ideal_norm (ring_of_integers (k:A ring))`;
    `\P:A->bool. log(&(ideal_norm (ring_of_integers k) P))`;
    `w:num->real`; `x:real`] PIT_PAIR_SUM) THEN
  ASM_SIMP_TAC[PIT_PRIME_IDEALS] THEN
  REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM; GSYM CONJ_ASSOC]);;

let DEDEKIND_PSI_SUM = prove
 (`!(k:A ring) x.
        number_field k
        ==> sum {(P,j) | prime_ideal (ring_of_integers k) P /\
                         ~(P = {ring_0 k}) /\ 1 <= j /\
                         &(ideal_norm (ring_of_integers k) P EXP j) <= x}
                (\(P,j). log(&(ideal_norm (ring_of_integers k) P))) =
            sum {m | 1 <= m /\ &m <= x}
                (\m. sum {P | prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k}) /\
                              ?j. 1 <= j /\
                                  ideal_norm (ring_of_integers k) P EXP j = m}
                         (\P. log(&(ideal_norm (ring_of_integers k) P))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `\m:num. &1`; `x:real`] PIT_PSI_SUM_WEIGHT) THEN
  ASM_REWRITE_TAC[REAL_MUL_RID]);;

let PIT_THETA_SUM = prove
 (`!(k:A ring) h b x.
        number_field k /\ b <= 2
        ==> sum {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\
                     &(ideal_norm (ring_of_integers k) P) <= x}
                (\P. h(ideal_norm (ring_of_integers k) P)) =
            sum {n | b <= n /\ &n <= x}
                (\n. &(CARD {P | prime_ideal (ring_of_integers k) P /\
                                 ~(P = {ring_0 k}) /\
                                 ideal_norm (ring_of_integers k) P = n}) *
                     h n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`tr_arith_fin_place (k:A ring)`;
    `ideal_norm (ring_of_integers (k:A ring))`;
    `h:num->real`; `b:num`; `x:real`] PIT_NORM_SUM) THEN
  ASM_SIMP_TAC[PIT_PRIME_IDEALS] THEN
  REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  SIMP_TAC[]);;

let PIT_PI_SUM = prove
 (`!(k:A ring) x.
        number_field k
        ==> &(CARD {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\
                        &(ideal_norm (ring_of_integers k) P) <= x}) =
            sum {n | 2 <= n /\ &n <= x}
                (\n. &(CARD {P | prime_ideal (ring_of_integers k) P /\
                                 ~(P = {ring_0 k}) /\
                                 ideal_norm (ring_of_integers k) P = n}))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`tr_arith_fin_place (k:A ring)`;
    `ideal_norm (ring_of_integers (k:A ring))`;
    `\n:num. &1`; `2`; `x:real`] PIT_NORM_SUM) THEN
  ASM_SIMP_TAC[PIT_PRIME_IDEALS; LE_REFL] THEN
  REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM; GSYM CONJ_ASSOC;
              REAL_MUL_RID] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  ASM_SIMP_TAC[SUM_CONST; REAL_MUL_RID]);;

let PIT_PSI_THETA = prove
 (`!(k:A ring) x.
        number_field k /\ &1 <= x
        ==> sum {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\
                     &(ideal_norm (ring_of_integers k) P) <= x}
                (\P. log(&(ideal_norm (ring_of_integers k) P)))
            <= sum {(P,j) | prime_ideal (ring_of_integers k) P /\
                            ~(P = {ring_0 k}) /\ 1 <= j /\
                            &(ideal_norm (ring_of_integers k) P EXP j) <= x}
                   (\(P,j). log(&(ideal_norm (ring_of_integers k) P))) /\
            sum {(P,j) | prime_ideal (ring_of_integers k) P /\
                         ~(P = {ring_0 k}) /\ 1 <= j /\
                         &(ideal_norm (ring_of_integers k) P EXP j) <= x}
                (\(P,j). log(&(ideal_norm (ring_of_integers k) P)))
            <= sum {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\
                        &(ideal_norm (ring_of_integers k) P) <= x}
                   (\P. log(&(ideal_norm (ring_of_integers k) P))) +
               &(extension_degree (subfield_generated k {},k) I) *
               sqrt x * log x pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[DEDEKIND_PSI_SUM] THEN
  MP_TAC(ISPECL [`k:A ring`; `\n:num. log(&n)`; `1`; `x:real`]
    PIT_THETA_SUM) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= p - t /\ p - t <= b ==> t <= p /\ p <= t + b`) THEN
  SIMP_TAC[GSYM SUM_SUB; FINITE_NUM_RANGE_LE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:num`] PIT_MANGOLDT_PRIME) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {m | 1 <= m /\ &m <= x}
        (\m. &(extension_degree (subfield_generated (k:A ring) {},k) I) *
             (if prime m then &0 else mangoldt m))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[FINITE_NUM_RANGE_LE; IN_ELIM_THM] THEN
    X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:num`] PIT_MANGOLDT_PRIME) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[REAL_POS] THEN
  MP_TAC(ISPECL [`{m | ~prime m}`; `x:real`] VK_PSI_THETA) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN `{p | prime p /\ &p <= x /\ ~prime p} = {}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_CLAUSES; REAL_ADD_LID] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `{n | 1 <= n /\ &n <= x /\ ~prime n} =
    {n | n IN {m | 1 <= m /\ &m <= x} /\ ~prime n}`
  SUBST1_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; CONJ_ASSOC];
    REWRITE_TAC[SUM_RESTRICT_SET; COND_SWAP]]);;

(* ------------------------------------------------------------------------- *)
(* The logarithmic derivative of the Dedekind zeta function as a Dirichlet   *)
(* series.                                                                   *)
(*                                                                           *)
(* PIT_PRIME_LD: for Re s > 1 the series of log(N P) / (N P^j)^s over j >= 1 *)
(* has the sum erh_hecke_prime_ld k (\x. Cx(&1)) P s, which is               *)
(* log(N P) x / (1 - x) with x = 1 / N P^s: a geometric series, as           *)
(* (N P^j)^s = (N P^s)^j (CPOW_NUM_EXP) and |x| <= 1/2.                      *)
(* PIT_LOGDERIV_SERIES: the Dirichlet series of Lambda_k at s is             *)
(* erh_hecke_prime_nld k (\x. Cx(&1)) s, minus the logarithmic derivative    *)
(* of the L-function of the trivial character. That function is the sum of   *)
(* the series over the primes p of the sums of the erh_hecke_prime_ld over   *)
(* the P above p (ERH_HECKE_PRIME_LOGDERIV), and by PIT_PAIR_REGROUP this    *)
(* series converges to the sum of the Dirichlet series as well; the family   *)
(* is summable by DEDEKIND_MANGOLDT_BOUND and PIT_DSERIES_FAMILY_SUMMABLE.   *)
(* DEDEKIND_ZETA_LOGDERIV: for an entire g with g(s) = (s - 1) zeta_k(s) on  *)
(* Re s > 1, 1 / (s - 1) - g'(s) / g(s) is the Dirichlet series of Lambda_k  *)
(* there. The L-function L of the trivial character is zeta_k on Re s > 1    *)
(* (ERH_HECKE_TRIVIAL_L_EQ_DEDEKIND_ZETA), so L(w) = g(w) / (w - 1) there,   *)
(* L'(s) = (g'(s) (s - 1) - g(s)) / (s - 1)^2, and L(s) is not 0             *)
(* (ERH_HECKE_PRIME_LOGDERIV).                                               *)
(* ------------------------------------------------------------------------- *)

let PIT_PRIME_LD = prove
 (`!(k:A ring) P s.
        number_field k /\ P IN tr_arith_fin_place k /\ &1 < Re s
        ==> ((\j. Cx(log(&(ideal_norm (ring_of_integers k) P))) *
                  inv(Cx(&(ideal_norm (ring_of_integers k) P EXP j)) cpow s))
             sums erh_hecke_prime_ld k (\x. Cx(&1)) P s) (from 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `\x:adele. Cx(&1)`; `P:A->bool`; `s:complex`]
    ERH_HECKE_PRIME_X_ONE) THEN
  MP_TAC(ISPECL [`k:A ring`; `\x:adele. Cx(&1)`; `P:A->bool`; `s:complex`]
    ERH_HECKE_PRIME_DEN_EQ) THEN
  ASM_SIMP_TAC[ERH_HECKE_FINITE_ORDER_ONE; REAL_LT_IMP_LE; erh_hecke_euler_den;
               ERH_HECKE_EULER_ONE; COMPLEX_MUL_LID] THEN
  REWRITE_TAC[COMPLEX_RING `Cx(&1) - a = Cx(&1) - b <=> a = b`] THEN
  REWRITE_TAC[erh_hecke_prime_ld; CPOW_NUM_EXP; GSYM COMPLEX_POW_INV] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
  MP_TAC(SPECL [`1`; `erh_hecke_prime_x (k:A ring) (\x. Cx(&1)) P s`]
    SUMS_GP) THEN
  REWRITE_TAC[COMPLEX_POW_1] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REAL_ARITH_TAC);;

let PIT_LOGDERIV_SERIES = prove
 (`!(k:A ring) s.
        number_field k /\ &1 < Re s
        ==> dseries
             (\m. Cx(sum {P | prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k}) /\
                              ?j. 1 <= j /\
                                  ideal_norm (ring_of_integers k) P EXP j = m}
                         (\P. log(&(ideal_norm (ring_of_integers k) P))))) s =
            erh_hecke_prime_nld k (\x. Cx(&1)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `\x:adele. Cx(&1)`] ERH_HECKE_PRIME_LOGDERIV) THEN
  ASM_REWRITE_TAC[ERH_HECKE_FINITE_ORDER_ONE] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o C MP (ASSUME `&1 < Re s`) o
    SPEC `s:complex`) THEN
  MP_TAC(ISPECL
   [`tr_arith_fin_place (k:A ring)`;
    `ideal_norm (ring_of_integers (k:A ring))`;
    `\P:A->bool. log(&(ideal_norm (ring_of_integers k) P))`;
    `\m. inv(Cx(&m) cpow s)`; `tr_arith_fin_place_res_prime (k:A ring)`;
    `\P. erh_hecke_prime_ld (k:A ring) (\x. Cx(&1)) P s`; `{p | prime p}`]
   PIT_PAIR_REGROUP) THEN
  ASM_SIMP_TAC[PIT_PRIME_IDEALS; PIT_PRIME_LD; GSYM tr_arith_p_place;
               TR_ARITH_FIN_PLACE_FINITE_RES_PRIME;
               TR_ARITH_FIN_PLACE_RES_PRIME; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `!m. {P | P IN tr_arith_fin_place k /\
             ?j. 1 <= j /\ ideal_norm (ring_of_integers k) P EXP j = m} =
        {P | prime_ideal (ring_of_integers k) P /\
             ~(P = {ring_0 (k:A ring)}) /\
             ?j. 1 <= j /\ ideal_norm (ring_of_integers k) P EXP j = m}`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM; GSYM CONJ_ASSOC];
    ALL_TAC] THEN
  REWRITE_TAC[dseries; complex_div] THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[SERIES_UNIQUE]] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LOG_POS THEN
    REWRITE_TAC[REAL_OF_NUM_LE] THEN
    ASM_MESON_TAC[ERH_HECKE_IDEAL_NORM_GE_2; ARITH_RULE `2 <= n ==> 1 <= n`];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[complex_div] PIT_DSERIES_FAMILY_SUMMABLE) THEN
  MAP_EVERY EXISTS_TAC
   [`&(extension_degree (subfield_generated (k:A ring) {},k) I)`; `1`] THEN
  ASM_REWRITE_TAC[REAL_POW_1; COMPLEX_NORM_CX] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:num`] DEDEKIND_MANGOLDT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    REAL_LE_TRANS)) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
  MP_TAC(SPEC `m:num` MANGOLDT_LE_LOG) THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= m ==> ~(m = 0)`] THEN REAL_ARITH_TAC);;

let DEDEKIND_ZETA_LOGDERIV = prove
 (`!(k:A ring) g s.
        number_field k /\ g holomorphic_on (:complex) /\
        (!s. &1 < Re s ==> g s = (s - Cx(&1)) * dedekind_zeta k s) /\
        &1 < Re s
        ==> Cx(&1) / (s - Cx(&1)) - complex_derivative g s / g s =
            dseries
             (\m. Cx(sum {P | prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k}) /\
                              ?j. 1 <= j /\
                                  ideal_norm (ring_of_integers k) P EXP j = m}
                         (\P. log(&(ideal_norm (ring_of_integers k) P))))) s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
  ASM_SIMP_TAC[PIT_LOGDERIV_SERIES;
               GSYM ERH_HECKE_TRIVIAL_L_EQ_DEDEKIND_ZETA] THEN
  REWRITE_TAC[erh_hecke_prime_nld] THEN
  MP_TAC(ISPECL [`k:A ring`; `\x:adele. Cx(&1)`] ERH_HECKE_PRIME_LOGDERIV) THEN
  ASM_REWRITE_TAC[ERH_HECKE_FINITE_ORDER_ONE] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o C MP (ASSUME `&1 < Re s`) o
    SPEC `s:complex`) THEN
  SPEC_TAC(`erh_hecke_l (k:A ring) (\x. Cx(&1)) {}`,`L:complex->complex`) THEN
  GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `!w. &1 < Re w ==> ~(w = Cx(&1))` ASSUME_TAC THENL
   [GEN_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    SIMP_TAC[RE_CX; REAL_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(L has_complex_derivative
     (complex_derivative g s * (s - Cx(&1)) - g s * Cx(&1)) /
     (s - Cx(&1)) pow 2) (at s)`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    MAP_EVERY EXISTS_TAC
     [`\w. (g:complex->complex) w / (w - Cx(&1))`; `{w | &1 < Re w}`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_RE_GT];
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ASM_SIMP_TAC[IN_ELIM_THM; COMPLEX_FIELD
       `~(w = Cx(&1)) ==> ((w - Cx(&1)) * z) / (w - Cx(&1)) = z`];
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DIV_AT THEN
      ASM_SIMP_TAC[COMPLEX_SUB_0; HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
        EXISTS_TAC `(:complex)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
        COMPLEX_DIFF_TAC THEN REWRITE_TAC[COMPLEX_SUB_RZERO]]];
    DISCH_THEN(SUBST1_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_DERIVATIVE) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `~(s = Cx(&1))` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `~((L:complex->complex) s = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The discriminant, the degree, and the hypotheses of the general theorems. *)
(*                                                                           *)
(* PIT_LOG_DISCRIMINANT: log d >= 0, as d >= 1 (DZG_DISCRIMINANT_GE_1 of     *)
(* Extras/dedekind_zeta_growth.ml: the discriminant is an integer other than *)
(* 0), n >= 1, and log(d x^n) = log d + n log x for x > 0.                   *)
(* PIT_HYPOTHESES: there is a number B >= 0 such that every number field k   *)
(* has a function f and a number K with log K <= log d + n B that satisfy    *)
(* the hypotheses of VON_KOCH_GENERAL_SHARP and                              *)
(* VON_KOCH_GENERAL_CESARO_SHARP with the exponent n + 1, e = 1 and the      *)
(* sequence Lambda_k: f is admissible with the exponent n + 1 and the        *)
(* constant K (vk_admissible of Extras/von_koch_zeta.ml: f is entire,        *)
(* K >= 1, |f(s)| <= K (|s| + 1)^(n + 1) for Re s >= 1/10, and               *)
(* |f(2 + i t)| >= 1/4), its zeros in Re s > 0 lie on the line Re s = 1/2,   *)
(* |Lambda_k(m)| <= (n + 2) mangoldt(m), and 1 / (s - 1) - f'(s) / f(s) is   *)
(* the Dirichlet series of Lambda_k on Re s > 1. With an entire g that is    *)
(* (s - 1) zeta_k(s) on Re s > 1 and the constant C of                       *)
(* DEDEKIND_ZETA_ADMISSIBLE: f = exp(n) g, K = d C^n and B = log(|C| + 1).   *)
(* The logarithmic derivative of f is that of g.                             *)
(* ------------------------------------------------------------------------- *)

let PIT_LOG_DISCRIMINANT = prove
 (`!(k:A ring) x.
        number_field k /\ &0 < x
        ==> &0 <= log(abs(real_of_int(number_field_discriminant k))) /\
            &1 <= &(extension_degree (subfield_generated k {},k) I) /\
            log(abs(real_of_int(number_field_discriminant k)) *
                x pow extension_degree (subfield_generated k {},k) I) =
            log(abs(real_of_int(number_field_discriminant k))) +
            &(extension_degree (subfield_generated k {},k) I) * log x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DZG_DISCRIMINANT_GE_1) THEN
  ASM_SIMP_TAC[LOG_POS; REAL_OF_NUM_LE; NUMBER_FIELD_DEGREE_POS; LOG_MUL;
               LOG_POW; REAL_POW_LT;
               REAL_ARITH `&1 <= d ==> &0 < d`]);;

let PIT_HYPOTHESES = prove
 (`?B. &0 <= B /\
      !k:A ring.
        number_field k
        ==> ?f K.
              log K <= log(abs(real_of_int(number_field_discriminant k))) +
                       &(extension_degree (subfield_generated k {},k) I) * B /\
              vk_admissible
                (extension_degree (subfield_generated k {},k) I + 1) K f /\
              (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
              (!m. 1 <= m
                   ==> norm(Cx(sum {P | prime_ideal (ring_of_integers k) P /\
                                        ~(P = {ring_0 k}) /\
                                        ?j. 1 <= j /\
                                            ideal_norm (ring_of_integers k) P
                                            EXP j = m}
                                   (\P. log(&(ideal_norm (ring_of_integers k)
                                                         P)))))
                       <= (&(extension_degree (subfield_generated k {},k) I +
                             1) + &1) * mangoldt m) /\
              (!s. &1 < Re s
                   ==> Cx(&1) / (s - Cx(&1)) - complex_derivative f s / f s =
                       dseries
                        (\m. Cx(sum {P | prime_ideal (ring_of_integers k) P /\
                                         ~(P = {ring_0 k}) /\
                                         ?j. 1 <= j /\
                                             ideal_norm (ring_of_integers k) P
                                             EXP j = m}
                                    (\P. log(&(ideal_norm (ring_of_integers k)
                                                          P))))) s)`,
  X_CHOOSE_TAC `C:real` DEDEKIND_ZETA_ADMISSIBLE THEN
  EXISTS_TAC `log(abs C + &1)` THEN
  CONJ_TAC THENL [MATCH_MP_TAC LOG_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `g:complex->complex` MP_TAC o
    MATCH_MP ERH_HECKE_EXISTS_CONTINUATION) THEN
  REWRITE_TAC[erh_is_continuation] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:A ring`; `g:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC th THEN
    MP_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE[vk_admissible] th)))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP DZG_DISCRIMINANT_GE_1) THEN
  MP_TAC(GEN `m:num`
   (SPECL [`k:A ring`; `m:num`] DEDEKIND_MANGOLDT_BOUND)) THEN
  MP_TAC(GEN `s:complex`
   (SPECL [`k:A ring`; `g:complex->complex`; `s:complex`]
          DEDEKIND_ZETA_LOGDERIV)) THEN
  MP_TAC(GEN `s:complex`
   (SPECL [`k:A ring`; `g:complex->complex`; `s:complex`]
          DEDEKIND_ZETA_ZERO_HALF)) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`extension_degree (subfield_generated (k:A ring) {},k) I`,
           `n:num`) THEN
  SPEC_TAC(`abs(real_of_int(number_field_discriminant (k:A ring)))`,
           `d:real`) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "zero") THEN
  DISCH_THEN(LABEL_TAC "ld") THEN DISCH_THEN(LABEL_TAC "mb") THEN
  REPEAT DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`\s. Cx(exp(&n)) * (g:complex->complex) s`; `d * C pow n`] THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; REAL_EXP_NZ] THEN
  REPEAT CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `log(d * (abs C + &1) pow n)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `abs C pow n` THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM REAL_ABS_POW] THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE2 THEN REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      SUBGOAL_THEN `&0 < d /\ &0 < abs C + &1` STRIP_ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[LOG_MUL; LOG_POW; REAL_POW_LT]];
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_CX; GSYM REAL_OF_NUM_ADD] THEN
    REMOVE_THEN "mb" (MP_TAC o SPEC `m:num`) THEN
    MP_TAC(SPEC `m:num` MANGOLDT_POS_LE) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    REMOVE_THEN "ld" (MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `complex_derivative (\s. Cx(exp(&n)) * g s) s =
      Cx(exp(&n)) * complex_derivative g s`
    SUBST1_TAC THENL
     [MATCH_MP_TAC COMPLEX_DERIVATIVE_LMUL THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:complex)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
      REWRITE_TAC[complex_div; COMPLEX_INV_MUL] THEN
      MP_TAC(SPEC `&n` REAL_EXP_NZ) THEN REWRITE_TAC[GSYM CX_INJ] THEN
      CONV_TAC COMPLEX_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* Inequalities between real numbers, for the error terms. In them B and c   *)
(* stand for constants, k for log K, d for the logarithm of the              *)
(* discriminant, n for the degree, s for a square root, and x and y for      *)
(* logarithms.                                                               *)
(*                                                                           *)
(* PIT_LOG_PSI: k + (n + 2) x <= (B / log 2 + 3) (d + n x) for               *)
(* k <= d + n B and x >= log 2, as n B <= (B / log 2) n x and n + 2 <= 3 n;  *)
(* both sides are then multiplied by s x.                                    *)
(* PIT_LOG_CESARO: k + n + 2 <= (B + 3) (d + n) for k <= d + n B; both       *)
(* sides are multiplied by s.                                                *)
(* PIT_LOG_MONO: s y (d + n y) <= s x (d + n x) for 0 <= y <= x.             *)
(* PIT_LOG_PI: (c x (d + n x) + 1) s / x <= (c + 4) s (d + n x) for          *)
(* x >= 1/2, as (d + n x) x >= 1/4.                                          *)
(* PIT_LOG_FIELD: d + n x <= (d / log 2 + n) x for d >= 0 and x >= log 2.    *)
(* ------------------------------------------------------------------------- *)

let PIT_LOG_PSI = prove
 (`!B k d n s x.
        &0 <= B /\ &0 <= k /\ &0 <= d /\ &1 <= n /\ &0 <= s /\
        log(&2) <= x /\ k <= d + n * B
        ==> &0 <= s * x * (k + ((n + &1) + &1) * x) /\
            s * x * (k + ((n + &1) + &1) * x)
            <= s * x * (B / log(&2) + &3) * (d + n * x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < log(&2)` ASSUME_TAC THENL
   [MP_TAC LOG_2_BOUNDS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= B / log(&2) * d /\ n * B <= n * B / log(&2) * x /\
    &1 * x <= n * x`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `B = B / log(&2) * log(&2)`
       (fun th -> GEN_REWRITE_TAC LAND_CONV [th])
      THENL [ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= x /\ &0 <= k + ((n + &1) + &1) * x /\
    k + ((n + &1) + &1) * x <= (B / log(&2) + &3) * (d + n * x)`
  STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_LMUL]]);;

let PIT_LOG_CESARO = prove
 (`!B k d n s.
        &0 <= B /\ &0 <= k /\ &0 <= d /\ &1 <= n /\ &0 <= s /\
        k <= d + n * B
        ==> &0 <= s * (k + (n + &1) + &1) /\
            s * (k + (n + &1) + &1) <= s * (B + &3) * (d + n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= k + (n + &1) + &1 /\ k + (n + &1) + &1 <= (B + &3) * (d + n)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`B:real`; `d:real`] REAL_LE_MUL) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_LMUL]]);;

let PIT_LOG_MONO = prove
 (`!d n s y x.
        &0 <= d /\ &1 <= n /\ &0 <= s /\ &0 <= y /\ y <= x
        ==> &0 <= s * y * (d + n * y) /\
            s * y * (d + n * y) <= s * x * (d + n * x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= n * y /\ n * y <= n * x` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_LMUL;
                 REAL_ARITH `&1 <= n ==> &0 <= n`];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC]);;

let PIT_LOG_PI = prove
 (`!c d n s x.
        &0 <= c /\ &0 <= d /\ &1 <= n /\ &0 <= s /\ &1 / &2 <= x
        ==> &0 <= (c * x * (d + n * x) + &1) * s / x /\
            (c * x * (d + n * x) + &1) * s / x <= (c + &4) * s * (d + n * x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 * x <= n * x` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= c * x * (d + n * x) /\
    s * &1 / &2 * &1 / &2 <= s * (d + n * x) * x`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
    REWRITE_TAC[REAL_ARITH `a * b / c = (a * b) / c`] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 / &2 <= x ==> &0 < x`] THEN
    ASM_REAL_ARITH_TAC]);;

let PIT_LOG_FIELD = prove
 (`!d n x. &0 <= d /\ log(&2) <= x ==> d + n * x <= (d / log(&2) + n) * x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < log(&2)` ASSUME_TAC THENL
   [MP_TAC LOG_2_BOUNDS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `d / log(&2) * log(&2) <= d / log(&2) * x` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE];
    ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The passage to one number field. If f(x) <= C s(x) log(d x^n) for the     *)
(* x >= 2, with a factor s(x) >= 0, then f(x) <= K s(x) log x for them, with *)
(* K = |C| (log d / log 2 + n): log(d x^n) = log d + n log x                 *)
(* (PIT_LOG_DISCRIMINANT) is at most (log d / log 2 + n) log x               *)
(* (PIT_LOG_FIELD).                                                          *)
(* ------------------------------------------------------------------------- *)

let PIT_FIELD_BOUND = prove
 (`!(k:A ring) C s f.
        number_field k /\
        (!x. &2 <= x
             ==> &0 <= s x /\
                 f x <= C * s x *
                        log(abs(real_of_int(number_field_discriminant k)) *
                            x pow extension_degree
                                    (subfield_generated k {},k) I))
        ==> ?K. !x. &2 <= x ==> f x <= K * s x * log x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC
   `abs C *
    (log(abs(real_of_int(number_field_discriminant (k:A ring)))) / log(&2) +
     &(extension_degree (subfield_generated k {},k) I))` THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN
  MP_TAC(SPECL [`k:A ring`; `x:real`] PIT_LOG_DISCRIMINANT) THEN
  ASM_SIMP_TAC[REAL_ARITH `&2 <= x ==> &0 < x`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[REAL_ARITH `(c * f) * s * l = c * s * f * l`] THEN
  MATCH_MP_TAC REAL_LE_LMUL_ABS THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_POS; LOG_POS; REAL_ARITH `&2 <= x ==> &1 <= x`];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC PIT_LOG_FIELD THEN
    ASM_SIMP_TAC[LOG_MONO_LE_IMP; REAL_ARITH `&0 < &2`]]);;

(* ------------------------------------------------------------------------- *)
(* The theorems with one constant for all number fields.                     *)
(*                                                                           *)
(* PRIME_IDEAL_THEOREM_PSI: by PIT_HYPOTHESES and VON_KOCH_GENERAL_SHARP     *)
(* the error is at most C sqrt(x) log(x) (log K + (n + 2) log x), and        *)
(* PIT_LOG_PSI bounds this by C (B / log 2 + 3) sqrt(x) log(x) log(d x^n).   *)
(* PRIME_IDEAL_CESARO: by VON_KOCH_GENERAL_CESARO_SHARP the error is at most *)
(* C sqrt(x) (log K + n + 2), and PIT_LOG_CESARO bounds this by              *)
(* C (B + 3) sqrt(x) (log d + n).                                            *)
(* PRIME_IDEAL_THEOREM_THETA: from the theorem for psi and PIT_PSI_THETA, as *)
(* n sqrt(x) log(x)^2 <= sqrt(x) log(x) log(d x^n).                          *)
(* PRIME_IDEAL_THEOREM: VK_PI_OF_THETA_WEIGHT for the weight w(m), the       *)
(* number of the P of norm m, the density 1 and                              *)
(* M = C log(x) (log d + n log x), which bounds                              *)
(* |theta_k(t) - t| / sqrt(t) for 2 <= t <= x by the theorem for theta       *)
(* (PIT_LOG_MONO). The result A (M + 1) sqrt(x) / log x is at most           *)
(* A (C + 4) sqrt(x) (log d + n log x) (PIT_LOG_PI).                         *)
(* ------------------------------------------------------------------------- *)

let PRIME_IDEAL_THEOREM_PSI = prove
 (`?C. !(k:A ring) x.
        number_field k /\ &2 <= x
        ==> abs(sum {(P,j) | prime_ideal (ring_of_integers k) P /\
                             ~(P = {ring_0 k}) /\ 1 <= j /\
                             &(ideal_norm (ring_of_integers k) P EXP j) <= x}
                    (\(P,j). log(&(ideal_norm (ring_of_integers k) P))) - x)
            <= C * sqrt x * log x *
               log(abs(real_of_int(number_field_discriminant k)) *
                   x pow extension_degree (subfield_generated k {},k) I)`,
  X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC PIT_HYPOTHESES THEN
  X_CHOOSE_TAC `C:real` VON_KOCH_GENERAL_SHARP THEN
  EXISTS_TAC `abs C * (B / log(&2) + &3)` THEN
  MAP_EVERY X_GEN_TAC [`k:A ring`; `x:real`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[DEDEKIND_PSI_SUM] THEN
  MP_TAC(SPECL [`k:A ring`; `x:real`] PIT_LOG_DISCRIMINANT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:A ring`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `K:real`
     (STRIP_ASSUME_TAC o REWRITE_RULE[vk_admissible]))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`f:complex->complex`;
    `\m. Cx(sum {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 (k:A ring)}) /\
                     ?j. 1 <= j /\
                         ideal_norm (ring_of_integers k) P EXP j = m}
                (\P. log(&(ideal_norm (ring_of_integers k) P))))`;
    `&1`; `extension_degree (subfield_generated (k:A ring) {},k) I + 1`;
    `K:real`]) THEN
  ASM_REWRITE_TAC[REAL_ABS_NUM; REAL_LE_REFL] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real`) THEN
  ASM_REWRITE_TAC[VSUM_CX; REAL_MUL_LID; GSYM CX_SUB; COMPLEX_NORM_CX;
                  GSYM REAL_OF_NUM_ADD] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[REAL_ARITH `(c * f) * s * l * e = c * s * l * f * e`] THEN
  MATCH_MP_TAC REAL_LE_LMUL_ABS THEN MATCH_MP_TAC PIT_LOG_PSI THEN
  ASM_SIMP_TAC[LOG_POS; SQRT_POS_LE; LOG_MONO_LE_IMP; REAL_ARITH `&0 < &2`;
               REAL_ARITH `&2 <= x ==> &0 <= x`]);;

let PRIME_IDEAL_CESARO = prove
 (`?C. !(k:A ring) x.
        number_field k /\ &1 <= x
        ==> abs(sum {(P,j) | prime_ideal (ring_of_integers k) P /\
                             ~(P = {ring_0 k}) /\ 1 <= j /\
                             &(ideal_norm (ring_of_integers k) P EXP j) <= x}
                    (\(P,j). log(&(ideal_norm (ring_of_integers k) P)) *
                             (&1 - &(ideal_norm (ring_of_integers k) P EXP j) /
                                   x)) -
                x / &2)
            <= C * sqrt x *
               (log(abs(real_of_int(number_field_discriminant k))) +
                &(extension_degree (subfield_generated k {},k) I))`,
  X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC PIT_HYPOTHESES THEN
  X_CHOOSE_TAC `C:real` VON_KOCH_GENERAL_CESARO_SHARP THEN
  EXISTS_TAC `abs C * (B + &3)` THEN
  MAP_EVERY X_GEN_TAC [`k:A ring`; `x:real`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `\m:num. &1 - &m / x`; `x:real`]
    PIT_PSI_SUM_WEIGHT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `x:real`] PIT_LOG_DISCRIMINANT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:A ring`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `K:real`
     (STRIP_ASSUME_TAC o REWRITE_RULE[vk_admissible]))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`f:complex->complex`;
    `\m. Cx(sum {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 (k:A ring)}) /\
                     ?j. 1 <= j /\
                         ideal_norm (ring_of_integers k) P EXP j = m}
                (\P. log(&(ideal_norm (ring_of_integers k) P))))`;
    `&1`; `extension_degree (subfield_generated (k:A ring) {},k) I + 1`;
    `K:real`]) THEN
  ASM_REWRITE_TAC[REAL_ABS_NUM; REAL_LE_REFL] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real`) THEN
  ASM_REWRITE_TAC[GSYM CX_MUL; VSUM_CX; REAL_MUL_LID; GSYM CX_SUB;
                  COMPLEX_NORM_CX; GSYM REAL_OF_NUM_ADD] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[REAL_ARITH `(c * f) * s * e = c * s * f * e`] THEN
  MATCH_MP_TAC REAL_LE_LMUL_ABS THEN MATCH_MP_TAC PIT_LOG_CESARO THEN
  ASM_SIMP_TAC[LOG_POS; SQRT_POS_LE; REAL_ARITH `&1 <= x ==> &0 <= x`]);;

let PRIME_IDEAL_THEOREM_THETA = prove
 (`?C. !(k:A ring) x.
        number_field k /\ &2 <= x
        ==> abs(sum {P | prime_ideal (ring_of_integers k) P /\
                         ~(P = {ring_0 k}) /\
                         &(ideal_norm (ring_of_integers k) P) <= x}
                    (\P. log(&(ideal_norm (ring_of_integers k) P))) - x)
            <= C * sqrt x * log x *
               log(abs(real_of_int(number_field_discriminant k)) *
                   x pow extension_degree (subfield_generated k {},k) I)`,
  X_CHOOSE_TAC `C:real` PRIME_IDEAL_THEOREM_PSI THEN
  EXISTS_TAC `C + &1` THEN
  MAP_EVERY X_GEN_TAC [`k:A ring`; `x:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:A ring`; `x:real`]) THEN
  MP_TAC(SPECL [`k:A ring`; `x:real`] PIT_PSI_THETA) THEN
  MP_TAC(SPECL [`k:A ring`; `x:real`] PIT_LOG_DISCRIMINANT) THEN
  ASM_SIMP_TAC[REAL_ARITH `&2 <= x ==> &1 <= x /\ &0 < x`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MATCH_MP_TAC(REAL_ARITH
   `e <= r
    ==> t <= p /\ p <= t + e ==> abs(p - x) <= c * r
        ==> abs(t - x) <= (c + &1) * r`) THEN
  SUBGOAL_THEN `&0 <= sqrt x /\ &0 <= log x` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS; SQRT_POS_LE;
                 REAL_ARITH `&2 <= x ==> &0 <= x /\ &1 <= x`];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `n * s * l pow 2 = s * l * n * l`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

let PRIME_IDEAL_THEOREM = prove
 (`?C. !(k:A ring) x.
        number_field k /\ &2 <= x
        ==> abs(&(CARD {P | prime_ideal (ring_of_integers k) P /\
                            ~(P = {ring_0 k}) /\
                            &(ideal_norm (ring_of_integers k) P) <= x}) -
                real_integral (real_interval[&2,x]) (\t. inv(log t)))
            <= C * sqrt x *
               log(abs(real_of_int(number_field_discriminant k)) *
                   x pow extension_degree (subfield_generated k {},k) I)`,
  X_CHOOSE_TAC `C:real` PRIME_IDEAL_THEOREM_THETA THEN
  X_CHOOSE_TAC `A:real` VK_PI_OF_THETA_WEIGHT THEN
  EXISTS_TAC `abs A * (abs C + &4)` THEN
  MAP_EVERY X_GEN_TAC [`k:A ring`; `x:real`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PIT_PI_SUM] THEN
  MP_TAC(SPECL [`k:A ring`; `x:real`] PIT_LOG_DISCRIMINANT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN `&0 <= sqrt x /\ &1 / &2 <= log x` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `log(&2)` THEN REWRITE_TAC[LOG_2_BOUNDS] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`\n. &(CARD {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 (k:A ring)}) /\
                     ideal_norm (ring_of_integers k) P = n})`;
    `&1`;
    `abs C * log x *
     (log(abs(real_of_int(number_field_discriminant (k:A ring)))) +
      &(extension_degree (subfield_generated k {},k) I) * log x)`;
    `x:real`]) THEN
  ASM_REWRITE_TAC[REAL_ABS_NUM; REAL_LE_REFL; REAL_MUL_LID] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL
       [`log(abs(real_of_int(number_field_discriminant (k:A ring))))`;
        `&(extension_degree (subfield_generated (k:A ring) {},k) I)`;
        `abs C`; `log x`; `log x`] PIT_LOG_MONO) THEN
      ASM_REWRITE_TAC[REAL_ABS_POS; REAL_LE_REFL] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `\n:num. log(&n)`; `2`; `t:real`]
      PIT_THETA_SUM) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:A ring`; `t:real`]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:A ring`; `t:real`] PIT_LOG_DISCRIMINANT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    REWRITE_TAC[REAL_ARITH `(c * l * e) * s = c * s * l * e`] THEN
    MATCH_MP_TAC REAL_LE_LMUL_ABS THEN MATCH_MP_TAC PIT_LOG_MONO THEN
    ASM_SIMP_TAC[SQRT_POS_LE; LOG_POS; LOG_MONO_LE_IMP;
                 REAL_ARITH `&2 <= t ==> &0 <= t /\ &1 <= t /\ &0 < t`];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[REAL_ARITH `(a * c) * s * e = a * c * s * e`] THEN
  MATCH_MP_TAC REAL_LE_LMUL_ABS THEN MATCH_MP_TAC PIT_LOG_PI THEN
  ASM_REWRITE_TAC[REAL_ABS_POS]);;

(* ------------------------------------------------------------------------- *)
(* One number field: by PIT_FIELD_BOUND the constant |C| (log d / log 2 + n) *)
(* serves, with the factor sqrt(x) for pi and sqrt(x) log(x) for psi.        *)
(* ------------------------------------------------------------------------- *)

let PRIME_IDEAL_THEOREM_FIELD = prove
 (`!k:A ring.
        number_field k
        ==> ?C. !x. &2 <= x
                    ==> abs(&(CARD {P | prime_ideal (ring_of_integers k) P /\
                                        ~(P = {ring_0 k}) /\
                                        &(ideal_norm (ring_of_integers k) P)
                                        <= x}) -
                            real_integral (real_interval[&2,x])
                                          (\t. inv(log t)))
                        <= C * sqrt x * log x`,
  X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
  X_CHOOSE_TAC `C:real` PRIME_IDEAL_THEOREM THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `C:real`] PIT_FIELD_BOUND) THEN
  ASM_SIMP_TAC[SQRT_POS_LE; REAL_ARITH `&2 <= x ==> &0 <= x`]);;

let PRIME_IDEAL_THEOREM_PSI_FIELD = prove
 (`!k:A ring.
        number_field k
        ==> ?C. !x. &2 <= x
                    ==> abs(sum {(P,j) | prime_ideal (ring_of_integers k) P /\
                                         ~(P = {ring_0 k}) /\ 1 <= j /\
                                         &(ideal_norm (ring_of_integers k) P
                                           EXP j) <= x}
                                (\(P,j). log(&(ideal_norm
                                                (ring_of_integers k) P))) -
                            x)
                        <= C * sqrt x * log x pow 2`,
  X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
  X_CHOOSE_TAC `C:real` PRIME_IDEAL_THEOREM_PSI THEN
  REWRITE_TAC[REAL_ARITH `c * s * l pow 2 = c * (s * l) * l`] THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `C:real`] PIT_FIELD_BOUND) THEN
  ASM_SIMP_TAC[GSYM REAL_MUL_ASSOC; REAL_LE_MUL; SQRT_POS_LE; LOG_POS;
               REAL_ARITH `&2 <= x ==> &0 <= x /\ &1 <= x`]);;

prioritize_real();;
prioritize_num();;
