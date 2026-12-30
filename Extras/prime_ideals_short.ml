(* ========================================================================= *)
(* Prime ideals of degree one in short intervals, with the error term of     *)
(* the extended Riemann hypothesis: for a number field; for the prime        *)
(* ideals that split completely in a Galois extension; and for the prime     *)
(* numbers that split completely in a field that is Galois over Q.           *)
(*                                                                           *)
(*   PRIME_IDEALS_SHORT_SMOOTH                                               *)
(*     |- ?C. !(k:A ring) w w1 w2 W x eta.                                   *)
(*            number_field k /\                                              *)
(*            (!v. (w has_real_derivative w1 v) (atreal v)) /\               *)
(*            (!v. (w1 has_real_derivative w2 v) (atreal v)) /\              *)
(*            w2 real_continuous_on (:real) /\                               *)
(*            (!v. v <= &0 \/ &1 <= v ==> w v = &0) /\                       *)
(*            (!v. abs(w v) <= W) /\ (!v. abs(w2 v) <= W) /\                 *)
(*            &2 <= x /\ &0 < eta /\ eta <= &1                               *)
(*            ==> abs(sum {P | prime_ideal (ring_of_integers k) P /\         *)
(*                             ~(P = {ring_0 k}) /\                          *)
(*                             prime(ideal_norm (ring_of_integers k) P) /\   *)
(*                             x <= &(ideal_norm (ring_of_integers k) P) /\  *)
(*                             &(ideal_norm (ring_of_integers k) P)          *)
(*                             <= x + eta * x}                               *)
(*                        (\P. w((&(ideal_norm (ring_of_integers k) P) -     *)
(*                                x) / (eta * x)) *                          *)
(*                             log(&(ideal_norm (ring_of_integers k) P))) -  *)
(*                    eta * x * real_integral (real_interval[&0,&1]) w)      *)
(*                <= C * W * sqrt x *                                        *)
(*                   (log(abs(real_of_int(number_field_discriminant k))) +   *)
(*                    &(extension_degree (subfield_generated k {},k) I) *    *)
(*                    (&1 + log(inv eta)))                                   *)
(*   PRIME_IDEALS_SHORT_INTERVAL                                             *)
(*     |- ?c. &0 < c /\                                                      *)
(*            !(k:A ring) x h.                                               *)
(*               number_field k /\ &2 <= x /\ &0 < h /\ h <= x /\            *)
(*               c * sqrt x *                                                *)
(*               (log(&2 *                                                   *)
(*                    abs(real_of_int(number_field_discriminant k))) +       *)
(*                &(extension_degree (subfield_generated k {},k) I) *        *)
(*                log(&3 * x / h)) <= h                                      *)
(*               ==> h / log(&2 * x)                                         *)
(*                   <= c *                                                  *)
(*                      &(CARD {P | prime_ideal (ring_of_integers k) P /\    *)
(*                                  ~(P = {ring_0 k}) /\                     *)
(*                                  prime(ideal_norm                         *)
(*                                         (ring_of_integers k) P) /\        *)
(*                                  x < &(ideal_norm                         *)
(*                                         (ring_of_integers k) P) /\        *)
(*                                  &(ideal_norm (ring_of_integers k) P)     *)
(*                                  < x + h})                                *)
(*   PRIMES_SPLIT_SHORT_SMOOTH                                               *)
(*     |- ?C. !(h:A->B) k l w w1 w2 W x eta.                                 *)
(*            number_field l /\ galois_extension(k,l) h /\                   *)
(*            (!v. (w has_real_derivative w1 v) (atreal v)) /\               *)
(*            (!v. (w1 has_real_derivative w2 v) (atreal v)) /\              *)
(*            w2 real_continuous_on (:real) /\                               *)
(*            (!v. v <= &0 \/ &1 <= v ==> w v = &0) /\                       *)
(*            (!v. abs(w v) <= W) /\ (!v. abs(w2 v) <= W) /\                 *)
(*            &2 <= x /\ &0 < eta /\ eta <= &1                               *)
(*            ==> abs(&(extension_degree(k,l) h) *                           *)
(*                    sum {p | prime_ideal (ring_of_integers k) p /\         *)
(*                             ~(p = {ring_0 k}) /\                          *)
(*                             prime(ideal_norm (ring_of_integers k) p) /\   *)
(*                             x <= &(ideal_norm (ring_of_integers k) p) /\  *)
(*                             &(ideal_norm (ring_of_integers k) p)          *)
(*                             <= x + eta * x /\                             *)
(*                             totally_split                                 *)
(*                              (ring_of_integers k,ring_of_integers l)      *)
(*                              h p}                                         *)
(*                        (\p. w((&(ideal_norm (ring_of_integers k) p) -     *)
(*                                x) / (eta * x)) *                          *)
(*                             log(&(ideal_norm (ring_of_integers k) p))) -  *)
(*                    eta * x * real_integral (real_interval[&0,&1]) w)      *)
(*                <= C * W * sqrt x *                                        *)
(*                   (log(abs(real_of_int(number_field_discriminant l))) +   *)
(*                    &(extension_degree (subfield_generated l {},l) I) *    *)
(*                    (&1 + log(inv eta)))                                   *)
(*   PRIMES_SPLIT_SHORT_INTERVAL                                             *)
(*     |- ?c. &0 < c /\                                                      *)
(*            !(h:A->B) k l x y.                                             *)
(*               number_field l /\ galois_extension(k,l) h /\                *)
(*               &2 <= x /\ &0 < y /\ y <= x /\                              *)
(*               c * sqrt x *                                                *)
(*               (log(&2 *                                                   *)
(*                    abs(real_of_int(number_field_discriminant l))) +       *)
(*                &(extension_degree (subfield_generated l {},l) I) *        *)
(*                log(&3 * x / y)) <= y                                      *)
(*               ==> y / log(&2 * x)                                         *)
(*                   <= c * &(extension_degree(k,l) h) *                     *)
(*                      &(CARD {p | prime_ideal (ring_of_integers k) p /\    *)
(*                                  ~(p = {ring_0 k}) /\                     *)
(*                                  prime(ideal_norm                         *)
(*                                         (ring_of_integers k) p) /\        *)
(*                                  x < &(ideal_norm                         *)
(*                                         (ring_of_integers k) p) /\        *)
(*                                  &(ideal_norm (ring_of_integers k) p)     *)
(*                                  < x + y /\                               *)
(*                                  ~((&(ideal_norm                          *)
(*                                        (ring_of_integers k) p):int)       *)
(*                                    divides                                *)
(*                                    number_field_discriminant l) /\        *)
(*                                  totally_split                            *)
(*                                   (ring_of_integers k,                    *)
(*                                    ring_of_integers l) h p})              *)
(*   SPLIT_PRIMES_SHORT_SMOOTH                                               *)
(*     |- ?C. !(k:A ring) w w1 w2 W x eta.                                   *)
(*            number_field k /\                                              *)
(*            galois_extension (subfield_generated k {},k) I /\              *)
(*            (!v. (w has_real_derivative w1 v) (atreal v)) /\               *)
(*            (!v. (w1 has_real_derivative w2 v) (atreal v)) /\              *)
(*            w2 real_continuous_on (:real) /\                               *)
(*            (!v. v <= &0 \/ &1 <= v ==> w v = &0) /\                       *)
(*            (!v. abs(w v) <= W) /\ (!v. abs(w2 v) <= W) /\                 *)
(*            &2 <= x /\ &0 < eta /\ eta <= &1                               *)
(*            ==> abs(&(extension_degree (subfield_generated k {},k) I) *    *)
(*                    sum {p | prime p /\ x <= &p /\ &p <= x + eta * x /\    *)
(*                             totally_split                                 *)
(*                              (integer_ring,ring_of_integers k)            *)
(*                              (ring_of_int k)                              *)
(*                              (ideal_generated integer_ring {&p})}         *)
(*                        (\p. w((&p - x) / (eta * x)) * log(&p)) -          *)
(*                    eta * x * real_integral (real_interval[&0,&1]) w)      *)
(*                <= C * W * sqrt x *                                        *)
(*                   (log(abs(real_of_int(number_field_discriminant k))) +   *)
(*                    &(extension_degree (subfield_generated k {},k) I) *    *)
(*                    (&1 + log(inv eta)))                                   *)
(*   SPLIT_PRIMES_SHORT_INTERVAL                                             *)
(*     |- ?c. &0 < c /\                                                      *)
(*            !(k:A ring) x h.                                               *)
(*               number_field k /\                                           *)
(*               galois_extension (subfield_generated k {},k) I /\           *)
(*               &2 <= x /\ &0 < h /\ h <= x /\                              *)
(*               c * sqrt x *                                                *)
(*               (log(&2 *                                                   *)
(*                    abs(real_of_int(number_field_discriminant k))) +       *)
(*                &(extension_degree (subfield_generated k {},k) I) *        *)
(*                log(&3 * x / h)) <= h                                      *)
(*               ==> h / log(&2 * x)                                         *)
(*                   <= c *                                                  *)
(*                      &(extension_degree (subfield_generated k {},k) I) *  *)
(*                      &(CARD {p | prime p /\ x < &p /\ &p < x + h /\       *)
(*                                  totally_split                            *)
(*                                   (integer_ring,ring_of_integers k)       *)
(*                                   (ring_of_int k)                         *)
(*                                   (ideal_generated integer_ring {&p})})   *)
(*                                                                           *)
(* In the usual notation. Let k be a number field of degree n = [k:Q] with   *)
(* the discriminant d_k, d = |d_k|; P runs over its nonzero prime ideals     *)
(* and N P is the norm of P; P has the degree one if N P is a prime number.  *)
(* Let w be a function on the real line with two derivatives, the second     *)
(* continuous, that vanishes outside the interval (0,1), and let W be a      *)
(* bound for |w| and for |w''|. Then, for x >= 2 and 0 < eta <= 1,           *)
(*                                                                           *)
(*   | sum of w((N P - x) / (eta x)) log N P over the P of degree one        *)
(*     with x <= N P <= x + eta x  -  eta x (integral of w over [0,1]) |     *)
(*       <= C W sqrt(x) (log d + n (1 + log(1 / eta))),                      *)
(*                                                                           *)
(* and, if 0 < h <= x and h >= c sqrt(x) (log(2 d) + n log(3 x / h)),        *)
(*                                                                           *)
(*   the number of the P of degree one with x < N P < x + h                  *)
(*   is at least h / (c log(2 x)).                                           *)
(*                                                                           *)
(* Let l be a number field that is Galois over a subfield k, with the        *)
(* degree [l:k], and let d and n be those of l. Then the same two            *)
(* statements hold for [l:k] times the sum over, and [l:k] times the         *)
(* number of, the prime ideals p of degree one of k that split completely    *)
(* in l; in the count the p whose norm divides the discriminant of l are     *)
(* left out. And if k is Galois over Q, they hold for n times the sum        *)
(* over, and n times the number of, the prime numbers p that split           *)
(* completely in k, with p in the place of N P.                              *)
(*                                                                           *)
(* C and c are constants that depend on nothing: not on the fields, not on   *)
(* their degrees, not on w (in HOL Light they are chosen before the fields:  *)
(* one for all number fields with elements of the type A, and of the types A *)
(* and B for an extension). These are the estimates that the extended        *)
(* Riemann hypothesis for the Dedekind zeta function gives; the hypothesis   *)
(* is a theorem of this repository (ERH_GRH_DEDEKIND_ZETA_ZEROS of           *)
(* RH/grh_strong_erh.ml), so the statements have no hypothesis. So an        *)
(* interval (x, x + h) with h <= x and h at least a constant times           *)
(* sqrt(x) (log d + n log x) contains at least h / (c log(2 x)) prime        *)
(* ideals of degree one; for the rational field, where n = 1 and d = 1,      *)
(* this is H. Cramer's theorem on the gaps between primes ("Some theorems    *)
(* concerning prime numbers", Arkiv for Matematik, Astronomi och Fysik 15    *)
(* (1920), no. 5; CRAMER_PRIME_GAP of Extras/prime_gaps.ml) for large x,     *)
(* with a lower bound for the number of the primes in the interval. For      *)
(* h = x the counts say that the interval (x, 2 x) contains at least         *)
(* x / (c log(2 x)) prime ideals of degree one as soon as                    *)
(* x >= c^2 (log(2 d) + n log 3)^2. That such a prime ideal exists is        *)
(* LEAST_PRIME_IDEAL, and LEAST_SPLIT_PRIME for the primes that split        *)
(* completely, of Extras/least_prime_ideal.ml again, with other constants;   *)
(* the count says more.                                                      *)
(*                                                                           *)
(* How the theorems stand to Appendix A of the preprint "The extended        *)
(* Riemann hypothesis for Dedekind zeta functions" of OpenAI (edition of     *)
(* 11 December 2026). Its Corollary A.1 is on a Galois extension L of F      *)
(* with the group G and a conjugacy class C of G of density                  *)
(* delta = |C| / |G|; with n_L = [L:Q], D_L the absolute value of the        *)
(* discriminant of L, H_L = log(2 D_L), and P_C the set of the primes of F   *)
(* whose norm is a prime number that does not divide D_L and whose           *)
(* Frobenius lies in C, it states for x >= 2, 0 < eta <= 1 and a smooth w    *)
(* with compact support in (0,1) that                                        *)
(*                                                                           *)
(*   (1 / delta) (sum of w((N p - x) / (eta x)) log N p over the p of P_C)   *)
(*       = eta x (integral of w) + O_w(sqrt(x) (H_L + n_L log(1 / eta)))     *)
(*                                                                           *)
(* and, "in particular", that the number of the p of P_C with                *)
(* x < N p < x + h is >> delta h / log(2 x) whenever 0 < h <= x and          *)
(* h >= c sqrt(x) (H_L + n_L log(x / h)), and that for h = x it suffices     *)
(* that x >= c^2 H_L^2. This file is on the class of the identity,           *)
(* C = {1}: then delta = 1 / [L:F], and the Frobenius of p is the            *)
(* identity if and only if p splits completely in L. With l for L and k      *)
(* for F:                                                                    *)
(*                                                                           *)
(* - The first formula. PRIMES_SPLIT_SHORT_SMOOTH has it for all the prime   *)
(*   ideals of degree one of k that split completely in l, whether their     *)
(*   norm divides D_L or not. If the base field is Q these are the primes    *)
(*   of P_C (a prime number that splits completely in l is unramified, so    *)
(*   it does not divide D_L): SPLIT_PRIMES_SHORT_SMOOTH is on the sum of     *)
(*   the corollary as it is written, for the base field Q and the class      *)
(*   of the identity, with the error term and the weights of the next two    *)
(*   items. For another base field P_C can be smaller (it leaves out the     *)
(*   p that split completely and lie above a prime number that divides       *)
(*   D_L), and the first formula for P_C itself is not proved here.          *)
(* - The error term is C W sqrt(x) (log D_L + n_L (1 + log(1 / eta))), with  *)
(*   log D_L + n_L in the place of H_L. The term n_L is at most a constant   *)
(*   times H_L by Minkowski's lower bound for the discriminant; that bound   *)
(*   is not used here.                                                       *)
(* - The weight has two derivatives, the second continuous, and vanishes     *)
(*   for v <= 0 and for v >= 1; the constant in the error term is C W with   *)
(*   W a bound for |w| and |w''|, in the place of O_w.                       *)
(* - The "in particular". PRIMES_SPLIT_SHORT_INTERVAL has it for the set     *)
(*   P_C itself, the prime ideals of degree one of k that split completely   *)
(*   in l and whose norm does not divide D_L, and                            *)
(*   SPLIT_PRIMES_SHORT_INTERVAL for the base field Q. The hypothesis is     *)
(*   h >= c sqrt(x) (log(2 D_L) + n_L log(3 x / h)), with log(3 x / h) in    *)
(*   the place of log(x / h): at h = x it reads                              *)
(*   x >= c^2 (H_L + n_L log 3)^2 (again n_L beside H_L).                    *)
(* - One field. PRIME_IDEALS_SHORT_SMOOTH and PRIME_IDEALS_SHORT_INTERVAL    *)
(*   are on all the prime ideals of degree one of a number field: the case   *)
(*   L = F, without the condition that the norm does not divide the          *)
(*   discriminant. The other theorems are proved from the first of them.     *)
(* - The classes C other than the identity are not treated here.             *)
(*                                                                           *)
(* In the statements:                                                        *)
(*                                                                           *)
(* - number_field k (ANT/numfield.ml of HOL Light) says that the ring k,     *)
(*   with elements of the type A, is a number field;                         *)
(*   extension_degree (subfield_generated k {},k) I is its degree over its   *)
(*   prime subfield, number_field_discriminant k (ANT/discriminant.ml) its   *)
(*   discriminant, an integer that is not 0, and abs(real_of_int ...) the    *)
(*   absolute value of that integer as a real number.                        *)
(* - The P with prime_ideal (ring_of_integers k) P other than {ring_0 k}     *)
(*   are the nonzero prime ideals of the ring of integers, and               *)
(*   ideal_norm (ring_of_integers k) P (ANT/ideal_norm.ml) is the norm.      *)
(*   The clause ~(P = {ring_0 k}) is not idle: the norm of the zero ideal    *)
(*   is the cardinality of an infinite set, which HOL Light leaves           *)
(*   undetermined. The sets of prime ideals in the statements are finite.    *)
(* - galois_extension(k,l) h (Library/galois.ml) says that the               *)
(*   homomorphism h:A->B makes l a Galois extension of the field k, and      *)
(*   extension_degree(k,l) h is the degree [l:k]; k is then a number         *)
(*   field. totally_split (ring_of_integers k,ring_of_integers l) h p        *)
(*   (ANT/splitting_types.ml) says that p splits completely in l: every      *)
(*   prime ideal of l above p has the ramification index 1 and the           *)
(*   residue degree 1. The trivial extension is allowed.                     *)
(* - In the last two theorems k is Galois over its prime subfield, and       *)
(*   totally_split (integer_ring,ring_of_integers k) (ring_of_int k)         *)
(*   (ideal_generated integer_ring {&p}) says that the prime number p        *)
(*   splits completely in k, as in SPLIT_PRIMES_COUNT of                     *)
(*   Extras/least_prime_ideal.ml.                                            *)
(* - (w has_real_derivative w1 v) (atreal v) says that w has the             *)
(*   derivative w1(v) at v (Multivariate/realanalysis.ml), so w1 is w'       *)
(*   and w2 is w''; real_integral (real_interval[&0,&1]) w is the integral   *)
(*   of w over [0,1]; inv eta is 1 / eta; & embeds the natural numbers in    *)
(*   the real numbers and, in (&(...):int), in the integers, where           *)
(*   divides is divisibility of integers.                                    *)
(*                                                                           *)
(* The route. Write L(m) for the von Mangoldt function of k, the sum of      *)
(* log N P over the nonzero prime ideals P with N P^j = m for some j >= 1,   *)
(* c(q) for the number of the prime ideals of norm q, and                    *)
(* y = 1 + log(1 / eta).                                                     *)
(*                                                                           *)
(* - The smooth formula for L (PIS_SMOOTH_MANGOLDT).                         *)
(*   Extras/von_koch_smooth.ml proves, for an entire function f that is      *)
(*   admissible with a constant K and an exponent m, has its zeros of        *)
(*   Re s > 0 on the line Re s = 1/2 and has e / (s - 1) - f'(s) / f(s) as   *)
(*   the Dirichlet series of a sequence a(i) with                            *)
(*   |a(i)| <= (m + 1) Lambda(i), that                                       *)
(*     | sum of a(i) w((i - x) / (eta x)) over the i of the window           *)
(*       - e eta x (integral of w) | <= C W sqrt(x) (log K + (m + 1) y)      *)
(*   (VON_KOCH_GENERAL_SMOOTH). PIT_HYPOTHESES of                            *)
(*   Extras/prime_ideal_theorem.ml gives such an f for the Dedekind zeta     *)
(*   function of k, with e = 1, the exponent n + 1, the sequence L and       *)
(*   log K <= log d + n B for an absolute B; so the error is at most         *)
(*   |C| (B + 3) W sqrt(x) (log d + n y) (PIS_ERROR_LE).                     *)
(* - From L to the prime ideals of degree one (PRIME_IDEALS_SHORT_SMOOTH).   *)
(*   At a prime m, L(m) = c(m) log m, and at every m,                        *)
(*   0 <= L(m) <= n Lambda(m) (PIT_MANGOLDT_PRIME, DEDEKIND_MANGOLDT_BOUND); *)
(*   the sum of Lambda over the m <= t that are not primes is at most        *)
(*   36 sqrt(t) (LPI_PRIME_POWER_SUM of Extras/least_prime_ideal.ml), and    *)
(*   the window ends at x + eta x <= 4 x. So the m of the window that are    *)
(*   not primes change the sum by at most 72 n W sqrt(x)                     *)
(*   (PIS_MANGOLDT_WINDOW), and the sum of c(q) w log q over the primes q    *)
(*   of the window is the sum over the prime ideals of prime norm            *)
(*   (PIS_WINDOW_SUM, from PIT_NORM_SUM).                                    *)
(* - The weight for the counts (PIS_BUMP): w(v) = 64 max(v (1 - v),0)^3.     *)
(*   It has two derivatives on the line, the second continuous               *)
(*   (PIS_POS_POW_DERIV, PIS_CORNER_CHAIN: max(u,0)^(j + 2) has the          *)
(*   derivative (j + 2) max(u,0)^(j + 1) also at u = 0), vanishes outside    *)
(*   (0,1), lies between 0 and 1, has |w''| <= 24 and the integral 16/35.    *)
(* - The counts. With this w, W = 24 and eta = h / x the weighted sum is at  *)
(*   most log(2 x) times the number of the prime ideals with norm in the     *)
(*   open interval (PIS_BUMP_SUM_LE), and at least                           *)
(*   16 h / 35 - 24 |C| sqrt(x) (log d + n (1 + log(x / h))). As             *)
(*   log 3 >= 1 (PIS_LOG_3), the hypothesis with c = 100 (|C| + 1) makes     *)
(*   the last term at most 24 |C| h / c, and the count follows               *)
(*   (PIS_INTERVAL_COUNT).                                                   *)
(* - A Galois extension l of k (PRIMES_SPLIT_SHORT_SMOOTH). For a prime      *)
(*   number q let s(q) be the number of the prime ideals of k of norm q      *)
(*   that split completely in l. Then                                        *)
(*   [l:k] s(q) <= c_l(q) <= [l:k] s(q) + v_q(d_l), with v_q(d_l) the        *)
(*   exponent of q in the discriminant of l (RMP_GALOIS_NORM_PRIME_CARD of   *)
(*   Extras/ramified_primes.ml), and the sum of the v_q(d_l) over the        *)
(*   primes q >= x, times log x, is at most log d_l (LPI_LOG_INDEX_SUM,      *)
(*   with LPI_DISCRIMINANT_NUM of Extras/least_prime_ideal.ml for the        *)
(*   absolute value of the discriminant as a natural number).                *)
(*   So [l:k] times the sum over the p that split completely differs from    *)
(*   the sum for l by at most 2 W log d_l (PIS_INDEX_SUM), which the error   *)
(*   term absorbs (PIS_SMOOTH_ADD_INDEX).                                    *)
(* - The count for the p whose norm does not divide d_l                      *)
(*   (PRIMES_SPLIT_SHORT_INTERVAL). The p of norm q with q dividing d_l      *)
(*   are at most [k:Q] for each such q (RMP_NORM_PRIME_CARD_LE), and         *)
(*   [l:k] [k:Q] = [l:Q]; so they change [l:k] times the weighted sum by     *)
(*   at most 2 [l:Q] log d_l (PIS_SPLIT_BUMP_SUM). The hypothesis gives      *)
(*   c [l:Q] <= sqrt(x), so this is at most 2 h / c^2                        *)
(*   (PIS_INTERVAL_COUNT).                                                   *)
(* - A field that is Galois over Q (SPLIT_PRIMES_SHORT_SMOOTH,               *)
(*   SPLIT_PRIMES_SHORT_INTERVAL): c(p) = n if p splits completely, and      *)
(*   c(p) <= v_p(d_k) if not (LPI_GALOIS_NORM_PRIME_CARD of                  *)
(*   Extras/least_prime_ideal.ml); the rest is as for a Galois extension.    *)
(*                                                                           *)
(* The other lemmas: PIS_SMOOTH_ADD (two error terms added),                 *)
(* PIS_WINDOW_FACTS and PIS_INTERVAL_FACTS (small facts on W, eta and        *)
(* h / x), PIS_SUM_SPLIT (a sum split by a property).                        *)
(*                                                                           *)
(* Needs: Extras/von_koch_smooth.ml (VON_KOCH_GENERAL_SMOOTH) and            *)
(* Extras/ramified_primes.ml (RMP_GALOIS_NUMBER_FIELD,                       *)
(* RMP_GALOIS_NORM_PRIME_CARD, RMP_NORM_PRIME_CARD_LE), which are needed     *)
(* first and whose load reads the proof of the extended Riemann hypothesis;  *)
(* Extras/least_prime_ideal.ml (LPI_PRIME_POWER_SUM, LPI_PRIME_POWER_TERM,   *)
(* LPI_LOG_INDEX_SUM, LPI_DISCRIMINANT_NUM, LPI_GALOIS_NORM_PRIME_CARD),     *)
(* Extras/prime_ideal_theorem.ml (PIT_HYPOTHESES, PIT_LOG_DISCRIMINANT,      *)
(* PIT_NORM_SUM, PIT_PRIME_IDEALS, PIT_MANGOLDT_PRIME,                       *)
(* DEDEKIND_MANGOLDT_BOUND), Extras/dedekind_zeta_growth.ml                  *)
(* (DZG_DISCRIMINANT_GE_1), Extras/von_koch_zeta.ml (vk_admissible) and,     *)
(* among the files that these load, Tensor/tr_arith_place_defs.ml            *)
(* (tr_arith_fin_place); of HOL Light ANT/numfield.ml (number_field),        *)
(* ANT/discriminant.ml (number_field_discriminant), ANT/relative_split.ml    *)
(* (NUMBER_FIELD_TOWER_LAW), ANT/splitting_types.ml (totally_split),         *)
(* ANT/algmisc.ml (REAL_LE_LMUL_ABS), Library/galois.ml (galois_extension),  *)
(* Library/prime.ml (index, INDEX_EQ_0, PRIME_GE_2, PRIME_1),                *)
(* Examples/mangoldt.ml (mangoldt), Sieve/nt.ml (FINITE_NUM_RANGE_LE),       *)
(* Sieve/primes.ml (FINITE_PRIMES_LE_REAL), Multivariate/realanalysis.ml     *)
(* (the real derivatives and integrals: REAL_DIFF_CHAIN_ATREAL,              *)
(* REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS, REAL_CONTINUOUS_ON_MAX),            *)
(* Multivariate/transcendentals.ml (the logarithm, E_APPROX_32) and          *)
(* Multivariate/complex_algebra.ml (VSUM_CX, COMPLEX_NORM_CX), with the      *)
(* files below them.                                                         *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/von_koch_smooth.ml";;
type_invention_error := false;;
needs "Extras/ramified_primes.ml";;
type_invention_error := false;;
needs "Extras/least_prime_ideal.ml";;
type_invention_error := false;;
needs "Extras/prime_ideal_theorem.ml";;
type_invention_error := false;;
needs "Extras/dedekind_zeta_growth.ml";;
type_invention_error := false;;
needs "Extras/von_koch_zeta.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
needs "Library/galois.ml";;
needs "Examples/mangoldt.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Sieve/nt.ml";;
needs "Sieve/primes.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/numfield.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/splitting_types.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Inequalities between real numbers for the error terms; in them k stands   *)
(* for log K, d for the logarithm of the discriminant, n for the degree, s   *)
(* for a square root and y for 1 + log(1 / eta).                             *)
(*                                                                           *)
(* PIS_ERROR_LE: k + (n + 2) y <= (B + 3) (d + n y) for k <= d + n B,        *)
(* y >= 1 and n >= 1, as n B <= n B y and (n + 2) y <= 3 n y; both sides are *)
(* multiplied by W s, and by C on the left and |C| on the right.             *)
(* PIS_SMOOTH_ADD: if |S1 - i| <= C W s (d + n y) and |S3 - S1| <= e with    *)
(* e <= c W s (d + n y), then |S3 - i| <= (|C| + c) W s (d + n y) (the two   *)
(* estimates come first, as two antecedents).                                *)
(* PIS_SMOOTH_ADD_INDEX: the same for e = 2 W d, with c = 2, as s >= 1.      *)
(* PIS_WINDOW_FACTS: for |w| <= W, x >= 2 and 0 < eta <= 1: W >= 0,          *)
(* sqrt(x) >= 1, 0 <= eta x <= x and 1 + log(1 / eta) >= 1.                  *)
(* ------------------------------------------------------------------------- *)

let PIS_ERROR_LE = prove
 (`!C B W s k d n y.
        &0 <= B /\ &0 <= W /\ &0 <= s /\ &0 <= k /\ &0 <= d /\ &1 <= n /\
        &1 <= y /\ k <= d + n * B
        ==> C * W * s * (k + ((n + &1) + &1) * y)
            <= (abs C * (B + &3)) * W * s * (d + n * y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= k + ((n + &1) + &1) * y /\
    k + ((n + &1) + &1) * y <= (B + &3) * (d + n * y)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`n * B:real`; `y - &1`] REAL_LE_MUL) THEN
    MP_TAC(ISPECL [`n - &1`; `y:real`] REAL_LE_MUL) THEN
    MP_TAC(ISPECL [`B:real`; `d:real`] REAL_LE_MUL) THEN
    MP_TAC(ISPECL [`n:real`; `B:real`] REAL_LE_MUL) THEN
    MP_TAC(ISPECL [`n:real`; `y:real`] REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= W * s * (k + ((n + &1) + &1) * y) /\
    W * s * (k + ((n + &1) + &1) * y) <= W * s * (B + &3) * (d + n * y)`
  MP_TAC THENL
   [CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]);
      REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[])];
    DISCH_THEN(MP_TAC o SPEC `C:real` o MATCH_MP REAL_LE_LMUL_ABS) THEN
    REAL_ARITH_TAC]);;

let PIS_SMOOTH_ADD = prove
 (`!C c W s d n y S1 S3 i e.
        abs(S1 - i) <= C * W * s * (d + n * y)
        ==> abs(S3 - S1) <= e
            ==> &0 <= W /\ &0 <= s /\ &0 <= d /\ &1 <= n /\ &1 <= y /\
                e <= c * W * s * (d + n * y)
                ==> abs(S3 - i) <= (abs C + c) * W * s * (d + n * y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= W * s * (d + n * y)` MP_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]) THEN
    MP_TAC(ISPECL [`n:real`; `y:real`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  SPEC_TAC(`W * s * (d + n * y)`,`z:real`) THEN GEN_TAC THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`C:real`; `abs(C:real)`; `z:real`] REAL_LE_RMUL) THEN
  ASM_REAL_ARITH_TAC);;

let PIS_SMOOTH_ADD_INDEX = prove
 (`!C W s d n y S1 S3 i.
        abs(S1 - i) <= C * W * s * (d + n * y)
        ==> abs(S3 - S1) <= &2 * W * d
            ==> &0 <= W /\ &1 <= s /\ &0 <= d /\ &1 <= n /\ &1 <= y
                ==> abs(S3 - i) <= (abs C + &2) * W * s * (d + n * y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th2 -> FIRST_X_ASSUM(fun th1 ->
    MATCH_MP_TAC(MATCH_MP (MATCH_MP PIS_SMOOTH_ADD th1) th2))) THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`W:real`; `(s - &1) * d`] REAL_LE_MUL) THEN
  MP_TAC(ISPECL [`s - &1`; `d:real`] REAL_LE_MUL) THEN
  MP_TAC(ISPECL [`W:real`; `s * n * y`] REAL_LE_MUL) THEN
  MP_TAC(ISPECL [`s:real`; `n * y`] REAL_LE_MUL) THEN
  MP_TAC(ISPECL [`n:real`; `y:real`] REAL_LE_MUL) THEN
  ASM_REAL_ARITH_TAC);;

let PIS_WINDOW_FACTS = prove
 (`!(w:real->real) W x eta.
        (!v. abs(w v) <= W) /\ &2 <= x /\ &0 < eta /\ eta <= &1
        ==> &0 <= W /\ &1 <= sqrt x /\ &0 <= eta * x /\ eta * x <= x /\
            &1 <= &1 + log(inv eta)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs((w:real->real) (&0))` THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL [`eta:real`; `&1`; `x:real`] REAL_LE_RMUL) THEN
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[LOG_POS; REAL_INV_1_LE;
                 REAL_ARITH `&1 <= &1 + y <=> &0 <= y`]]);;

(* ------------------------------------------------------------------------- *)
(* The smooth formula for the von Mangoldt function of a number field: the   *)
(* theorem VON_KOCH_GENERAL_SMOOTH for the function f, the number K and the  *)
(* exponent [k:Q] + 1 of PIT_HYPOTHESES, with e = 1 and the sequence         *)
(* Lambda_k. As log K <= log d + [k:Q] B, the error term                     *)
(* C W sqrt(x) (log K + ([k:Q] + 2) (1 + log(1 / eta))) is at most           *)
(* |C| (B + 3) W sqrt(x) (log d + [k:Q] (1 + log(1 / eta))) (PIS_ERROR_LE).  *)
(* ------------------------------------------------------------------------- *)

let PIS_SMOOTH_MANGOLDT = prove
 (`?C. !(k:A ring) w w1 w2 W x eta.
        number_field k /\
        (!v. (w has_real_derivative w1 v) (atreal v)) /\
        (!v. (w1 has_real_derivative w2 v) (atreal v)) /\
        w2 real_continuous_on (:real) /\
        (!v. v <= &0 \/ &1 <= v ==> w v = &0) /\
        (!v. abs(w v) <= W) /\ (!v. abs(w2 v) <= W) /\
        &2 <= x /\ &0 < eta /\ eta <= &1
        ==> abs(sum {m | 1 <= m /\ x <= &m /\ &m <= x + eta * x}
                    (\m. sum {P | prime_ideal (ring_of_integers k) P /\
                                  ~(P = {ring_0 k}) /\
                                  ?j. 1 <= j /\
                                      ideal_norm (ring_of_integers k) P
                                      EXP j = m}
                             (\P. log(&(ideal_norm (ring_of_integers k)
                                                   P))) *
                         w((&m - x) / (eta * x))) -
                eta * x * real_integral (real_interval[&0,&1]) w)
            <= C * W * sqrt x *
               (log(abs(real_of_int(number_field_discriminant k))) +
                &(extension_degree (subfield_generated k {},k) I) *
                (&1 + log(inv eta)))`,
  X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC PIT_HYPOTHESES THEN
  X_CHOOSE_TAC `C:real` VON_KOCH_GENERAL_SMOOTH THEN
  EXISTS_TAC `abs C * (B + &3)` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`w:real->real`; `W:real`; `x:real`; `eta:real`]
    PIS_WINDOW_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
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
    `K:real`; `w:real->real`; `w1:real->real`; `w2:real->real`; `W:real`;
    `x:real`; `eta:real`]) THEN
  ASM_REWRITE_TAC[REAL_ABS_NUM; REAL_LE_REFL] THEN
  REWRITE_TAC[GSYM CX_MUL; VSUM_CX; REAL_MUL_LID; GSYM CX_SUB;
              COMPLEX_NORM_CX; GSYM REAL_OF_NUM_ADD] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MATCH_MP_TAC PIS_ERROR_LE THEN
  ASM_SIMP_TAC[LOG_POS; SQRT_POS_LE; REAL_ARITH `&2 <= x ==> &0 <= x`]);;

(* ------------------------------------------------------------------------- *)
(* Sums over prime ideals of prime norm in a window [x,y], grouped by the    *)
(* norm. For a property Q of prime ideals, the sum of g(N P) over the        *)
(* nonzero prime ideals P with Q whose norm is a prime number of [x,y] is    *)
(* the sum, over the prime numbers q of [x,y], of g(q) times the number of   *)
(* the P of norm q with Q; and there are finitely many such P                *)
(* (PIS_WINDOW_SUM, from PIT_NORM_SUM of Extras/prime_ideal_theorem.ml for   *)
(* the function that is g at the primes q >= x and 0 elsewhere).             *)
(*                                                                           *)
(* PIS_MANGOLDT_WINDOW: the sum of c(q) g(q) log q over the prime numbers q  *)
(* of [x,y], where c(q) is the number of the prime ideals of norm q, against *)
(* the sum of Lambda_k(m) g(m) over all the m of [x,y], for |g| <= W: they   *)
(* differ by at most 36 [k:Q] W sqrt(y). At a prime m the two terms agree    *)
(* (PIT_MANGOLDT_PRIME); at another m the second is at most                  *)
(* [k:Q] W mangoldt(m) in absolute value (DEDEKIND_MANGOLDT_BOUND), and the  *)
(* sum of mangoldt over the m <= y that are not primes is at most            *)
(* 36 sqrt(y) (LPI_PRIME_POWER_SUM of Extras/least_prime_ideal.ml).          *)
(* ------------------------------------------------------------------------- *)

let PIS_WINDOW_SUM = prove
 (`!(k:A ring) Q g x y.
        number_field k
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\
                        prime(ideal_norm (ring_of_integers k) P) /\
                        x <= &(ideal_norm (ring_of_integers k) P) /\
                        &(ideal_norm (ring_of_integers k) P) <= y /\ Q P} /\
            sum {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\
                     prime(ideal_norm (ring_of_integers k) P) /\
                     x <= &(ideal_norm (ring_of_integers k) P) /\
                     &(ideal_norm (ring_of_integers k) P) <= y /\ Q P}
                (\P. g(ideal_norm (ring_of_integers k) P)) =
            sum {q | prime q /\ x <= &q /\ &q <= y}
                (\q. &(CARD {P | prime_ideal (ring_of_integers k) P /\
                                 ~(P = {ring_0 k}) /\
                                 ideal_norm (ring_of_integers k) P = q /\
                                 Q P}) *
                     g q)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 (k:A ring)}) /\
          (Q:(A->bool)->bool) P}`;
    `ideal_norm (ring_of_integers (k:A ring))`;
    `\n. if prime n /\ x <= &n then (g:num->real) n else &0`;
    `2`; `y:real`] PIT_NORM_SUM) THEN
  REWRITE_TAC[LE_REFL; IN_ELIM_THM] THEN ANTS_TAC THENL
   [MP_TAC(ISPEC `k:A ring` PIT_PRIME_IDEALS) THEN
    ASM_REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM] THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `c:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `c:num`) THEN
    MATCH_MP_TAC(MESON[FINITE_SUBSET]
     `(s:(A->bool)->bool) SUBSET t ==> FINITE t ==> FINITE s`) THEN
    SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MATCH_MP_TAC(TAUT `p /\ (e ==> q) ==> e ==> p /\ q`) THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[COND_RAND; REAL_MUL_RZERO] THEN
  REWRITE_TAC[GSYM SUM_RESTRICT_SET; IN_ELIM_THM] THEN
  MATCH_MP_TAC(MESON[]
   `(x1:real) = x1' /\ (x2:real) = x2' ==> x1 = x2 ==> x1' = x2'`) THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
    BINOP_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[PRIME_GE_2];
      ABS_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      MESON_TAC[]]]);;

let PIS_MANGOLDT_WINDOW = prove
 (`!(k:A ring) g W x y.
        number_field k /\ &1 <= y /\ (!m. abs(g m) <= W)
        ==> abs(sum {q | prime q /\ x <= &q /\ &q <= y}
                    (\q. &(CARD {P | prime_ideal (ring_of_integers k) P /\
                                     ~(P = {ring_0 k}) /\
                                     ideal_norm (ring_of_integers k) P =
                                     q}) *
                         g q * log(&q)) -
                sum {m | 1 <= m /\ x <= &m /\ &m <= y}
                    (\m. sum {P | prime_ideal (ring_of_integers k) P /\
                                  ~(P = {ring_0 k}) /\
                                  ?j. 1 <= j /\
                                      ideal_norm (ring_of_integers k) P
                                      EXP j = m}
                             (\P. log(&(ideal_norm (ring_of_integers k)
                                                   P))) *
                         g m))
            <= &36 * &(extension_degree (subfield_generated k {},k) I) *
               W * sqrt y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= W` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs((g:num->real) 0)` THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{q | prime q /\ x <= &q /\ &q <= y} =
    {m | m IN {m | 1 <= m /\ &m <= y} /\ prime m /\ x <= &m} /\
    {m | 1 <= m /\ x <= &m /\ &m <= y} =
    {m | m IN {m | 1 <= m /\ &m <= y} /\ x <= &m}`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    MESON_TAC[PRIME_GE_2; ARITH_RULE `2 <= m ==> 1 <= m`];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_RESTRICT_SET] THEN
  SIMP_TAC[GSYM SUM_SUB; FINITE_NUM_RANGE_LE] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {m | 1 <= m /\ &m <= y}
        (\m. (&(extension_degree (subfield_generated (k:A ring) {},k) I) *
              W) *
             (mangoldt m - (if prime m then log(&m) else &0)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_ABS_LE THEN
    REWRITE_TAC[FINITE_NUM_RANGE_LE; IN_ELIM_THM] THEN
    X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN
    MP_TAC(ISPECL [`k:A ring`; `m:num`] DEDEKIND_MANGOLDT_BOUND) THEN
    MP_TAC(SPEC `m:num` LPI_PRIME_POWER_TERM) THEN
    MP_TAC(ISPECL [`k:A ring`; `m:num`] PIT_MANGOLDT_PRIME) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `x <= &m` THEN ASM_REWRITE_TAC[] THENL
     [ALL_TAC;
      REWRITE_TAC[REAL_SUB_REFL; REAL_ABS_NUM] THEN
      DISCH_THEN(K ALL_TAC) THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      REPEAT DISCH_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS]] THEN
    ASM_CASES_TAC `prime m` THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID] THENL
     [DISCH_THEN(SUBST1_TAC o MATCH_MP
       (REAL_ARITH `c <= l /\ l <= c ==> l = c`)) THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_RZERO; REAL_ABS_NUM; REAL_LE_REFL;
                  REAL_ARITH `c * g * l - (c * l) * g = &0`];
      REWRITE_TAC[REAL_SUB_RZERO; REAL_SUB_LZERO; REAL_ABS_NEG;
                  REAL_ABS_MUL] THEN
      DISCH_THEN(K ALL_TAC) THEN DISCH_THEN(K ALL_TAC) THEN STRIP_TAC THEN
      DISCH_TAC THEN
      GEN_REWRITE_TAC RAND_CONV
       [REAL_ARITH `(n * w) * m = (n * m) * w`] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
      ASM_REAL_ARITH_TAC];
    REWRITE_TAC[SUM_LMUL] THEN
    MP_TAC(SPEC `y:real` LPI_PRIME_POWER_SUM) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
     `&(extension_degree (subfield_generated (k:A ring) {},k) I) * W` o
     MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_LMUL)) THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS] THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP (REAL_ARITH
     `(n * w) * s <= (n * w) * &36 * r
      ==> (n * w) * s <= &36 * n * w * r`))]);;

(* ------------------------------------------------------------------------- *)
(* The prime ideals of degree one in a window with a smooth weight: the      *)
(* formula for Lambda_k (PIS_SMOOTH_MANGOLDT) with the sum over the m of the *)
(* window replaced by the sum over the prime ideals of prime norm            *)
(* (PIS_WINDOW_SUM, PIS_MANGOLDT_WINDOW). The window ends at                 *)
(* x + eta x <= 4 x, and sqrt(4 x) = 2 sqrt(x): the change is at most        *)
(* 72 [k:Q] W sqrt(x).                                                       *)
(* ------------------------------------------------------------------------- *)

let PRIME_IDEALS_SHORT_SMOOTH = prove
 (`?C. !(k:A ring) w w1 w2 W x eta.
        number_field k /\
        (!v. (w has_real_derivative w1 v) (atreal v)) /\
        (!v. (w1 has_real_derivative w2 v) (atreal v)) /\
        w2 real_continuous_on (:real) /\
        (!v. v <= &0 \/ &1 <= v ==> w v = &0) /\
        (!v. abs(w v) <= W) /\ (!v. abs(w2 v) <= W) /\
        &2 <= x /\ &0 < eta /\ eta <= &1
        ==> abs(sum {P | prime_ideal (ring_of_integers k) P /\
                         ~(P = {ring_0 k}) /\
                         prime(ideal_norm (ring_of_integers k) P) /\
                         x <= &(ideal_norm (ring_of_integers k) P) /\
                         &(ideal_norm (ring_of_integers k) P)
                         <= x + eta * x}
                    (\P. w((&(ideal_norm (ring_of_integers k) P) - x) /
                           (eta * x)) *
                         log(&(ideal_norm (ring_of_integers k) P))) -
                eta * x * real_integral (real_interval[&0,&1]) w)
            <= C * W * sqrt x *
               (log(abs(real_of_int(number_field_discriminant k))) +
                &(extension_degree (subfield_generated k {},k) I) *
                (&1 + log(inv eta)))`,
  X_CHOOSE_TAC `C:real` PIS_SMOOTH_MANGOLDT THEN
  EXISTS_TAC `abs C + &72` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`w:real->real`; `W:real`; `x:real`; `eta:real`]
    PIS_WINDOW_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `x:real`] PIT_LOG_DISCRIMINANT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`k:A ring`; `w:real->real`; `w1:real->real`; `w2:real->real`;
    `W:real`; `x:real`; `eta:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `\P:A->bool. T`;
    `\q. w((&q - x) / (eta * x)) * log(&q)`; `x:real`; `x + eta * x`]
   PIS_WINDOW_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `\m. (w:real->real)((&m - x) / (eta * x))`; `W:real`;
    `x:real`; `x + eta * x`] PIS_MANGOLDT_WINDOW) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun thw -> DISCH_THEN(fun th1 ->
    MP_TAC(MATCH_MP (MATCH_MP PIS_SMOOTH_ADD th1) thw))) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[LOG_POS; SQRT_POS_LE; REAL_INV_1_LE;
               REAL_ARITH `&2 <= x ==> &0 <= x`;
               REAL_ARITH `&1 <= &1 + y <=> &0 <= y`] THEN
  SUBGOAL_THEN `sqrt(x + eta * x) <= &2 * sqrt x` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LSQRT THEN
    ASM_SIMP_TAC[REAL_POW_MUL; SQRT_POW_2; SQRT_POS_LE;
                 REAL_ARITH `&2 <= x ==> &0 <= x`] THEN
    MP_TAC(SPEC `x:real` SQRT_POS_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= log(inv eta) /\ &0 <= sqrt x /\
                &0 <= sqrt(x + eta * x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS; SQRT_POS_LE; REAL_INV_1_LE] THEN
    CONJ_TAC THEN MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`n = &(extension_degree (subfield_generated (k:A ring) {},k) I)`;
    `d = log(abs(real_of_int(number_field_discriminant (k:A ring))))`;
    `s = sqrt x`; `t = sqrt(x + eta * x)`; `L = log(inv eta)`] THEN
  MP_TAC(ISPECL [`n:real`; `d + n * (&1 + L)`; `W * t:real`; `W * &2 * s`]
    REAL_LE_MUL2) THEN
  MP_TAC(ISPECL [`W:real`; `t:real`; `&2 * s`] REAL_LE_LMUL) THEN
  MP_TAC(ISPECL [`W:real`; `t:real`] REAL_LE_MUL) THEN
  MP_TAC(ISPECL [`n:real`; `L:real`] REAL_LE_MUL) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A weight for the count: w(v) = 64 max(v (1 - v),0)^3. The function        *)
(* max(u,0)^(n + 2) of u has the derivative (n + 2) max(u,0)^(n + 1) on the  *)
(* whole line, also at the corner u = 0 (PIS_POS_POW_DERIV), so its          *)
(* composition with a differentiable function q is differentiable            *)
(* (PIS_CORNER_CHAIN, the chain rule). With q(v) = v (1 - v) and             *)
(* p = max(q,0):                                                             *)
(*   w = 64 p^3,  w' = 192 p^2 (1 - 2 v),                                    *)
(*   w'' = 384 p (1 - 2 v)^2 - 384 p^2,                                      *)
(* and w'' is continuous. Outside the interval (0,1), q <= 0 and p = 0: w    *)
(* vanishes there. Always 0 <= p <= 1/4, as q = 1/4 - (v - 1/2)^2: so        *)
(* 0 <= w <= 1. Where q > 0, (1 - 2 v)^2 = 1 - 4 q and w'' = 384 q (1 - 5 q) *)
(* lies between -24 (at q = 1/4) and 96/5 (at q = 1/10): so |w''| <= 24. On  *)
(* [0,1], w = 64 v^3 (1 - v)^3 is the derivative of                          *)
(* 16 v^4 - (192/5) v^5 + 32 v^6 - (64/7) v^7, so its integral is 16/35      *)
(* (PIS_BUMP).                                                               *)
(* ------------------------------------------------------------------------- *)

let PIS_POS_POW_DERIV = prove
 (`!n v. ((\v. max v (&0) pow (n + 2)) has_real_derivative
          (&(n + 2) * max v (&0) pow (n + 1))) (atreal v)`,
  REPEAT GEN_TAC THEN
  REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
   (REAL_ARITH `v < &0 \/ v = &0 \/ &0 < v`)
  THENL
   [SUBGOAL_THEN `max v (&0) = &0` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_ZERO; ADD_EQ_0; ARITH; REAL_MUL_RZERO] THEN
    MP_TAC(ISPECL
     [`\v:real. &0`; `&0`; `\v:real. max v (&0) pow (n + 2)`; `v:real`;
      `--v:real`] HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL) THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `max y (&0) = &0` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_ZERO; ADD_EQ_0; ARITH];
    FIRST_X_ASSUM SUBST1_TAC THEN
    REWRITE_TAC[REAL_ARITH `max (&0) (&0) = &0`; REAL_POW_ZERO; ADD_EQ_0;
                ARITH; REAL_MUL_RZERO] THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_ATREAL; REALLIM_ATREAL] THEN
    REWRITE_TAC[REAL_ARITH `max (&0) (&0) = &0`; REAL_POW_ZERO; ADD_EQ_0;
                ARITH; REAL_SUB_RZERO] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN EXISTS_TAC `min e (&1)` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    DISJ_CASES_TAC(REAL_ARITH `x <= &0 \/ &0 < x`) THENL
     [SUBGOAL_THEN `max x (&0) = &0` SUBST1_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_POW_ZERO; ADD_EQ_0; ARITH; real_div; REAL_MUL_LZERO;
                  REAL_ABS_NUM] THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN `max x (&0) = x` SUBST1_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `x pow (n + 2) / x = x pow (n + 1)` SUBST1_TAC THENL
       [REWRITE_TAC[ARITH_RULE `n + 2 = SUC(n + 1)`; real_pow] THEN
        UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      MP_TAC(SPECL [`n + 1`; `1`; `x:real`] REAL_POW_MONO_INV) THEN
      MP_TAC(SPECL [`x:real`; `n + 1`] REAL_POW_LE) THEN
      REWRITE_TAC[REAL_POW_1; ARITH_RULE `1 <= n + 1`] THEN
      ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN `max v (&0) = v` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\v:real. v pow (n + 2)`; `&(n + 2) * v pow (n + 1)`;
      `\v:real. max v (&0) pow (n + 2)`; `v:real`; `v:real`]
     HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:real` THEN DISCH_TAC THEN
      SUBGOAL_THEN `max y (&0) = y` SUBST1_TAC THENL
       [ASM_REAL_ARITH_TAC; REFL_TAC];
      REAL_DIFF_TAC THEN REWRITE_TAC[ARITH_RULE `(n + 2) - 1 = n + 1`] THEN
      REAL_ARITH_TAC]]);;

let PIS_CORNER_CHAIN = prove
 (`!n q q' v.
        (q has_real_derivative q') (atreal v)
        ==> ((\v. max (q v) (&0) pow (n + 2)) has_real_derivative
             (&(n + 2) * max (q v) (&0) pow (n + 1)) * q') (atreal v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`q:real->real`; `\u:real. max u (&0) pow (n + 2)`; `q':real`;
    `&(n + 2) * max ((q:real->real) v) (&0) pow (n + 1)`; `v:real`]
   REAL_DIFF_CHAIN_ATREAL) THEN
  ASM_REWRITE_TAC[PIS_POS_POW_DERIV; o_DEF]);;

let PIS_BUMP = prove
 (`?w w1 w2.
        (!v. (w has_real_derivative w1 v) (atreal v)) /\
        (!v. (w1 has_real_derivative w2 v) (atreal v)) /\
        w2 real_continuous_on (:real) /\
        (!v. v <= &0 \/ &1 <= v ==> w v = &0) /\
        (!v. &0 <= w v /\ w v <= &1) /\
        (!v. abs(w2 v) <= &24) /\
        (w has_real_integral &16 / &35) (real_interval[&0,&1])`,
  MAP_EVERY EXISTS_TAC
   [`\v. &64 * max (v * (&1 - v)) (&0) pow 3`;
    `\v. &192 * max (v * (&1 - v)) (&0) pow 2 * (&1 - &2 * v)`;
    `\v. &384 * max (v * (&1 - v)) (&0) * (&1 - &2 * v) pow 2 -
         &384 * max (v * (&1 - v)) (&0) pow 2`] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!v. &0 <= max (v * (&1 - v)) (&0) /\
        max (v * (&1 - v)) (&0) <= &1 / &4 /\
        (v <= &0 \/ &1 <= v ==> max (v * (&1 - v)) (&0) = &0) /\
        (&0 <= v /\ v <= &1 ==> max (v * (&1 - v)) (&0) = v * (&1 - v))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(SPEC `v - &1 / &2` REAL_LE_POW_2) THEN
    MP_TAC(SPECL [`--v:real`; `&1 - v`] REAL_LE_MUL) THEN
    MP_TAC(SPECL [`v:real`; `v - &1`] REAL_LE_MUL) THEN
    MP_TAC(SPECL [`v:real`; `&1 - v`] REAL_LE_MUL) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `v:real` THEN
    MP_TAC(ISPECL [`1`; `\v:real. v * (&1 - v)`; `&1 - &2 * v`; `v:real`]
      PIS_CORNER_CHAIN) THEN
    ANTS_TAC THENL [REAL_DIFF_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `&64` o MATCH_MP
      HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SPEC_TAC(`max (v * (&1 - v)) (&0)`,`p:real`) THEN GEN_TAC THEN
    REAL_ARITH_TAC;
    X_GEN_TAC `v:real` THEN
    MP_TAC(ISPECL [`0`; `\v:real. v * (&1 - v)`; `&1 - &2 * v`; `v:real`]
      PIS_CORNER_CHAIN) THEN
    ANTS_TAC THENL [REAL_DIFF_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] HAS_REAL_DERIVATIVE_MUL_ATREAL)) THEN
    DISCH_THEN(MP_TAC o ISPECL [`\v:real. &1 - &2 * v`; `-- &2`]) THEN
    ANTS_TAC THENL [REAL_DIFF_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `&192` o MATCH_MP
      HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SPEC_TAC(`max (v * (&1 - v)) (&0)`,`p:real`) THEN GEN_TAC THEN
    REWRITE_TAC[REAL_POW_1] THEN REAL_ARITH_TAC;
    REPEAT(FIRST
     [MATCH_ACCEPT_TAC REAL_CONTINUOUS_ON_CONST;
      MATCH_ACCEPT_TAC REAL_CONTINUOUS_ON_ID;
      MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN CONJ_TAC;
      MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL;
      MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC;
      MATCH_MP_TAC REAL_CONTINUOUS_ON_POW;
      MATCH_MP_TAC REAL_CONTINUOUS_ON_MAX THEN CONJ_TAC]);
    X_GEN_TAC `v:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[REAL_POW_ZERO; ARITH; REAL_MUL_RZERO];
    X_GEN_TAC `v:real` THEN FIRST_X_ASSUM(MP_TAC o SPEC `v:real`) THEN
    SPEC_TAC(`max (v * (&1 - v)) (&0)`,`p:real`) THEN GEN_TAC THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`p:real`; `3`] REAL_POW_LE) THEN
    MP_TAC(SPECL [`3`; `p:real`; `&1 / &4`] REAL_POW_LE2) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REAL_ARITH_TAC;
    X_GEN_TAC `v:real` THEN FIRST_X_ASSUM(MP_TAC o SPEC `v:real`) THEN
    SUBGOAL_THEN `(&1 - &2 * v) pow 2 = &1 - &4 * (v * (&1 - v))`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    SPEC_TAC(`v * (&1 - v)`,`q:real`) THEN GEN_TAC THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    DISJ_CASES_TAC(REAL_ARITH `q <= &0 \/ &0 < q`) THENL
     [SUBGOAL_THEN `max q (&0) = &0` SUBST1_TAC THENL
       [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      SUBGOAL_THEN `max q (&0) = q` SUBST1_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_TAC THEN
      MP_TAC(SPEC `q - &1 / &10` REAL_LE_POW_2) THEN
      MP_TAC(SPECL [`&1 - &4 * q`; `&20 * q + &1`] REAL_LE_MUL) THEN
      ASM_REAL_ARITH_TAC];
    MP_TAC(ISPECL
     [`\v. &16 * v pow 4 - &192 / &5 * v pow 5 + &32 * v pow 6 -
           &64 / &7 * v pow 7`;
      `\v. &64 * max (v * (&1 - v)) (&0) pow 3`; `&0`; `&1`]
     REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
    REWRITE_TAC[REAL_POS] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    X_GEN_TAC `v:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The count in an interval from the smooth sum. log 3 >= 1, as e <= 3       *)
(* (PIS_LOG_3, from E_APPROX_32). For a weight w between 0 and 1, x >= 2 and *)
(* 0 < h <= x: |w| <= 24, 0 < h / x <= 1 and (h / x) x = h                   *)
(* (PIS_INTERVAL_FACTS: what the smooth theorems ask for at eta = h / x).    *)
(*                                                                           *)
(* PIS_BUMP_SUM_LE: let w vanish outside (0,1) and lie between 0 and 1, let  *)
(* 2 <= x and 0 < h <= x, and let s be a finite set whose elements t have    *)
(* numbers N t in [x, x + h]. Then the sum of w((N t - x) / h) log(N t) over *)
(* s is at most log(2 x) times the number of the t with x < N t < x + h: at  *)
(* the two ends w vanishes, and inside w <= 1 and 0 <= log(N t) <= log(2 x). *)
(*                                                                           *)
(* PIS_INTERVAL_COUNT, on real numbers: with c = 100 (|C| + 1), if           *)
(*   |S - 16 h / 35| <= 24 C sqrt(x) (log d + n (1 + log(x / h))),           *)
(*   c sqrt(x) (log(2 d) + n log(3 x / h)) <= h and                          *)
(*   S <= log(2 x) N + 2 n log d,                                            *)
(* then h / log(2 x) <= c N. (The first hypothesis is written as the smooth  *)
(* theorems give it for eta = h / x: with h / x * x * 16 / 35 and with       *)
(* log(inv(h / x)).) Put t = h / c. The second hypothesis gives              *)
(* sqrt(x) (log d + n (1 + log(x / h))) <= t, as log d <= log(2 d) and       *)
(* 1 + log(x / h) <= log(3 x / h), and it gives c n <= sqrt(x) (as           *)
(* h <= x = sqrt(x)^2 and log(3 x / h) >= 1), hence c n log d <= t and       *)
(* 2 n log d <= t / 50. So                                                   *)
(* log(2 x) N >= 16 c t / 35 - 24 |C| t - t / 50 >= t.                       *)
(* ------------------------------------------------------------------------- *)

let PIS_LOG_3 = prove
 (`&1 <= log(&3)`,
  MP_TAC(SPECL [`exp(&1)`; `&3`] LOG_MONO_LE_IMP) THEN
  REWRITE_TAC[LOG_EXP; REAL_EXP_POS_LT] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC E_APPROX_32 THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REAL_ARITH_TAC);;

let PIS_INTERVAL_FACTS = prove
 (`!(w:real->real) x h.
        (!v. &0 <= w v /\ w v <= &1) /\ &2 <= x /\ &0 < h /\ h <= x
        ==> (!v. abs(w v) <= &24) /\
            &0 < h / x /\ h / x <= &1 /\ h / x * x = h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC(REAL_ARITH
     `&0 <= a /\ a <= &1 ==> abs a <= &24`) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ; REAL_DIV_RMUL; REAL_MUL_LID;
                 REAL_ARITH `&2 <= x ==> &0 < x /\ ~(x = &0)`]]);;

let PIS_BUMP_SUM_LE = prove
 (`!(N:X->num) w s x h.
        (!v. v <= &0 \/ &1 <= v ==> w v = &0) /\
        (!v. &0 <= w v /\ w v <= &1) /\
        &2 <= x /\ &0 < h /\ h <= x /\ FINITE s /\
        (!t. t IN s ==> x <= &(N t) /\ &(N t) <= x + h)
        ==> sum s (\t. w((&(N t) - x) / h) * log(&(N t)))
            <= log(&2 * x) *
               &(CARD {t | t IN s /\ x < &(N t) /\ &(N t) < x + h})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {t:X | t IN s /\ x < &(N t) /\ &(N t) < x + h}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:X->bool` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
  ASM_SIMP_TAC[GSYM SUM_CONST] THEN REWRITE_TAC[SUM_RESTRICT_SET] THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:X` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:X`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN COND_CASES_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC(MESON[REAL_MUL_LZERO; REAL_LE_REFL]
     `a = &0 ==> a * b <= &0`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ] THEN
    ASM_REAL_ARITH_TAC]);;

let PIS_INTERVAL_COUNT = prove
 (`!C d n x h S N.
        abs(S - h / x * x * &16 / &35)
        <= C * &24 * sqrt x * (log d + n * (&1 + log(inv(h / x))))
        ==> &1 <= d /\ &1 <= n /\ &2 <= x /\ &0 < h /\ h <= x /\
            (&100 * (abs C + &1)) * sqrt x *
            (log(&2 * d) + n * log(&3 * x / h)) <= h /\
            S <= log(&2 * x) * N + &2 * n * log d
            ==> h / log(&2 * x) <= (&100 * (abs C + &1)) * N`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `C <= abs C /\ &0 <= abs C` MP_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `a = abs(C:real)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x / h /\ &1 <= x / h` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_RDIV_EQ; REAL_MUL_LID;
                 REAL_ARITH `&2 <= x ==> &0 < x`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= log d /\ log d <= log(&2 * d) /\ &0 < log(&2 * x) /\
    &0 <= log(inv(h / x)) /\ &1 + log(inv(h / x)) <= log(&3 * x / h)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_INV_DIV] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_POS_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[LOG_MUL; REAL_ARITH `&0 < &3`] THEN
      MP_TAC PIS_LOG_3 THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `h / x * x * &16 / &35 = h * &16 / &35` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `&2 <= x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt x /\ sqrt x * sqrt x = x` MP_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; GSYM REAL_POW_2; SQRT_POW_2;
                 REAL_ARITH `&2 <= x ==> &0 < x /\ &0 <= x`];
    ALL_TAC] THEN
  ABBREV_TAC `s = sqrt x` THEN STRIP_TAC THEN
  ABBREV_TAC `c = &100 * (a + &1)` THEN
  SUBGOAL_THEN `&100 <= c /\ &0 < c` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `L1 = log(inv(h / x))` THEN
  ABBREV_TAC `L3 = log(&3 * x / h)` THEN
  ABBREV_TAC `L2 = log(&2 * d)` THEN
  ABBREV_TAC `t = h / c` THEN
  SUBGOAL_THEN `h = c * t` SUBST_ALL_TAC THENL
   [EXPAND_TAC "t" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC REAL_DIV_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `c:real` REAL_LT_LCANCEL_IMP) THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `s * (L2 + n * L3) <= t` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `c:real` REAL_LE_LCANCEL_IMP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= s * L2 /\ &0 <= s * n /\ s * n <= s * n * L3 /\
    s * n * (&1 + L1) <= s * n * L3 /\ &0 <= s * n * (&1 + L1) /\
    s * log d <= s * L2 /\ &0 <= s * log d`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= s /\ &0 <= n /\ &0 <= s * n` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE;
                   REAL_ARITH `&1 <= n ==> &0 <= n`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s:real`; `L2:real`] REAL_LE_MUL) THEN
    MP_TAC(ISPECL [`s * n:real`; `&1`; `L3:real`] REAL_LE_LMUL) THEN
    MP_TAC(ISPECL [`s * n:real`; `&1 + L1`; `L3:real`] REAL_LE_LMUL) THEN
    MP_TAC(ISPECL [`s * n:real`; `&1 + L1`] REAL_LE_MUL) THEN
    MP_TAC(ISPECL [`s:real`; `log d`; `L2:real`] REAL_LE_LMUL) THEN
    MP_TAC(ISPECL [`s:real`; `log d`] REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `c * n <= s` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `s:real` REAL_LE_LCANCEL_IMP) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:real`; `s * n:real`; `t:real`] REAL_LE_LMUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `C * &24 * s * (log d + n * (&1 + L1)) <= &24 * a * t /\
    &100 * n * log d <= t /\ &0 <= a * t`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`a:real`; `s * (log d + n * (&1 + L1))`; `t:real`] REAL_LE_LMUL) THEN
      MP_TAC(ISPECL
       [`C:real`; `a:real`; `s * (log d + n * (&1 + L1))`] REAL_LE_RMUL) THEN
      ASM_REAL_ARITH_TAC;
      MP_TAC(ISPECL [`c * n:real`; `s:real`; `log d`; `L2:real`]
        REAL_LE_MUL2) THEN
      MP_TAC(ISPECL [`&100`; `c:real`; `n * log d`] REAL_LE_RMUL) THEN
      MP_TAC(ISPECL [`n:real`; `log d`] REAL_LE_MUL) THEN
      MP_TAC(ISPECL [`c:real`; `n:real`] REAL_LE_MUL) THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `c * t = &100 * a * t + &100 * t` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The count of the prime ideals of degree one in an interval (x, x + h):    *)
(* PRIME_IDEALS_SHORT_SMOOTH for the weight of PIS_BUMP, with W = 24 and     *)
(* eta = h / x, so that the window is [x, x + h]. The weighted sum is at     *)
(* most log(2 x) times the number of the prime ideals with norm in the open  *)
(* interval (PIS_BUMP_SUM_LE), and PIS_INTERVAL_COUNT does the rest.         *)
(* ------------------------------------------------------------------------- *)

let PRIME_IDEALS_SHORT_INTERVAL = prove
 (`?c. &0 < c /\
       !(k:A ring) x h.
          number_field k /\ &2 <= x /\ &0 < h /\ h <= x /\
          c * sqrt x *
          (log(&2 * abs(real_of_int(number_field_discriminant k))) +
           &(extension_degree (subfield_generated k {},k) I) *
           log(&3 * x / h)) <= h
          ==> h / log(&2 * x)
              <= c * &(CARD {P | prime_ideal (ring_of_integers k) P /\
                                 ~(P = {ring_0 k}) /\
                                 prime(ideal_norm (ring_of_integers k) P) /\
                                 x < &(ideal_norm (ring_of_integers k) P) /\
                                 &(ideal_norm (ring_of_integers k) P)
                                 < x + h})`,
  X_CHOOSE_TAC `C:real` PRIME_IDEALS_SHORT_SMOOTH THEN
  X_CHOOSE_THEN `w:real->real` (X_CHOOSE_THEN `w1:real->real`
   (X_CHOOSE_THEN `w2:real->real` STRIP_ASSUME_TAC)) PIS_BUMP THEN
  EXISTS_TAC `&100 * (abs C + &1)` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`w:real->real`; `x:real`; `h:real`]
    PIS_INTERVAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` DZG_DISCRIMINANT_GE_1) THEN
  MP_TAC(SPECL [`k:A ring`; `x:real`] PIT_LOG_DISCRIMINANT) THEN
  ASM_SIMP_TAC[REAL_ARITH `&2 <= x ==> &0 < x`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`k:A ring`; `w:real->real`; `w1:real->real`; `w2:real->real`; `&24`;
    `x:real`; `h / x`]) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  DISCH_THEN(MP_TAC o MATCH_MP PIS_INTERVAL_COUNT) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `s <= a /\ &0 <= b ==> s <= a + b`) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REAL_ARITH_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PIS_BUMP_SUM_LE o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `\P:A->bool. T`; `\q:num. &0`; `x:real`; `x + h`]
     PIS_WINDOW_SUM) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> s <= a ==> s <= b`) THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* Two counting functions a(q) and b(q) on the prime numbers with            *)
(* |m a(q) - b(q)| <= r v_q(D), where v_q(D) is the exponent of q in a       *)
(* natural number D, give nearly the same weighted sums of logarithms over   *)
(* the primes of [x,y], y <= 2 x: for weights g with |g| <= W, m times the   *)
(* sum of a(q) g(q) log q and the sum of b(q) g(q) log q differ by at most   *)
(* 2 r W log D. The difference is at most r W log(2 x) times the sum of the  *)
(* v_q(D), log(2 x) <= 2 log x, and the sum of the v_q(D) over the primes    *)
(* q >= x, times log x, is at most log D (LPI_LOG_INDEX_SUM).                *)
(* ------------------------------------------------------------------------- *)

let PIS_INDEX_SUM = prove
 (`!D m r a b g W x y.
        ~(D = 0) /\ &2 <= x /\ y <= &2 * x /\ &0 <= r /\
        (!q. abs(g q) <= W) /\
        (!q. prime q /\ x <= &q /\ &q <= y
             ==> abs(m * a q - b q) <= r * &(index q D))
        ==> abs(m * sum {q | prime q /\ x <= &q /\ &q <= y}
                        (\q. a q * g q * log(&q)) -
                sum {q | prime q /\ x <= &q /\ &q <= y}
                    (\q. b q * g q * log(&q)))
            <= &2 * r * W * log(&D)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {q | prime q /\ x <= &q /\ &q <= y}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{q | prime q /\ &q <= y}` THEN
    REWRITE_TAC[FINITE_PRIMES_LE_REAL] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= W` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs((g:num->real) 0)` THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN ASM_SIMP_TAC[GSYM SUM_SUB] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {q | prime q /\ x <= &q /\ &q <= y}
        (\q. (r * &(index q D)) * W * log(&2 * x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_ABS_LE THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    REWRITE_TAC[REAL_ARITH
     `m * a * g * l - b * g * l = (m * a - b) * g * l`] THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_ABS_POS] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
    MP_TAC(SPECL [`&q:real`; `&2 * x`] LOG_MONO_LE_IMP) THEN
    MP_TAC(SPEC `&q:real` LOG_POS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SUM_RMUL; SUM_LMUL] THEN
  MP_TAC(SPECL [`D:num`; `x:real`; `y:real`] LPI_LOG_INDEX_SUM) THEN
  ASM_SIMP_TAC[REAL_ARITH `&2 <= x ==> &1 <= x`] THEN
  SUBGOAL_THEN
   `&0 <= sum {q | prime q /\ x <= &q /\ &q <= y} (\q. &(index q D))`
  MP_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  SPEC_TAC(`sum {q | prime q /\ x <= &q /\ &q <= y} (\q. &(index q D))`,
           `v:real`) THEN
  GEN_TAC THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`r * W:real`; `v * log(&2 * x)`; `&2 * log(&D)`]
    REAL_LE_LMUL) THEN
  MP_TAC(ISPECL [`v:real`; `log(&2 * x)`; `&2 * log x`] REAL_LE_LMUL) THEN
  MP_TAC(ISPECL [`r:real`; `W:real`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`&2`; `x:real`] LOG_MONO_LE_IMP) THEN
  MP_TAC(SPECL [`&2`; `x:real`] LOG_MUL) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A Galois extension l of k: the prime ideals of degree one of k that split *)
(* completely in l, in a window with a smooth weight. The sum over them,     *)
(* times [l:k], against the sum over the prime ideals of degree one of l     *)
(* (PRIME_IDEALS_SHORT_SMOOTH for l): both are sums over the prime numbers q *)
(* of the window (PIS_WINDOW_SUM), and the numbers [l:k] s(q) and c_l(q) of  *)
(* RMP_GALOIS_NORM_PRIME_CARD differ by at most v_q(d_l), so the sums differ *)
(* by at most 2 W log d_l (PIS_INDEX_SUM).                                   *)
(* ------------------------------------------------------------------------- *)

let PRIMES_SPLIT_SHORT_SMOOTH = prove
 (`?C. !(h:A->B) k l w w1 w2 W x eta.
        number_field l /\ galois_extension(k,l) h /\
        (!v. (w has_real_derivative w1 v) (atreal v)) /\
        (!v. (w1 has_real_derivative w2 v) (atreal v)) /\
        w2 real_continuous_on (:real) /\
        (!v. v <= &0 \/ &1 <= v ==> w v = &0) /\
        (!v. abs(w v) <= W) /\ (!v. abs(w2 v) <= W) /\
        &2 <= x /\ &0 < eta /\ eta <= &1
        ==> abs(&(extension_degree(k,l) h) *
                sum {p | prime_ideal (ring_of_integers k) p /\
                         ~(p = {ring_0 k}) /\
                         prime(ideal_norm (ring_of_integers k) p) /\
                         x <= &(ideal_norm (ring_of_integers k) p) /\
                         &(ideal_norm (ring_of_integers k) p)
                         <= x + eta * x /\
                         totally_split
                          (ring_of_integers k,ring_of_integers l) h p}
                    (\p. w((&(ideal_norm (ring_of_integers k) p) - x) /
                           (eta * x)) *
                         log(&(ideal_norm (ring_of_integers k) p))) -
                eta * x * real_integral (real_interval[&0,&1]) w)
            <= C * W * sqrt x *
               (log(abs(real_of_int(number_field_discriminant l))) +
                &(extension_degree (subfield_generated l {},l) I) *
                (&1 + log(inv eta)))`,
  X_CHOOSE_TAC `C:real` (INST_TYPE [`:B`,`:A`] PRIME_IDEALS_SHORT_SMOOTH) THEN
  EXISTS_TAC `abs C + &2` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    RMP_GALOIS_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`w:real->real`; `W:real`; `x:real`; `eta:real`]
    PIS_WINDOW_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `x:real`] PIT_LOG_DISCRIMINANT) THEN
  ASM_SIMP_TAC[REAL_ARITH `&2 <= x ==> &0 < x`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPEC `l:B ring` LPI_DISCRIMINANT_NUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`l:B ring`; `w:real->real`; `w1:real->real`; `w2:real->real`;
    `W:real`; `x:real`; `eta:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `\P:B->bool. T`;
    `\q. w((&q - x) / (eta * x)) * log(&q)`; `x:real`; `x + eta * x`]
   PIS_WINDOW_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\p. totally_split (ring_of_integers k,ring_of_integers l) (h:A->B) p`;
    `\q. w((&q - x) / (eta * x)) * log(&q)`; `x:real`; `x + eta * x`]
   PIS_WINDOW_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`num_of_int(abs(number_field_discriminant (l:B ring)))`;
    `&(extension_degree(k,l) (h:A->B))`; `&1`;
    `\q. &(CARD {p | prime_ideal (ring_of_integers k) p /\
                     ~(p = {ring_0 (k:A ring)}) /\
                     ideal_norm (ring_of_integers k) p = q /\
                     totally_split (ring_of_integers k,ring_of_integers l)
                                   (h:A->B) p})`;
    `\q. &(CARD {P | prime_ideal (ring_of_integers l) P /\
                     ~(P = {ring_0 (l:B ring)}) /\
                     ideal_norm (ring_of_integers l) P = q})`;
    `\q. (w:real->real)((&q - x) / (eta * x))`; `W:real`; `x:real`;
    `x + eta * x`] PIS_INDEX_SUM) THEN
  ASM_REWRITE_TAC[REAL_POS; REAL_MUL_LID] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH
     `a <= b /\ b <= a + i ==> abs(a - b) <= i`) THEN
    MATCH_MP_TAC RMP_GALOIS_NORM_PRIME_CARD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun thi -> FIRST_X_ASSUM(fun thl ->
    MP_TAC(MATCH_MP (MATCH_MP PIS_SMOOTH_ADD_INDEX thl) thi))) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A sum over a finite set, split by a property P of its elements            *)
(* (PIS_SUM_SPLIT). Then, for a Galois extension l of k and a weight w       *)
(* between 0 and 1 that vanishes outside (0,1): [l:k] times the sum of       *)
(* w((N p - x) / y) log(N p) over the prime ideals p of degree one of k with *)
(* norm in [x, x + y] that split completely in l is at most [l:k] log(2 x)   *)
(* times the number of those whose norm lies in the open interval and does   *)
(* not divide d_l, plus 2 [l:Q] log d_l (PIS_SPLIT_BUMP_SUM). The p whose    *)
(* norm does not divide d_l are counted by PIS_BUMP_SUM_LE. For the others   *)
(* the sum is a sum over the prime numbers q of the window (PIS_WINDOW_SUM); *)
(* the number b(q) of the p of norm q with q dividing d_l that split         *)
(* completely is 0 if q does not divide d_l and at most [k:Q] if it does     *)
(* (RMP_NORM_PRIME_CARD_LE), and then v_q(d_l) >= 1: so                      *)
(* [l:k] b(q) <= [l:Q] v_q(d_l) (the degrees multiply:                       *)
(* NUMBER_FIELD_TOWER_LAW), and PIS_INDEX_SUM bounds [l:k] times the sum by  *)
(* 2 [l:Q] log d_l.                                                          *)
(* ------------------------------------------------------------------------- *)

let PIS_SUM_SPLIT = prove
 (`!P s (f:X->real).
        FINITE s
        ==> sum s f =
            sum {x | x IN s /\ P x} f + sum {x | x IN s /\ ~P x} f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:X->bool`; `P:X->bool`; `f:X->real`; `f:X->real`]
    SUM_CASES) THEN
  ASM_REWRITE_TAC[COND_ID; ETA_AX]);;

let PIS_SPLIT_BUMP_SUM = prove
 (`!(h:A->B) k l w x y.
        number_field l /\ galois_extension(k,l) h /\
        (!v. v <= &0 \/ &1 <= v ==> w v = &0) /\
        (!v. &0 <= w v /\ w v <= &1) /\
        &2 <= x /\ &0 < y /\ y <= x
        ==> &(extension_degree(k,l) h) *
            sum {p | prime_ideal (ring_of_integers k) p /\
                     ~(p = {ring_0 k}) /\
                     prime(ideal_norm (ring_of_integers k) p) /\
                     x <= &(ideal_norm (ring_of_integers k) p) /\
                     &(ideal_norm (ring_of_integers k) p) <= x + y /\
                     totally_split
                      (ring_of_integers k,ring_of_integers l) h p}
                (\p. w((&(ideal_norm (ring_of_integers k) p) - x) / y) *
                     log(&(ideal_norm (ring_of_integers k) p)))
            <= log(&2 * x) *
               &(extension_degree(k,l) h) *
               &(CARD {p | prime_ideal (ring_of_integers k) p /\
                           ~(p = {ring_0 k}) /\
                           prime(ideal_norm (ring_of_integers k) p) /\
                           x < &(ideal_norm (ring_of_integers k) p) /\
                           &(ideal_norm (ring_of_integers k) p) < x + y /\
                           ~((&(ideal_norm (ring_of_integers k) p):int)
                             divides number_field_discriminant l) /\
                           totally_split
                            (ring_of_integers k,ring_of_integers l) h p}) +
               &2 * &(extension_degree (subfield_generated l {},l) I) *
               log(abs(real_of_int(number_field_discriminant l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    RMP_GALOIS_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `l:B ring` LPI_DISCRIMINANT_NUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!v. abs((w:real->real) v) <= &1` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC(REAL_ARITH
     `&0 <= a /\ a <= &1 ==> abs a <= &1`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\p. totally_split (ring_of_integers k,ring_of_integers l) (h:A->B) p`;
    `\q:num. &0`; `x:real`; `x + y`] PIS_WINDOW_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
   (ISPEC `\p. (&(ideal_norm (ring_of_integers (k:A ring)) p):int) divides
               number_field_discriminant (l:B ring)` PIS_SUM_SPLIT) o
   rand o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `m * b <= e /\ m * g <= m * (l * c)
    ==> m * (b + g) <= l * m * c + e`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `\p. totally_split (ring_of_integers k,ring_of_integers l)
                         (h:A->B) p /\
           (&(ideal_norm (ring_of_integers (k:A ring)) p):int) divides
           number_field_discriminant (l:B ring)`;
      `\q. w((&q - x) / y) * log(&q)`; `x:real`; `x + y`]
     PIS_WINDOW_SUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`num_of_int(abs(number_field_discriminant (l:B ring)))`;
      `&(extension_degree(k,l) (h:A->B))`;
      `&(extension_degree (subfield_generated (l:B ring) {},l) I)`;
      `\q. &(CARD {P | prime_ideal (ring_of_integers k) P /\
                       ~(P = {ring_0 (k:A ring)}) /\
                       ideal_norm (ring_of_integers k) P = q /\
                       totally_split (ring_of_integers k,ring_of_integers l)
                                     (h:A->B) P /\
                       (&(ideal_norm (ring_of_integers k) P):int) divides
                       number_field_discriminant (l:B ring)})`;
      `\q:num. &0`;
      `\q. (w:real->real)((&q - x) / y)`; `&1`; `x:real`; `x + y`]
     PIS_INDEX_SUM) THEN
    ASM_REWRITE_TAC[REAL_POS; REAL_MUL_LZERO; SUM_0; REAL_SUB_RZERO;
                    REAL_MUL_LID] THEN
    ANTS_TAC THENL
     [ALL_TAC;
      DISCH_THEN(ACCEPT_TAC o MATCH_MP
       (REAL_ARITH `abs s <= e ==> s <= e`))] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM; REAL_OF_NUM_MUL;
                REAL_OF_NUM_LE] THEN
    ASM_CASES_TAC
     `q divides num_of_int(abs(number_field_discriminant (l:B ring)))`
    THENL
     [ALL_TAC;
      MATCH_MP_TAC(MESON[MULT_CLAUSES; LE_0]
       `c = 0 ==> m * c <= e`) THEN
      MATCH_MP_TAC(MESON[CARD_CLAUSES]
       `s = {} ==> CARD(s:(A->bool)->bool) = 0`) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      ASM_MESON_TAC[]] THEN
    TRANS_TAC LE_TRANS
     `extension_degree(k,l) (h:A->B) *
      extension_degree (subfield_generated (k:A ring) {},k) I` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
      TRANS_TAC LE_TRANS
       `CARD {P | prime_ideal (ring_of_integers k) P /\
                  ~(P = {ring_0 (k:A ring)}) /\
                  ideal_norm (ring_of_integers k) P = q}` THEN
      ASM_SIMP_TAC[RMP_NORM_PRIME_CARD_LE] THEN
      MATCH_MP_TAC CARD_SUBSET THEN
      ASM_SIMP_TAC[RMP_NORM_PRIME_CARD_LE] THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      NUMBER_FIELD_TOWER_LAW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `1 <= index q (num_of_int(abs(number_field_discriminant (l:B ring))))`
    ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; INDEX_EQ_0] THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PRIME_1];
      ALL_TAC] THEN
    TRANS_TAC LE_TRANS
     `(extension_degree (subfield_generated (k:A ring) {},k) I *
       extension_degree(k,l) (h:A->B)) * 1` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[MULT_CLAUSES] THEN MATCH_MP_TAC EQ_IMP_LE THEN
      MATCH_ACCEPT_TAC MULT_SYM;
      ASM_REWRITE_TAC[LE_MULT_LCANCEL]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PIS_BUMP_SUM_LE o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN ANTS_TAC THENL
   [SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> s <= a ==> s <= b`) THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* The count of the prime ideals of degree one of k with norm in (x, x + y)  *)
(* that split completely in a Galois extension l and whose norm does not     *)
(* divide the discriminant of l: PRIMES_SPLIT_SHORT_SMOOTH for the weight of *)
(* PIS_BUMP, PIS_SPLIT_BUMP_SUM and PIS_INTERVAL_COUNT.                      *)
(* ------------------------------------------------------------------------- *)

let PRIMES_SPLIT_SHORT_INTERVAL = prove
 (`?c. &0 < c /\
       !(h:A->B) k l x y.
          number_field l /\ galois_extension(k,l) h /\
          &2 <= x /\ &0 < y /\ y <= x /\
          c * sqrt x *
          (log(&2 * abs(real_of_int(number_field_discriminant l))) +
           &(extension_degree (subfield_generated l {},l) I) *
           log(&3 * x / y)) <= y
          ==> y / log(&2 * x)
              <= c * &(extension_degree(k,l) h) *
                 &(CARD {p | prime_ideal (ring_of_integers k) p /\
                             ~(p = {ring_0 k}) /\
                             prime(ideal_norm (ring_of_integers k) p) /\
                             x < &(ideal_norm (ring_of_integers k) p) /\
                             &(ideal_norm (ring_of_integers k) p) < x + y /\
                             ~((&(ideal_norm (ring_of_integers k) p):int)
                               divides number_field_discriminant l) /\
                             totally_split
                              (ring_of_integers k,ring_of_integers l)
                              h p})`,
  X_CHOOSE_TAC `C:real` PRIMES_SPLIT_SHORT_SMOOTH THEN
  X_CHOOSE_THEN `w:real->real` (X_CHOOSE_THEN `w1:real->real`
   (X_CHOOSE_THEN `w2:real->real` STRIP_ASSUME_TAC)) PIS_BUMP THEN
  EXISTS_TAC `&100 * (abs C + &1)` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`w:real->real`; `x:real`; `y:real`]
    PIS_INTERVAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `l:B ring` DZG_DISCRIMINANT_GE_1) THEN
  MP_TAC(ISPECL [`l:B ring`; `x:real`] PIT_LOG_DISCRIMINANT) THEN
  ASM_SIMP_TAC[REAL_ARITH `&2 <= x ==> &0 < x`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`h:A->B`; `k:A ring`; `l:B ring`; `w:real->real`; `w1:real->real`;
    `w2:real->real`; `&24`; `x:real`; `y / x`]) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  DISCH_THEN(MP_TAC o MATCH_MP PIS_INTERVAL_COUNT) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC PIS_SPLIT_BUMP_SUM THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The prime numbers that split completely in a field k that is Galois over  *)
(* Q, in a window with a smooth weight and in an interval. The number of the *)
(* prime ideals of norm p is [k:Q] if p splits completely, and at most       *)
(* v_p(d_k) if not (LPI_GALOIS_NORM_PRIME_CARD of                            *)
(* Extras/least_prime_ideal.ml): so [k:Q] times the sum over the primes that *)
(* split completely differs from the sum over the prime ideals of degree one *)
(* (PRIME_IDEALS_SHORT_SMOOTH, PIS_WINDOW_SUM) by at most 2 W log d_k        *)
(* (PIS_INDEX_SUM). The count in an interval follows as for the prime        *)
(* ideals.                                                                   *)
(* ------------------------------------------------------------------------- *)

let SPLIT_PRIMES_SHORT_SMOOTH = prove
 (`?C. !(k:A ring) w w1 w2 W x eta.
        number_field k /\ galois_extension (subfield_generated k {},k) I /\
        (!v. (w has_real_derivative w1 v) (atreal v)) /\
        (!v. (w1 has_real_derivative w2 v) (atreal v)) /\
        w2 real_continuous_on (:real) /\
        (!v. v <= &0 \/ &1 <= v ==> w v = &0) /\
        (!v. abs(w v) <= W) /\ (!v. abs(w2 v) <= W) /\
        &2 <= x /\ &0 < eta /\ eta <= &1
        ==> abs(&(extension_degree (subfield_generated k {},k) I) *
                sum {p | prime p /\ x <= &p /\ &p <= x + eta * x /\
                         totally_split (integer_ring,ring_of_integers k)
                                       (ring_of_int k)
                                       (ideal_generated integer_ring {&p})}
                    (\p. w((&p - x) / (eta * x)) * log(&p)) -
                eta * x * real_integral (real_interval[&0,&1]) w)
            <= C * W * sqrt x *
               (log(abs(real_of_int(number_field_discriminant k))) +
                &(extension_degree (subfield_generated k {},k) I) *
                (&1 + log(inv eta)))`,
  X_CHOOSE_TAC `C:real` PRIME_IDEALS_SHORT_SMOOTH THEN
  EXISTS_TAC `abs C + &2` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`w:real->real`; `W:real`; `x:real`; `eta:real`]
    PIS_WINDOW_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `x:real`] PIT_LOG_DISCRIMINANT) THEN
  ASM_SIMP_TAC[REAL_ARITH `&2 <= x ==> &0 < x`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPEC `k:A ring` LPI_DISCRIMINANT_NUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`k:A ring`; `w:real->real`; `w1:real->real`; `w2:real->real`;
    `W:real`; `x:real`; `eta:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `\P:A->bool. T`;
    `\q. w((&q - x) / (eta * x)) * log(&q)`; `x:real`; `x + eta * x`]
   PIS_WINDOW_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`num_of_int(abs(number_field_discriminant (k:A ring)))`;
    `&(extension_degree (subfield_generated (k:A ring) {},k) I)`; `&1`;
    `\q. if totally_split (integer_ring,ring_of_integers (k:A ring))
                          (ring_of_int k)
                          (ideal_generated integer_ring {&q})
         then &1 else &0`;
    `\q. &(CARD {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 (k:A ring)}) /\
                     ideal_norm (ring_of_integers k) P = q})`;
    `\q. (w:real->real)((&q - x) / (eta * x))`; `W:real`; `x:real`;
    `x + eta * x`] PIS_INDEX_SUM) THEN
  ASM_REWRITE_TAC[REAL_POS; REAL_MUL_LID] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`] LPI_GALOIS_NORM_PRIME_CARD) THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
    REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum {q | prime q /\ x <= &q /\ &q <= x + eta * x}
        (\q. (if totally_split (integer_ring,ring_of_integers (k:A ring))
                               (ring_of_int k)
                               (ideal_generated integer_ring {&q})
              then &1 else &0) *
             w((&q - x) / (eta * x)) * log(&q)) =
    sum {p | prime p /\ x <= &p /\ &p <= x + eta * x /\
             totally_split (integer_ring,ring_of_integers (k:A ring))
                           (ring_of_int k)
                           (ideal_generated integer_ring {&p})}
        (\p. w((&p - x) / (eta * x)) * log(&p))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `sum {q | prime q /\ x <= &q /\ &q <= x + eta * x}
          (\q. if totally_split (integer_ring,ring_of_integers (k:A ring))
                                (ring_of_int k)
                                (ideal_generated integer_ring {&q})
               then w((&q - x) / (eta * x)) * log(&q) else &0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN
      REWRITE_TAC[REAL_MUL_LID; REAL_MUL_LZERO];
      REWRITE_TAC[GSYM SUM_RESTRICT_SET; IN_ELIM_THM; GSYM CONJ_ASSOC]];
    ALL_TAC] THEN
  DISCH_THEN(fun thi -> FIRST_X_ASSUM(fun thl ->
    MP_TAC(MATCH_MP (MATCH_MP PIS_SMOOTH_ADD_INDEX thl) thi))) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let SPLIT_PRIMES_SHORT_INTERVAL = prove
 (`?c. &0 < c /\
       !(k:A ring) x h.
          number_field k /\ galois_extension (subfield_generated k {},k) I /\
          &2 <= x /\ &0 < h /\ h <= x /\
          c * sqrt x *
          (log(&2 * abs(real_of_int(number_field_discriminant k))) +
           &(extension_degree (subfield_generated k {},k) I) *
           log(&3 * x / h)) <= h
          ==> h / log(&2 * x)
              <= c * &(extension_degree (subfield_generated k {},k) I) *
                 &(CARD {p | prime p /\ x < &p /\ &p < x + h /\
                             totally_split
                              (integer_ring,ring_of_integers k)
                              (ring_of_int k)
                              (ideal_generated integer_ring {&p})})`,
  X_CHOOSE_TAC `C:real` SPLIT_PRIMES_SHORT_SMOOTH THEN
  X_CHOOSE_THEN `w:real->real` (X_CHOOSE_THEN `w1:real->real`
   (X_CHOOSE_THEN `w2:real->real` STRIP_ASSUME_TAC)) PIS_BUMP THEN
  EXISTS_TAC `&100 * (abs C + &1)` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`w:real->real`; `x:real`; `h:real`]
    PIS_INTERVAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` DZG_DISCRIMINANT_GE_1) THEN
  MP_TAC(SPECL [`k:A ring`; `x:real`] PIT_LOG_DISCRIMINANT) THEN
  ASM_SIMP_TAC[REAL_ARITH `&2 <= x ==> &0 < x`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`k:A ring`; `w:real->real`; `w1:real->real`; `w2:real->real`; `&24`;
    `x:real`; `h / x`]) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  DISCH_THEN(MP_TAC o MATCH_MP PIS_INTERVAL_COUNT) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `n * s <= n * (l * c) /\ &0 <= b ==> n * s <= l * n * c + b`) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
  MP_TAC(ISPECL
   [`\p:num. p`; `w:real->real`;
    `{p | prime p /\ x <= &p /\ &p <= x + h /\
          totally_split (integer_ring,ring_of_integers (k:A ring))
                        (ring_of_int k)
                        (ideal_generated integer_ring {&p})}`;
    `x:real`; `h:real`] PIS_BUMP_SUM_LE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [SIMP_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{p | prime p /\ &p <= x + h}` THEN
    REWRITE_TAC[FINITE_PRIMES_LE_REAL] THEN SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> s <= a ==> s <= b`) THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[REAL_LT_IMP_LE]);;

prioritize_real();;
prioritize_num();;
