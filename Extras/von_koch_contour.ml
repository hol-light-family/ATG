(* ========================================================================= *)
(* Von Koch's theorem for psi: by the Riemann hypothesis,                    *)
(* psi(x) = x + O(sqrt(x) log^2 x). It is the case of the zeta function of   *)
(* a theorem on an entire function of polynomial growth whose zeros in the   *)
(* half-plane Re s > 0 lie on the critical line.                             *)
(*                                                                           *)
(*   VON_KOCH_PSI                                                            *)
(*     |- ?C. !x. &2 <= x                                                    *)
(*                ==> abs(sum {n | 1 <= n /\ &n <= x} mangoldt - x)          *)
(*                    <= C * sqrt x * log x pow 2                            *)
(*                                                                           *)
(* The sum is Chebyshev's function psi(x), the sum of the von Mangoldt       *)
(* function (mangoldt, Examples/mangoldt.ml) over the n <= x. H. von Koch    *)
(* proved the estimate in 1901 as a consequence of the Riemann hypothesis    *)
(* ("Sur la distribution des nombres premiers", Acta Math. 24). Here the     *)
(* hypothesis is the theorem RH_MAIN_RIEMANN_HYPOTHESIS of                   *)
(* RH/riemann_hypothesis.ml, and the statement has no hypothesis.            *)
(*                                                                           *)
(* The proof uses of Z(s) = (s - 1) zeta(s) only that it is an entire        *)
(* function with |Z(s)| <= 12 (|s| + 1)^2 in the half-plane Re s >= 1/10     *)
(* and |Z(2 + i t)| >= 1/4, that its zeros in Re s > 0 have the real part    *)
(* 1/2, and that 1/(s - 1) - Z'/Z(s) is the Dirichlet series of the von      *)
(* Mangoldt function in Re s > 1. It is made for every function with such    *)
(* properties:                                                               *)
(*                                                                           *)
(*   VON_KOCH_GENERAL_SHARP                                                  *)
(*     |- ?C. !f a e m K.                                                    *)
(*          f holomorphic_on (:complex) /\ &1 <= K /\                        *)
(*          (!s. &1 / &10 <= Re s                                            *)
(*               ==> norm(f s) <= K * (norm s + &1) pow m) /\                *)
(*          (!t. &1 / &4 <= norm(f(Cx(&2) + ii * Cx t))) /\                  *)
(*          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\            *)
(*          abs e <= &1 /\                                                   *)
(*          (!n. 1 <= n ==> norm(a n) <= (&m + &1) * mangoldt n) /\          *)
(*          (!s. &1 < Re s                                                   *)
(*               ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =    *)
(*                   dseries a s)                                            *)
(*          ==> !x. &2 <= x                                                  *)
(*                  ==> norm(vsum {n | 1 <= n /\ &n <= x} a - Cx(e * x))     *)
(*                      <= C * sqrt x * log x *                              *)
(*                         (log K + (&m + &1) * log x)                       *)
(*                                                                           *)
(* The first four hypotheses say that f is admissible with the exponent m    *)
(* and the constant K (they are vk_admissible m K f of                       *)
(* Extras/von_koch_zeta.ml, written out). The sequence a has                 *)
(* |a(n)| <= (m + 1) Lambda(n), and its Dirichlet series (dseries,           *)
(* Sieve/dseries.ml) is e/(s - 1) - f'/f(s) in Re s > 1, where e is a real   *)
(* number with |e| <= 1, the residue of the series at 1. Then the sum of     *)
(* the a(n) over the n <= x is                                               *)
(* e x + O(sqrt(x) log x (log K + (m + 1) log x)), and the constant C does   *)
(* not depend on f, a, e, m or K. The error term is linear in log K and in   *)
(* m. This is the form that the zeta function of a number field asks for,    *)
(* where log K has the size of the logarithm of the discriminant and m that  *)
(* of the degree, and the coefficients are at most the degree times          *)
(* Lambda(n). As log x (log K + (m + 1) log x) <= ((m + 1) log(K x))^2, a    *)
(* sequence a with |a(n)| <= Lambda(n) has the weaker estimate               *)
(*                                                                           *)
(*   VON_KOCH_GENERAL                                                        *)
(*     |- ?C. !f a e m K.                                                    *)
(*          f holomorphic_on (:complex) /\ &1 <= K /\                        *)
(*          (!s. &1 / &10 <= Re s                                            *)
(*               ==> norm(f s) <= K * (norm s + &1) pow m) /\                *)
(*          (!t. &1 / &4 <= norm(f(Cx(&2) + ii * Cx t))) /\                  *)
(*          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\            *)
(*          abs e <= &1 /\                                                   *)
(*          (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\                      *)
(*          (!s. &1 < Re s                                                   *)
(*               ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =    *)
(*                   dseries a s)                                            *)
(*          ==> !x. &2 <= x                                                  *)
(*                  ==> norm(vsum {n | 1 <= n /\ &n <= x} a - Cx(e * x))     *)
(*                      <= C * sqrt x * ((&m + &1) * log(K * x)) pow 2       *)
(*                                                                           *)
(* VON_KOCH_PSI is the case f = Z, a = Lambda, e = 1, m = 2, K = 12 of it.   *)
(*                                                                           *)
(* They come from an explicit formula, truncated at a height Th, here in     *)
(* the form of an inequality, for any kernel k that is holomorphic in        *)
(* Re s > 0 (the notation is explained below; B bounds f'/f and X bounds k   *)
(* on the upper and the lower side of a rectangle that has no zero of f on   *)
(* these sides):                                                             *)
(*                                                                           *)
(*   VK_LD_EXPLICIT                                                          *)
(*     |- !m K f e k Th B X.                                                 *)
(*          vk_admissible m K f /\                                           *)
(*          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\            *)
(*          k holomorphic_on {s | Re s > &0} /\ abs e <= &1 /\ &2 <= Th /\   *)
(*          (!u. &9 / &20 <= u /\ u <= &2                                    *)
(*               ==> ~(f(Cx u + ii * Cx Th) = Cx(&0)) /\                     *)
(*                   ~(f(Cx u - ii * Cx Th) = Cx(&0)) /\                     *)
(*                   norm(complex_derivative f (Cx u + ii * Cx Th) /         *)
(*                        f(Cx u + ii * Cx Th)) <= B /\                      *)
(*                   norm(complex_derivative f (Cx u - ii * Cx Th) /         *)
(*                        f(Cx u - ii * Cx Th)) <= B /\                      *)
(*                   norm(k(Cx u + ii * Cx Th)) <= X /\                      *)
(*                   norm(k(Cx u - ii * Cx Th)) <= X)                        *)
(*          ==> norm(path_integral                                           *)
(*                     (linepath(Cx(&2) + ii * Cx(--Th),                     *)
(*                               Cx(&2) + ii * Cx Th))                       *)
(*                     (\s. (Cx e / (s - Cx(&1)) -                           *)
(*                           complex_derivative f s / f s) * k s) -          *)
(*                   Cx(&2) * Cx pi * ii *                                   *)
(*                   (Cx e * k(Cx(&1)) -                                     *)
(*                    vsum {z | f z = Cx(&0) /\ &0 < Re z /\                 *)
(*                              abs(Im z) < Th}                              *)
(*                         (\z. Cx(&(vk_order f z)) * k z)))                 *)
(*              <= &4 * (B + &1) * X +                                       *)
(*                 norm(path_integral                                        *)
(*                       (linepath(Cx(&9 / &20) + ii * Cx Th,                *)
(*                                 Cx(&9 / &20) + ii * Cx(--Th)))            *)
(*                       (\s. (Cx e / (s - Cx(&1)) -                         *)
(*                             complex_derivative f s / f s) * k s))         *)
(*                                                                           *)
(* The integral over the right side of the rectangle is 2 pi i times the     *)
(* sum of the residues, e k(1) at the point 1 and -m(rho) k(rho) at the      *)
(* zeros rho, up to the integrals over the other three sides. A formula of   *)
(* Perron then evaluates the integral over the right side. For the kernel    *)
(* of this file, vk_kernel x, it gives the sum of the a(n) against the       *)
(* weight that is 1 up to x and falls linearly to 0 at x + 1. If             *)
(* |a(n)| <= A Lambda(n) with a number A >= 0, the formula becomes           *)
(*                                                                           *)
(*   VK_LD_EXPLICIT_SUM                                                      *)
(*     |- !m K f a e A x Th B.                                               *)
(*          vk_admissible m K f /\                                           *)
(*          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\            *)
(*          abs e <= &1 /\ &0 <= A /\                                        *)
(*          (!n. 1 <= n ==> norm(a n) <= A * mangoldt n) /\                  *)
(*          (!s. &1 < Re s                                                   *)
(*               ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =    *)
(*                   dseries a s) /\                                         *)
(*          &1 <= x /\ &6 <= Th /\                                           *)
(*          (!u. &9 / &20 <= u /\ u <= &2                                    *)
(*               ==> ~(f(Cx u + ii * Cx Th) = Cx(&0)) /\                     *)
(*                   ~(f(Cx u - ii * Cx Th) = Cx(&0)) /\                     *)
(*                   norm(complex_derivative f (Cx u + ii * Cx Th) /         *)
(*                        f(Cx u + ii * Cx Th)) <= B /\                      *)
(*                   norm(complex_derivative f (Cx u - ii * Cx Th) /         *)
(*                        f(Cx u - ii * Cx Th)) <= B)                        *)
(*          ==> norm(vsum {n | 1 <= n /\ &n <= x} a - Cx(e * x))             *)
(*              <= &768 * A * (x + &1) pow 3 / Th +                          *)
(*                 &8 * (B + &1) * (x + &1) pow 3 / Th pow 2 +               *)
(*                 norm(path_integral                                        *)
(*                       (linepath(Cx(&9 / &20) + ii * Cx Th,                *)
(*                                 Cx(&9 / &20) + ii * Cx(--Th)))            *)
(*                       (\s. (Cx e / (s - Cx(&1)) -                         *)
(*                             complex_derivative f s / f s) *               *)
(*                            vk_kernel x s)) +                              *)
(*                 sum {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th}     *)
(*                     (\z. &(vk_order f z) * norm(vk_kernel x z)) +         *)
(*                 A * log(x + &1) + &1 / &2                                 *)
(*                                                                           *)
(* VK_LD_EXPLICIT_ZEROS is the same formula with the sum over the zeros      *)
(* kept, and with the sum of the a(n) against the weight written as          *)
(* P(x + 1) - P(x), where P(y) is the sum of a(n) (y - n) over the n <= y.   *)
(* For the zeta function they are the next two theorems, where A = 1 and,    *)
(* in the first, the kernel at a zero rho is at most sqrt(x + 1) / |rho|.    *)
(* There a hypothesis on the upper side of the rectangle is enough, as Z     *)
(* commutes with complex conjugation, and the integrand is the constant      *)
(* vk_integrand x:                                                           *)
(*                                                                           *)
(*   VK_EXPLICIT                                                             *)
(*     |- !x Th B.                                                           *)
(*          &1 <= x /\ &6 <= Th /\                                           *)
(*          (!u. &9 / &20 <= u /\ u <= &2                                    *)
(*               ==> ~(rh_zeta_continuation(Cx u + ii * Cx Th) = Cx(&0)) /\  *)
(*                   norm(rh_primes_zeta_xi_ld(Cx u + ii * Cx Th)) <= B)     *)
(*          ==> abs(sum {n | 1 <= n /\ &n <= x} mangoldt - x)                *)
(*              <= &768 * (x + &1) pow 3 / Th +                              *)
(*                 &8 * (B + &1) * (x + &1) pow 3 / Th pow 2 +               *)
(*                 norm(path_integral                                        *)
(*                       (linepath(Cx(&9 / &20) + ii * Cx Th,                *)
(*                                 Cx(&9 / &20) + ii * Cx(--Th)))            *)
(*                       (vk_integrand x)) +                                 *)
(*                 sqrt(x + &1) *                                            *)
(*                 sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\  *)
(*                          abs(Im z) < Th}                                  *)
(*                     (\z. &(rh_primes_zeta_order z) / norm z) +            *)
(*                 log(x + &1) + &1 / &2                                     *)
(*                                                                           *)
(*   VK_EXPLICIT_ZEROS                                                       *)
(*     |- !x Th B.                                                           *)
(*          &1 <= x /\ &6 <= Th /\                                           *)
(*          (!u. &9 / &20 <= u /\ u <= &2                                    *)
(*               ==> ~(rh_zeta_continuation(Cx u + ii * Cx Th) = Cx(&0)) /\  *)
(*                   norm(rh_primes_zeta_xi_ld(Cx u + ii * Cx Th)) <= B)     *)
(*          ==> norm((vsum {n | 1 <= n /\ &n <= x + &1}                      *)
(*                         (\n. Cx(mangoldt n) * Cx((x + &1) - &n)) -        *)
(*                    vsum {n | 1 <= n /\ &n <= x}                           *)
(*                         (\n. Cx(mangoldt n) * Cx(x - &n))) -              *)
(*                   Cx(x + &1 / &2) +                                       *)
(*                   vsum {z | rh_zeta_continuation z = Cx(&0) /\            *)
(*                             &0 < Re z /\ abs(Im z) < Th}                  *)
(*                        (\z. Cx(&(rh_primes_zeta_order z)) *               *)
(*                             vk_kernel x z))                               *)
(*              <= &768 * (x + &1) pow 3 / Th +                              *)
(*                 &8 * (B + &1) * (x + &1) pow 3 / Th pow 2 +               *)
(*                 norm(path_integral                                        *)
(*                       (linepath(Cx(&9 / &20) + ii * Cx Th,                *)
(*                                 Cx(&9 / &20) + ii * Cx(--Th)))            *)
(*                       (vk_integrand x))                                   *)
(*                                                                           *)
(* Two theorems on the weight hold for any sequence a. The first is the      *)
(* right side of the rectangle, Perron's formula for the weight, for the     *)
(* Dirichlet series of a sequence a with |a(n)| <= A (1 + log n)^k for       *)
(* which the sums of |a(n)| / n^2 are at most B:                             *)
(*                                                                           *)
(*   VK_RIGHT_EDGE_SERIES                                                    *)
(*     |- !a A k B.                                                          *)
(*          (!n. 1 <= n ==> norm(a n) <= A * (&1 + log(&n)) pow k) /\        *)
(*          (!N. sum(1..N) (\n. norm(a n) * &n rpow (-- &2)) <= B)           *)
(*          ==> !x Th. &1 <= x /\ &6 <= Th                                   *)
(*                     ==> norm(path_integral                                *)
(*                                (linepath(Cx(&2) + ii * Cx(--Th),          *)
(*                                          Cx(&2) + ii * Cx Th))            *)
(*                                (\s. dseries a s * vk_kernel x s) -        *)
(*                              Cx(&2) * Cx pi * ii *                        *)
(*                              (vsum {n | 1 <= n /\ &n <= x + &1}           *)
(*                                    (\n. a n * Cx((x + &1) - &n)) -        *)
(*                               vsum {n | 1 <= n /\ &n <= x}                *)
(*                                    (\n. a n * Cx(x - &n))))               *)
(*                         <= &64 * B * (x + &1) pow 3 / Th                  *)
(*                                                                           *)
(* For a sequence a with |a(n)| <= A Lambda(n), A >= 0, where k = 1 and      *)
(* B = 12 A, whose Dirichlet series is e/(s - 1) - f'/f(s) in Re s > 1,      *)
(* this is VK_LD_RIGHT_EDGE, with (e/(s - 1) - f'/f(s)) vk_kernel x s for    *)
(* the integrand.                                                            *)
(*                                                                           *)
(* The second is the difference of the two sums of that formula, the sum of  *)
(* a against the weight: it is the sum of the a(n) over the n <= x and one   *)
(* term more, that of the least integer above x:                             *)
(*                                                                           *)
(*   VK_TRAPEZOID_SERIES                                                     *)
(*     |- !a x. &1 <= x                                                      *)
(*              ==> ?m. &m <= x /\ x < &m + &1 /\                            *)
(*                      vsum {n | 1 <= n /\ &n <= x + &1}                    *)
(*                           (\n. a n * Cx((x + &1) - &n)) -                 *)
(*                      vsum {n | 1 <= n /\ &n <= x}                         *)
(*                           (\n. a n * Cx(x - &n)) =                        *)
(*                      vsum {n | 1 <= n /\ &n <= x} a +                     *)
(*                      a(m + 1) * Cx(x - &m)                                *)
(*                                                                           *)
(* Three theorems count the zeros of an admissible f whose zeros in          *)
(* Re s > 0 have the real part 1/2, each with its order vk_order f z: the    *)
(* zeros up to a height N, the sum of the 1/|z| over them, and the sum of    *)
(* the 1/|z|^2 from a height N on, which does not depend on where it ends.   *)
(* All three are linear in log K and in m:                                   *)
(*                                                                           *)
(*   VK_LD_ZERO_COUNT                                                        *)
(*     |- ?C. !m K f.                                                        *)
(*          vk_admissible m K f /\                                           *)
(*          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)               *)
(*          ==> !N. sum {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < &N}    *)
(*                      (\z. &(vk_order f z))                                *)
(*                  <= C * &N * (log K + (&m + &1) * log(&N + &2))           *)
(*                                                                           *)
(*   VK_LD_ZERO_HEAD                                                         *)
(*     |- ?C. !m K f.                                                        *)
(*          vk_admissible m K f /\                                           *)
(*          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)               *)
(*          ==> !N. sum {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < &N}    *)
(*                      (\z. &(vk_order f z) / norm z)                       *)
(*                  <= C * (log K * log(&N + &2) +                           *)
(*                          (&m + &1) * log(&N + &2) pow 2)                  *)
(*                                                                           *)
(*   VK_LD_ZERO_TAIL                                                         *)
(*     |- ?C. !m K f.                                                        *)
(*          vk_admissible m K f /\                                           *)
(*          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)               *)
(*          ==> !N Th. 1 <= N /\ &N <= Th                                    *)
(*                     ==> sum {z | f z = Cx(&0) /\ &0 < Re z /\             *)
(*                                  &N <= abs(Im z) /\ abs(Im z) < Th}       *)
(*                             (\z. &(vk_order f z) / norm z pow 2)          *)
(*                         <= C * (log K + (&m + &1) * log(&N + &2)) / &N    *)
(*                                                                           *)
(* The general forms are used by Extras/von_koch_cesaro.ml (VK_LD_EXPLICIT   *)
(* with VK_PERRON, VK_LD_LEFT_CUT, VK_LD_LEFT_PIECE, VK_LD_ZERO_COUNT,       *)
(* VK_LD_ZERO_TAIL and other lemmas, for a kernel of quadratic decay, of     *)
(* which the kernel x^s / (s (s + 1)) of the weight 1 - n/x is a case), by   *)
(* Extras/grh_character_sums.ml (VON_KOCH_GENERAL, for                       *)
(* the L-function of a non-principal Dirichlet character modulo q, where     *)
(* e = 0, m = 2 and K = 11 q: the estimate is then uniform in q), by         *)
(* Extras/prime_ideal_theorem.ml (VON_KOCH_GENERAL_SHARP, for the Dedekind   *)
(* zeta function of a number field of degree n and discriminant d, where     *)
(* e = 1, m = n + 1 and log K <= log |d| + C n: the estimate is then         *)
(* uniform in the field), by Extras/mertens_function.ml                      *)
(* (VK_RIGHT_EDGE_SERIES and VK_TRAPEZOID_SERIES, for the Moebius function)  *)
(* and by Extras/prime_gaps_explicit.ml (VK_EXPLICIT_ZEROS, and              *)
(* VK_LD_ZERO_COUNT and VK_LD_ZERO_TAIL for the zeros of Z).                 *)
(*                                                                           *)
(* Notation. f is an entire function that is admissible with the exponent m  *)
(* and the constant K, e is a real number with |e| <= 1,                     *)
(* N(s) = e/(s - 1) - f'/f(s), and m(rho) = vk_order f rho is the order of   *)
(* a zero rho of f (Extras/von_koch_zeta.ml); m without an argument is the   *)
(* exponent. Lambda is mangoldt. For the zeta function,                      *)
(* Z(s) = (s - 1) zeta(s) is the entire function rh_zeta_continuation        *)
(* (RH/rh_rational.ml), L = Z'/Z is rh_primes_zeta_xi_ld and                 *)
(* m(rho) = rh_primes_zeta_order rho (RH/rh_primes_zeta.ml), so that         *)
(* N(s) = 1/(s - 1) - L(s) = -zeta'/zeta(s). The proof stays in the          *)
(* half-plane Re s > 0: no functional equation and no gamma function are     *)
(* used. VK_ORDER, VK_LD_LEFT, VK_LD_GOOD_HEIGHT and VK_ZEROS_WINDOW are     *)
(* theorems of Extras/von_koch_zeta.ml on an admissible function; by         *)
(* VK_XI_ADMISSIBLE, VK_XI_ORDER and VK_XI_ZERO_HALF of that file Z is       *)
(* admissible with m = 2 and K = 12, rh_primes_zeta_order is vk_order of     *)
(* Z, and the zeros of Z in Re s > 0 have the real part 1/2. For u >= 0,     *)
(* L(u) = log K + (m + 1) log(u + 2): the bounds of Extras/von_koch_zeta.ml  *)
(* at the height u are multiples of L(u), and of its square at a good        *)
(* height.                                                                   *)
(*                                                                           *)
(* The route.                                                                *)
(* - The trapezoid weight. Let P(y) be the sum of a(n) (y - n) over the      *)
(*   n <= y. Then P(x + 1) - P(x) is the sum of the a(n) over the n <= x     *)
(*   and the term a(j + 1) (x - j), where j is the integer part of x         *)
(*   (VK_TRAPEZOID_SERIES): this is the sum of a(n) against the weight       *)
(*   that is 1 up to x and falls linearly to 0 at x + 1, and at most one n   *)
(*   lies between x and x + 1. If |a(n)| <= A Lambda(n) the term is at most  *)
(*   A log(x + 1). The difference is taken under the integral, before        *)
(*   anything is estimated: the difference of two estimates for P would      *)
(*   give the exponent 3/4 at best.                                          *)
(* - The kernel. Perron's formula (PERRON_SERIES, Sieve/perron.ml) gives     *)
(*   P(y) by the kernel y^(s + 1) / (s (s + 1)); the kernel of the           *)
(*   difference is                                                           *)
(*       D(s) = ((x + 1)^(s + 1) - x^(s + 1)) / (s (s + 1)),                 *)
(*   the constant vk_kernel x s (VK_KERNEL_SPLIT). For Re s >= 0             *)
(*       |D(s)| <= (x + 1)^(Re s) / |s|                   (VK_KERNEL_BOUND1) *)
(*       |D(s)| <= 2 (x + 1)^(Re s + 1) / |s (s + 1)|     (VK_KERNEL_BOUND2) *)
(*   The first is the mean value theorem for u^(s + 1) between x and x + 1   *)
(*   (VK_KERNEL_DIFF); it has the size of the kernel x^s / s of the sharp    *)
(*   cutoff and gives sqrt(x) at the zeros. The second makes the integrals   *)
(*   small at great height.                                                  *)
(* - The integrand G(s) = N(s) k(s), for a kernel k that is holomorphic in   *)
(*   Re s > 0; in the end k = D. In Re s > 0, G is differentiable off the    *)
(*   point 1 and the zeros of f (VK_LD_DIFFERENTIABLE), with simple poles    *)
(*   there: the residue is e k(1) at 1 and -m(rho) k(rho) at a zero rho      *)
(*   (VK_LD_RESIDUE), and D(1) = x + 1/2 (VK_KERNEL_AT_1). For Z and         *)
(*   k = D, G is the constant vk_integrand x (VK_INTEGRAND_LD), and N is     *)
(*   the Dirichlet series of Lambda in Re s > 1 (VK_XI_LD_DSERIES).          *)
(* - The right side. PERRON_SERIES on the line Re s = 2, at y = x + 1 and at *)
(*   y = x (VK_PERRON), gives for Th >= 6 the integral from 2 - i Th to      *)
(*   2 + i Th of D times the Dirichlet series of a sequence a as 2 pi i      *)
(*   times the difference of the sums of a(n) (y - n) over the n <= y at     *)
(*   y = x + 1 and at y = x, with an error of at most 64 B (x + 1)^3 / Th if *)
(*   the sums of |a(n)| / n^2 are at most B (VK_RIGHT_EDGE_SERIES). If       *)
(*   |a(n)| <= A Lambda(n) then B = 12 A, and if N is the Dirichlet series   *)
(*   of a in Re s > 1 the integrand is G: its integral is                    *)
(*   2 pi i (P(x + 1) - P(x)) with an error of at most 768 A (x + 1)^3 / Th  *)
(*   (VK_LD_RIGHT_EDGE).                                                     *)
(* - The rectangle with the corners 9/20 - i Th, 2 - i Th, 2 + i Th,         *)
(*   9/20 + i Th, for a height Th > 0 such that f has no zero on the upper   *)
(*   and the lower side. If the zeros of f in Re s > 0 have the real part    *)
(*   1/2, those with |Im rho| < Th are inside the rectangle, and they are    *)
(*   finite in number (VK_LD_ZEROS_FINITE; for Z it is VK_ZEROS_FINITE).     *)
(*   The residue theorem RH_RECTANGLE_RESIDUES (RH/rh_rectangle.ml) gives    *)
(*   the integral of G over the boundary as                                  *)
(*       2 pi i (e k(1) - sum of m(rho) k(rho) over the |Im rho| < Th)       *)
(*   (VK_LD_RESIDUES), and it is the sum of the integrals over the four      *)
(*   sides (VK_RECTANGLE_SIDES).                                             *)
(* - The upper and the lower side. If |f'/f| <= B and |k| <= X on them and   *)
(*   Th >= 2, then |G| <= (B + 1) X there, and each of the two integrals     *)
(*   is at most 2 (B + 1) X (VK_LD_HORIZONTAL_EDGE). With the residue        *)
(*   theorem this is VK_LD_EXPLICIT. For k = D, X = 2 (x + 1)^3 / Th^2 by    *)
(*   VK_KERNEL_BOUND2 (VK_KERNEL_HORIZONTAL). For Z a bound on the upper     *)
(*   side holds on the lower side too (VK_HEIGHT_SYM: Z and L commute with   *)
(*   complex conjugation).                                                   *)
(* - The left side. On the line Re s = 9/20, |f'/f(s)| <= C L(|t|)           *)
(*   (VK_LD_LEFT) and |e/(s - 1)| <= 2, so |N(s)| <= C L(|t|)                *)
(*   (VK_LD_BOUND_LEFT). With E = (x + 1)^(9/20),                            *)
(*   |D(s)| <= 9 E / (|t| + 2) by VK_KERNEL_BOUND1 and                       *)
(*   |D(s)| <= 98 (x + 1) E / (|t| + 2)^2 by VK_KERNEL_BOUND2                *)
(*   (VK_KERNEL_BOUND_LEFT). A path integral over a segment is at most the   *)
(*   integral of a bound for the integrand, which is H(1) - H(0) if the      *)
(*   bound has a primitive H (VK_LINE_INTEGRAL_BOUND); for a piece of the    *)
(*   line and any kernel that is VK_LD_LEFT_PIECE. The side is cut in the    *)
(*   middle (VK_LD_LEFT_CUT, for any kernel) and each half at a height       *)
(*   Y <= Th. Up to Y the first bound for D is used, where L(u) / (u + 2)    *)
(*   has the primitive log K log(u + 2) + (m + 1) log^2(u + 2) / 2; from Y   *)
(*   on the second, where L(u) / (u + 2)^2 has the primitive                 *)
(*   -(log K + (m + 1) (log(u + 2) + 1)) / (u + 2) (VK_LD_LEFT_HALF). So     *)
(*   the integral over the left side is at most                              *)
(*       C E (log(Y + 2) L(Y)                                                *)
(*            + (x + 1) (log K + (m + 1) (log(Y + 2) + 1))                   *)
(*              (1/(Y + 2) - 1/(Th + 2)))                                    *)
(*   (VK_LD_LEFT_EDGE). With Y = x >= 2 that is at most C E log x L(x),      *)
(*   whatever the height Th; with Y = Th the second term is 0 (for Z it is   *)
(*   VK_LEFT_EDGE, with the bound C E log^2 Th).                             *)
(* - The zeros. The zeros with k <= |Im rho| < k + 1 lie in two windows of   *)
(*   height one, where VK_ZEROS_WINDOW counts them: their orders add up to   *)
(*   at most C L(k + 1), and as |rho| >= (k + 1) / 3 and |rho| >= k the      *)
(*   sum of m(rho) / |rho| over them is at most C L(k + 1) / (k + 1) and     *)
(*   that of m(rho) / |rho|^2 at most C L(k + 1) (1/k - 1/(k + 1))           *)
(*   (VK_LD_ZERO_RING). The zeros with M <= |Im rho| < N are those of the    *)
(*   rings M <= k < N, so the sum of any weight over them is at most the     *)
(*   sum of bounds for its sums over these rings (VK_LD_RING_SUM). So the    *)
(*   orders of the zeros with |Im rho| < N add up to at most C N L(N)        *)
(*   (VK_LD_ZERO_COUNT); with HARMONIC_LE_LOG (Sieve/nt.ml), the sum of      *)
(*   m(rho) / |rho| over them is at most C log(N + 2) L(N)                   *)
(*   (VK_LD_ZERO_HEAD); and the sum of m(rho) / |rho|^2 over the zeros with  *)
(*   N <= |Im rho| < Th is at most C L(N) / N, since the bounds for the      *)
(*   rings are at most the differences g(k) - g(k + 1) of the sequence       *)
(*   g(k) = (log K + (m + 1) (log(k + 3) + 1)) / k (VK_LOG_TELESCOPE,        *)
(*   VK_LD_ZERO_TAIL). For Z, where m = 2 and K = 12, the count and the sum  *)
(*   from a height on are taken from VK_LD_ZERO_COUNT and VK_LD_ZERO_TAIL    *)
(*   in Extras/prime_gaps_explicit.ml. At a point rho with Re rho = 1/2,     *)
(*   |D(rho)| <= sqrt(x + 1) / |rho| and                                     *)
(*   |D(rho)| <= 2 (x + 1) sqrt(x + 1) / |rho|^2 (VK_KERNEL_AT_HALF). With   *)
(*   the first bound below the height x and the second from there on, the    *)
(*   sum of m(rho) |D(rho)| over the zeros with |Im rho| < Th is at most     *)
(*   C sqrt(x) log x L(x) for x <= Th (VK_LD_ZERO_SUM).                      *)
(* - Together, for k = D (VK_COMBINE, VK_LD_EXPLICIT_ZEROS): for x >= 1,     *)
(*   Th >= 6, B as above and |a(n)| <= A Lambda(n),                          *)
(*       |P(x + 1) - P(x) - e (x + 1/2)                                      *)
(*        + (sum of m(rho) D(rho), |Im rho| < Th)|                           *)
(*         <= 768 A (x + 1)^3 / Th + 8 (B + 1) (x + 1)^3 / Th^2              *)
(*            + |integral of G over the left side|,                          *)
(*   an explicit formula for the trapezoid weight, truncated at Th. With     *)
(*   the sum of the a(n) over the n <= x, S(x) (VK_LD_EXPLICIT_SUM),         *)
(*       |S(x) - e x| <= 768 A (x + 1)^3 / Th + 8 (B + 1) (x + 1)^3 / Th^2   *)
(*                       + |integral of G over the left side|                *)
(*                       + (sum of m(rho) |D(rho)|, |Im rho| < Th)           *)
(*                       + A log(x + 1) + 1/2.                               *)
(*   VK_EXPLICIT_ZEROS and VK_EXPLICIT are the cases of Z and Lambda, where  *)
(*   e = 1, A = 1 and S = psi.                                               *)
(* - The theorem. For x >= 2 and A = m + 1 let w = (m + 1) K x^2 and let     *)
(*   Th be a height between w^2 and w^2 + 1 with no zero of f on the upper   *)
(*   and the lower side and |f'/f| <= C (log K + (m + 1) log(w^2 + 2))^2     *)
(*   there (VK_LD_GOOD_HEIGHT). The left side and the zeros are bounded      *)
(*   whatever the height, so the height can be taken so great that the       *)
(*   first two terms are bounded too: (x + 1)^3 <= 8 Th, and                 *)
(*   log K + (m + 1) log(w^2 + 2) <= 3 Th / x^2 as log K <= K and            *)
(*   log(w^2 + 2) <= 2 w. Each of the six terms is then at most a constant   *)
(*   times sqrt(x) log x (log K + (m + 1) log x) (VON_KOCH_GENERAL_SHARP).   *)
(*   A height that is a power of x alone would leave the square of           *)
(*   log K + (m + 1) log x in the second term. VON_KOCH_GENERAL follows,     *)
(*   and for Z, log(12 x) <= 5 log x (VON_KOCH_PSI).                         *)
(* That the zeros of f in Re s > 0 have the real part 1/2 (for Z, the        *)
(* Riemann hypothesis) is used for the left side (no zero of f on it, and    *)
(* in VK_LD_LEFT), for the rectangle (the zeros are inside) and for the      *)
(* size of D at the zeros.                                                   *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   VK_CPOW_SUC                     y^(s + 1) = y exp(s log y) for y > 0    *)
(*   VK_KERNEL_HOLOMORPHIC, VK_KERNEL_DIFFERENTIABLE                         *)
(*                                   the kernel in the half-plane Re s > 0   *)
(*   VK_MANGOLDT_BOUND, VK_LAMBDA_SERIES                                     *)
(*                                   the hypotheses of VK_RIGHT_EDGE_SERIES  *)
(*                                   for Lambda: A = k = 1, B = 12           *)
(*   VK_PERRON_INTEGRABLE            the integrands of VK_PERRON are path    *)
(*                                   integrable                              *)
(*   VK_VSUM_SCALE                   y times the Cesaro sum is P(y)          *)
(*   VK_XI_LD_CNJ                    L commutes with complex conjugation     *)
(*   VK_LD_CONTINUOUS_LEFT           G is continuous on Re s = 9/20          *)
(*   VK_LOG_LE                       log y <= k log x for y <= x^k, x >= 2   *)
(*   VK_SUM_UNION_LE                 a sum over a union of two finite sets   *)
(*   VK_EXP_HALF_LOG                 exp(log(y) / 2) = sqrt y                *)
(*   VK_LOG_LINEAR                   log K + (m + 1) log a is at least 1/2   *)
(*                                   and increases with a >= 2               *)
(*   VK_LOG_TELESCOPE                the bounds for the rings are at most    *)
(*                                   the differences of a sequence           *)
(*                                                                           *)
(* Needs: Sieve/perron.ml (PERRON_SERIES, KERNEL_HOLOMORPHIC,                *)
(* SIDE_INTEGRAL_BOUND, SEGMENT_COMPONENTS, SEGMENT_VERTICAL_LINE),          *)
(* Sieve/dseries.ml (LAMBDA_SERIES_BOUND, HOLOMORPHIC_DSERIES_ABS),          *)
(* Sieve/nt.ml (HARMONIC_LE_LOG, MANGOLDT_LE_LOG, FINITE_NUM_RANGE_LE),      *)
(* Sieve/zeta_window.ml (DSERIES_MANGOLDT_ZETA), Examples/mangoldt.ml        *)
(* (mangoldt, MANGOLDT_POS_LE, LOG_2_BOUNDS), Library/floor.ml (FLOOR,       *)
(* FLOOR_POS), ANT/algmisc.ml (REAL_LE_LMUL_ABS), Multivariate/topology.ml   *)
(* (COMPACT_EQ_BOLZANO_WEIERSTRASS), Multivariate/cauchy.ml (path            *)
(* integrals, PATH_INTEGRAL_SPLIT, ANALYTIC_CONTINUATION) and                *)
(* Multivariate/realanalysis.ml (REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS,       *)
(* REAL_DIFF_TAC, REAL_DIFF_CHAIN_WITHIN) with the files below them;         *)
(* RH/rh_primes_zeta.ml (rh_primes_zeta_xi_ld,                               *)
(* rh_primes_zeta_order, RH_PRIMES_ZETA_LOGDERIV, RH_PRIMES_ZETA_XI_CNJ,     *)
(* RH_PRIMES_ZETA_XI_DERIV_CNJ), RH/rh_rectangle.ml (rh_rectangle_path,      *)
(* RH_RECTANGLE_RESIDUES) and Extras/von_koch_zeta.ml (vk_admissible,        *)
(* vk_order, VK_ORDER, VK_LD_LEFT, VK_LD_GOOD_HEIGHT, VK_ZEROS_WINDOW, and   *)
(* for the cases of Z: VK_XI_ADMISSIBLE, VK_XI_ORDER, VK_XI_ZERO_HALF,       *)
(* VK_LOG_12). The Riemann hypothesis, RH_MAIN_RIEMANN_HYPOTHESIS of         *)
(* RH/riemann_hypothesis.ml, is used through VK_XI_ZERO_HALF, in the cases   *)
(* of Z only; that file is needed first, and its load reads all the others   *)
(* but Sieve/perron.ml and Extras/von_koch_zeta.ml.                          *)
(* Priority: complex. In the statements the height of the rectangle is       *)
(* written Th.                                                               *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/riemann_hypothesis.ml";;
type_invention_error := false;;
needs "Library/floor.ml";;
needs "Examples/mangoldt.ml";;
needs "ANT/algmisc.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Sieve/nt.ml";;
needs "Sieve/dseries.ml";;
needs "Sieve/perron.ml";;
type_invention_error := false;;
needs "Sieve/zeta_window.ml";;
needs "RH/rh_primes_zeta.ml";;
needs "RH/rh_rectangle.ml";;
needs "Extras/von_koch_zeta.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The kernel of the trapezoid weight,                                       *)
(*     vk_kernel x s = ((x + 1)^(s + 1) - x^(s + 1)) / (s (s + 1)).          *)
(* A power of a positive real number is an exponential (VK_CPOW_SUC), so     *)
(* the kernel is the difference of two kernels of Sieve/perron.ml, with the  *)
(* factors x + 1 and x (VK_KERNEL_SPLIT).                                    *)
(* ------------------------------------------------------------------------- *)

let vk_kernel = new_definition
 `vk_kernel x s =
        (Cx(x + &1) cpow (s + Cx(&1)) - Cx x cpow (s + Cx(&1))) /
        (s * (s + Cx(&1)))`;;

let VK_CPOW_SUC = prove
 (`!y s. &0 < y ==> Cx y cpow (s + Cx(&1)) = Cx y * cexp(s * Cx(log y))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[cpow; CX_INJ; REAL_LT_IMP_NZ; GSYM CX_LOG;
               COMPLEX_ADD_RDISTRIB; CEXP_ADD; COMPLEX_MUL_LID; GSYM CX_EXP;
               EXP_LOG] THEN
  MATCH_ACCEPT_TAC COMPLEX_MUL_SYM);;

let VK_KERNEL_SPLIT = prove
 (`!x s. &0 < x
         ==> vk_kernel x s =
             Cx(x + &1) *
             cexp(s * Cx(log(x + &1))) / (s * (s + Cx(&1))) -
             Cx x * cexp(s * Cx(log x)) / (s * (s + Cx(&1)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[vk_kernel; VK_CPOW_SUC;
               REAL_ARITH `&0 < x ==> &0 < x + &1`] THEN
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The trapezoid weight. With m = floor x the two sums run over 1..m + 1     *)
(* and over 1..m. For any sequence a the term of n = m + 1 is                *)
(* a(m + 1) (x - m), where 0 <= x - m < 1, and the other terms differ by     *)
(* a(n) (VK_TRAPEZOID_SERIES).                                               *)
(* ------------------------------------------------------------------------- *)

let VK_TRAPEZOID_SERIES = prove
 (`!a x. &1 <= x
         ==> ?m. &m <= x /\ x < &m + &1 /\
                 vsum {n | 1 <= n /\ &n <= x + &1}
                      (\n. a n * Cx((x + &1) - &n)) -
                 vsum {n | 1 <= n /\ &n <= x} (\n. a n * Cx(x - &n)) =
                 vsum {n | 1 <= n /\ &n <= x} a + a(m + 1) * Cx(x - &m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `x:real` FLOOR_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC `x:real` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!n. (&n <= x <=> n <= m) /\ (&n <= x + &1 <=> n <= m + 1)`
   (fun th -> REWRITE_TAC[th; GSYM numseg])
  THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM ADD1; VSUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC m`] THEN
  REWRITE_TAC[COMPLEX_RING `(a + b) - c = (a - c) + b`;
              GSYM VSUM_SUB_NUMSEG] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_SUC; CX_ADD; CX_SUB; ETA_AX;
              COMPLEX_RING `l * ((x + Cx(&1)) - n) - l * (x - n) = l`] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The two bounds for the kernel in Re s >= 0.                               *)
(* VK_KERNEL_DIFF: the function u |-> u^(s + 1) has the derivative           *)
(* (s + 1) u^s, of modulus at most |s + 1| (x + 1)^(Re s) on the segment     *)
(* from x to x + 1, which has the length 1 (COMPLEX_DIFFERENTIABLE_BOUND).   *)
(* VK_KERNEL_BOUND1 divides this by |s (s + 1)|.                             *)
(* VK_KERNEL_BOUND2 is the triangle inequality: both powers have modulus     *)
(* at most (x + 1)^(Re s + 1).                                               *)
(* ------------------------------------------------------------------------- *)

let VK_KERNEL_DIFF = prove
 (`!x s. &1 <= x /\ &0 <= Re s
         ==> norm(Cx(x + &1) cpow (s + Cx(&1)) - Cx x cpow (s + Cx(&1)))
             <= norm(s + Cx(&1)) * exp(Re s * log(x + &1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z:complex. z cpow (s + Cx(&1))`;
                 `\z:complex. (s + Cx(&1)) * z cpow s`;
                 `segment[Cx x,Cx(x + &1)]`;
                 `norm(s + Cx(&1)) * exp(Re s * log(x + &1))`]
        COMPLEX_DIFFERENTIABLE_BOUND) THEN
  REWRITE_TAC[CONVEX_SEGMENT] THEN ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN
    DISCH_THEN(MP_TAC o MATCH_MP IN_SEGMENT_RE_IM) THEN
    REWRITE_TAC[RE_CX; IM_CX] THEN STRIP_TAC THEN
    SUBGOAL_THEN `Im z = &0 /\ x <= Re z /\ Re z <= x + &1 /\ &0 < Re z`
    STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `real z` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[real]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
      MP_TAC(ISPECL [`s + Cx(&1)`; `z:complex`]
        HAS_COMPLEX_DERIVATIVE_CPOW) THEN
      ASM_REWRITE_TAC[COMPLEX_RING `(s + Cx(&1)) - Cx(&1) = s`];
      REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      REWRITE_TAC[NORM_POS_LE] THEN
      ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_EXP_MONO_LE] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPECL [`Cx(x + &1)`; `Cx x`]) THEN
    REWRITE_TAC[ENDS_IN_SEGMENT; GSYM CX_SUB; COMPLEX_NORM_CX] THEN
    REWRITE_TAC[REAL_ARITH `abs((x + &1) - x) = &1`; REAL_MUL_RID]]);;

let VK_KERNEL_BOUND1 = prove
 (`!x s. &1 <= x /\ &0 <= Re s /\ ~(s = Cx(&0))
         ==> norm(vk_kernel x s) <= exp(Re s * log(x + &1)) / norm s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < norm s /\ &0 < norm(s + Cx(&1))` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_NZ] THEN
    DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    REWRITE_TAC[RE_ADD; RE_CX] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[vk_kernel; COMPLEX_NORM_DIV; COMPLEX_NORM_MUL;
               REAL_LE_LDIV_EQ; REAL_LT_MUL] THEN
  SUBGOAL_THEN
   `exp(Re s * log(x + &1)) / norm s * norm s * norm(s + Cx(&1)) =
    norm(s + Cx(&1)) * exp(Re s * log(x + &1))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < norm(s:complex)` THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[VK_KERNEL_DIFF]]);;

let VK_KERNEL_BOUND2 = prove
 (`!x s. &1 <= x /\ &0 <= Re s
         ==> norm(vk_kernel x s)
             <= &2 * exp((Re s + &1) * log(x + &1)) /
                norm(s * (s + Cx(&1)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[vk_kernel; COMPLEX_NORM_DIV; real_div; REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_INV_EQ; NORM_POS_LE] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm a = e /\ norm b <= e ==> norm(a - b:complex) <= &2 * e`) THEN
  ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; RE_ADD;
               REAL_ARITH `&1 <= x ==> &0 < x /\ &0 < x + &1`] THEN
  REWRITE_TAC[REAL_EXP_MONO_LE] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The kernel is holomorphic in Re s > 0 (KERNEL_HOLOMORPHIC of              *)
(* Sieve/perron.ml for its two parts), and its value at 1 is                 *)
(* ((x + 1)^2 - x^2) / 2 = x + 1/2.                                          *)
(* ------------------------------------------------------------------------- *)

let VK_KERNEL_HOLOMORPHIC = prove
 (`!x. &0 < x ==> vk_kernel x holomorphic_on {s | Re s > &0}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
  EXISTS_TAC
   `\s. Cx(x + &1) * cexp(s * Cx(log(x + &1))) / (s * (s + Cx(&1))) -
        Cx x * cexp(s * Cx(log x)) / (s * (s + Cx(&1)))` THEN
  ASM_SIMP_TAC[VK_KERNEL_SPLIT] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
  MATCH_MP_TAC KERNEL_HOLOMORPHIC THEN REWRITE_TAC[IN_ELIM_THM; real_gt] THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN CONJ_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN REWRITE_TAC[RE_NEG; RE_CX] THEN
  ASM_REAL_ARITH_TAC);;

let VK_KERNEL_DIFFERENTIABLE = prove
 (`!x z. &0 < x /\ &0 < Re z ==> vk_kernel x complex_differentiable at z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
  EXISTS_TAC `{s | Re s > &0}` THEN
  ASM_SIMP_TAC[VK_KERNEL_HOLOMORPHIC; OPEN_HALFSPACE_RE_GT; IN_ELIM_THM;
               real_gt]);;

let VK_KERNEL_AT_1 = prove
 (`!x. &0 < x ==> vk_kernel x (Cx(&1)) = Cx(x + &1 / &2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[vk_kernel; GSYM CX_ADD] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  ASM_SIMP_TAC[CPOW_N; CX_INJ;
               REAL_ARITH `&0 < x ==> ~(x + &1 = &0) /\ ~(x = &0)`] THEN
  REWRITE_TAC[GSYM CX_POW; GSYM CX_SUB; GSYM CX_MUL; GSYM CX_DIV; CX_INJ] THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The integrand. For an entire function f that is admissible                *)
(* (vk_admissible m K f, Extras/von_koch_zeta.ml), a real number e and a     *)
(* kernel k that is holomorphic in Re s > 0 it is                            *)
(*     (e/(s - 1) - f'/f(s)) k(s),                                           *)
(* written out in the statements. For the zeta function f = Z, e = 1 and     *)
(* k = vk_kernel x, and the integrand is the constant                        *)
(* vk_integrand x s = (1/(s - 1) - L(s)) vk_kernel x s (VK_INTEGRAND_LD);    *)
(* for Re s > 1 its first factor is -zeta'/zeta(s)                           *)
(* (RH_PRIMES_ZETA_LOGDERIV), the Dirichlet series of Lambda                 *)
(* (VK_XI_LD_DSERIES, by DSERIES_MANGOLDT_ZETA of Sieve/zeta_window.ml).     *)
(* The integrand is differentiable at the points of Re s > 0 other than 1    *)
(* and the zeros of f (VK_LD_DIFFERENTIABLE). So it is continuous on every   *)
(* segment of the line Re s = 9/20 if the zeros of f in Re s > 0 have the    *)
(* real part 1/2 (VK_LD_CONTINUOUS_LEFT).                                    *)
(* ------------------------------------------------------------------------- *)

let vk_integrand = new_definition
 `vk_integrand x s =
        (Cx(&1) / (s - Cx(&1)) - rh_primes_zeta_xi_ld s) * vk_kernel x s`;;

let VK_XI_LD_DSERIES = prove
 (`!s. &1 < Re s
      ==> Cx(&1) / (s - Cx(&1)) -
          complex_derivative rh_zeta_continuation s / rh_zeta_continuation s =
          dseries (\n. Cx(mangoldt n)) s`,
  SIMP_TAC[DSERIES_MANGOLDT_ZETA; RH_PRIMES_ZETA_LOGDERIV] THEN
  REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING);;

let VK_INTEGRAND_LD = prove
 (`!x. vk_integrand x =
      \s. (Cx(&1) / (s - Cx(&1)) -
           complex_derivative rh_zeta_continuation s /
           rh_zeta_continuation s) * vk_kernel x s`,
  REWRITE_TAC[FUN_EQ_THM; vk_integrand; rh_primes_zeta_xi_ld]);;

let VK_LD_DIFFERENTIABLE = prove
 (`!m K f e k z.
        vk_admissible m K f /\ k holomorphic_on {s | Re s > &0} /\
        &0 < Re z /\ ~(z = Cx(&1)) /\ ~(f z = Cx(&0))
        ==> (\s. (Cx e / (s - Cx(&1)) - complex_derivative f s / f s) * k s)
            complex_differentiable at z`,
  REWRITE_TAC[vk_admissible] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_MUL_AT THEN CONJ_TAC THENL
   [MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_DIV_AT THEN
    ASM_SIMP_TAC[COMPLEX_DIFFERENTIABLE_SUB; COMPLEX_DIFFERENTIABLE_ID;
                 COMPLEX_DIFFERENTIABLE_CONST; COMPLEX_SUB_0; ETA_AX] THEN
    CONJ_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `(:complex)` THEN
    ASM_SIMP_TAC[HOLOMORPHIC_COMPLEX_DERIVATIVE; OPEN_UNIV; IN_UNIV];
    REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `{s | Re s > &0}` THEN
    ASM_REWRITE_TAC[OPEN_HALFSPACE_RE_GT; IN_ELIM_THM; real_gt]]);;

let VK_LD_CONTINUOUS_LEFT = prove
 (`!m K f e k p q.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
        k holomorphic_on {s | Re s > &0} /\
        Re p = &9 / &20 /\ Re q = &9 / &20
        ==> (\s. (Cx e / (s - Cx(&1)) - complex_derivative f s / f s) * k s)
            continuous_on segment[p,q]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
  X_GEN_TAC `s:complex` THEN
  DISCH_THEN(MP_TAC o MATCH_MP SEGMENT_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `Re s = &9 / &20` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
  MATCH_MP_TAC VK_LD_DIFFERENTIABLE THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `K:real`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REAL_ARITH_TAC;
    DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN ASM_REWRITE_TAC[RE_CX] THEN
    REAL_ARITH_TAC;
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `s:complex`) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The poles of the integrand in Re s > 0 are simple. At a point z,          *)
(*     (s - z) (e/(s - 1) - f'/f(s)) k(s)                                    *)
(*       = ((s - z) e/(s - 1) - (s - z) f'/f(s)) k(s),                       *)
(* where (s - z) e/(s - 1) tends to e if z = 1 and to 0 otherwise,           *)
(* (s - z) f'/f(s) tends to the order of f at z (vk_order f z, by VK_ORDER   *)
(* of Extras/von_koch_zeta.ml), and k is continuous. So the limit is k(z)    *)
(* times e minus the order of f at z if z = 1, and times minus that order    *)
(* otherwise.                                                                *)
(* ------------------------------------------------------------------------- *)

let VK_LD_RESIDUE = prove
 (`!m K f e k z.
        vk_admissible m K f /\ k holomorphic_on {s | Re s > &0} /\ &0 < Re z
        ==> ((\s. (s - z) *
                  (Cx e / (s - Cx(&1)) - complex_derivative f s / f s) *
                  k s) -->
             ((if z = Cx(&1) then Cx e else Cx(&0)) - Cx(&(vk_order f z))) *
             k z) (at z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC o SPEC `z:complex` o
    MATCH_MP VK_ORDER) THEN
  SUBGOAL_THEN `((\s:complex. s - z) --> Cx(&0)) (at z)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`at (z:complex)`; `\s:complex. s`; `\s:complex. (z:complex)`;
      `z:complex`; `z:complex`] LIM_SUB) THEN
    REWRITE_TAC[LIM_AT_ID; LIM_CONST; COMPLEX_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\s. ((s - z) * Cx e / (s - Cx(&1)) -
           (s - z) * complex_derivative f s / f s) * k s) -->
     ((if z = Cx(&1) then Cx e else Cx(&0)) - Cx(&(vk_order f z))) * k z)
    (at z)`
  MP_TAC THENL
   [MATCH_MP_TAC LIM_COMPLEX_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIM_SUB THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        MATCH_MP_TAC LIM_TRANSFORM_AT THEN
        MAP_EVERY EXISTS_TAC [`\s:complex. Cx e`; `&1`] THEN
        REWRITE_TAC[LIM_CONST; REAL_LT_01; GSYM DIST_NZ] THEN
        X_GEN_TAC `w:complex` THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
        CONV_TAC COMPLEX_FIELD;
        MP_TAC(ISPECL [`at (z:complex)`; `\s:complex. s - z`;
                       `\s:complex. Cx e / (s - Cx(&1))`; `Cx(&0)`;
                       `Cx e / (z - Cx(&1))`] LIM_COMPLEX_MUL) THEN
        ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN DISCH_THEN MATCH_MP_TAC THEN
        MATCH_MP_TAC LIM_COMPLEX_DIV THEN
        ASM_SIMP_TAC[COMPLEX_SUB_0; LIM_SUB; LIM_AT_ID; LIM_CONST]];
      REWRITE_TAC[ETA_AX; GSYM CONTINUOUS_AT] THEN
      MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `{s | Re s > &0}` THEN
      ASM_REWRITE_TAC[OPEN_HALFSPACE_RE_GT; IN_ELIM_THM; real_gt]];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; complex_div] THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* Perron's formula on the line Re s = 2 for a sequence a.                   *)
(* PERRON_SERIES asks for a bound A (1 + log n)^k for the coefficients and   *)
(* for a bound B for the sums of |a n| n^(-c), here with c = 2. For the von  *)
(* Mangoldt function A = k = 1 (VK_MANGOLDT_BOUND) and B = 12                *)
(* (VK_LAMBDA_SERIES, by LAMBDA_SERIES_BOUND and exp(1/2) <= 2).             *)
(* VK_PERRON is the formula, with the error 32 B y^2 / Th.                   *)
(* VK_PERRON_INTEGRABLE: its integrand is continuous on the line, as the     *)
(* Dirichlet series is holomorphic in Re s > 1.                              *)
(* VK_VSUM_SCALE: y times the Cesaro sum of PERRON_SERIES is the sum of      *)
(* a(n) (y - n).                                                             *)
(* ------------------------------------------------------------------------- *)

let VK_MANGOLDT_BOUND = prove
 (`!n. 1 <= n ==> norm(Cx(mangoldt n)) <= &1 * (&1 + log(&n)) pow 1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_POW_1; REAL_MUL_LID] THEN
  MP_TAC(SPEC `n:num` MANGOLDT_LE_LOG) THEN
  MP_TAC(SPEC `n:num` MANGOLDT_POS_LE) THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN REAL_ARITH_TAC);;

let VK_LAMBDA_SERIES = prove
 (`!N. sum(1..N) (\n. norm(Cx(mangoldt n)) * &n rpow (-- &2)) <= &12`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`\n:num. Cx(&1)`; `&2`; `N:num`] LAMBDA_SERIES_BOUND) THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LE_REFL;
              COMPLEX_MUL_RID] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  MP_TAC(SPEC `&1 / &2` REAL_EXP_BOUND_LEMMA) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC);;

let VK_PERRON = prove
 (`!a A k B y Th.
        (!n. 1 <= n ==> norm(a n) <= A * (&1 + log(&n)) pow k) /\
        (!N. sum(1..N) (\n. norm(a n) * &n rpow (-- &2)) <= B) /\
        &0 < y /\ &6 <= Th
        ==> norm(path_integral
                   (linepath(Cx(&2) - ii * Cx Th,Cx(&2) + ii * Cx Th))
                   (\s. dseries a s *
                        cexp(s * Cx(log y)) / (s * (s + Cx(&1)))) -
                 Cx(&2) * Cx pi * ii *
                 vsum {n | 1 <= n /\ &n <= y} (\n. a n * Cx(&1 - &n / y)))
            <= &32 * B * y pow 2 / Th`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:num->complex`; `A:real`; `k:num`; `y:real`; `&2`;
                 `Th:real`; `B:real`] PERRON_SERIES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[REAL_EXP_N; EXP_LOG] THEN REWRITE_TAC[real_div] THEN
  REAL_ARITH_TAC);;

let VK_PERRON_INTEGRABLE = prove
 (`!a A k y Th.
        (!n. 1 <= n ==> norm(a n) <= A * (&1 + log(&n)) pow k)
        ==> (\s. dseries a s * cexp(s * Cx(log y)) / (s * (s + Cx(&1))))
            path_integrable_on
            linepath(Cx(&2) - ii * Cx Th,Cx(&2) + ii * Cx Th)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP HOLOMORPHIC_DSERIES_ABS) THEN
  MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_LINEPATH THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `{s | Re s > &1}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC KERNEL_HOLOMORPHIC THEN REWRITE_TAC[IN_ELIM_THM; real_gt] THEN
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN CONJ_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN REWRITE_TAC[RE_NEG; RE_CX] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM; real_gt] THEN X_GEN_TAC `s:complex` THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP SEGMENT_VERTICAL_LINE) THEN
    REAL_ARITH_TAC]);;

let VK_VSUM_SCALE = prove
 (`!f y. &0 < y
         ==> Cx y * vsum {n | 1 <= n /\ &n <= y} (\n. f n * Cx(&1 - &n / y)) =
             vsum {n | 1 <= n /\ &n <= y} (\n. f n * Cx(y - &n))`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUM_RANGE_LE] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REWRITE_TAC[CX_SUB; CX_DIV] THEN
  SUBGOAL_THEN `~(Cx y = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The right side of the rectangle.                                          *)
(* VK_RIGHT_EDGE_SERIES, for a sequence a as in VK_PERRON: the Dirichlet     *)
(* series of a times the kernel is (x + 1) F(x + 1) - x F(x), where F(y) is  *)
(* the integrand of VK_PERRON. The two integrals exist, and VK_PERRON and    *)
(* VK_VSUM_SCALE give them as 2 pi i times the sum of a(n) (x + 1 - n) over  *)
(* the n <= x + 1 and the sum of a(n) (x - n) over the n <= x, with the      *)
(* errors 32 B (x + 1)^3 / Th and 32 B x^3 / Th; and B >= 0, as the sum for  *)
(* N = 0 is empty.                                                           *)
(* VK_LD_RIGHT_EDGE: a function f, a number e and a sequence a such that     *)
(* e/(s - 1) - f'/f(s) is the Dirichlet series of a in Re s > 1, with        *)
(* |a(n)| <= A Lambda(n) for a number A >= 0. Then the hypotheses of         *)
(* VK_RIGHT_EDGE_SERIES hold with A, k = 1 and B = 12 A (VK_MANGOLDT_BOUND,  *)
(* VK_LAMBDA_SERIES), and on Re s = 2 the integrand                          *)
(* (e/(s - 1) - f'/f(s)) D(s) is that series times the kernel.               *)
(* ------------------------------------------------------------------------- *)

let VK_RIGHT_EDGE_SERIES = prove
 (`!a A k B.
        (!n. 1 <= n ==> norm(a n) <= A * (&1 + log(&n)) pow k) /\
        (!N. sum(1..N) (\n. norm(a n) * &n rpow (-- &2)) <= B)
        ==> !x Th. &1 <= x /\ &6 <= Th
                   ==> norm(path_integral
                              (linepath(Cx(&2) + ii * Cx(--Th),
                                        Cx(&2) + ii * Cx Th))
                              (\s. dseries a s * vk_kernel x s) -
                            Cx(&2) * Cx pi * ii *
                            (vsum {n | 1 <= n /\ &n <= x + &1}
                                  (\n. a n * Cx((x + &1) - &n)) -
                             vsum {n | 1 <= n /\ &n <= x}
                                  (\n. a n * Cx(x - &n))))
                       <= &64 * B * (x + &1) pow 3 / Th`,
  REWRITE_TAC[CX_NEG; COMPLEX_MUL_RNEG; GSYM complex_sub] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x /\ &0 < x + &1 /\ &0 < Th` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUM_TRIV_NUMSEG; ARITH_RULE `0 < 1`]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM VK_VSUM_SCALE] THEN
  MP_TAC(ISPECL [`a:num->complex`; `A:real`; `k:num`; `B:real`; `x + &1`;
                 `Th:real`] VK_PERRON) THEN
  MP_TAC(ISPECL [`a:num->complex`; `A:real`; `k:num`; `B:real`; `x:real`;
                 `Th:real`] VK_PERRON) THEN
  MP_TAC(ISPECL [`a:num->complex`; `A:real`; `k:num`; `x + &1`; `Th:real`]
        VK_PERRON_INTEGRABLE) THEN
  MP_TAC(ISPECL [`a:num->complex`; `A:real`; `k:num`; `x:real`; `Th:real`]
        VK_PERRON_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `L = linepath(Cx(&2) - ii * Cx Th,Cx(&2) + ii * Cx Th)` THEN
  ABBREV_TAC
   `G = \y s. dseries a s * cexp(s * Cx(log y)) / (s * (s + Cx(&1)))` THEN
  SUBGOAL_THEN
   `!y. (\s. dseries a s * cexp(s * Cx(log y)) / (s * (s + Cx(&1)))) = G y`
   (fun th -> REWRITE_TAC[th])
  THENL [EXPAND_TAC "G" THEN REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `path_integral L (\s. dseries a s * vk_kernel x s) =
    Cx(x + &1) * path_integral L (G(x + &1)) -
    Cx x * path_integral L ((G:real->complex->complex) x)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `path_integral L
       (\s. Cx(x + &1) * (G:real->complex->complex) (x + &1) s -
            Cx x * G x s)` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN EXPAND_TAC "G" THEN
      ASM_SIMP_TAC[VK_KERNEL_SPLIT] THEN CONV_TAC COMPLEX_RING;
      ASM_SIMP_TAC[PATH_INTEGRAL_SUB; PATH_INTEGRAL_COMPLEX_LMUL;
                   PATH_INTEGRABLE_COMPLEX_LMUL; ETA_AX]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(x + &1) * &32 * B * (x + &1) pow 2 / Th +
              x * &32 * B * x pow 2 / Th` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(NORM_ARITH
     `!a b:complex. u = a - b /\ norm a <= p /\ norm b <= q
                    ==> norm u <= p + q`) THEN
    EXISTS_TAC
     `Cx(x + &1) *
      (path_integral L ((G:real->complex->complex) (x + &1)) -
       Cx(&2) * Cx pi * ii *
       vsum {n | 1 <= n /\ &n <= x + &1}
            (\n. a n * Cx(&1 - &n / (x + &1))))` THEN
    EXISTS_TAC
     `Cx x *
      (path_integral L ((G:real->complex->complex) x) -
       Cx(&2) * Cx pi * ii *
       vsum {n | 1 <= n /\ &n <= x} (\n. a n * Cx(&1 - &n / x)))` THEN
    CONJ_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; GSYM COMPLEX_NORM_MUL];
    SUBGOAL_THEN `B * x pow 3 <= B * (x + &1) pow 3` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(x + &1) * &32 * B * (x + &1) pow 2 / Th +
      x * &32 * B * x pow 2 / Th =
      (&32 * (B * (x + &1) pow 3 + B * x pow 3)) / Th /\
      &64 * B * (x + &1) pow 3 / Th = (&64 * B * (x + &1) pow 3) / Th`
     (CONJUNCTS_THEN SUBST1_TAC)
    THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN REAL_ARITH_TAC]);;

let VK_LD_RIGHT_EDGE = prove
 (`!f a e A.
        &0 <= A /\ (!n. 1 <= n ==> norm(a n) <= A * mangoldt n) /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                 dseries a s)
        ==> !x Th. &1 <= x /\ &6 <= Th
                   ==> norm(path_integral
                              (linepath(Cx(&2) + ii * Cx(--Th),
                                        Cx(&2) + ii * Cx Th))
                              (\s. (Cx e / (s - Cx(&1)) -
                                    complex_derivative f s / f s) *
                                   vk_kernel x s) -
                            Cx(&2) * Cx pi * ii *
                            (vsum {n | 1 <= n /\ &n <= x + &1}
                                  (\n. a n * Cx((x + &1) - &n)) -
                             vsum {n | 1 <= n /\ &n <= x}
                                  (\n. a n * Cx(x - &n))))
                       <= &768 * A * (x + &1) pow 3 / Th`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:num->complex`; `A:real`; `1`; `&12 * A`]
    VK_RIGHT_EDGE_SERIES) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS `A * mangoldt n` THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `n:num` VK_MANGOLDT_BOUND) THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
      X_GEN_TAC `N:num` THEN
      TRANS_TAC REAL_LE_TRANS
       `A * sum(1..N) (\n. norm(Cx(mangoldt n)) * &n rpow (-- &2))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE_NUMSEG THEN
        X_GEN_TAC `n:num` THEN STRIP_TAC THEN
        REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
        SIMP_TAC[RPOW_POS_LE; REAL_POS; COMPLEX_NORM_CX; MANGOLDT_POS_LE;
                 REAL_ARITH `&0 <= x ==> abs x = x`] THEN
        ASM_SIMP_TAC[];
        GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[VK_LAMBDA_SERIES]]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:real`; `Th:real`]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
   [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PATH_INTEGRAL_EQ THEN
    REWRITE_TAC[PATH_IMAGE_LINEPATH; CX_NEG; COMPLEX_MUL_RNEG;
                GSYM complex_sub] THEN
    X_GEN_TAC `s:complex` THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP SEGMENT_VERTICAL_LINE) THEN
    ASM_SIMP_TAC[REAL_ARITH `&1 < &2`];
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The zeros of f in Re s > 0 with |Im s| < Th are finite in number if they  *)
(* have the real part 1/2 (VK_LD_ZEROS_FINITE): they lie in a disc, and an   *)
(* infinite set of zeros in a disc would have a limit point                  *)
(* (COMPACT_EQ_BOLZANO_WEIERSTRASS), so that f would vanish identically      *)
(* (ANALYTIC_CONTINUATION); but |f(2)| >= 1/4. VK_ZEROS_FINITE is the case   *)
(* of Z, whose zeros in Re s > 0 have the real part 1/2 by VK_XI_ZERO_HALF,  *)
(* the Riemann hypothesis.                                                   *)
(* ------------------------------------------------------------------------- *)

let VK_LD_ZEROS_FINITE = prove
 (`!m K f Th.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)
        ==> FINITE {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th}`,
  REWRITE_TAC[vk_admissible] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{z | z IN cball(Cx(&0),abs Th + &1) /\ f z = Cx(&0)}` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&0`) THEN
    ASM_SMT_TAC[INFINITE; COMPACT_EQ_BOLZANO_WEIERSTRASS; COMPACT_CBALL;
                ANALYTIC_CONTINUATION; OPEN_UNIV; CONNECTED_UNIV; SUBSET_UNIV;
                IN_UNIV; COMPLEX_NORM_0; REAL_ARITH `~(&1 / &4 <= &0)`];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_CBALL; dist; COMPLEX_SUB_LZERO;
                NORM_NEG] THEN
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `z:complex` COMPLEX_NORM_LE_RE_IM) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC]);;

let VK_ZEROS_FINITE = prove
 (`!Th. FINITE {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                   abs(Im z) < Th}`,
  GEN_TAC THEN MATCH_MP_TAC VK_LD_ZEROS_FINITE THEN
  MAP_EVERY EXISTS_TAC [`2`; `&12`] THEN
  REWRITE_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF]);;

(* ------------------------------------------------------------------------- *)
(* The symmetry of Z under complex conjugation. The point u - i Th is the    *)
(* conjugate of u + i Th, and Z and L commute with the conjugation           *)
(* (RH_PRIMES_ZETA_XI_CNJ, VK_XI_LD_CNJ): Z(u - i Th) = 0 exactly if         *)
(* Z(u + i Th) = 0, and |L(u - i Th)| = |L(u + i Th)| (VK_HEIGHT_SYM). So    *)
(* for Z a hypothesis on the upper side of the rectangle holds on the lower  *)
(* side too. An admissible f need not have this symmetry: the general        *)
(* lemmas ask for both sides.                                                *)
(* ------------------------------------------------------------------------- *)

let VK_XI_LD_CNJ = prove
 (`!s. rh_primes_zeta_xi_ld(cnj s) = cnj(rh_primes_zeta_xi_ld s)`,
  REWRITE_TAC[rh_primes_zeta_xi_ld; RH_PRIMES_ZETA_XI_CNJ;
              RH_PRIMES_ZETA_XI_DERIV_CNJ; CNJ_DIV]);;

let VK_HEIGHT_SYM = prove
 (`!u Th. (rh_zeta_continuation(Cx u - ii * Cx Th) = Cx(&0) <=>
          rh_zeta_continuation(Cx u + ii * Cx Th) = Cx(&0)) /\
         norm(rh_primes_zeta_xi_ld(Cx u - ii * Cx Th)) =
         norm(rh_primes_zeta_xi_ld(Cx u + ii * Cx Th))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `Cx u - ii * Cx Th = cnj(Cx u + ii * Cx Th)` SUBST1_TAC THENL
   [REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_II; CNJ_CX] THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[RH_PRIMES_ZETA_XI_CNJ; VK_XI_LD_CNJ; COMPLEX_NORM_CNJ;
                CNJ_EQ_0]]);;

(* ------------------------------------------------------------------------- *)
(* The residue theorem on the rectangle [9/20,2] x [-Th,Th], for the set     *)
(* of the point 1 and the zeros of f in Re s > 0 with |Im s| < Th, if the    *)
(* zeros of f in Re s > 0 have the real part 1/2 and f has no zero on the    *)
(* upper and the lower side. These points are inside (their real parts       *)
(* are 1 and 1/2). The integrand is differentiable at the other points of    *)
(* the closed rectangle: a zero of f with |Im s| < Th is in the set, and a   *)
(* point with |Im s| = Th is u + i Th or u - i Th, u its real part. The      *)
(* residues are those of VK_LD_RESIDUE; f has no zero at 1, so the residue   *)
(* there is e k(1), and their sum is e k(1) minus the sum of m(rho) k(rho)   *)
(* over the zeros, where m(rho) = vk_order f rho.                            *)
(* ------------------------------------------------------------------------- *)

let VK_LD_RESIDUES = prove
 (`!m K f e k Th.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
        k holomorphic_on {s | Re s > &0} /\ &0 < Th /\
        (!u. &9 / &20 <= u /\ u <= &2
             ==> ~(f(Cx u + ii * Cx Th) = Cx(&0)) /\
                 ~(f(Cx u - ii * Cx Th) = Cx(&0)))
        ==> ((\s. (Cx e / (s - Cx(&1)) - complex_derivative f s / f s) * k s)
             has_path_integral
             Cx(&2) * Cx pi * ii *
             (Cx e * k(Cx(&1)) -
              vsum {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th}
                   (\z. Cx(&(vk_order f z)) * k z)))
            (rh_rectangle_path (&9 / &20) (&2) (--Th) Th)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Zs = {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th}` THEN
  SUBGOAL_THEN
   `FINITE(Zs:complex->bool) /\
    (!z. z IN Zs <=> f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Zs" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC VK_LD_ZEROS_FINITE THEN
    MAP_EVERY EXISTS_TAC [`m:num`; `K:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(f(Cx(&1)) = Cx(&0))` ASSUME_TAC THENL
   [ASM_MESON_TAC[RE_CX; REAL_ARITH `&0 < &1 /\ ~(&1 = &1 / &2)`];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\s. (Cx e / (s - Cx(&1)) - complex_derivative f s / f s) * k s`;
    `\z. ((if z = Cx(&1) then Cx e else Cx(&0)) - Cx(&(vk_order f z))) *
         k z`;
    `Cx(&1) INSERT Zs`; `&9 / &20:real`; `&2:real`; `--Th:real`; `Th:real`]
   RH_RECTANGLE_RESIDUES) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; IN_INSERT] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      X_GEN_TAC `z:complex` THEN STRIP_TAC THENL
       [ASM_REWRITE_TAC[RE_CX; IM_CX] THEN ASM_REAL_ARITH_TAC;
        SUBGOAL_THEN `Re z = &1 / &2` MP_TAC THENL
         [ASM_MESON_TAC[]; ASM_REAL_ARITH_TAC]];
      X_GEN_TAC `z:complex` THEN
      REWRITE_TAC[TAUT `~(a \/ b) <=> ~a /\ ~b`] THEN STRIP_TAC THEN
      MATCH_MP_TAC VK_LD_DIFFERENTIABLE THEN
      MAP_EVERY EXISTS_TAC [`m:num`; `K:real`] THEN ASM_REWRITE_TAC[] THEN
      (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
      ASM_CASES_TAC `abs(Im z) < Th` THENL
       [ASM_MESON_TAC[REAL_ARITH `&9 / &20 <= r ==> &0 < r`]; ALL_TAC] THEN
      SUBGOAL_THEN
       `z = Cx(Re z) + ii * Cx Th \/ z = Cx(Re z) - ii * Cx Th`
      MP_TAC THENL
       [REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_SUB; IM_SUB; RE_CX; IM_CX;
                    RE_MUL_II; IM_MUL_II] THEN
        ASM_REAL_ARITH_TAC;
        DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN ASM_SIMP_TAC[]];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC VK_LD_RESIDUE THEN
      MAP_EVERY EXISTS_TAC [`m:num`; `K:real`] THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC) THEN
      SIMP_TAC[RE_CX; REAL_LT_01]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REPEAT AP_TERM_TAC THEN
  ASM_SIMP_TAC[VSUM_CLAUSES] THEN
  FIRST_ASSUM(MP_TAC o SPEC `Cx(&1)` o MATCH_MP VK_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:real`
   (SUBST1_TAC o last o CONJUNCTS)) THEN
  REWRITE_TAC[COMPLEX_SUB_RZERO;
              COMPLEX_RING `a + b = a - c <=> b = --c`; GSYM VSUM_NEG] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `z:complex` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN COND_CASES_TAC THENL
   [ASM_MESON_TAC[]; CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* An integral over the boundary of a rectangle is the sum of the integrals  *)
(* over the four sides, and these exist (PATH_INTEGRABLE_JOIN,               *)
(* PATH_INTEGRAL_JOIN).                                                      *)
(* ------------------------------------------------------------------------- *)

let VK_RECTANGLE_SIDES = prove
 (`!f i a b c d.
        (f has_path_integral i) (rh_rectangle_path a b c d)
        ==> f path_integrable_on linepath(Cx a + ii * Cx c,Cx b + ii * Cx c) /\
            f path_integrable_on linepath(Cx b + ii * Cx c,Cx b + ii * Cx d) /\
            f path_integrable_on linepath(Cx b + ii * Cx d,Cx a + ii * Cx d) /\
            f path_integrable_on linepath(Cx a + ii * Cx d,Cx a + ii * Cx c) /\
            path_integral (linepath(Cx a + ii * Cx c,Cx b + ii * Cx c)) f +
            path_integral (linepath(Cx b + ii * Cx c,Cx b + ii * Cx d)) f +
            path_integral (linepath(Cx b + ii * Cx d,Cx a + ii * Cx d)) f +
            path_integral (linepath(Cx a + ii * Cx d,Cx a + ii * Cx c)) f = i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_rectangle_path] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PATH_INTEGRAL_UNIQUE) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP HAS_PATH_INTEGRAL_INTEGRABLE) THEN
  SIMP_TAC[PATH_INTEGRABLE_JOIN; VALID_PATH_JOIN; VALID_PATH_LINEPATH;
           PATHSTART_JOIN; PATHFINISH_JOIN; PATHSTART_LINEPATH;
           PATHFINISH_LINEPATH] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[PATH_INTEGRAL_JOIN; PATH_INTEGRABLE_JOIN; VALID_PATH_JOIN;
               VALID_PATH_LINEPATH; PATHSTART_JOIN; PATHFINISH_JOIN;
               PATHSTART_LINEPATH; PATHFINISH_LINEPATH]);;

(* ------------------------------------------------------------------------- *)
(* The upper and the lower side of the rectangle, at the height t = Th or    *)
(* t = -Th, where Th >= 2. If |f'/f(u + i t)| <= B and |k(u + i t)| <= X     *)
(* for 9/20 <= u <= 2, then at a point s of the side |e/(s - 1)| <= 1, as    *)
(* |e| <= 1, and the integrand is at most (B + 1) X; the side has a length   *)
(* of at most 2 (VK_LD_HORIZONTAL_EDGE, by SIDE_INTEGRAL_BOUND of            *)
(* Sieve/perron.ml). For the kernel D of the trapezoid weight                *)
(* |D(s)| <= 2 (x + 1)^3 / Th^2 on both sides by VK_KERNEL_BOUND2, as |s|    *)
(* and |s + 1| are at least Th (VK_KERNEL_HORIZONTAL).                       *)
(* ------------------------------------------------------------------------- *)

let VK_KERNEL_HORIZONTAL = prove
 (`!x Th s. &1 <= x /\ &2 <= Th /\ &9 / &20 <= Re s /\ Re s <= &2 /\
           abs(Im s) = Th
           ==> norm(vk_kernel x s) <= &2 * (x + &1) pow 3 / Th pow 2`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&2 * exp((Re s + &1) * log(x + &1)) /
              norm(s * (s + Cx(&1)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VK_KERNEL_BOUND2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  REWRITE_TAC[REAL_EXP_POS_LE; REAL_LE_INV_EQ; NORM_POS_LE] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `(x + &1) pow 3 = exp(&3 * log(x + &1))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_EXP_N; EXP_LOG;
                   REAL_ARITH `&1 <= x ==> &0 < x + &1`];
      REWRITE_TAC[REAL_EXP_MONO_LE] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; REAL_POW_2] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    MP_TAC(SPEC `s:complex` COMPLEX_NORM_GE_RE_IM) THEN
    MP_TAC(SPEC `s + Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[IM_ADD; IM_CX; REAL_ADD_RID] THEN ASM_REAL_ARITH_TAC]);;

let VK_LD_HORIZONTAL_EDGE = prove
 (`!f e k Th B X t a b.
        abs e <= &1 /\ &2 <= Th /\ abs t = Th /\
        &9 / &20 <= a /\ a <= &2 /\ &9 / &20 <= b /\ b <= &2 /\
        (!u. &9 / &20 <= u /\ u <= &2
             ==> norm(complex_derivative f (Cx u + ii * Cx t) /
                      f(Cx u + ii * Cx t)) <= B /\
                 norm(k(Cx u + ii * Cx t)) <= X) /\
        (\s. (Cx e / (s - Cx(&1)) - complex_derivative f s / f s) * k s)
        path_integrable_on linepath(Cx a + ii * Cx t,Cx b + ii * Cx t)
        ==> norm(path_integral (linepath(Cx a + ii * Cx t,Cx b + ii * Cx t))
                   (\s. (Cx e / (s - Cx(&1)) - complex_derivative f s / f s) *
                        k s))
            <= &2 * (B + &1) * X`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SIDE_INTEGRAL_BOUND THEN
  EXISTS_TAC `(B + &1) * X` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= B /\ &0 <= X` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `&2:real`) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MESON_TAC[NORM_POS_LE; REAL_LE_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (B + &1) * X` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:complex` THEN
    DISCH_THEN(MP_TAC o MATCH_MP SEGMENT_COMPONENTS) THEN
    REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `&9 / &20 <= Re s /\ Re s <= &2 /\ Im s = t`
    STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `s = Cx(Re s) + ii * Cx t` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                      IM_MUL_II] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Re s`) THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN STRIP_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm a <= &1 /\ norm b <= B ==> norm(a - b:complex) <= B + &1`) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX] THEN
    SUBGOAL_THEN `&1 <= norm(s - Cx(&1))` ASSUME_TAC THENL
     [MP_TAC(SPEC `s - Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
      REWRITE_TAC[IM_SUB; IM_CX; REAL_SUB_RZERO] THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= n ==> &0 < n`] THEN
      ASM_REAL_ARITH_TAC];
    REWRITE_TAC[COMPLEX_RING `(b + i) - (a + i) = b - a:complex`;
                GSYM CX_SUB; COMPLEX_NORM_CX] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `((B + &1) * X) * &2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The explicit formula for any kernel k. The integral over the boundary     *)
(* of the rectangle (VK_LD_RESIDUES) is the sum of the integrals over the    *)
(* four sides (VK_RECTANGLE_SIDES), and the upper and the lower side give    *)
(* at most 2 (B + 1) X each (VK_LD_HORIZONTAL_EDGE). So the integral over    *)
(* the right side differs from 2 pi i times                                  *)
(*     e k(1) - (sum of m(rho) k(rho) over the zeros with |Im rho| < Th)     *)
(* by at most 4 (B + 1) X plus the integral over the left side. Perron's     *)
(* formula is not in this: for a given kernel it evaluates the integral      *)
(* over the right side.                                                      *)
(* ------------------------------------------------------------------------- *)

let VK_LD_EXPLICIT = prove
 (`!m K f e k Th B X.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
        k holomorphic_on {s | Re s > &0} /\ abs e <= &1 /\ &2 <= Th /\
        (!u. &9 / &20 <= u /\ u <= &2
             ==> ~(f(Cx u + ii * Cx Th) = Cx(&0)) /\
                 ~(f(Cx u - ii * Cx Th) = Cx(&0)) /\
                 norm(complex_derivative f (Cx u + ii * Cx Th) /
                      f(Cx u + ii * Cx Th)) <= B /\
                 norm(complex_derivative f (Cx u - ii * Cx Th) /
                      f(Cx u - ii * Cx Th)) <= B /\
                 norm(k(Cx u + ii * Cx Th)) <= X /\
                 norm(k(Cx u - ii * Cx Th)) <= X)
        ==> norm(path_integral
                   (linepath(Cx(&2) + ii * Cx(--Th),Cx(&2) + ii * Cx Th))
                   (\s. (Cx e / (s - Cx(&1)) - complex_derivative f s / f s) *
                        k s) -
                 Cx(&2) * Cx pi * ii *
                 (Cx e * k(Cx(&1)) -
                  vsum {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th}
                       (\z. Cx(&(vk_order f z)) * k z)))
            <= &4 * (B + &1) * X +
               norm(path_integral
                     (linepath(Cx(&9 / &20) + ii * Cx Th,
                               Cx(&9 / &20) + ii * Cx(--Th)))
                     (\s. (Cx e / (s - Cx(&1)) -
                           complex_derivative f s / f s) * k s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `K:real`; `f:complex->complex`; `e:real`;
                `k:complex->complex`; `Th:real`] VK_LD_RESIDUES) THEN
  ASM_SIMP_TAC[REAL_ARITH `&2 <= Th ==> &0 < Th`] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP VK_RECTANGLE_SIDES) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm ib <= &2 * y /\ norm it <= &2 * y
    ==> norm(ir - (ib + ir + it + il):complex) <= &4 * y + norm il`) THEN
  CONJ_TAC THEN MATCH_MP_TAC VK_LD_HORIZONTAL_EDGE THEN
  EXISTS_TAC `Th:real` THEN
  ASM_SIMP_TAC[CX_NEG; COMPLEX_MUL_RNEG; GSYM complex_sub] THEN
  ASM_REWRITE_TAC[GSYM CX_NEG; complex_sub; GSYM COMPLEX_MUL_RNEG] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A path integral over a segment is bounded by the integral of a bound g    *)
(* for the integrand (INTEGRAL_NORM_BOUND_INTEGRAL); if g has a primitive G  *)
(* on [0,1], that is G(1) - G(0).                                            *)
(* ------------------------------------------------------------------------- *)

let VK_LINE_INTEGRAL_BOUND = prove
 (`!f a b g G.
        f path_integrable_on linepath(a,b) /\
        (!t. &0 <= t /\ t <= &1
             ==> norm(f(linepath(a,b) (lift t))) * norm(b - a) <= g t /\
                 (G has_real_derivative g t)
                 (atreal t within real_interval[&0,&1]))
        ==> norm(path_integral (linepath(a,b)) f) <= G(&1) - G(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:real->real`; `g:real->real`; `&0`; `&1`]
        REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ASM_SIMP_TAC[IN_REAL_INTERVAL; REAL_POS] THEN
  REWRITE_TAC[HAS_REAL_INTEGRAL; LIFT_NUM] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP HAS_PATH_INTEGRAL_INTEGRAL) THEN
  REWRITE_TAC[HAS_PATH_INTEGRAL_LINEPATH] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\x. (f:complex->complex)(linepath(a,b) x) * (b - a)`;
                 `lift o (g:real->real) o drop`;
                 `interval[vec 0:real^1,vec 1]`]
        INTEGRAL_NORM_BOUND_INTEGRAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[integrable_on];
      ASM_MESON_TAC[integrable_on];
      X_GEN_TAC `t:real^1` THEN
      REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; o_THM; LIFT_DROP;
                  COMPLEX_NORM_MUL] THEN
      STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `drop t`) THEN
      ASM_REWRITE_TAC[LIFT_DROP] THEN SIMP_TAC[]];
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE)) THEN
    REWRITE_TAC[LIFT_DROP]]);;

(* ------------------------------------------------------------------------- *)
(* The left side of the rectangle, on the line Re s = 9/20, for an           *)
(* admissible f whose zeros in Re s > 0 have the real part 1/2 and for       *)
(* |e| <= 1. Here L(u) = log K + (m + 1) log(u + 2) and E = (x + 1)^(9/20).  *)
(* VK_LOG_LINEAR: for 2 <= a <= b the number log K + (m + 1) log a is at     *)
(* least 1/2 and at most log K + (m + 1) log b.                              *)
(* VK_LD_BOUND_LEFT: the first factor of the integrand. At s = 9/20 + i t,   *)
(* |e/(s - 1)| <= 2, which is at most 4 L(|t|), and |f'/f(s)| <= C L(|t|)    *)
(* (VK_LD_LEFT).                                                             *)
(* VK_KERNEL_BOUND_LEFT: the kernel. |D(s)| <= E / |s| (VK_KERNEL_BOUND1)    *)
(* and |D(s)| <= 2 (x + 1) E / |s (s + 1)| (VK_KERNEL_BOUND2), with |s| and  *)
(* |s + 1| at least (|t| + 2) / 7.                                           *)
(* VK_LD_LEFT_PIECE, for any kernel k that is holomorphic in Re s > 0: the   *)
(* integral from 9/20 + i d Y to 9/20 + i d Th, d = 1 or -1, 0 <= Y <= Th.   *)
(* No pole lies on the line (VK_LD_CONTINUOUS_LEFT). If |k| <= b(u) at the   *)
(* points 9/20 + i d u, Y <= u <= Th, and H is a primitive of L(u) b(u) on   *)
(* [Y,Th], the integral is at most C (H(Th) - H(Y)): the point of parameter  *)
(* t is 9/20 + i d u with u = Y + (Th - Y) t, the integrand times the length *)
(* Th - Y is at most C L(u) b(u) (Th - Y) there, and this is the derivative  *)
(* of C H(Y + (Th - Y) t) (VK_LINE_INTEGRAL_BOUND).                          *)
(* VK_LD_LEFT_HALF: the integral from 9/20 to 9/20 + i d Th, cut at a height *)
(* Y. Up to Y the kernel is at most 98 E / (u + 2), and L(u) / (u + 2) has   *)
(* the primitive log K log(u + 2) + (m + 1) log^2(u + 2) / 2; from Y on it   *)
(* is at most 98 (x + 1) E / (u + 2)^2, and L(u) / (u + 2)^2 has the         *)
(* primitive -(log K + (m + 1) (log(u + 2) + 1)) / (u + 2). So the integral  *)
(* is at most                                                                *)
(*     C E (log(Y + 2) L(Y)                                                  *)
(*          + (x + 1) (log K + (m + 1) (log(Y + 2) + 1))                     *)
(*            (1/(Y + 2) - 1/(Th + 2))).                                     *)
(* VK_LD_LEFT_CUT, for any kernel k that is holomorphic in Re s > 0: the     *)
(* side is cut in the middle. The integral over it, from 9/20 + i Th down    *)
(* to 9/20 - i Th, is the integral from 9/20 to 9/20 - i Th less the         *)
(* integral from 9/20 to 9/20 + i Th (PATH_INTEGRAL_SPLIT,                   *)
(* PATH_INTEGRAL_REVERSE_LINEPATH).                                          *)
(* VK_LD_LEFT_EDGE: the two halves, so that the bound is the same with 2 C.  *)
(* For Y = Th its second term is 0; for Y = x it is at most                  *)
(* C E (log K + (m + 1) (log(x + 2) + 1)), whatever the height Th.           *)
(* VK_LEFT_EDGE: the case of Z with Y = Th, where m = 2, K = 12, e = 1 and   *)
(* the integrand is vk_integrand x (VK_INTEGRAND_LD);                        *)
(* log(Th + 2) <= 2 log Th and log 12 <= 4 log Th for Th >= 2 (VK_LOG_LE).   *)
(* ------------------------------------------------------------------------- *)

let VK_LOG_LINEAR = prove
 (`!m K a b.
        &1 <= K /\ &2 <= a /\ a <= b
        ==> &1 / &2 <= log K + (&m + &1) * log a /\
            log K + (&m + &1) * log a <= log K + (&m + &1) * log b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= log K /\ &1 / &2 <= log a /\ log a <= log b`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
      TRANS_TAC REAL_LE_TRANS `log(&2)` THEN REWRITE_TAC[LOG_2_BOUNDS] THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &m * log a /\ &m * log a <= &m * log b` MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_LMUL] THEN
    REWRITE_TAC[REAL_POS] THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

let VK_LD_BOUND_LEFT = prove
 (`?C. &0 <= C /\
       !m K f e.
          vk_admissible m K f /\
          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
          abs e <= &1
          ==> !t. norm(Cx e / ((Cx(&9 / &20) + ii * Cx t) - Cx(&1)) -
                       complex_derivative f (Cx(&9 / &20) + ii * Cx t) /
                       f(Cx(&9 / &20) + ii * Cx t))
                  <= C * (log K + (&m + &1) * log(abs t + &2))`,
  X_CHOOSE_TAC `C0:real` VK_LD_LEFT THEN EXISTS_TAC `&4 + abs C0` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `t:real` THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [vk_admissible]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `K:real`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `t:real`) THEN
  ABBREV_TAC `s = Cx(&9 / &20) + ii * Cx t` THEN
  SUBGOAL_THEN `&1 / &2 <= norm(s - Cx(&1))` ASSUME_TAC THENL
   [MP_TAC(SPEC `s - Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN EXPAND_TAC "s" THEN
    REWRITE_TAC[RE_SUB; RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `K:real`; `abs t + &2`; `abs t + &2`]
    VK_LOG_LINEAR) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  ABBREV_TAC `l = log K + (&m + &1) * log(abs t + &2)` THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm a <= p /\ norm b <= q ==> norm(a - b:complex) <= p + q`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 / &2 <= n ==> &0 < n`] THEN
    ASM_REAL_ARITH_TAC;
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `n <= c ==> c <= d ==> n <= d`)) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC]);;

let VK_KERNEL_BOUND_LEFT = prove
 (`!x t. &1 <= x
         ==> norm(vk_kernel x (Cx(&9 / &20) + ii * Cx t))
             <= exp(&9 / &20 * log(x + &1)) * &9 / (abs t + &2) /\
             norm(vk_kernel x (Cx(&9 / &20) + ii * Cx t))
             <= exp(&9 / &20 * log(x + &1)) * &98 * (x + &1) /
                (abs t + &2) pow 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `s = Cx(&9 / &20) + ii * Cx t` THEN
  SUBGOAL_THEN `Re s = &9 / &20 /\ Im s = t` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(abs t + &2) / &7 <= norm(s:complex) /\
    (abs t + &2) / &7 <= norm(s + Cx(&1))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `s:complex` COMPLEX_NORM_GE_RE_IM) THEN
    MP_TAC(SPEC `s + Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
    ASM_REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`x:real`; `s:complex`] VK_KERNEL_BOUND1) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN ASM_REWRITE_TAC[RE_CX] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_EXP_POS_LE] THEN
    TRANS_TAC REAL_LE_TRANS `inv((abs t + &2) / &7)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_INV_DIV; real_div] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN
      REAL_ARITH_TAC];
    MP_TAC(SPECL [`x:real`; `s:complex`] VK_KERNEL_BOUND2) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
    ASM_SIMP_TAC[REAL_ARITH `(&9 / &20 + &1) * l = &9 / &20 * l + l`;
                 REAL_EXP_ADD; EXP_LOG;
                 REAL_ARITH `&1 <= x ==> &0 < x + &1`] THEN
    REWRITE_TAC[real_div; COMPLEX_NORM_MUL; REAL_INV_MUL; REAL_ARITH
     `&2 * (e * y) * p * q <= e * &98 * y * r <=>
      (e * y) * &2 * p * q <= (e * y) * &98 * r`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&98 * inv((abs t + &2) pow 2) =
      &2 * inv((abs t + &2) / &7) * inv((abs t + &2) / &7)`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_INV_DIV; real_div; REAL_POW_2; REAL_INV_MUL] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_LE_INV_EQ; NORM_POS_LE] THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC]);;

let VK_LD_LEFT_PIECE =
  let lemma = prove
   (`!Y Th t. Y <= Th /\ &0 <= t /\ t <= &1
              ==> Y <= Y + (Th - Y) * t /\ Y + (Th - Y) * t <= Th`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`Th - Y:real`; `t:real`] REAL_LE_MUL) THEN
    MP_TAC(ISPECL [`Th - Y:real`; `&1 - t`] REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC) in
  prove
   (`?C. &0 <= C /\
         !m K f e.
            vk_admissible m K f /\
            (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
            abs e <= &1
            ==> !k b H Y Th d.
                  k holomorphic_on {s | Re s > &0} /\
                  &0 <= Y /\ Y <= Th /\ abs d = &1 /\
                  (!u. Y <= u /\ u <= Th
                       ==> norm(k(Cx(&9 / &20) + ii * Cx(d * u))) <= b u /\
                           (H has_real_derivative
                            (log K + (&m + &1) * log(u + &2)) * b u)
                           (atreal u within real_interval[Y,Th]))
                  ==> norm(path_integral
                            (linepath(Cx(&9 / &20) + ii * Cx(d * Y),
                                      Cx(&9 / &20) + ii * Cx(d * Th)))
                            (\s. (Cx e / (s - Cx(&1)) -
                                  complex_derivative f s / f s) * k s))
                      <= C * (H Th - H Y)`,
    X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC VK_LD_BOUND_LEFT THEN
    EXISTS_TAC `C:real` THEN ASM_REWRITE_TAC[] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`m:num`; `K:real`; `f:complex->complex`; `e:real`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\s. (Cx e / (s - Cx(&1)) - complex_derivative f s / f s) *
           (k:complex->complex) s`;
      `Cx(&9 / &20) + ii * Cx(d * Y)`; `Cx(&9 / &20) + ii * Cx(d * Th)`;
      `\t. ((C * (log K + (&m + &1) * log((Y + (Th - Y) * t) + &2))) *
            b(Y + (Th - Y) * t)) * (Th - Y)`;
      `\t. C * (H:real->real)(Y + (Th - Y) * t)`]
     VK_LINE_INTEGRAL_BOUND) THEN
    REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO; REAL_ADD_RID; REAL_SUB_ADD2;
                GSYM REAL_SUB_LDISTRIB] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_LINEPATH THEN
      MATCH_MP_TAC VK_LD_CONTINUOUS_LEFT THEN
      MAP_EVERY EXISTS_TAC [`m:num`; `K:real`] THEN
      ASM_REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`Y:real`; `Th:real`; `t:real`] lemma) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `u:real = Y + (Th - Y) * t` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:real` o
      check (is_imp o snd o dest_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `linepath(Cx(&9 / &20) + ii * Cx(d * Y),
                 Cx(&9 / &20) + ii * Cx(d * Th)) (lift t) =
        Cx(&9 / &20) + ii * Cx(d * u)`
      SUBST1_TAC THENL
       [EXPAND_TAC "u" THEN
        REWRITE_TAC[linepath; LIFT_DROP; COMPLEX_CMUL; CX_SUB; CX_MUL;
                    CX_ADD] THEN
        CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      SIMP_TAC[REAL_LE_MUL; NORM_POS_LE] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `(d:real) * u`) THEN
        ASM_REWRITE_TAC[REAL_ABS_MUL; REAL_MUL_LID] THEN
        ASM_SIMP_TAC[REAL_ARITH `&0 <= Y /\ Y <= u ==> abs u = u`];
        REWRITE_TAC[COMPLEX_RING
                     `(a + ii * p) - (a + ii * q) = ii * (p - q)`;
                    GSYM CX_SUB; COMPLEX_NORM_MUL; COMPLEX_NORM_II;
                    COMPLEX_NORM_CX; REAL_MUL_LID; GSYM REAL_SUB_LDISTRIB;
                    REAL_ABS_MUL] THEN
        ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
      MP_TAC(ISPECL
       [`\t:real. Y + (Th - Y) * t`; `H:real->real`; `Th - Y:real`;
        `(log K + (&m + &1) * log(u + &2)) * (b:real->real) u`;
        `t:real`; `real_interval[&0,&1]`] REAL_DIFF_CHAIN_WITHIN) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [REAL_DIFF_TAC THEN REAL_ARITH_TAC;
          MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_SUBSET THEN
          EXISTS_TAC `real_interval[Y,Th]` THEN ASM_REWRITE_TAC[] THEN
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_REAL_INTERVAL] THEN
          ASM_SIMP_TAC[lemma]];
        DISCH_THEN(MP_TAC o SPEC `C:real` o
          MATCH_MP HAS_REAL_DERIVATIVE_LMUL_WITHIN) THEN
        REWRITE_TAC[o_DEF; GSYM REAL_MUL_ASSOC]]]);;

let VK_LD_LEFT_HALF = prove
 (`?C. &0 <= C /\
       !m K f e.
          vk_admissible m K f /\
          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
          abs e <= &1
          ==> !x Y Th d.
                &1 <= x /\ &0 <= Y /\ Y <= Th /\ &0 < Th /\ abs d = &1
                ==> norm(path_integral
                          (linepath(Cx(&9 / &20),
                                    Cx(&9 / &20) + ii * Cx(d * Th)))
                          (\s. (Cx e / (s - Cx(&1)) -
                                complex_derivative f s / f s) *
                               vk_kernel x s))
                    <= C * exp(&9 / &20 * log(x + &1)) *
                       (log(Y + &2) * (log K + (&m + &1) * log(Y + &2)) +
                        (x + &1) *
                        (log K + (&m + &1) * (log(Y + &2) + &1)) *
                        (inv(Y + &2) - inv(Th + &2)))`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC VK_LD_LEFT_PIECE THEN
  EXISTS_TAC `&98 * C` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [vk_admissible]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`; `e:real`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `vk_kernel x`) THEN
  SUBGOAL_THEN
   `&0 <= exp(&9 / &20 * log(x + &1)) /\ &0 < x /\ &0 <= &m + &1 /\
    &0 <= log K /\ &0 <= log(&2) /\ &0 <= log(Y + &2) /\
    log(Y + &2) <= log(Th + &2) /\ &0 <= inv(Th + &2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_POS_LE; REAL_LE_INV_EQ] THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC LOG_POS) THEN TRY(MATCH_MP_TAC LOG_MONO_LE_IMP) THEN
    MP_TAC(SPEC `m:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `E = exp(&9 / &20 * log(x + &1))` THEN
  ABBREV_TAC `c = &m + &1` THEN ABBREV_TAC `lk = log K` THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL
     [`\u. E * &98 * (x + &1) / (u + &2) pow 2`;
      `\u. --(E * &98 * (x + &1)) * (lk + c * (log(u + &2) + &1)) /
           (u + &2)`;
      `Y:real`; `Th:real`; `d:real`] th) THEN
    MP_TAC(SPECL
     [`\u. E * &98 / (u + &2)`;
      `\u. (E * &98) * (lk * log(u + &2) + c * log(u + &2) pow 2 / &2)`;
      `&0`; `Y:real`; `d:real`] th)) THEN
  ASM_SIMP_TAC[VK_KERNEL_HOLOMORPHIC; REAL_LE_REFL; REAL_MUL_RZERO;
               COMPLEX_MUL_RZERO; COMPLEX_ADD_RID; REAL_ADD_LID] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `u:real` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`x:real`; `(d:real) * u`] VK_KERNEL_BOUND_LEFT) THEN
      ASM_REWRITE_TAC[REAL_ABS_MUL; REAL_MUL_LID] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= u ==> abs u = u`] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[real_div] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN
      ASM_REAL_ARITH_TAC;
      REAL_DIFF_TAC THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1] THEN
      SUBGOAL_THEN `~(u + &2 = &0)` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]];
    DISCH_THEN(LABEL_TAC "head")] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `u:real` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`x:real`; `(d:real) * u`] VK_KERNEL_BOUND_LEFT) THEN
      ASM_REWRITE_TAC[REAL_ABS_MUL; REAL_MUL_LID] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= Y /\ Y <= u ==> abs u = u`];
      REAL_DIFF_TAC THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1] THEN
      SUBGOAL_THEN `~(u + &2 = &0)` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]];
    DISCH_THEN(LABEL_TAC "tail")] THEN
  MP_TAC(ISPECL
   [`\s. (Cx e / (s - Cx(&1)) - complex_derivative f s / f s) *
         vk_kernel x s`;
    `Cx(&9 / &20)`; `Cx(&9 / &20) + ii * Cx(d * Th)`;
    `Cx(&9 / &20) + ii * Cx(d * Y)`; `Y / Th:real`] PATH_INTEGRAL_SPLIT) THEN
  ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ;
               REAL_MUL_LID] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_CMUL; COMPLEX_RING `(a + b) - a = b:complex`;
                  CX_MUL; CX_DIV] THEN
      SUBGOAL_THEN `~(Cx Th = Cx(&0))` MP_TAC THENL
       [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC;
        CONV_TAC COMPLEX_FIELD];
      MATCH_MP_TAC VK_LD_CONTINUOUS_LEFT THEN
      MAP_EVERY EXISTS_TAC [`m:num`; `K:real`] THEN
      ASM_SIMP_TAC[VK_KERNEL_HOLOMORPHIC; ETA_AX] THEN
      REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "tail" MP_TAC THEN REMOVE_THEN "head" MP_TAC THEN
  REWRITE_TAC[real_div] THEN
  ABBREV_TAC `a = log(Y + &2)` THEN ABBREV_TAC `a' = log(Th + &2)` THEN
  ABBREV_TAC `p = inv(Y + &2)` THEN ABBREV_TAC `q = inv(Th + &2)` THEN
  SUBGOAL_THEN
   `(E * &98) * (lk * a + c * a pow 2 * inv(&2)) -
    (E * &98) * (lk * log(&2) + c * log(&2) pow 2 * inv(&2))
    <= (E * &98) * a * (lk + c * a) /\
    --(E * &98 * (x + &1)) * (lk + c * (a' + &1)) * q -
    --(E * &98 * (x + &1)) * (lk + c * (a + &1)) * p
    <= (E * &98) * (x + &1) * (lk + c * (a + &1)) * (p - q)`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH
       `&0 <= w * y /\ w * x <= w * z ==> w * x - w * y <= w * z`) THEN
      CONJ_TAC THENL
       [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
        TRY(MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC) THEN
        REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
        REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MP_TAC(ISPECL [`c:real`; `(a:real) pow 2`] REAL_LE_MUL) THEN
        ASM_REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC];
      SUBGOAL_THEN `&0 <= (E * &98 * (x + &1)) * q * c * (a' - a)`
      MP_TAC THENL
       [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
        ASM_REAL_ARITH_TAC;
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN(MP_TAC o MATCH_MP REAL_LE_LMUL o
    CONJ (ASSUME `&0 <= C`))) THEN
  CONV_TAC NORM_ARITH);;

let VK_LOG_LE = prove
 (`!k x y. &2 <= x /\ &0 < y /\ y <= x pow k ==> log y <= &k * log x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM LOG_POW; REAL_ARITH `&2 <= x ==> &0 < x`] THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[]);;

let VK_LD_LEFT_CUT = prove
 (`!m K f e k Th.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
        k holomorphic_on {s | Re s > &0}
        ==> path_integral
              (linepath(Cx(&9 / &20) + ii * Cx Th,
                        Cx(&9 / &20) + ii * Cx(--Th)))
              (\s. (Cx e / (s - Cx(&1)) - complex_derivative f s / f s) *
                   k s) =
            path_integral
              (linepath(Cx(&9 / &20),Cx(&9 / &20) + ii * Cx(--Th)))
              (\s. (Cx e / (s - Cx(&1)) - complex_derivative f s / f s) *
                   k s) -
            path_integral
              (linepath(Cx(&9 / &20),Cx(&9 / &20) + ii * Cx Th))
              (\s. (Cx e / (s - Cx(&1)) - complex_derivative f s / f s) *
                   k s)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `g = \s. (Cx e / (s - Cx(&1)) - complex_derivative f s / f s) *
            (k:complex->complex) s` THEN
  SUBGOAL_THEN
   `!p q. Re p = &9 / &20 /\ Re q = &9 / &20
          ==> (g:complex->complex) continuous_on segment[p,q]`
  ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC VK_LD_CONTINUOUS_LEFT THEN
    MAP_EVERY EXISTS_TAC [`m:num`; `K:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`g:complex->complex`; `Cx(&9 / &20) + ii * Cx Th`;
    `Cx(&9 / &20) + ii * Cx(--Th)`; `Cx(&9 / &20)`; `&1 / &2`]
   PATH_INTEGRAL_SPLIT) THEN
  ANTS_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV THEN CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_CMUL; CX_NEG; CX_DIV] THEN CONV_TAC COMPLEX_FIELD;
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`g:complex->complex`; `Cx(&9 / &20) + ii * Cx Th`; `Cx(&9 / &20)`]
   PATH_INTEGRAL_REVERSE_LINEPATH) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING]);;

let VK_LD_LEFT_EDGE = prove
 (`?C. !m K f e.
          vk_admissible m K f /\
          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
          abs e <= &1
          ==> !x Y Th.
                &1 <= x /\ &0 <= Y /\ Y <= Th /\ &0 < Th
                ==> norm(path_integral
                          (linepath(Cx(&9 / &20) + ii * Cx Th,
                                    Cx(&9 / &20) + ii * Cx(--Th)))
                          (\s. (Cx e / (s - Cx(&1)) -
                                complex_derivative f s / f s) *
                               vk_kernel x s))
                    <= C * exp(&9 / &20 * log(x + &1)) *
                       (log(Y + &2) * (log K + (&m + &1) * log(Y + &2)) +
                        (x + &1) *
                        (log K + (&m + &1) * (log(Y + &2) + &1)) *
                        (inv(Y + &2) - inv(Th + &2)))`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC VK_LD_LEFT_HALF THEN
  EXISTS_TAC `&2 * C` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`; `e:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`x:real`; `Y:real`; `Th:real`; `&1`] th) THEN
    MP_TAC(SPECL [`x:real`; `Y:real`; `Th:real`; `-- &1`] th)) THEN
  ASM_REWRITE_TAC[REAL_MUL_LID; REAL_MUL_LNEG; REAL_ABS_NEG; REAL_ABS_NUM] THEN
  MP_TAC(ISPECL
   [`m:num`; `K:real`; `f:complex->complex`; `e:real`; `vk_kernel x`;
    `Th:real`] VK_LD_LEFT_CUT) THEN
  ASM_SIMP_TAC[VK_KERNEL_HOLOMORPHIC; REAL_ARITH `&1 <= x ==> &0 < x`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(NORM_ARITH
   `d = &2 * e
    ==> norm b <= e ==> norm a <= e ==> norm(b - a:complex) <= d`) THEN
  REAL_ARITH_TAC);;

let VK_LEFT_EDGE = prove
 (`?C. !x Th. &1 <= x /\ &2 <= Th
              ==> norm(path_integral
                        (linepath(Cx(&9 / &20) + ii * Cx Th,
                                  Cx(&9 / &20) + ii * Cx(--Th)))
                        (vk_integrand x))
                  <= C * exp(&9 / &20 * log(x + &1)) * log Th pow 2`,
  X_CHOOSE_TAC `C:real` VK_LD_LEFT_EDGE THEN
  EXISTS_TAC `&20 * abs C` THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`2`; `&12`; `rh_zeta_continuation`; `&1`]) THEN
  REWRITE_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF; REAL_ABS_NUM;
              REAL_LE_REFL] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:real`; `Th:real`; `Th:real`]) THEN
  ASM_REWRITE_TAC[VK_INTEGRAND_LD; REAL_LE_REFL; REAL_SUB_REFL;
                  REAL_MUL_RZERO; REAL_ADD_RID] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
  SUBGOAL_THEN
   `&0 <= log(Th + &2) /\ log(Th + &2) <= &2 * log Th /\
    &0 <= log(&12) /\ log(&12) <= &4 * log Th`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC VK_LOG_LE THEN ASM_REWRITE_TAC[REAL_POW_2] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `&2 * Th` THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_POS THEN REAL_ARITH_TAC;
      MATCH_MP_TAC VK_LOG_LE THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`4`; `&2`; `Th:real`] REAL_POW_LE2) THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH
   `(&20 * c) * e * l pow 2 = c * e * (&2 * l) * (&10 * l)`] THEN
  MATCH_MP_TAC REAL_LE_LMUL_ABS THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    REWRITE_TAC[REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The zeros of an admissible f whose zeros in Re s > 0 have the real part   *)
(* 1/2: their number, and the sums of m(rho) / |rho| and of m(rho) / |rho|^2 *)
(* over them. Here m(rho) is vk_order f rho and                              *)
(* L(u) = log K + (m + 1) log(u + 2).                                        *)
(* VK_LD_ZERO_RING: a zero with k <= |Im rho| < k + 1 lies in the window     *)
(* |Im s - (k + 1/2)| <= 1/2 or in the window |Im s + (k + 1/2)| <= 1/2,     *)
(* in each of which the sum of the orders is at most C L(k + 1/2)            *)
(* (VK_ZEROS_WINDOW); so the orders of the ring add up to at most            *)
(* 2 C L(k + 1). As |rho| >= (k + 1) / 3 and |rho| >= k, the sum of          *)
(* m(rho) / |rho| is at most 6 C L(k + 1) / (k + 1), and for k >= 1 the sum  *)
(* of m(rho) / |rho|^2 is at most 6 C L(k + 1) (1/k - 1/(k + 1)). The first  *)
(* two hold for k = 0 too: a zero may lie near the real axis, and K is in    *)
(* the bound.                                                                *)
(* VK_LD_RING_SUM, for any function f and any weight w: the zeros with       *)
(* M <= |Im rho| < N + 1 are those with M <= |Im rho| < N and those of the   *)
(* ring k = N if M <= N, and there are none if M > N. So, by induction on    *)
(* N, if the sum of w over the ring k is at most b(k + 1) for M <= k < N,    *)
(* the sum of w over the zeros with M <= |Im rho| < N is at most             *)
(* b(M + 1) + ... + b(N).                                                    *)
(* VK_LD_ZERO_COUNT: the weight m(rho), with b(n) = C L(N), as               *)
(* k + 3 <= N + 2 for k < N: the orders of the zeros with |Im rho| < N add   *)
(* up to at most C N L(N).                                                   *)
(* VK_LD_ZERO_HEAD: the weight m(rho) / |rho|, with b(n) = C L(N) / n: the   *)
(* sum over the zeros with |Im rho| < N is at most                           *)
(* C L(N) (1 + 1/2 + ... + 1/N), and the harmonic sum is at most             *)
(* 1 + log N <= 3 log(N + 2) (HARMONIC_LE_LOG).                              *)
(* VK_LOG_TELESCOPE: with g(k) = (l + c (log(k + 3) + 1)) / k, for c >= 0    *)
(* and k >= 1,                                                               *)
(*     (l + c log(k + 3)) (1/k - 1/(k + 1)) <= g(k) - g(k + 1),              *)
(* as log(k + 4) - log(k + 3) <= 1/(k + 3) <= 1/k.                           *)
(* VK_LD_ZERO_TAIL: the weight m(rho) / |rho|^2 over the zeros with          *)
(* N <= |Im rho| < Th, N >= 1. With l = log K, c = m + 1 and                 *)
(* b(n) = C (g(n - 1) - g(n)) the sum over the zeros with                    *)
(* N <= |Im rho| < M is at most C (g(N) - g(M)) <= C g(N) for every M        *)
(* (SUM_DIFFS), and g(N) <= 4 L(N) / N: the bound does not depend on the     *)
(* height Th.                                                                *)
(* ------------------------------------------------------------------------- *)

let VK_SUM_UNION_LE = prove
 (`!f s t:A->bool.
        FINITE s /\ FINITE t /\ (!x. x IN t ==> &0 <= f x)
        ==> sum (s UNION t) f <= sum s f + sum t f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `s UNION t:A->bool = s UNION (t DIFF s)` SUBST1_TAC THENL
   [SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_UNION; FINITE_DIFF;
               SET_RULE `DISJOINT (s:A->bool) (t DIFF s)`] THEN
  REWRITE_TAC[REAL_LE_LADD] THEN MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
  ASM_SIMP_TAC[SUBSET_DIFF; IN_DIFF]);;

let VK_LD_ZERO_RING = prove
 (`?C. &0 <= C /\
       !m K f.
          vk_admissible m K f /\
          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)
          ==> !k. FINITE {z | f z = Cx(&0) /\ &0 < Re z /\
                              &k <= abs(Im z) /\ abs(Im z) < &k + &1} /\
                  sum {z | f z = Cx(&0) /\ &0 < Re z /\
                           &k <= abs(Im z) /\ abs(Im z) < &k + &1}
                      (\z. &(vk_order f z))
                  <= C * (log K + (&m + &1) * log(&k + &3)) /\
                  sum {z | f z = Cx(&0) /\ &0 < Re z /\
                           &k <= abs(Im z) /\ abs(Im z) < &k + &1}
                      (\z. &(vk_order f z) / norm z)
                  <= C * (log K + (&m + &1) * log(&k + &3)) / (&k + &1) /\
                  (1 <= k
                   ==> sum {z | f z = Cx(&0) /\ &0 < Re z /\
                                &k <= abs(Im z) /\ abs(Im z) < &k + &1}
                           (\z. &(vk_order f z) / norm z pow 2)
                       <= C * (log K + (&m + &1) * log(&k + &3)) *
                          (inv(&k) - inv(&k + &1)))`,
  X_CHOOSE_TAC `C0:real` VK_ZEROS_WINDOW THEN
  EXISTS_TAC `&6 * abs C0` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "half")) THEN
  X_GEN_TAC `k:num` THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [vk_admissible]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `K:real`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `&k + &1 / &2` th) THEN
    MP_TAC(SPEC `--(&k + &1 / &2)` th)) THEN
  REWRITE_TAC[REAL_ABS_NEG] THEN
  SUBGOAL_THEN `abs(&k + &1 / &2) + &2 = &k + &5 / &2` SUBST1_TAC THENL
   [MP_TAC(SPEC `k:num` REAL_POS) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `Wm = {z | f z = Cx(&0) /\ &9 / &20 <= Re z /\ Re z <= &2 /\
              abs(Im z - --(&k + &1 / &2)) <= &1 / &2}` THEN
  ABBREV_TAC
   `Wp = {z | f z = Cx(&0) /\ &9 / &20 <= Re z /\ Re z <= &2 /\
              abs(Im z - (&k + &1 / &2)) <= &1 / &2}` THEN
  ABBREV_TAC
   `R = {z | f z = Cx(&0) /\ &0 < Re z /\
             &k <= abs(Im z) /\ abs(Im z) < &k + &1}` THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  ASSUME_TAC(SPEC `k:num` REAL_POS) THEN
  SUBGOAL_THEN `(R:complex->bool) SUBSET Wp UNION Wm` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["R"; "Wp"; "Wm"] THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `Re z = &1 / &2` MP_TAC THENL
     [USE_THEN "half" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(R:complex->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `Wp UNION Wm:complex->bool` THEN
    ASM_REWRITE_TAC[FINITE_UNION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`m:num`; `K:real`; `&k + &5 / &2`; `&k + &3`]
    VK_LOG_LINEAR) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `L = log K + (&m + &1) * log(&k + &3)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `sum R (\z. &(vk_order f z)) <= &2 * abs C0 * L`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `sum (Wp UNION Wm) (\z:complex. &(vk_order f z))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      ASM_REWRITE_TAC[FINITE_UNION; REAL_POS];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `sum Wp (\z:complex. &(vk_order f z)) +
      sum Wm (\z:complex. &(vk_order f z))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VK_SUM_UNION_LE THEN ASM_REWRITE_TAC[REAL_POS];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`C0:real`; `log K + (&m + &1) * log(&k + &5 / &2)`; `L:real`]
     REAL_LE_LMUL_ABS) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:complex.
        z IN R
        ==> inv(norm z) <= &3 * inv(&k + &1) /\
            (1 <= k
             ==> inv(norm z pow 2) <= &3 * (inv(&k) - inv(&k + &1)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(&k + &1) / &3 <= norm(z:complex) /\ &k <= norm z`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPEC `z:complex` COMPLEX_NORM_GE_RE_IM) THEN
      SUBGOAL_THEN `Re z = &1 / &2` MP_TAC THENL
       [USE_THEN "half" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `inv(norm(z:complex)) <= &3 * inv(&k + &1)`
    ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `inv((&k + &1) / &3)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_INV_DIV; real_div] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `inv(&k) - inv(&k + &1) = inv(&k) * inv(&k + &1)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&1 <= &k` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_2; REAL_INV_MUL;
                REAL_ARITH `&3 * a * b = a * &3 * b`] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_LE_INV_EQ; NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= abs C0 * L` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    TRANS_TAC REAL_LE_TRANS
     `(&3 * inv(&k + &1)) * sum R (\z:complex. &(vk_order f z))`;
    DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `(&3 * (inv(&k) - inv(&k + &1))) *
      sum R (\z:complex. &(vk_order f z))`] THEN
  (CONJ_TAC THENL
    [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE THEN
     ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
     FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
     STRIP_TAC THEN REWRITE_TAC[real_div] THEN
     GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
     MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS];
     REWRITE_TAC[real_div; REAL_ARITH
      `(&6 * c) * l * i = (&3 * i) * (&2 * c * l)`] THEN
     MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
     MATCH_MP_TAC REAL_LE_MUL THEN
     CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
     REWRITE_TAC[REAL_LE_INV_EQ; REAL_SUB_LE] THEN
     TRY(MATCH_MP_TAC REAL_LE_INV2) THEN
     RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_LE]) THEN
     ASM_REAL_ARITH_TAC]));;

let VK_LD_RING_SUM = prove
 (`!f (w:complex->real) b M N.
        (!k. M <= k /\ k < N
             ==> FINITE {z | f z = Cx(&0) /\ &0 < Re z /\
                             &k <= abs(Im z) /\ abs(Im z) < &k + &1} /\
                 sum {z | f z = Cx(&0) /\ &0 < Re z /\
                          &k <= abs(Im z) /\ abs(Im z) < &k + &1} w
                 <= b(k + 1))
        ==> FINITE {z | f z = Cx(&0) /\ &0 < Re z /\
                        &M <= abs(Im z) /\ abs(Im z) < &N} /\
            sum {z | f z = Cx(&0) /\ &0 < Re z /\
                     &M <= abs(Im z) /\ abs(Im z) < &N} w
            <= sum(M + 1..N) b`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[REAL_ARITH `~(abs x < &0)`; EMPTY_GSPEC; FINITE_EMPTY;
                SUM_CLAUSES; SUM_CLAUSES_NUMSEG; ADD_EQ_0; ARITH_EQ;
                REAL_LE_REFL];
    ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    STRIP_TAC] THEN
  ASM_CASES_TAC `M:num <= N` THENL
   [ALL_TAC;
    SUBGOAL_THEN
     `{z | f z = Cx(&0) /\ &0 < Re z /\
           &M <= abs(Im z) /\ abs(Im z) < &(SUC N)} = {}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      X_GEN_TAC `z:complex` THEN
      MATCH_MP_TAC(TAUT `~(c /\ d) ==> ~(a /\ b /\ c /\ d)`) THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP
       (ARITH_RULE `~(M <= N) ==> SUC N <= M`)) THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN REAL_ARITH_TAC;
      REWRITE_TAC[FINITE_EMPTY; SUM_CLAUSES] THEN
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC SUM_TRIV_NUMSEG THEN ASM_ARITH_TAC]] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N:num`) THEN ASM_REWRITE_TAC[LT] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `{z | f z = Cx(&0) /\ &0 < Re z /\
         &M <= abs(Im z) /\ abs(Im z) < &(SUC N)} =
    {z | f z = Cx(&0) /\ &0 < Re z /\
         &M <= abs(Im z) /\ abs(Im z) < &N} UNION
    {z | f z = Cx(&0) /\ &0 < Re z /\
         &N <= abs(Im z) /\ abs(Im z) < &N + &1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM; GSYM REAL_OF_NUM_SUC] THEN
    X_GEN_TAC `z:complex` THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM REAL_OF_NUM_LE]) THEN
    ASM_CASES_TAC `f(z:complex) = Cx(&0)` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `DISJOINT
     {z | f z = Cx(&0) /\ &0 < Re z /\ &M <= abs(Im z) /\ abs(Im z) < &N}
     {z | f z = Cx(&0) /\ &0 < Re z /\
          &N <= abs(Im z) /\ abs(Im z) < &N + &1}`
  ASSUME_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    X_GEN_TAC `z:complex` THEN
    MATCH_MP_TAC(TAUT
     `~(c /\ d) ==> ~((a /\ b /\ m /\ c) /\ (a /\ b /\ d /\ e))`) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_UNION; FINITE_UNION] THEN
  ASM_SIMP_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `M <= N ==> M + 1 <= SUC N`;
               ADD1] THEN
  ASM_REAL_ARITH_TAC);;

let VK_LD_ZERO_COUNT = prove
 (`?C. !m K f.
          vk_admissible m K f /\
          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)
          ==> !N. sum {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < &N}
                      (\z. &(vk_order f z))
                  <= C * &N * (log K + (&m + &1) * log(&N + &2))`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC VK_LD_ZERO_RING THEN
  EXISTS_TAC `C:real` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `N:num` THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [vk_admissible]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `K:real`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `\z:complex. &(vk_order f z)`;
    `\n:num. C * (log K + (&m + &1) * log(&N + &2))`; `0`; `N:num`]
   VK_LD_RING_SUM) THEN
  REWRITE_TAC[LE_0; REAL_ABS_POS; ADD_CLAUSES; SUM_CONST_NUMSEG; ADD_SUB] THEN
  ANTS_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  X_GEN_TAC `k:num` THEN
  DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE `k < N ==> k + 1 <= N`)) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_ADD] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `C * (log K + (&m + &1) * log(&k + &3))` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`m:num`; `K:real`; `&k + &3`; `&N + &2`] VK_LOG_LINEAR) THEN
  ANTS_TAC THENL
   [MP_TAC(SPEC `k:num` REAL_POS) THEN ASM_REAL_ARITH_TAC; SIMP_TAC[]]);;

let VK_LD_ZERO_HEAD = prove
 (`?C. !m K f.
          vk_admissible m K f /\
          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)
          ==> !N. sum {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < &N}
                      (\z. &(vk_order f z) / norm z)
                  <= C * (log K * log(&N + &2) +
                          (&m + &1) * log(&N + &2) pow 2)`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC VK_LD_ZERO_RING THEN
  EXISTS_TAC `&3 * C` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `N:num` THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [vk_admissible]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `K:real`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`m:num`; `K:real`; `&N + &2`; `&N + &2`] VK_LOG_LINEAR) THEN
  ANTS_TAC THENL
   [MP_TAC(SPEC `N:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `\z:complex. &(vk_order f z) / norm z`;
    `\k. C * (log K + (&m + &1) * log(&N + &2)) * inv(&k)`; `0`; `N:num`]
   VK_LD_RING_SUM) THEN
  REWRITE_TAC[LE_0; REAL_ABS_POS; ADD_CLAUSES; SUM_LMUL] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `k:num` THEN
    DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE `k < N ==> k + 1 <= N`)) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_ADD] THEN DISCH_TAC THEN
    ASSUME_TAC(SPEC `k:num` REAL_POS) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS
     `C * (log K + (&m + &1) * log(&k + &3)) / (&k + &1)` THEN
    ASM_REWRITE_TAC[real_div] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MP_TAC(SPECL [`m:num`; `K:real`; `&k + &3`; `&N + &2`] VK_LOG_LINEAR) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> s <= a ==> s <= b`) THEN
  REWRITE_TAC[REAL_ARITH
   `(&3 * C) * (lk * a + c * a pow 2) = C * (lk + c * a) * &3 * a`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `N = 0` THENL
   [ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN MP_TAC LOG_2_BOUNDS THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `N:num` HARMONIC_LE_LOG) THEN ASM_SIMP_TAC[LE_1] THEN
  SUBGOAL_THEN `log(&N) <= log(&N + &2) /\ &1 / &2 <= log(&N + &2)`
  MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `&1 <= &N` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
    TRANS_TAC REAL_LE_TRANS `log(&2)` THEN REWRITE_TAC[LOG_2_BOUNDS] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC]);;

let VK_LOG_TELESCOPE = prove
 (`!l c k. &0 <= c /\ 1 <= k
           ==> (l + c * log(&k + &3)) * (inv(&k) - inv(&k + &1))
               <= (l + c * (log(&k + &3) + &1)) / &k -
                  (l + c * (log(&(k + 1) + &3) + &1)) / &(k + 1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_ADD; real_div] THEN
  SPEC_TAC(`&k`,`u:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= inv(u + &1) /\ inv u - inv(u + &1) = inv u * inv(u + &1) /\
    log((u + &1) + &3) - log(u + &3) <= inv u`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_INV_EQ] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `&1 <= u` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `(u + &1) + &3 = (u + &3) * (&1 + inv(u + &3))`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&1 <= u` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < u + &3 /\ &0 <= inv(u + &3) /\ inv(u + &3) <= inv u`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_LE_INV_EQ] THEN
      REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_LE_INV2) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_MUL; REAL_ARITH `&0 <= i ==> &0 < &1 + i`] THEN
    MP_TAC(SPEC `inv(u + &3)` LOG_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= c * (inv u - inv(u + &1) -
               (log((u + &1) + &3) - log(u + &3)) * inv(u + &1))`
  MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_SUB_LE] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REWRITE_TAC[]);;

let VK_LD_ZERO_TAIL = prove
 (`?C. !m K f.
          vk_admissible m K f /\
          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)
          ==> !N Th. 1 <= N /\ &N <= Th
                     ==> sum {z | f z = Cx(&0) /\ &0 < Re z /\
                                  &N <= abs(Im z) /\ abs(Im z) < Th}
                             (\z. &(vk_order f z) / norm z pow 2)
                         <= C * (log K + (&m + &1) * log(&N + &2)) / &N`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC VK_LD_ZERO_RING THEN
  EXISTS_TAC `&4 * C` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`N:num`; `Th:real`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [vk_admissible]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `K:real`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= &N /\ &0 <= &m + &1 /\ &0 <= log K`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LE; LOG_POS] THEN
    MP_TAC(SPEC `m:num` REAL_POS) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `Th:real` FLOOR_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN
  MP_TAC(SPEC `Th:real` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `c = &m + &1` THEN ABBREV_TAC `lk = log K` THEN
  ABBREV_TAC `g = \j. (lk + c * (log(&j + &3) + &1)) / &j` THEN
  SUBGOAL_THEN
   `&0 <= (g:num->real)(M + 1) /\
    g N <= &4 * (lk + c * log(&N + &2)) / &N /\
    &0 <= &4 * (lk + c * log(&N + &2)) / &N`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `&0 <= log(&(M + 1) + &3) /\ &1 / &2 <= log(&N + &2) /\
      log(&N + &3) <= &2 * log(&N + &2)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC LOG_POS THEN MP_TAC(SPEC `M + 1` REAL_POS) THEN
        REAL_ARITH_TAC;
        TRANS_TAC REAL_LE_TRANS `log(&2)` THEN REWRITE_TAC[LOG_2_BOUNDS] THEN
        MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC VK_LOG_LE THEN REWRITE_TAC[REAL_POW_2] THEN
        REPEAT(CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
        TRANS_TAC REAL_LE_TRANS `&2 * (&N + &2)` THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 <= c * (log(&(M + 1) + &3) + &1) /\ &0 <= c * log(&N + &2) /\
      c * (log(&N + &3) + &1) <= c * &4 * log(&N + &2)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN
      (MATCH_MP_TAC REAL_LE_MUL ORELSE MATCH_MP_TAC REAL_LE_LMUL) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `&4 * x / n = (&4 * x) / n`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS] THEN
      ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_ARITH `&1 <= n ==> &0 < n`] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `\z:complex. &(vk_order f z) / norm z pow 2`;
    `\n. C * ((g:num->real)(n - 1) - g n)`; `N:num`; `M + 1`]
   VK_LD_RING_SUM) THEN
  REWRITE_TAC[ADD_SUB] THEN ANTS_TAC THENL
   [X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN
    SUBGOAL_THEN `1 <= k` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS
     `C * (lk + c * log(&k + &3)) * (inv(&k) - inv(&k + &1))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC VK_LOG_TELESCOPE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_OFFSET; ADD_SUB; SUM_LMUL; SUM_DIFFS] THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {z | f z = Cx(&0) /\ &0 < Re z /\
             &N <= abs(Im z) /\ abs(Im z) < &(M + 1)}
        (\z. &(vk_order f z) / norm z pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[REAL_LE_DIV; REAL_POS; REAL_LE_POW_2] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; GSYM REAL_OF_NUM_ADD] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `s <= c * d ==> c * d <= e ==> s <= e`)) THEN
  REWRITE_TAC[REAL_ARITH `(&4 * C) * x / n = C * &4 * x / n`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The kernel at the zeros. At a point rho with Re rho = 1/2, where          *)
(* (x + 1)^(1/2) = sqrt(x + 1) (VK_EXP_HALF_LOG) and |rho + 1| >= |rho|,     *)
(* VK_KERNEL_BOUND1 and VK_KERNEL_BOUND2 read                                *)
(*     |D(rho)| <= sqrt(x + 1) / |rho|,                                      *)
(*     |D(rho)| <= 2 (x + 1) sqrt(x + 1) / |rho|^2      (VK_KERNEL_AT_HALF). *)
(* VK_LD_ZERO_SUM: the sum of m(rho) |D(rho)| over the zeros with            *)
(* |Im rho| < Th, for 2 <= x <= Th. Let N be the integer part of x. The      *)
(* zeros with |Im rho| < N have the first bound and VK_LD_ZERO_HEAD; those   *)
(* with N <= |Im rho| < Th have the second bound and VK_LD_ZERO_TAIL, where  *)
(* (x + 1) / N <= 2. As log(N + 2) <= 2 log x and sqrt(x + 1) <= 2 sqrt x,   *)
(* the sum is at most C sqrt(x) log x (log K + (m + 1) log x), whatever the  *)
(* height Th.                                                                *)
(* ------------------------------------------------------------------------- *)

let VK_EXP_HALF_LOG = prove
 (`!y. &0 < y ==> exp(&1 / &2 * log y) = sqrt y`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_ARITH `&1 / &2 * (l:real) = l / &2`; GSYM LOG_SQRT;
               EXP_LOG; SQRT_POS_LT]);;

let VK_KERNEL_AT_HALF = prove
 (`!x z. &1 <= x /\ Re z = &1 / &2
         ==> norm(vk_kernel x z) <= sqrt(x + &1) / norm z /\
             norm(vk_kernel x z)
             <= &2 * (x + &1) * sqrt(x + &1) / norm z pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`x:real`; `z:complex`] VK_KERNEL_BOUND1) THEN
    ASM_SIMP_TAC[VK_EXP_HALF_LOG; REAL_ARITH `&1 <= x ==> &0 < x + &1`] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN ASM_REWRITE_TAC[RE_CX] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `z:complex`] VK_KERNEL_BOUND2) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
  ASM_SIMP_TAC[REAL_ARITH `(&1 / &2 + &1) * l = l + &1 / &2 * l`;
               REAL_EXP_ADD; EXP_LOG; VK_EXP_HALF_LOG;
               REAL_ARITH `&1 <= x ==> &0 < x + &1`] THEN
  REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC] THEN
  REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LE; REAL_ARITH `&1 <= x ==> &0 <= x + &1`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC]) THEN
  SUBGOAL_THEN `&1 / &2 <= norm(z:complex) /\ norm z <= norm(z + Cx(&1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC `z:complex` COMPLEX_NORM_GE_RE_IM) THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[complex_norm] THEN MATCH_MP_TAC SQRT_MONO_LE THEN
      ASM_REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; REAL_POW_2] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]);;

let VK_LD_ZERO_SUM = prove
 (`?C. !m K f.
          vk_admissible m K f /\
          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)
          ==> !x Th. &2 <= x /\ x <= Th
                     ==> sum {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th}
                             (\z. &(vk_order f z) * norm(vk_kernel x z))
                         <= C * sqrt x * log x *
                            (log K + (&m + &1) * log x)`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "head") VK_LD_ZERO_HEAD THEN
  X_CHOOSE_THEN `C2:real` (LABEL_TAC "tail") VK_LD_ZERO_TAIL THEN
  EXISTS_TAC `&8 * abs C1 + &32 * abs C2` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `Th:real`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [vk_admissible]) THEN
  MP_TAC(SPEC `x:real` FLOOR_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MP_TAC(SPEC `x:real` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= N /\ &2 <= &N` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN
    REWRITE_TAC[ARITH_RULE `1 <= N /\ 2 <= N <=> 1 < N`;
                GSYM REAL_OF_NUM_LT] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "head" (MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `N:num`) THEN
  REMOVE_THEN "tail" (MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`N:num`; `Th:real`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= log K /\ &1 <= &m + &1 /\ &1 / &2 <= log x /\ &1 <= sqrt x /\
    &0 <= sqrt(x + &1) /\ sqrt(x + &1) <= &2 * sqrt x /\
    &0 <= log(&N + &2) /\ log(&N + &2) <= &2 * log x /\
    &0 <= inv(&N) /\ (x + &1) * inv(&N) <= &2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
      MP_TAC(SPEC `m:num` REAL_POS) THEN REAL_ARITH_TAC;
      TRANS_TAC REAL_LE_TRANS `log(&2)` THEN REWRITE_TAC[LOG_2_BOUNDS] THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LSQRT THEN
      ASM_SIMP_TAC[REAL_POW_MUL; SQRT_POW_2; SQRT_POS_LE; REAL_LE_MUL;
                   REAL_POS; REAL_ARITH `&2 <= x ==> &0 <= x`] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC VK_LOG_LE THEN ASM_REWRITE_TAC[REAL_POW_2] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `&2 * x` THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS];
      ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ;
                   REAL_ARITH `&2 <= n ==> &0 < n`] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `c = &m + &1` THEN ABBREV_TAC `lk = log K` THEN
  ABBREV_TAC `lx = log x` THEN ABBREV_TAC `s = sqrt x` THEN
  ABBREV_TAC `s1 = sqrt(x + &1)` THEN ABBREV_TAC `a = log(&N + &2)` THEN
  SUBGOAL_THEN
   `&0 <= lk + c * a /\ lk + c * a <= &2 * (lk + c * lx) /\
    &1 / &2 <= lk + c * lx`
  MP_TAC THENL
   [SUBGOAL_THEN `&0 <= c * a /\ c * a <= c * &2 * lx /\ &1 * lx <= c * lx`
    MP_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_LMUL;
      MATCH_MP_TAC REAL_LE_RMUL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `Lx:real = lk + c * lx` THEN STRIP_TAC THEN
  ABBREV_TAC
   `Z1 = {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < &N}` THEN
  ABBREV_TAC
   `Z2 = {z | f z = Cx(&0) /\ &0 < Re z /\
              &N <= abs(Im z) /\ abs(Im z) < Th}` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `FINITE(Z1:complex->bool) /\ FINITE(Z2:complex->bool) /\
    (!z. z IN Z1 \/ z IN Z2 ==> Re z = &1 / &2)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Z1"; "Z2"] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC VK_LD_ZEROS_FINITE THEN
      MAP_EVERY EXISTS_TAC [`m:num`; `K:real`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th}` THEN
      CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
      MATCH_MP_TAC VK_LD_ZEROS_FINITE THEN
      MAP_EVERY EXISTS_TAC [`m:num`; `K:real`] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th} = Z1 UNION Z2 /\
    DISJOINT (Z1:complex->bool) Z2`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Z1"; "Z2"] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_UNION;
                IN_ELIM_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `z:complex` THEN
    ASM_CASES_TAC `f(z:complex) = Cx(&0)` THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_UNION] THEN
  SUBGOAL_THEN
   `sum Z1 (\z. &(vk_order f z) * norm(vk_kernel x z))
    <= s1 * sum Z1 (\z. &(vk_order f z) / norm z) /\
    sum Z2 (\z. &(vk_order f z) * norm(vk_kernel x z))
    <= (&2 * (x + &1) * s1) *
       sum Z2 (\z. &(vk_order f z) / norm z pow 2)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM SUM_LMUL] THEN CONJ_TAC THEN MATCH_MP_TAC SUM_LE THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`x:real`; `z:complex`] VK_KERNEL_AT_HALF) THEN
    ASM_SIMP_TAC[REAL_ARITH `&2 <= x ==> &1 <= x`] THEN
    DISCH_THEN(CONJUNCTS_THEN(MP_TAC o MATCH_MP REAL_LE_LMUL o
      CONJ (SPEC `vk_order f z` REAL_POS))) THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s1 * sum Z1 (\z. &(vk_order f z) / norm z)
    <= (&8 * abs C1) * s * lx * Lx /\
    (&2 * (x + &1) * s1) * sum Z2 (\z. &(vk_order f z) / norm z pow 2)
    <= (&32 * abs C2) * s * lx * Lx`
  MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `(&2 * s) * (abs C1 * (&2 * lx) * (&2 * Lx))` THEN
    CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_POS_LE THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_POS; NORM_POS_LE];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `h <= C * (lk * a + c * a pow 2)
      ==> C * a * (lk + c * a) <= b ==> h <= b`)) THEN
    MATCH_MP_TAC REAL_LE_LMUL_ABS THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_MUL2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `(&2 * (x + &1) * s1) * (abs C2 * (&2 * Lx) * inv(&N))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `h <= C * l / n ==> C * l / n <= b ==> h <= b`)) THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL_ABS THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_RMUL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((x + &1) * inv(&N)) * (abs C2 * Lx * s1) <= &2 * (abs C2 * Lx * s1) /\
    (abs C2 * Lx) * s1 <= (abs C2 * Lx) * (&2 * s) /\
    (abs C2 * Lx * s) * &1 <= (abs C2 * Lx * s) * (&2 * lx)`
  MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL; MATCH_MP_TAC REAL_LE_LMUL;
    MATCH_MP_TAC REAL_LE_LMUL] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(CONJ_TAC ORELSE MATCH_MP_TAC REAL_LE_MUL) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The explicit formula for the trapezoid weight.                            *)
(* VK_COMBINE is the arithmetic: if an integral J is 2 pi i W up to R and    *)
(* 2 pi i M up to X, then |W - M| <= R + X, as |W - M| <= |2 pi i (W - M)|.  *)
(* VK_LD_EXPLICIT_ZEROS: VK_LD_EXPLICIT for the kernel D, where              *)
(* X = 2 (x + 1)^3 / Th^2 (VK_KERNEL_HORIZONTAL) and D(1) = x + 1/2, and     *)
(* VK_LD_RIGHT_EDGE, where W is the difference of the sums of a(n) (y - n)   *)
(* over the n <= y at y = x + 1 and at y = x, for a sequence a with          *)
(* |a(n)| <= A Lambda(n), A >= 0. VK_EXPLICIT_ZEROS is the case of Z and     *)
(* Lambda, with A = 1, where the bound on the upper side holds on the        *)
(* lower side too (VK_HEIGHT_SYM).                                           *)
(* VK_LD_EXPLICIT_SUM: W is the sum of the a(n) over the n <= x and the      *)
(* term a(j + 1) (x - j), j the integer part of x (VK_TRAPEZOID_SERIES),     *)
(* which is at most A Lambda(j + 1) <= A log(x + 1); the main terms          *)
(* e (x + 1/2) and e x differ by at most 1/2; and the sum over the zeros is  *)
(* at most the sum of the m(rho) |D(rho)|. VK_EXPLICIT is the case of Z and  *)
(* Lambda, where |D(rho)| <= sqrt(x + 1) / |rho| (VK_KERNEL_AT_HALF).        *)
(* ------------------------------------------------------------------------- *)

let VK_COMBINE = prove
 (`!J W M R X.
        norm(J - Cx(&2) * Cx pi * ii * W) <= R /\
        norm(J - Cx(&2) * Cx pi * ii * M) <= X
        ==> norm(W - M) <= R + X`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm(Cx(&2) * Cx pi * ii * (W - M))` THEN CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; COMPLEX_NORM_II;
                REAL_MUL_LID] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC;
    REWRITE_TAC[COMPLEX_SUB_LDISTRIB] THEN
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC NORM_ARITH]);;

let VK_LD_EXPLICIT_ZEROS = prove
 (`!m K f a e A x Th B.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\ abs e <= &1 /\
        &0 <= A /\ (!n. 1 <= n ==> norm(a n) <= A * mangoldt n) /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                 dseries a s) /\
        &1 <= x /\ &6 <= Th /\
        (!u. &9 / &20 <= u /\ u <= &2
             ==> ~(f(Cx u + ii * Cx Th) = Cx(&0)) /\
                 ~(f(Cx u - ii * Cx Th) = Cx(&0)) /\
                 norm(complex_derivative f (Cx u + ii * Cx Th) /
                      f(Cx u + ii * Cx Th)) <= B /\
                 norm(complex_derivative f (Cx u - ii * Cx Th) /
                      f(Cx u - ii * Cx Th)) <= B)
        ==> norm((vsum {n | 1 <= n /\ &n <= x + &1}
                       (\n. a n * Cx((x + &1) - &n)) -
                  vsum {n | 1 <= n /\ &n <= x} (\n. a n * Cx(x - &n))) -
                 Cx(e * (x + &1 / &2)) +
                 vsum {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th}
                      (\z. Cx(&(vk_order f z)) * vk_kernel x z))
            <= &768 * A * (x + &1) pow 3 / Th +
               &8 * (B + &1) * (x + &1) pow 3 / Th pow 2 +
               norm(path_integral
                     (linepath(Cx(&9 / &20) + ii * Cx Th,
                               Cx(&9 / &20) + ii * Cx(--Th)))
                     (\s. (Cx e / (s - Cx(&1)) -
                           complex_derivative f s / f s) * vk_kernel x s))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x /\ &2 <= Th` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`; `K:real`; `f:complex->complex`; `e:real`; `vk_kernel x`;
    `Th:real`; `B:real`; `&2 * (x + &1) pow 3 / Th pow 2`]
   VK_LD_EXPLICIT) THEN
  ASM_SIMP_TAC[VK_KERNEL_HOLOMORPHIC; VK_KERNEL_AT_1] THEN ANTS_TAC THENL
   [X_GEN_TAC `u:real` THEN STRIP_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC VK_KERNEL_HORIZONTAL THEN
    ASM_REWRITE_TAC[RE_ADD; RE_SUB; IM_ADD; IM_SUB; RE_CX; IM_CX; RE_MUL_II;
                    IM_MUL_II] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `a:num->complex`; `e:real`; `A:real`]
    VK_LD_RIGHT_EDGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`x:real`; `Th:real`]) THEN
  ASM_REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP VK_COMBINE) THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

let VK_EXPLICIT_ZEROS = prove
 (`!x Th B.
        &1 <= x /\ &6 <= Th /\
        (!u. &9 / &20 <= u /\ u <= &2
             ==> ~(rh_zeta_continuation(Cx u + ii * Cx Th) = Cx(&0)) /\
                 norm(rh_primes_zeta_xi_ld(Cx u + ii * Cx Th)) <= B)
        ==> norm((vsum {n | 1 <= n /\ &n <= x + &1}
                       (\n. Cx(mangoldt n) * Cx((x + &1) - &n)) -
                  vsum {n | 1 <= n /\ &n <= x}
                       (\n. Cx(mangoldt n) * Cx(x - &n))) -
                 Cx(x + &1 / &2) +
                 vsum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                           abs(Im z) < Th}
                      (\z. Cx(&(rh_primes_zeta_order z)) * vk_kernel x z))
            <= &768 * (x + &1) pow 3 / Th +
               &8 * (B + &1) * (x + &1) pow 3 / Th pow 2 +
               norm(path_integral
                     (linepath(Cx(&9 / &20) + ii * Cx Th,
                               Cx(&9 / &20) + ii * Cx(--Th)))
                     (vk_integrand x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`2`; `&12`; `rh_zeta_continuation`; `\n:num. Cx(mangoldt n)`; `&1`;
    `&1`; `x:real`; `Th:real`; `B:real`] VK_LD_EXPLICIT_ZEROS) THEN
  ASM_SIMP_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF; VK_XI_LD_DSERIES;
               GSYM VK_INTEGRAND_LD; GSYM rh_primes_zeta_xi_ld;
               VK_HEIGHT_SYM; VK_XI_ORDER; REAL_MUL_LID; REAL_ABS_NUM;
               REAL_LE_REFL; REAL_POS; COMPLEX_NORM_CX; MANGOLDT_POS_LE;
               REAL_ARITH `&0 <= x ==> abs x <= x`]);;

let VK_LD_EXPLICIT_SUM = prove
 (`!m K f a e A x Th B.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\ abs e <= &1 /\
        &0 <= A /\ (!n. 1 <= n ==> norm(a n) <= A * mangoldt n) /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                 dseries a s) /\
        &1 <= x /\ &6 <= Th /\
        (!u. &9 / &20 <= u /\ u <= &2
             ==> ~(f(Cx u + ii * Cx Th) = Cx(&0)) /\
                 ~(f(Cx u - ii * Cx Th) = Cx(&0)) /\
                 norm(complex_derivative f (Cx u + ii * Cx Th) /
                      f(Cx u + ii * Cx Th)) <= B /\
                 norm(complex_derivative f (Cx u - ii * Cx Th) /
                      f(Cx u - ii * Cx Th)) <= B)
        ==> norm(vsum {n | 1 <= n /\ &n <= x} a - Cx(e * x))
            <= &768 * A * (x + &1) pow 3 / Th +
               &8 * (B + &1) * (x + &1) pow 3 / Th pow 2 +
               norm(path_integral
                     (linepath(Cx(&9 / &20) + ii * Cx Th,
                               Cx(&9 / &20) + ii * Cx(--Th)))
                     (\s. (Cx e / (s - Cx(&1)) -
                           complex_derivative f s / f s) * vk_kernel x s)) +
               sum {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th}
                   (\z. &(vk_order f z) * norm(vk_kernel x z)) +
               A * log(x + &1) + &1 / &2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:num->complex`; `x:real`] VK_TRAPEZOID_SERIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL
   [`m:num`; `K:real`; `f:complex->complex`; `a:num->complex`; `e:real`;
    `A:real`; `x:real`; `Th:real`; `B:real`] VK_LD_EXPLICIT_ZEROS) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(s:complex) <= t /\ norm(y:complex) <= l /\
    norm(c' - c:complex) <= h
    ==> norm((p + y) - c' + s) <= a + b + i
        ==> norm(p - c) <= a + b + i + t + l + h`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN CONJ_TAC THENL
     [MATCH_MP_TAC VK_LD_ZEROS_FINITE THEN
      MAP_EVERY EXISTS_TAC [`m:num`; `K:real`] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM;
                  REAL_LE_REFL]];
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    TRANS_TAC REAL_LE_TRANS `(A * log(&(j + 1))) * &1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN
      REWRITE_TAC[NORM_POS_LE; REAL_ABS_POS] THEN CONJ_TAC THENL
       [TRANS_TAC REAL_LE_TRANS `A * mangoldt(j + 1)` THEN
        ASM_SIMP_TAC[ARITH_RULE `1 <= j + 1`] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[MANGOLDT_LE_LOG; ADD_EQ_0; ARITH_EQ];
        ASM_REAL_ARITH_TAC];
      REWRITE_TAC[REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
      MP_TAC(SPEC `j:num` REAL_POS) THEN ASM_REAL_ARITH_TAC];
    REWRITE_TAC[GSYM CX_SUB; COMPLEX_NORM_CX] THEN ASM_REAL_ARITH_TAC]);;

let VK_EXPLICIT = prove
 (`!x Th B.
        &1 <= x /\ &6 <= Th /\
        (!u. &9 / &20 <= u /\ u <= &2
             ==> ~(rh_zeta_continuation(Cx u + ii * Cx Th) = Cx(&0)) /\
                 norm(rh_primes_zeta_xi_ld(Cx u + ii * Cx Th)) <= B)
        ==> abs(sum {n | 1 <= n /\ &n <= x} mangoldt - x)
            <= &768 * (x + &1) pow 3 / Th +
               &8 * (B + &1) * (x + &1) pow 3 / Th pow 2 +
               norm(path_integral
                     (linepath(Cx(&9 / &20) + ii * Cx Th,
                               Cx(&9 / &20) + ii * Cx(--Th)))
                     (vk_integrand x)) +
               sqrt(x + &1) *
               sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                        abs(Im z) < Th}
                   (\z. &(rh_primes_zeta_order z) / norm z) +
               log(x + &1) + &1 / &2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`2`; `&12`; `rh_zeta_continuation`; `\n:num. Cx(mangoldt n)`; `&1`;
    `&1`; `x:real`; `Th:real`; `B:real`] VK_LD_EXPLICIT_SUM) THEN
  ASM_SIMP_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF; VK_XI_LD_DSERIES;
               GSYM VK_INTEGRAND_LD; GSYM rh_primes_zeta_xi_ld;
               VK_HEIGHT_SYM; VK_XI_ORDER; REAL_MUL_LID; REAL_ABS_NUM;
               REAL_LE_REFL; REAL_POS; COMPLEX_NORM_CX; MANGOLDT_POS_LE;
               REAL_ARITH `&0 <= x ==> abs x <= x`; VSUM_CX; GSYM CX_SUB] THEN
  MATCH_MP_TAC(REAL_ARITH
   `s <= t
    ==> n <= a + b + i + s + l + h ==> n <= a + b + i + t + l + h`) THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE THEN
  REWRITE_TAC[VK_ZEROS_FINITE; IN_ELIM_THM] THEN
  X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `z:complex`] VK_KERNEL_AT_HALF) THEN
  ASM_SIMP_TAC[VK_XI_ZERO_HALF] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_LE_LMUL o
    CONJ (SPEC `vk_order rh_zeta_continuation z` REAL_POS) o CONJUNCT1) THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The general theorem in its sharp form, the general theorem, and von       *)
(* Koch's theorem for psi.                                                   *)
(* VON_KOCH_GENERAL_SHARP: let c = m + 1, w = c K x^2 and                    *)
(* L = log K + c log x, and let Th be a good height between w^2 and          *)
(* w^2 + 1 (VK_LD_GOOD_HEIGHT), so that |f'/f| <= B = C1 l^2 on the upper    *)
(* and the lower side, with l = log K + c log(w^2 + 2). Then                 *)
(* x <= x^4 <= w^2 <= Th and (x + 1)^3 <= 8 x^4 <= 8 Th. As log K <= K and   *)
(* log(w^2 + 2) <= 2 log(w + 1) <= 2 w,                                      *)
(*     l x^2 <= K x^2 + 2 c x^2 w <= 3 w^2 <= 3 Th,                          *)
(* so that B (x + 1)^3 <= 72 |C1| Th^2. In VK_LD_EXPLICIT_SUM with A = c     *)
(* the first two terms are therefore at most 6144 c and 576 |C1| + 64. The   *)
(* third is the left side, VK_LD_LEFT_EDGE with Y = x, where                 *)
(* log(x + 2) <= 2 log x and (x + 1) (1/(x + 2) - 1/(Th + 2)) <= 1: at most  *)
(* 24 |C3| sqrt(x) log x L. The fourth is VK_LD_ZERO_SUM: at most            *)
(* |C2| sqrt(x) log x L. The fifth is c log(x + 1) <= 2 c log x. With        *)
(* sqrt x >= 1, log x >= 1/2 and L >= c log x >= 1/2 each of the six terms   *)
(* is at most a constant times sqrt(x) log x L. The height is so great only  *)
(* in order that the two terms with the height in them are bounded; the      *)
(* left side and the zeros do not grow with it.                              *)
(* VON_KOCH_GENERAL is the case |a(n)| <= Lambda(n) <= (m + 1) Lambda(n),    *)
(* where log x (log K + (m + 1) log x) <= ((m + 1) log(K x))^2.              *)
(* VON_KOCH_PSI is the case f = Z, a = Lambda, e = 1, m = 2, K = 12          *)
(* (VK_XI_ADMISSIBLE, VK_XI_ZERO_HALF, VK_XI_LD_DSERIES), where              *)
(* log(12 x) <= 5 log x (VK_LOG_12 of Extras/von_koch_zeta.ml).              *)
(* ------------------------------------------------------------------------- *)

let VON_KOCH_GENERAL_SHARP = prove
 (`?C. !f a e m K.
        f holomorphic_on (:complex) /\ &1 <= K /\
        (!s. &1 / &10 <= Re s ==> norm(f s) <= K * (norm s + &1) pow m) /\
        (!t. &1 / &4 <= norm(f(Cx(&2) + ii * Cx t))) /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\ abs e <= &1 /\
        (!n. 1 <= n ==> norm(a n) <= (&m + &1) * mangoldt n) /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                 dseries a s)
        ==> !x. &2 <= x
                ==> norm(vsum {n | 1 <= n /\ &n <= x} a - Cx(e * x))
                    <= C * sqrt x * log x * (log K + (&m + &1) * log x)`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "good") VK_LD_GOOD_HEIGHT THEN
  X_CHOOSE_THEN `C2:real` (LABEL_TAC "zeros") VK_LD_ZERO_SUM THEN
  X_CHOOSE_THEN `C3:real` (LABEL_TAC "left") VK_LD_LEFT_EDGE THEN
  EXISTS_TAC `&24838 + &2304 * abs C1 + abs C2 + &24 * abs C3` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `vk_admissible m K f` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[vk_admissible]; ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&1 <= &m + &1 /\ &0 <= log K /\ log K <= K /\ &1 / &2 <= log x /\
    &1 <= sqrt x /\ sqrt(x + &1) <= &2 * sqrt x /\
    log(x + &1) <= &2 * log x /\ &0 <= log(x + &2) /\
    log(x + &2) <= &2 * log x /\ (x + &1) pow 3 <= &8 * x pow 4 /\
    &4 <= x pow 2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(SPEC `m:num` REAL_POS) THEN REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC LOG_LT_X THEN
      ASM_REAL_ARITH_TAC;
      TRANS_TAC REAL_LE_TRANS `log(&2)` THEN REWRITE_TAC[LOG_2_BOUNDS] THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LSQRT THEN
      ASM_SIMP_TAC[REAL_POW_MUL; SQRT_POW_2; SQRT_POS_LE; REAL_LE_MUL;
                   REAL_POS; REAL_ARITH `&2 <= x ==> &0 <= x`] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC VK_LOG_LE THEN ASM_REWRITE_TAC[REAL_POW_2] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `&2 * x` THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC VK_LOG_LE THEN ASM_REWRITE_TAC[REAL_POW_2] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `&2 * x` THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      TRANS_TAC REAL_LE_TRANS `(&2 * x) pow 3` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_POW_MUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_MONO THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ARITH_TAC];
      MP_TAC(SPECL [`2`; `&2`; `x:real`] REAL_POW_LE2) THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `w = (&m + &1) * K * x pow 2` THEN
  SUBGOAL_THEN
   `&4 <= w /\ &0 <= K * x pow 2 /\ K * x pow 2 <= w /\
    (&m + &1) * x pow 2 <= w /\ x pow 4 <= w pow 2 /\
    log(w pow 2 + &2) <= &2 * w`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&1 * K * x pow 2 <= w /\ (&m + &1) * &1 * x pow 2 <= w`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 * x pow 2 <= K * x pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&4 <= w` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`2`; `(x:real) pow 2`; `w:real`] REAL_POW_LE2) THEN
      REWRITE_TAC[REAL_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      TRANS_TAC REAL_LE_TRANS `log((&1 + w) pow 2)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC LOG_MONO_LE_IMP THEN
        MP_TAC(SPEC `w:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[LOG_POW; REAL_ARITH `&4 <= w ==> &0 < &1 + w`] THEN
        MP_TAC(SPEC `w:real` LOG_LE) THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  USE_THEN "good"
   (MP_TAC o SPECL [`m:num`; `K:real`; `f:complex->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `(w:real) pow 2`) THEN
  REWRITE_TAC[REAL_LE_POW_2] THEN
  DISCH_THEN(X_CHOOSE_THEN `Th:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `l = log K + (&m + &1) * log(w pow 2 + &2)` THEN
  ABBREV_TAC `B:real = C1 * l pow 2` THEN
  SUBGOAL_THEN
   `&16 <= Th /\ x <= Th /\ (x + &1) pow 3 <= &8 * Th /\
    &0 <= l /\ l * x pow 2 <= &3 * Th`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&16 <= x pow 4 /\ x <= x pow 4` STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`4`; `&2`; `x:real`] REAL_POW_LE2) THEN
      MP_TAC(SPECL [`1`; `4`; `x:real`] REAL_POW_MONO) THEN
      REWRITE_TAC[REAL_POW_1] THEN CONV_TAC NUM_REDUCE_CONV THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT(CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    SUBGOAL_THEN
     `&0 <= (&m + &1) * log(w pow 2 + &2) /\
      (&m + &1) * log(w pow 2 + &2) <= (&m + &1) * &2 * w /\
      (K * x pow 2) * &1 <= w * w /\
      ((&m + &1) * x pow 2) * w <= w * w /\
      log K * x pow 2 <= K * x pow 2 /\
      ((&m + &1) * log(w pow 2 + &2)) * x pow 2
      <= ((&m + &1) * &2 * w) * x pow 2`
    MP_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC LOG_POS THEN MP_TAC(SPEC `w:real` REAL_LE_POW_2) THEN
        REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_RMUL THEN
        CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
      EXPAND_TAC "l" THEN
      UNDISCH_TAC `(w:real) pow 2 <= Th` THEN
      REWRITE_TAC[REAL_POW_2] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= B /\
    &8 * (B + &1) * (x + &1) pow 3 / Th pow 2 <= &576 * abs C1 + &64 /\
    &768 * (&m + &1) * (x + &1) pow 3 / Th <= &6144 * (&m + &1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `&2:real`) THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN
      MESON_TAC[NORM_POS_LE; REAL_LE_TRANS];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < Th /\ &0 < Th pow 2 /\ &1 * Th <= Th * Th`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN CONJ_TAC THENL
     [ALL_TAC;
      MP_TAC(ISPECL [`&m + &1`; `(x + &1) pow 3`; `&8 * Th`]
        REAL_LE_LMUL) THEN
      ASM_REAL_ARITH_TAC] THEN
    SUBGOAL_THEN
     `C1 * l pow 2 * (x + &1) pow 3 <= abs C1 * &72 * Th pow 2`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL_ABS THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
        MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`2`; `(l:real) * x pow 2`; `&3 * Th`] REAL_POW_LE2) THEN
      MP_TAC(ISPECL [`(l:real) pow 2`; `(x + &1) pow 3`; `&8 * x pow 4`]
        REAL_LE_LMUL) THEN
      ASM_SIMP_TAC[REAL_LE_POW_2; REAL_LE_MUL; REAL_POW_LE;
                   REAL_ARITH `&2 <= x ==> &0 <= x`] THEN
      REAL_ARITH_TAC;
      EXPAND_TAC "B" THEN UNDISCH_TAC `&1 * Th <= Th * Th` THEN
      UNDISCH_TAC `(x + &1) pow 3 <= &8 * Th` THEN
      REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`m:num`; `K:real`; `f:complex->complex`; `a:num->complex`; `e:real`;
    `&m + &1`; `x:real`; `Th:real`; `B:real`] VK_LD_EXPLICIT_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "zeros"
   (MP_TAC o SPECL [`m:num`; `K:real`; `f:complex->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:real`; `Th:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "left"
   (MP_TAC o SPECL [`m:num`; `K:real`; `f:complex->complex`; `e:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:real`; `x:real`; `Th:real`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH
   `(x + &1) * l * (inv(x + &2) - inv(Th + &2)) =
    ((x + &1) * (inv(x + &2) - inv(Th + &2))) * l`] THEN
  ABBREV_TAC `c = &m + &1` THEN ABBREV_TAC `lk = log K` THEN
  ABBREV_TAC `lx = log x` THEN ABBREV_TAC `s = sqrt x` THEN
  ABBREV_TAC `a2 = log(x + &2)` THEN
  ABBREV_TAC `E = exp(&9 / &20 * log(x + &1))` THEN
  SUBGOAL_THEN
   `&0 <= E /\ E <= &2 * s /\
    &0 <= (x + &1) * (inv(x + &2) - inv(Th + &2)) /\
    (x + &1) * (inv(x + &2) - inv(Th + &2)) <= &1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "E" THEN REWRITE_TAC[REAL_EXP_POS_LE];
      TRANS_TAC REAL_LE_TRANS `sqrt(x + &1)` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GSYM VK_EXP_HALF_LOG;
                   REAL_ARITH `&2 <= x ==> &0 < x + &1`] THEN
      EXPAND_TAC "E" THEN
      REWRITE_TAC[REAL_EXP_MONO_LE] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_SUB_LE] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      ASM_REAL_ARITH_TAC;
      TRANS_TAC REAL_LE_TRANS `(x + &1) * inv(x + &2)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[REAL_ARITH `a - b <= a <=> &0 <= b`; REAL_LE_INV_EQ] THEN
        ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ;
                     REAL_ARITH `&2 <= x ==> &0 < x + &2`] THEN
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ABBREV_TAC `r = (x + &1) * (inv(x + &2) - inv(Th + &2))` THEN
  SUBGOAL_THEN
   `&1 / &2 <= lk + c * lx /\ c * lx <= lk + c * lx /\ c <= &2 * c * lx /\
    &0 <= lk + c * a2 /\ lk + c * a2 <= &2 * (lk + c * lx) /\
    &0 <= lk + c * (a2 + &1) /\
    lk + c * (a2 + &1) <= &4 * (lk + c * lx)`
  MP_TAC THENL
   [SUBGOAL_THEN
     `&1 * lx <= c * lx /\ c * &1 <= c * &2 * lx /\ &0 <= c * a2 /\
      c * a2 <= c * &2 * lx`
    MP_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL; MATCH_MP_TAC REAL_LE_LMUL;
      MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_LMUL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `Lx:real = lk + c * lx` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= s * lx * Lx /\ Lx <= &2 * s * lx * Lx /\
    abs C1 <= &4 * abs C1 * s * lx * Lx /\
    C2 * s * lx * Lx <= abs C2 * s * lx * Lx /\
    c * log(x + &1) <= c * &2 * lx /\
    C3 * E * (a2 * (lk + c * a2) + r * (lk + c * (a2 + &1)))
    <= abs C3 * (&2 * s) * (&12 * lx * Lx)`
  MP_TAC THENL
   [SUBGOAL_THEN `&1 / &2 <= s * lx` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`&1`; `s:real`; `&1 / &2`; `lx:real`] REAL_LE_MUL2) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `Lx * &1 <= Lx * &2 * s * lx` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= s * lx * Lx` ASSUME_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      MP_TAC(ISPECL [`abs C1`; `&1`; `&4 * s * lx * Lx`] REAL_LE_LMUL) THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL_ABS THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN
          MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `a2 * (lk + c * a2) <= (&2 * lx) * (&2 * Lx) /\
          r * (lk + c * (a2 + &1)) <= &1 * (&4 * Lx) /\
          Lx * &1 <= Lx * (&2 * lx)`
        MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
        REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL2; MATCH_MP_TAC REAL_LE_MUL2;
          MATCH_MP_TAC REAL_LE_LMUL] THEN
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let VON_KOCH_GENERAL = prove
 (`?C. !f a e m K.
        f holomorphic_on (:complex) /\ &1 <= K /\
        (!s. &1 / &10 <= Re s ==> norm(f s) <= K * (norm s + &1) pow m) /\
        (!t. &1 / &4 <= norm(f(Cx(&2) + ii * Cx t))) /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\ abs e <= &1 /\
        (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                 dseries a s)
        ==> !x. &2 <= x
                ==> norm(vsum {n | 1 <= n /\ &n <= x} a - Cx(e * x))
                    <= C * sqrt x * ((&m + &1) * log(K * x)) pow 2`,
  X_CHOOSE_TAC `C:real` VON_KOCH_GENERAL_SHARP THEN EXISTS_TAC `abs C` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`f:complex->complex`; `a:num->complex`; `e:real`; `m:num`; `K:real`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `&1 * mangoldt n` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_MUL_LID];
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[MANGOLDT_POS_LE] THEN
      MP_TAC(SPEC `m:num` REAL_POS) THEN REAL_ARITH_TAC];
    DISCH_THEN(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC(REAL_ARITH `c <= d ==> a <= c ==> a <= d`) THEN
  SUBGOAL_THEN
   `&0 <= log K /\ &0 <= log x /\ log(K * x) = log K + log x /\
    &0 <= sqrt x`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &m * log K /\ &0 <= &m * log x` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_POS];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL_ABS THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POW_2] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC]);;

let VON_KOCH_PSI = prove
 (`?C. !x. &2 <= x
          ==> abs(sum {n | 1 <= n /\ &n <= x} mangoldt - x)
              <= C * sqrt x * log x pow 2`,
  X_CHOOSE_TAC `C:real` VON_KOCH_GENERAL THEN
  EXISTS_TAC `&225 * abs C` THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o ISPECL
   [`rh_zeta_continuation`; `\n:num. Cx(mangoldt n)`; `&1`; `2`; `&12`]) THEN
  SIMP_TAC[REWRITE_RULE[vk_admissible] VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF;
           VK_XI_LD_DSERIES; REAL_ABS_NUM; REAL_LE_REFL; COMPLEX_NORM_CX;
           MANGOLDT_POS_LE; REAL_ARITH `&0 <= x ==> abs x <= x`] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real`) THEN
  ASM_REWRITE_TAC[VSUM_CX; REAL_MUL_LID; GSYM CX_SUB; COMPLEX_NORM_CX] THEN
  MATCH_MP_TAC(REAL_ARITH `c <= d ==> a <= c ==> a <= d`) THEN
  REWRITE_TAC[REAL_ARITH `(&225 * c) * s * l = c * s * &225 * l`] THEN
  MATCH_MP_TAC REAL_LE_LMUL_ABS THEN
  SUBGOAL_THEN `&0 <= sqrt x` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_POW_2] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&15 * log x) pow 2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN
    MP_TAC(SPEC `x:real` VK_LOG_12) THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_POW_MUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[REAL_LE_REFL]]);;

prioritize_real();;
prioritize_num();;
