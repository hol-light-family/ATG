# Arithmetic tensor geometry in HOL Light: the Riemann hypothesis, GRH, abc, Beal's conjecture and Hilbert's tenth problem over Q

Formal proofs in [HOL Light](https://github.com/jrh13/hol-light) of

- the **Riemann hypothesis**, the **extended Riemann hypothesis** for the Dedekind zeta
  function of every number field, and forms of the **generalized Riemann hypothesis**: for
  Dirichlet L-functions, for the Hecke characters of finite order of the rationals and for
  abelian extensions of number fields;
- the **abc conjecture**;
- **Beal's conjecture**, with Fermat's Last Theorem as a corollary;
- **Hilbert's tenth problem over Q**: the integers are a Diophantine subset of the
  rationals.

The proofs of the Riemann hypothesis and of its extension to number fields, of the abc
conjecture and of Beal's conjecture are OpenAI's, and so is the theory on which they stand,
arithmetic tensor geometry: OpenAI published them in 2026 as preprints together with formal
proofs in Lean 4, in the repository [openai/math](https://github.com/openai/math). This
repository owes them to that publication. Its proofs of them were made from both sources,
the preprints and the Lean proofs: in the main they follow the Lean proofs, which follow
the preprints, and they leave them where HOL Light and its library offer a shorter way;
for Beal's conjecture, where the preprint and the Lean proof take different routes, both
were worked on. "Sources", below, and the route documents in `doc/` say which source each
proof follows where.

The proofs of the Riemann hypothesis, of abc and of Beal's conjecture stand on one
foundation, arithmetic tensor geometry (`Tensor/`); the repository, ATG, has its name from
it.

The proof for Hilbert's tenth problem over Q is of another kind. It follows no formal
proof: it was formalized from the mathematical papers, above all those of M. Bhargava and
A. Burungale, whose proof is in their words "inspired by OpenAI's approach to Hilbert's
tenth problem over Q". It takes a height bound from the abc conjecture, so it too rests on
the foundation, through the proof of abc.

The directory `Extras/` holds further results proved on the same machinery. Three stand on the
proof of Beal's conjecture. The first is a proof of **Fermat's Last Theorem** without the
finite searches of that proof: it takes one height bound from it and is elementary
otherwise. The idea of such a proof is D. J. Bernstein's. The second is **Catalan's
conjecture**, the theorem of Mihailescu: 8 and 9 are the only consecutive perfect powers.
Its proof takes another height bound from the proof of Beal's conjecture and loads none of
its searches; the rest is classical number theory, most of it in HOL Light's library.
The third says that **no two consecutive numbers are both 4-full**, where a number is 4-full
when every prime that divides it divides it at least four times: it takes one more bound
from the proof of Beal's conjecture and none of its searches, and ends with a search over
43,057 numbers whose every step is checked in the logic.

Four stand on the proof of abc. The first is a set of twenty classical **consequences of the abc
conjecture**, among them Pillai's conjecture and the Fermat-Catalan conjecture, that the
equation of Nagell and Ljunggren (x^n - 1) / (x - 1) = y^q has only finitely many solutions,
that only finitely many Fibonacci numbers are powerful, and Silverman's count of the primes
p <= x with a^(p-1) not congruent to 1 modulo p^2: they are at least c log x. Two counts of the
same kind come with it: for every k >= 1 at least c log x of these primes are congruent to 1
modulo k; and at least c log x primes p <= x are not **Wall-Sun-Sun primes**, that is, p^2 does
not divide F(p - 1) F(p + 1), where F(n) is the n-th Fibonacci number, so that infinitely many
primes are not Wall-Sun-Sun primes.
The second has those that come by way of Belyi maps: **Roth's theorem**, and **Mordell's
conjecture for hyperelliptic curves** y^2 = f(x) with f of degree at least 5. The third is
**Szpiro's conjecture** for elliptic curves over Q: the minimal discriminant is bounded by a
power of the conductor, with the conductor defined by Ogg's formula.
The fourth has **powerful values of polynomials**, with **the conjecture of Schinzel and
Tijdeman**, and **the prime factors of 2^n - 1**: a polynomial f with rational coefficients that
has at least three simple roots takes only finitely many powerful values at the integers, the
value 0 not counted, where a number is powerful when every prime that divides it divides it at
least twice; and y^2 z^3 = f(x) has a solution in integers y and z other than 0 for only
finitely many integers x, which is the conjecture of Schinzel and Tijdeman as they state it: the
other roots of f may have any multiplicity. And for every e > 0 and all large n the number
2^n - 1 has a prime factor of at least n^(2 - e).
With them comes Granville's theorem on **the squarefree values of polynomials**: for a
polynomial f with integer coefficients and without multiple root the proportion of the n <= N
for which f(n) is squarefree tends to the product over the primes p of 1 - w(p) / p^2, where
w(p) is the number of the residues r modulo p^2 with p^2 dividing f(r); the limit is positive if
and only if no square of a prime divides all the values, and then f takes infinitely many
squarefree values. No rate is proved for the convergence. For the polynomials of degree at most
2 the same statement is proved without the abc conjecture, from HOL Light's library alone.
And with them comes a statement on **squarefree numbers in short intervals**: for every e > 0
and all large x there is a squarefree number n with x < n <= x + x^e.
They give no bounds and
no lists of solutions, since the proof of abc is not effective. One stands on the theorem on
Hilbert's tenth problem over Q, as its corollary: **Mazur's conjecture** on the topology of
rational points is false.

Eighteen stand on the proof of the Riemann hypothesis. The first is **von Koch's theorem**, the
prime number theorem with the error term of the Riemann hypothesis:
psi(x) = x + O(sqrt(x) log(x)^2), with the estimates for theta(x) and pi(x) that go with it,
and with them **Mertens's theorems** on the sums of 1/p and of log(p)/p and on the product
of 1 - 1/p over the primes p <= x, with the error terms O(log(x) / sqrt(x)) and
O(log(x)^2 / sqrt(x)) of the hypothesis, and with the constants named for the product and for
the sum of 1/p: the product is exp(-gamma) / log x + O(1 / sqrt(x)) with Euler's constant gamma,
and the sum of 1/p is log log x + gamma + B + O(log(x) / sqrt(x)), where B is the sum of
log(1 - 1/p) + 1/p over all primes p. That the product times log x tends to exp(-gamma) is
**Mertens's third theorem**; it is proved here without the hypothesis as well, from HOL Light's
library alone.
The second gives the hypothesis in **two classical
forms**, for a reader who wants to check the statement against a textbook: Riemann's own, on
the zeros of his function xi, and one on the zeros of a convergent series, with no analytic
continuation. The other three are classical consequences of the hypothesis, as von Koch's
theorem is: the **Lindelof hypothesis**, zeta(1/2 + it) = O(|t|^e) for every e > 0, with the
bound O(log |t|) for zeta'/zeta to the right of the critical line; the bound O(x^(1/2 + e))
for the **Mertens function**, the sum of the Moebius function mu(n) over the n <= x, and for
the sums of the **Liouville function**, with the convergence of the series of mu(n) / n^s to
1 / zeta(s) for Re s > 1/2, and with the theorem of Redheffer: the Mertens function M(n) is the
determinant of **Redheffer's matrix**, the n by n matrix of zeros and ones that has a one in row
i and column j exactly if j = 1 or i divides j, so that the bound is a bound for these
determinants;
and **Cramer's theorem** on the gaps between consecutive primes
p < q: q - p = O(sqrt(p) log(p)).
With Cramer's theorem comes the count of **the primes in short intervals**: for every e > 0 the
number of the primes in (x, x + h] is h / log x + O(h / log(x)^2) for x^(1/2 + e) <= h <= x; and
the n-th prime p differs from the real number y with Li(y) = n by O(sqrt(p) log(p)^2).
The sixth is the **Riemann-von Mangoldt formula** for the
number N(T) of the zeros of zeta in the critical strip with 0 < Im s <= T, counted with their
orders: N(T) = (T / 2 pi) log(T / 2 pi) - T / 2 pi + O(log T), and the same for the zeros on the
critical line. In the books this formula has no hypothesis, and the classical proofs need none;
the proof here uses the Riemann hypothesis.
With the formula come three corollaries for the zeros 1/2 + i t on the critical line: those with
T < t <= T + 1, counted with their orders, are O(log T); there is a constant C such that every
interval from T to T + C with T >= C has the ordinate of a zero; and the n-th positive ordinate,
counted with multiplicity, is (2 pi n / log n) (1 + o(1)).
The seventh is the **theorem of Franel and Landau** on the Farey fractions of order n, the
fractions in the interval 0 < x <= 1 with denominators up to n: if f_1 < f_2 < ... < f_m are
these fractions in their order, then the sum of the |f_k - k/m| over k is O(n^(1/2 + e)) and the
sum of the (f_k - k/m)^2 is O(n^(e - 1)), for every e > 0. Two identities that need no
hypothesis come with it: Franel's formula for the sum of the squares, and that the sum of
cos(2 pi x) over the Farey fractions x of order n is the Mertens function M(n).
The eighth has **the series of M. Riesz and of Hardy and Littlewood**: for real x >= 1 the
series of the (-1)^(k+1) x^k / ((k-1)! zeta(2k)) over k >= 1 converges and its sum is
O(x^(1/4 + e)), and the series of the (-x)^k / (k! zeta(2k+1)) converges and its sum is
O(x^(-1/4 + e)), for every e > 0. These are consequences of the hypothesis, through the bound
for the Mertens function. Each of the two bounds is in fact equivalent to the hypothesis: these
are the criteria of Riesz and of Hardy and Littlewood. That direction is not proved here.
With the two series come **the numbers of Maslanka**, the sums c(k) of the
(-1)^j binom(k,j) / zeta(2j + 2) over j = 0, ..., k: they are O(k^(-3/4 + e)) for every e > 0.
That bound is equivalent to the hypothesis as well, by the criterion of L. Baez-Duarte; here it
is proved from the hypothesis, and the other direction is not proved.
The
ninth counts **the squarefree numbers**: the number of the squarefree n <= x is
6 x / pi^2 + O(x^(2/5 + e)), and that of the k-free numbers, which no k-th power other than 1
divides, is x / zeta(k) + O(x^(2/(2k+1) + e)), for every e > 0. Without the hypothesis, and from
HOL Light's library alone, the two counts are proved with the errors 3 sqrt(x) and 3 x^(1/k),
and with them the density 6 / pi^2 of the squarefree numbers.
The tenth has **Littlewood's bounds near the critical line**, theorems of J. E. Littlewood of
1924 under the Riemann hypothesis: there is a constant C such that for |t| >= 3 and
sigma >= 1/2 + 2 / log log |t| the absolute value of zeta(sigma + i t) lies between
exp(-C log |t| / log log |t|) and exp(C log |t| / log log |t|), and zeta'/zeta(sigma + i t) is
at most C log |t| in absolute value; on the critical line and in the whole half-plane
sigma >= 1/2 the absolute value of zeta(sigma + i t) is at most exp(C log |t| / log log |t|),
which is sharper than the Lindelof hypothesis; and with them, from his bound for 1 / zeta(s)
near the line, **the Mertens function** M(x) and the sum of the Liouville function up to x are
at most sqrt(x) exp(C log x / log log x) in absolute value for x >= 3, which is sharper than
O(x^(1/2 + e)).
With these bounds come **the order of zeta in the left half of the critical strip** and **its
moments on the critical line**: for 0 <= sigma <= 1/2 and |t| >= 1 the absolute value of
zeta(sigma + i t) is at most C |t|^(1/2 - sigma + e), for every e > 0, and the integral
of |zeta(1/2 + i t)|^(2k) over 0 <= t <= T is at most C T^(1 + e), for every k and every e > 0,
which is the form of the Lindelof hypothesis of Hardy and Littlewood; each also with
Littlewood's factor exp(C log |t| / log log |t|) in the place of |t|^e. No asymptotic formula
for a moment is proved.
The eleventh has **the zeros counted with Littlewood's remainder, and their
gaps**: N(T) = (T / 2 pi) log(T / 2 pi) - T / 2 pi + O(log T / log log T), for the zeros of the
critical strip and for those on the critical line; the zeros with an ordinate in (T, T + h],
counted with their orders, are (h / 2 pi) log T + O(log T / log log T) for 0 <= h <= 1; there is
a constant C such that every interval (T, T + C / log log T] with T >= C contains the ordinate
of a zero, so that **the gaps between the zeros tend to 0**; and the order of a zero 1/2 + i t
is at most C log t / log log t. The constants are only said to exist.
The twelfth is **Cramer's mean value theorem**: the integral of (psi(x) - x)^2 over the interval
from X to 2 X is at most C X^2 for X >= 2, so that psi(x) - x has the size of sqrt(x) in mean
square, where von Koch's theorem gives sqrt(x) log(x)^2 at every point.
With it comes the theorem **with its constant**: there is a number A > 0, the sum of the
m^2 / |rho|^2 over the zeros rho of zeta, m being the order of the zero, such that 1 / log X
times the integral of ((psi(x) - x) / x)^2 over the interval from 1 to X tends to A. If all the
zeros are simple, A is the number 2 + gamma - log(4 pi) that is named with the zeros of xi,
below; that all the zeros are simple is not known, and it is not claimed. And with it comes
**Schmidt's theorem**, in the case that the hypothesis holds: there is a c > 0 such that
psi(x) - x >= c sqrt(x) for arbitrarily large x and psi(x) - x <= -c sqrt(x) for arbitrarily
large x.
The thirteenth is **the
divisor problem of Piltz** with the exponent 1/2: for every k >= 1 the number of the k-tuples of
positive integers with product at most x is x P(log x) + O(x^(1/2 + e)) for every e > 0, with a
polynomial P of degree k - 1 and leading coefficient 1 / (k - 1)!. This is what the Lindelof
hypothesis gives for every k; for small k better exponents are known without any hypothesis, and
they are not proved here. With it comes **Dirichlet's theorem** on the number tau(n) of the
divisors of n: the sum of tau(n) over the n <= x is x log x + (2 gamma - 1) x + O(sqrt(x)), with
Euler's constant gamma. It needs no hypothesis and is proved without one, from HOL Light's
library. In these statements too the constants are only said to exist.
The fourteenth is **Landau's formula**: for a fixed real x > 1 the sum of x^rho over the zeros
rho of zeta with 0 < Im rho <= T, counted with their orders,
is -(T / 2 pi) Lambda(x) + O(log T), where Lambda(x) is the von Mangoldt function at x if x is a
natural number and 0 otherwise; the constant depends on x. The fifteenth is **the explicit
formula of von Mangoldt with a sharp cut**: for x >= 2 and T >= 2, psi(x) is x minus the real
part of the sum of x^rho / rho over the zeros rho with |Im rho| <= T, counted with their orders,
up to C (x / T + 1) log(x T)^2, with one constant for all x and T. This is the error term that
is proved; the books have a smaller one. In the books the two formulas have no hypothesis and
are about the zeros of the critical strip; what is proved here is their form for the zeros on
the critical line, which by the Riemann hypothesis are all the zeros. The sixteenth is
**Selberg's theorem on primes in almost all short intervals**: for X >= 2 and log(X)^2 <= h <= X
the integral of (psi(x + h) - psi(x) - h)^2 over the interval from X to 2 X is at most
C h X log(2 X / h)^2 (the literature has this bound for all 1 <= h <= X; here it is proved for
h >= log(X)^2); the x in that interval for which (x, x + h] contains no prime form a set of
measure at most C X log(X)^2 / h, for 0 < h <= X; and if f(x) tends to infinity with x, then for
every e > 0 and all large X every x in the interval from X to 2 X outside a set of measure at
most e X has a prime in (x, x + f(x) log(x)^2].
With it come three statements on **the gaps between consecutive primes**, p' being the least
prime above p: the gaps p' - p >= h that begin at the primes p <= x add up to at most
C x log(x)^2 / h; the squares (p' - p)^2 of the gaps that begin at the primes p <= x add up to
at most C x log(x)^3; and all the n <= N but at most C log(N)^3 of them have a prime between n^2
and (n + 1)^2. Selberg's own theorem is for the sum of the (p' - p)^2 / p, which is O(log(x)^3);
what is proved here is the sum without the weight 1/p, which is a little weaker. Legendre's
conjecture, that there is such a prime for every n, is not proved: only that the exceptions are
few.
The seventeenth has **the zeros of Riemann's
function xi**, which by the hypothesis are the points rho = 1/2 + i g with zeta(rho) = 0: for
every s that is no zero, xi'(s) / xi(s) is the limit, as T grows, of the sums of the
m / (s - rho) over the zeros with |g| <= T, m being the order of the zero (**the partial
fractions**); the products of the (1 - s/rho)^m over the same zeros tend to 2 xi(s)
(**Hadamard's product**); the sum of the m / |rho|^2 over all the zeros is
2 + gamma - log(4 pi), with Euler's constant gamma; and for n >= 1 the number lambda_n of Li,
which is 1 / (n - 1)! times the n-th derivative of s^(n-1) log xi(s) at s = 1, is the limit of
the sums of the m (1 - (1 - 1/rho)^n) over the zeros with |g| <= T, and it is not negative. That
lambda_n >= 0 for all n >= 1 is equivalent to the Riemann hypothesis: this is **Li's
criterion**, and here the direction from the hypothesis is proved; the converse is not.
With them come three **values**: the sums of the m / rho over the zeros with |g| <= T tend to
1 + gamma/2 - log(4 pi)/2, half the number above, which is the first of Li's numbers, lambda_1;
the zeta function has no zero s with 0 < Re s < 1 and |Im s| <= 6, which is only what the sum of
the 1 / |rho|^2 gives (the first zero is near 1/2 + 14.13 i, and that is not proved); and
zeta'(0) = -log(2 pi) / 2, which needs no hypothesis and is proved from HOL Light's library
alone. The eighteenth is **Nicolas's inequality**: for all large x the number
exp(gamma) log theta(x) is less than the product of the 1 / (1 - 1/p) over the primes p <= x,
where theta(x) is the sum of log p over these primes; in other words
N / phi(N) > exp(gamma) log log N for the product N of the primes up to n, for all large n, with
Euler's function phi. By the theorem of J.-L. Nicolas of 1983 the inequality at all these
products is equivalent to the Riemann hypothesis; here the direction from the hypothesis is
proved, and for all large n only: the small ones are not covered, no bound for "large" is given,
and the converse is not proved. In these statements too the constants are only said to exist.

Nine stand on the generalized Riemann hypothesis for Dirichlet L-functions, one of the
forms named above, and each of them is uniform in the modulus. The first is the distribution
of the **primes in arithmetic progressions** with the error term of the hypothesis,
psi(x; q, a) = x/phi(q) + O(sqrt(x) log(q x)^2) with one constant for all moduli q, and the
bound C (phi(q) log q)^2 for the least prime in a progression. The second is **Ankeny's
theorem**: the least quadratic non-residue modulo a prime p is at most C log(p)^2. The third
is **Miller's primality test**: there is a constant C such that an odd number n > 1 is prime
if and only if it passes the strong pseudoprime test to every base up to C log(n)^2.
The fourth has the **L-functions to the right of the critical line**: for a character chi
modulo q that is not principal, L(s, chi) and 1 / L(s, chi) are O((q (|t| + 2))^e) for
Re s >= 1/2 + d, L(s, chi) is so on the critical line as well, which is the Lindelof
hypothesis in the modulus and in the height together, and |L(1, chi)| lies between
1 / (C log q) and C log q. The fifth bounds **the least prime with a given quadratic
character**: for a real character chi modulo q that is not principal some prime
p <= C log(q)^2 has chi(p) = 1 and some has chi(p) = -1, so that every quadratic field
Q(sqrt d) has a prime that splits and a prime that is inert up to C log(4 |d|)^2. The sixth is
**the least primitive root of a prime**: every prime p has a primitive root, and a prime one,
that is at most C (omega(p - 1) + 1)^6 log(p)^2, where omega(p - 1) is the number of the primes
that divide p - 1, and so at most C log(p)^8.
The seventh counts **the zeros of Dirichlet L-functions**: for a primitive character chi modulo
q > 1 the number N(T, chi) of the zeros of L(s, chi) in the critical strip with |Im s| <= T,
counted with their orders, is (T / pi) log(q T / (2 pi e)) + O(log(q T)), with one constant for
all q, chi and T, and the same holds for the zeros on the critical line. This is the Riemann-von
Mangoldt formula for Dirichlet L-functions. In the books it has no hypothesis, and the classical
proofs need none; the proof here uses the generalized Riemann hypothesis, as that for zeta uses
the Riemann hypothesis.
With the formula come two corollaries for the zeros 1/2 + i t of L(s, chi) on the critical line:
those with T < |t| <= T + 1, counted with their orders, are O(log(q T)); and there is a constant
C such that for every T >= C some zero has T < |t| <= T + C. The constants are the same for all
q and chi.
The eighth has **Littlewood's bounds on the line 1**: for a character chi modulo q that is not
principal, L(1, chi) and 1 / L(1, chi) are O(log log q), and on the whole line L(1 + i t, chi)
and its reciprocal are O(log log(q (|t| + 2))); L'/L(s, chi) is O(log log(q (|t| + 2))) in the
half-plane Re s >= 1; and, by the Riemann hypothesis, zeta(1 + i t) and 1 / zeta(1 + i t) are
O(log log |t|) for |t| >= 3, and zeta'/zeta(s) is so for Re s >= 1. Littlewood's theorems have
constants in front of log log; they are not proved here. With these bounds comes one for **the
sums of a character**: the sum of chi(n) over the n <= x is O(q^e x^(1/2 + e)) for every e > 0.
The statements give no value for C.
The ninth has **Littlewood's theorems for Dirichlet L-functions**, his theorems of 1924 for the
zeta function in the form for L(s, chi), with one constant for all moduli, characters and
heights. For a character chi modulo q that is not principal, with y = q (|t| + 2): the absolute
value of L(sigma + i t, chi) lies between exp(-C log y / log log y) and
exp(C log y / log log y), and L'/L(sigma + i t, chi) is at most C log y in absolute value, for
sigma >= 1/2 + 2 / log log y; and |L(sigma + i t, chi)| is at most exp(C log y / log log y) on
the critical line and in the half-plane sigma >= 1/2. For a primitive character chi modulo
q > 1: N(T, chi) = (T / pi) log(q T / (2 pi e)) + O(log(q T) / log log(q T)), for the zeros of
the critical strip and for those on the critical line; the zeros 1/2 + i t with T
< |t| <= T + h, counted with their orders, are (h / pi) log(q T) + O(log(q T) / log log(q T))
for 0 <= h <= 1; and for every T >= C some zero has T < |t| <= T + C / log log(q T). The order
of a zero 1/2 + i t of L(s, chi) is at most C log y / log log y.

Four stand on the extended Riemann hypothesis for the Dedekind zeta functions. The first is
the **prime ideal theorem** with the error term of the hypothesis. For a number field of
degree n with the discriminant d the number of the prime ideals of norm at most x is
Li(x) + O(sqrt(x) log(|d| x^n)), with one constant for all number fields; with it come a
prime ideal of degree one of norm at most C (log |d| + n)^2 and, for a field that is Galois
over Q, the count of the primes that split completely and such a prime up to the same bound,
and the **theorem of Frobenius** with the same error term: in a Galois extension of number
fields, the count of the unramified prime ideals whose Frobenius elements generate a
conjugate of a given cyclic subgroup of the Galois group. The prime ideal theorem itself is
Landau's and the density theorem Frobenius's, and they need no hypothesis; what the
hypothesis gives is the error term. The second has the **prime ideals of degree one in short
intervals**: for x >= 2 an interval from x to x + h with h <= x and h at least a constant
times sqrt(x) (log |d| + n log x) contains at least h / (C log(2 x)) prime ideals whose norm
is a prime number, and for a Galois extension the same bound holds, with the degree and the
discriminant of the upper field, for its degree times the number of the prime ideals of
degree one of the lower field that split completely. Corollary A.1 of the preprint on the
extended Riemann hypothesis is a statement of this kind for a conjugacy class of the Galois
group; the subsection below says in which forms its case of the class of the identity is
proved here, and that no other class is.
The third is **Artin's conjecture on primitive roots**, after Hooley, for every base: for an
integer a other than -1 and the squares the number of the primes p <= x for which a is a
primitive root is A Li(x) + O(x log(log x) / log(x)^2) with a number A > 0, so that these
primes have the density A among the primes; and a is a primitive root modulo infinitely many
primes exactly if it is not -1 and not a square. The theorems give the density: it is
Artin's constant, the product of 1 - 1/(q (q - 1)) over the primes q, times a positive
rational number that depends on a and is 1 for a = 2. C. Hooley proved this in 1967 under
the Riemann hypothesis for the Dedekind zeta functions of the fields Q(zeta_k, a^(1/k)), and
that hypothesis is a theorem here. The facts on these fields that the proof needs, their
degrees among them, are proved from HOL Light's library alone and have a check file of their
own.
The fourth has **Hasse's densities**: the number of the primes p <= x that divide some number
2^n + 1 is (17/24) Li(x) + O(sqrt(x) log(x)^2), and for an odd prime q and an integer a that is
not a q-th power the number of the primes p <= x for which q divides the order of a modulo p is
(q / (q^2 - 1)) Li(x) + O(sqrt(x) log(x)^2); so these primes have the densities 17/24 and
q / (q^2 - 1) among the primes. H. Hasse proved the two densities in 1965 and 1966, and they
need no hypothesis. What is proved here is the count with the error term that the extended
Riemann hypothesis gives, which is a theorem here, and the densities from it; the proof without
hypothesis is not here. With them come the degrees of the Kummer fields Q(zeta_k, a^(1/k)) for k
a power of a prime, which use no hypothesis.

Four theorems stand on none of these proofs: they need no hypothesis and use none, and they are
proved from HOL Light's library alone. Two are the theorems of **Landau** and of **Gronwall**
on the extreme orders of Euler's function phi and of the sum of the divisors sigma: the lower
limit of phi(n) log log n / n is exp(-gamma) (E. Landau, 1903), and the upper limit of
sigma(n) / (n log log n) is exp(gamma) (T. H. Gronwall, 1913), with Euler's constant gamma. They
are here because they stand on Mertens's third theorem with its constant, named above, and
because they are the theorems behind two criteria for the Riemann hypothesis: that of
J.-L. Nicolas (1983), for phi at the products of the first primes, and that of G. Robin (1984),
sigma(n) < exp(gamma) n log log n for all n > 5040. Nicolas's inequality for all large products
of the first primes is proved here from the hypothesis, and it is named above; for every
product, and for Robin's inequality, explicit constants are needed in every error term, and
those are not proved.
The other two are **the theorem of Mason and Stothers**, which is the abc conjecture for
polynomials and is a theorem: if A + B = C for polynomials with complex coefficients, not all
three constant, and A and B have no common zero, then each of the three degrees is less than the
number of the distinct zeros of A B C; and its best known corollary, **Fermat's last theorem for
polynomials**: for k >= 3 there are no such polynomials X, Y and Z with X^k + Y^k = Z^k. They
stand beside the consequences of the abc conjecture as their classical analogue: they do not
follow from that conjecture, they say nothing about integers, and no theorem of this repository
is used in their proof.

Every theorem named below has no hypothesis, and each proof assumes nothing beyond the three
axioms of HOL Light (`ETA_AX`, `SELECT_AX`, `INFINITY_AX`): no axiom is added and no theorem
is taken on trust.

<a href="https://hol-light.github.io/benchmark-results/"><img src="https://img.shields.io/badge/hol%20light%20benchmark-8A2BE2" alt="Proofs are continuously checked by HOL Light Benchmarks" /></a>

## The theorems

The statements are shown as HOL Light prints them at the end of a load.

### The Riemann hypothesis and its extensions

```
RH_MAIN_RIEMANN_ZETA_ZEROS =
  |- forall s.
       riemann_zeta s = Cx (&0) /\
       ~(exists n. s = --Cx (&2) * (Cx (&n) + Cx (&1)))
       ==> Re s = &1 / &2
```

Every zero of the Riemann zeta function other than -2, -4, ... has real part 1/2
(`RH/riemann_hypothesis.ml`). `riemann_zeta` is the zeta function of HOL Light's own library
(`Multivariate/zeta.ml`), defined on the whole plane. The theorem follows from the form for
the zeros in the open strip, `RH_MAIN_RIEMANN_HYPOTHESIS`, with the lemma that a zero other
than -2, -4, ... lies in that strip (`RH_NONTRIVIAL_ZERO_IN_STRIP`, `RH/rh_rational.ml`); the
statement of that form is the constant

```
rh_riemann_hypothesis =
  |- rh_riemann_hypothesis <=>
   (forall s.
        riemann_zeta s = Cx (&0) /\ &0 < Re s /\ Re s < &1 ==> Re s = &1 / &2)
```

For number fields (`RH/extended_riemann_hypothesis.ml`):

```
ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE =
  |- forall k.
       number_field k
       ==> (exists g.
                g holomorphic_on (:real^2) /\
                ~(g (Cx (&1)) = Cx (&0)) /\
                (forall s.
                     &1 < Re s ==> g s = (s - Cx (&1)) * dedekind_zeta k s) /\
                (forall s.
                     &0 < Re s /\ Re s < &1 /\ g s = Cx (&0)
                     ==> Re s = &1 / &2))
```

For every number field `k` the function (s - 1) zeta_k(s) has an entire continuation, and
its zeros with 0 < Re s < 1 lie on the line Re s = 1/2. `number_field` and `dedekind_zeta`
are those of HOL Light (`ANT/numfield.ml`, `ANT/dedekind_zeta.ml`). The case of the rationals
is a second proof of the Riemann hypothesis (`ERH_MAIN_RIEMANN_HYPOTHESIS`): this file does
not load the first.

Forms of the generalized Riemann hypothesis, derived from the theorem for number fields
(`RH/grh_main.ml`, `RH/grh_lfun.ml`, `RH/grh_strong_erh.ml`, `RH/grh_hecke_rat.ml`,
`RH/grh_abelian.ml`):

```
ERH_GRH_DIRICHLET_L_CRITICAL_LINE =
  |- forall q c s.
       dirichlet_character q c /\
       ~(q = 0) /\
       dirichlet_lfunction q c s = Cx (&0) /\
       &0 < Re s /\
       Re s < &1
       ==> Re s = &1 / &2

ERH_GRH_PRIMITIVE_L_ZEROS =
  |- forall q c s.
       primitive_character q c /\
       ~(q = 0) /\
       dirichlet_lfunction q c s = Cx (&0)
       ==> Re s = &1 / &2 \/
           c (q - 1) = Cx (&1) /\ (exists n. s = --Cx (&(2 * n))) \/
           c (q - 1) = --Cx (&1) /\ (exists n. s = --Cx (&(2 * n + 1)))

ERH_GRH_DEDEKIND_ZETA_ZEROS =
  |- forall k g.
       number_field k /\
       g holomorphic_on (:real^2) /\
       (forall s. &1 < Re s ==> g s = (s - Cx (&1)) * dedekind_zeta k s)
       ==> (forall s.
                g s = Cx (&0) ==> Re s = &1 / &2 \/ (exists n. s = --Cx (&n)))

ERH_GRH_HECKE_RAT =
  |- forall om s.
       finite_order_hecke_character rational_field om /\
       &0 < Re s /\
       Re s < &1 /\
       erh_hecke_l rational_field om {} s = Cx (&0)
       ==> Re s = &1 / &2

ERH_GRH_ARTIN_ABELIAN =
  |- forall k l h psi.
       number_field k /\
       number_field l /\
       ring_homomorphism (k,l) h /\
       galois_extension (k,l) h /\
       abelian_group (galois_group (k,l) h) /\
       group_homomorphism (galois_group (k,l) h,unit_group complex_ring) psi
       ==> (exists f.
                (forall z. ~(z = Cx (&1)) ==> f analytic_on {z}) /\
                ((exists g.
                      g IN group_carrier (galois_group (k,l) h) /\
                      ~(psi g = Cx (&1)))
                 ==> f holomorphic_on (:real^2)) /\
                (forall s.
                     &1 < Re s ==> f s = artin_abelian_lseries (k,l) h psi s) /\
                (forall s.
                     &0 < Re s /\ Re s < &1 /\ f s = Cx (&0)
                     ==> Re s = &1 / &2))
```

The zeros in the strip of the L-function of every Dirichlet character lie on the line; all
zeros of a primitive L-function and of a Dedekind zeta function lie on the line or are the
trivial ones; the same holds in the strip for the L-functions of the Hecke characters of
finite order of the rationals and for the L-series of the characters of an abelian extension
of number fields. `dirichlet_lfunction` is HOL Light's (`Multivariate/zeta.ml`);
`erh_hecke_l` (`RH/erh_hecke_l.ml`) and `artin_abelian_lseries` (`FLT/artinabelian.ml`) are
defined in this repository. The top files have more forms; among them
`ERH_GRH_DEDEKIND_ZETA_TRIVIAL_ZEROS` (`RH/grh_sharp_zero.ml`), which says which of the
points 0, -1, -2, ... are zeros, and `ERH_GRH_HECKE_ABELIAN` (`RH/grh_abelian.ml`).

### The abc conjecture

```
ABC_ABC =
  |- forall e.
       &0 < e
       ==> FINITE
           {a,b,c | 0 < a /\
                    0 < b /\
                    0 < c /\
                    pairwise (\x y. coprime (x,y)) {a, b, c} /\
                    a + b = c /\
                    &(abc_radical (a * b * c)) rpow (&1 + e) < &c}

ABC_ABC_VARIANTS_LT_CONSTANT_MUL =
  |- forall e.
       &0 < e
       ==> (exists C.
                forall a b c.
                    0 < a /\
                    0 < b /\
                    0 < c /\
                    pairwise (\x y. coprime (x,y)) {a, b, c} /\
                    a + b = c
                    ==> &c < C * &(abc_radical (a * b * c)) rpow (&1 + e))
```

For every e > 0 only finitely many triples of pairwise coprime positive integers with
a + b = c have rad(abc)^(1+e) < c; equivalently c < C rad(abc)^(1+e) with a constant C that
depends on e (`ABC/abc_conjecture.ml`). The proof gives no value for C. The radical is

```
abc_prime_factors =
  |- forall n. abc_prime_factors n = {p | prime p /\ p divides n /\ ~(n = 0)}

abc_radical =
  |- forall n. abc_radical n = nproduct (abc_prime_factors n) (\p. p)
```

A third form, `ABC_ABC_VARIANTS_QUALITY`, is stated with the quality log c / log rad(abc).

### Hilbert's tenth problem over Q

```
H10Q_INTEGERS_DIOPHANTINE =
  |- diophantine rational_field {a | integer (a one)}

H10Q_INTEGERS_POLYNOMIAL =
  |- exists ph.
       forall b.
           integer b <=>
           (exists x.
                (forall j. rational (x j)) /\ x 0 = b /\ zval_real x ph = &0)
```

The integers are a Diophantine subset of the rationals (`H10/hilbert_tenth_over_q.ml`): by
the first theorem in the sense of the general definition

```
diophantine =
  |- forall s r.
       diophantine r s <=>
       (exists n f.
            (forall i. i < n ==> ring_polyfun r (f i)) /\
            s =
            {a | (forall v. a v IN ring_carrier r) /\
                 (exists x.
                      (forall j. x j IN ring_carrier r) /\
                      (forall i. i < n ==> f i (dio_join a x) = ring_0 r))})
```

and by the second by one polynomial with integer coefficients: a real number b is an
integer exactly when the polynomial has a rational zero with b as its first coordinate
(`zval_real x ph` is the value at `x` of a polynomial `ph` given as a term: variables,
integer constants, sums and products; `Elliptic/h10nonstd.ml`).

The rational points that the construction needs come from a criterion for congruent
numbers (`Congruent/comparison.ml`):

```
TYZ7_GENUS_CRITERION =
  |- forall D.
       squarefree D /\
       (D == 7) (mod 8) /\
       ODD (tyz7_genus_sum genus_class_number D)
       ==> congruent_number (&D)
```

The link to logic is an optional part of the repository (`H10/undecidability.ml`, which the
loads above do not read). With Hilbert's tenth problem over the integers, which this
repository proves as well (the steps of the theorem of Matiyasevich, Robinson, Davis and
Putnam in `Elliptic/mrdp.ml`; the theorem, `SIGMA1_NDIOPHANTINE`, and
`H10Z_NONSOLVABLE_NOT_SIGMA1` in `Elliptic/h10zundec.ml`, a file of the optional part), it
derives

```
H10Q_NOT_DELTA1 =
  |- ~delta1
    {zcode f | exists x. (forall j. rational (x j)) /\ zval_real x f = &0}
```

The set of the codes of the polynomials with integer coefficients that have a rational zero
is not Delta-1, that is, it and its complement are not both Sigma-1 definable in the
standard model of arithmetic. (That this is undecidability in the usual sense rests on the
classical characterization of the recursively enumerable sets, which is not formalized.)

### Beal's conjecture and Fermat's Last Theorem

```
BEAL_CONJECTURE =
  |- forall a b c x y z.
       0 < a /\
       0 < b /\
       0 < c /\
       3 <= x /\
       3 <= y /\
       3 <= z /\
       a EXP x + b EXP y = c EXP z
       ==> (exists p. prime p /\ p divides a /\ p divides b /\ p divides c)

BEAL_FERMAT =
  |- forall n x y z.
       3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
       ==> ~(x EXP n + y EXP n = z EXP n)
```

If a^x + b^y = c^z with positive integers a, b, c and exponents x, y, z >= 3, then a prime
divides a, b and c (`Beal/beal_conjecture.ml`); Fermat's Last Theorem is the corollary for
x = y = z (`Beal/pbeal_fermat.ml`, which that file loads). The two statements use nothing but
the arithmetic of the natural numbers.

### Extras: Fermat's Last Theorem without the searches, Catalan's conjecture, and 4-full numbers

```
BEAL_FERMAT_DIRECT =
  |- forall n x y z.
       3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
       ==> ~(x EXP n + y EXP n = z EXP n)
```

The same statement as `BEAL_FERMAT`, proved in `Extras/beal_fermat_direct.ml` without the finite
searches of the proof of Beal's conjecture. From that proof it takes one bound, the first
conjunct of `BEAL_CYCLIC_RATIONAL_BOUNDS` (`Beal/beal_cyclic_rational.ml`): three pairwise
coprime 4-full numbers of which one is the sum of the other two are below 2^74. The rest is the
exponents 3 and 4 (`FLT3`, `Baker/flt3.ml`, and `FLT4`, `Library/pythagorean.ml`, of HOL Light)
and elementary number theory, the relations of Barlow and Abel.

The idea of this proof is D. J. Bernstein's (messages of 23 and 24 December 2026 in the
[HOL Light Zulip chat](https://hol-light.zulipchat.com/#narrow/channel/473085-Math-challenges/topic/FLT/near/654493393)):
do Fermat's Last Theorem directly, rather than Beal's conjecture first, and a height bound
for sums of three pairwise coprime 4-full numbers leaves only small checks, with none of the
finite computations of the proof of Beal's conjecture. His remarks were for the bound 2^42
of the preprint on the conjecture, which has no formal proof, and close the small exponents
by congruences modulo a few primes; the proof here takes the bound 2^74, which has one, and
the relations of Barlow and Abel.

Catalan's conjecture:

```
CATALAN_CONJECTURE =
  |- forall x y m n.
       1 <= y /\ 2 <= m /\ 2 <= n /\ x EXP m = y EXP n + 1
       ==> x = 3 /\ y = 2 /\ m = 2 /\ n = 3

CATALAN_CONJECTURE_INT =
  |- forall x y m n.
       ~(x = &0) /\ ~(y = &0) /\ 2 <= m /\ 2 <= n /\ x pow m - y pow n = &1
       ==> (x = &3 \/ x = -- &3) /\ y = &2 /\ m = 2 /\ n = 3
```

If x^m = y^n + 1 with y >= 1 and exponents m, n >= 2, then x = 3, y = 2, m = 2 and n = 3: 8 and
9 are the only consecutive perfect powers. This is Catalan's conjecture, the theorem of
Mihailescu (2002), over the natural numbers and, in the second form, over the integers
(`Extras/catalan_conjecture.ml`). HOL Light's library has the theorem of Tijdeman
(`CATALAN_FINITE`, `Baker/catalan_finite.ml`): the solutions are finite in number, by Baker's
method and without a bound that could be evaluated; the proof here takes three small lemmas of
that file.

The proof is not that of Mihailescu. From the proof of Beal's conjecture it takes one bound, the
second conjunct of `BEAL_CYCLIC_RATIONAL_BOUNDS` (`Beal/beal_cyclic_rational.ml`), for the sums
t = u + 1 and u = t + 1: of two consecutive numbers, one 3-full and the other 5-full, the 5-full
one is below 2^132. It loads none of the finite searches of that proof. The rest is classical:
of HOL Light, the theorem of Lebesgue (`LEBESGUE`, `Baker/lebesgue.ml`), the descent of
Ko Chao's case (`KO_CHAO_DESCENT`, `Baker/kochao.ml`), the factorizations of Cassels' type
(`Baker/catalan_nt.ml`) and the case of equal exponents (`CATALAN_EQUAL_EXPONENTS`,
`Baker/catalan.ml`); of the proof of Beal's conjecture, Euler's theorem on cubes in arithmetic
progression (`PBEAL_AP_DESCENT`, `Beal/pbeal_progression.ml`); and the evaluation of 1,655
numbers when the file is loaded. The head of the file has the route.

No two consecutive numbers are both 4-full:

```
CONSECUTIVE_FOURFULL =
  |- forall n.
       1 <= n /\ (forall p. prime p /\ p divides n ==> p EXP 4 divides n)
       ==> (exists p. prime p /\ p divides n + 1 /\ ~(p EXP 4 divides n + 1))

CONSECUTIVE_FOURFULL_BEAL =
  |- forall n. ~(beal_full 4 n /\ beal_full 4 (n + 1))
```

A number is 4-full when every prime that divides it divides it at least four times
(`Extras/consecutive_fourfull.ml`). The first statement needs no definition of this repository:
if n >= 1 is 4-full, then some prime divides n + 1 and its fourth power does not. The second has
`beal_full` (`Beal/beal_primitive_sum.ml`), for which 1 is 4-full and 0 is not; by divisibility
alone 0 and 1 would be a pair, hence 1 <= n in the first. This is the case v = 1 of the question
whether a sum u + v = t of three pairwise coprime 4-full numbers exists. That question is not
settled here. (For 3-full numbers A. Nitaj found infinitely many such sums: "On a conjecture of
Erdos on 3-powerful numbers", Bulletin of the London Mathematical Society 27, 1995.)

The proof belongs with that of Catalan's conjecture. From the proof of Beal's conjecture it
takes one bound, the lemma `BEAL_CYCLIC_FIBER_ON_PRIM_SUM` (`Beal/beal_cyclic_rational.ml`) for
the sum t = u + 1 of two consecutive numbers: if both are 4-full, the larger is below 2^63
(`FOURFULL_BOUND`). It loads none of the finite searches of that proof. The rest is elementary:
residues modulo 16, the shape a^4 b^5 c^6 d^7 of an odd 4-full number, and a search in which
43,057 numbers are shown not to be 4-full, each by a certificate that is found outside the logic
and checked inside. Nothing of the search stands in the file: it is computed when the file is
loaded. The head of the file has the route and the counts.

### Extras: consequences of the abc conjecture, and Mazur's conjecture

```
ABC_APP_PILLAI =
  |- forall k.
       0 < k
       ==> FINITE
           {x,y,m,n | 2 <= x /\
                      2 <= y /\
                      2 <= m /\
                      2 <= n /\
                      x EXP m = y EXP n + k}

ABC_APP_FERMAT_CATALAN =
  |- FINITE
   {x,y,z,p,q,r | 2 <= x /\
                  2 <= y /\
                  coprime (x,y) /\
                  ~(p = 0) /\
                  ~(q = 0) /\
                  ~(r = 0) /\
                  inv (&p) + inv (&q) + inv (&r) < &1 /\
                  x EXP p + y EXP q = z EXP r}

ABC_APP_NON_WIEFERICH =
  |- forall a.
       2 <= a
       ==> INFINITE {p | prime p /\ ~(a EXP (p - 1) == 1) (mod (p EXP 2))}

ABC_APP_BROCARD =
  |- FINITE {n,m | FACT n + 1 = m EXP 2}
```

Twenty classical consequences of the abc conjecture (`Extras/abc_consequences.ml`), each
proved from the abc conjecture as a theorem (`ABC_RATIONAL_REDUCTION`,
`ABC/abc_rational_deduction.ml`); none has the conjecture as a hypothesis. Nine of them come
first, eight more stand below, and three more behind those. Of the nine, the four above are
Pillai's conjecture: for every k > 0 the equation x^m = y^n + k has finitely many solutions with
x, y, m, n >= 2; the Fermat-Catalan conjecture: x^p + y^q = z^r has finitely many solutions with
coprime x, y >= 2, positive exponents and 1/p + 1/q + 1/r < 1; Silverman's theorem: to every
base a >= 2 there are infinitely many primes p with a^(p-1) not congruent to 1 modulo p^2, the
primes that are not Wieferich primes to the base a (it is a corollary now of the count
`ABC_APP_NON_WIEFERICH_COUNT`, below); and Brocard's problem: n! + 1 = m^2 has finitely many
solutions. The other five:

- `ABC_APP_DABROWSKI`: for every a > 0 the equation n! + a = m^2 has finitely many solutions;
- `ABC_APP_POWERFUL_TRIPLES`: only finitely many n > 0 are such that n, n + 1 and n + 2 are all
  powerful (divisible by the square of each of their prime divisors);
- `ABC_APP_ERDOS_WOODS`: only finitely many pairs 0 < x < y are such that x + i and y + i have the
  same prime divisors for i = 0, 1 and 2;
- `ABC_APP_HALL_WEAK`, the weak form of Hall's conjecture: for every e > 0 there is a constant C
  with x <= C |x^3 - y^2|^(2+e) for all natural numbers x and y such that x^3 is not y^2;
- `ABC_APP_FERMAT_TYPE_CURVES`: only finitely many (x, y, p, q) with nonzero rational numbers x
  and y, exponents p, q >= 2 and 1/p + 1/q + 1/max(p,q) < 1 satisfy x^p + y^q = 1.

None of the nine comes with a bound: the sets are finite or infinite, the constant C has no
value, and no solution is listed, since the proof of the abc conjecture is not effective. The
arguments are those of the literature that the heads of the files name: the survey of Granville
and Tucker, and Silverman, Overholt, Dabrowski, Langevin, and Darmon and Granville.
`Extras/abc_app_restored.ml` has lemmas of two files of `ABC/` that were taken out when this
repository was cut and that these proofs use.

Eight more consequences of the abc conjecture:

```
ABC_APP_NAGELL_LJUNGGREN =
  |- FINITE
   {x,y,n,q | 2 <= x /\
              2 <= y /\
              3 <= n /\
              2 <= q /\
              x EXP n - 1 = (x - 1) * y EXP q}

ABC_APP_CONSECUTIVE_FULL =
  |- forall k l.
       ~(k = 0) /\ ~(l = 0) /\ inv (&k) + inv (&l) < &1
       ==> FINITE
           {n | 0 < n /\
                (forall p. prime p /\ p divides n ==> p EXP k divides n) /\
                (forall p.
                     prime p /\ p divides n + 1 ==> p EXP l divides n + 1)}

ABC_APP_CONSECUTIVE_THREEFULL =
  |- FINITE
   {n | 0 < n /\
        (forall i p.
             i <= 1 /\ prime p /\ p divides n + i ==> p EXP 3 divides n + i)}

ABC_APP_COCHRANE_DRESSLER =
  |- forall e.
       &0 < e
       ==> (exists C.
                &0 < C /\
                (forall a b.
                     0 < a /\
                     a < b /\
                     (forall p. prime p ==> (p divides a <=> p divides b))
                     ==> C * &a rpow (&1 / &2 - e) <= &b - &a))

ABC_APP_NON_WIEFERICH_COUNT =
  |- forall a.
       2 <= a
       ==> (exists c X.
                &0 < c /\
                (forall x.
                     X <= x
                     ==> c * log x <=
                         &(CARD
                          {p | prime p /\
                               &p <= x /\
                               ~(a EXP (p - 1) == 1) (mod (p EXP 2))})))

ABC_APP_POWERFUL_POWER_MINUS_ONE =
  |- FINITE
   {x,n | 2 <= x /\
          3 <= n /\
          (forall p.
               prime p /\ p divides x EXP n - 1
               ==> p EXP 2 divides x EXP n - 1)}

ABC_APP_POWERFUL_MERSENNE =
  |- forall a.
       2 <= a
       ==> FINITE
           {n | forall p.
                    prime p /\ p divides a EXP n - 1
                    ==> p EXP 2 divides a EXP n - 1}

ABC_APP_POWERFUL_FIBONACCI =
  |- FINITE
   {n | forall p. prime p /\ p divides fib n ==> p EXP 2 divides fib n}
```

These eight are printed by the same check file, behind the nine. Each is a consequence of the
abc conjecture, which is a theorem of this repository, and none has a hypothesis.

- `ABC_APP_NAGELL_LJUNGGREN` (`Extras/abc_app_nagell_ljunggren.ml`), the equation of Nagell and
  Ljunggren: (x^n - 1) / (x - 1) = y^q has only finitely many solutions in natural numbers x >= 2,
  y >= 2, n >= 3 and q >= 2, all four unknowns at once. The left side is 1 + x + ... + x^(n-1),
  the number that is written with n digits 1 in the base x. Three solutions are known,
  1 + 3 + 9 + 27 + 81 = 11^2, 1 + 7 + 49 + 343 = 20^2 and 1 + 18 + 324 = 7^3, and it is
  conjectured that there is no other; that is not proved here, and neither is any of the theorems
  on the equation that are known without hypothesis;
- `ABC_APP_CONSECUTIVE_FULL` and `ABC_APP_CONSECUTIVE_THREEFULL`
  (`Extras/abc_app_full_numbers.ml`): call a natural number k-full if p^k divides it for every
  prime p that divides it. If 1/k + 1/l < 1, only finitely many n >= 1 have n k-full and n + 1
  l-full; in particular only finitely many n >= 1 have n and n + 1 both 3-full. Whether two
  consecutive 3-full numbers exist is a question of P. Erdos; the theorem does not decide it: for
  3-full numbers only the finiteness is proved. Without abc this repository has that no two
  consecutive numbers are both 4-full (`CONSECUTIVE_FOURFULL`, above);
- `ABC_APP_COCHRANE_DRESSLER` (`Extras/abc_app_same_primes.ml`), the gaps between integers with
  the same prime factors: for every e > 0 there is a constant C > 0 such that
  b - a >= C a^(1/2 - e) for all natural numbers 0 < a < b that are divisible by the same primes
  (T. Cochrane and R. E. Dressler, "Gaps between integers with the same prime factors",
  Mathematics of Computation 68 (1999), 395-401). The exponent 1/2 cannot be raised; this remark
  of the head of the file is not proved here;
- `ABC_APP_NON_WIEFERICH_COUNT` (`Extras/abc_app_silverman.ml`), the count of J. H. Silverman
  ("Wieferich's criterion and the abc-conjecture", Journal of Number Theory 30 (1988), 226-237):
  for every a >= 2 there are c > 0 and X such that for all x >= X at least c log x primes p <= x
  have a^(p-1) not congruent to 1 modulo p^2. No more than c log x is proved.
  `ABC_APP_NON_WIEFERICH`, above, the infinitude of these primes, is its corollary now;
- `ABC_APP_POWERFUL_POWER_MINUS_ONE`, `ABC_APP_POWERFUL_MERSENNE` and `ABC_APP_POWERFUL_FIBONACCI`
  (`Extras/abc_app_powerful_terms.ml`), powerful terms: only finitely many of the numbers x^n - 1
  with x >= 2 and n >= 3 are powerful, all bases and all exponents at once; for every a >= 2 only
  finitely many of the numbers a^n - 1 are powerful; and only finitely many Fibonacci numbers are
  powerful (P. Ribenboim and P. G. Walsh, "The ABC conjecture and the powerful part of terms in
  binary recurring sequences", Journal of Number Theory 74 (1999), 134-147). In the first of the
  three the exponent n = 2 is left out: by a remark of the head of the file, which is not proved
  here, infinitely many numbers x^2 - 1 are powerful.

None of the eight comes with a bound: the constants and the finite sets are only said to exist,
and no solution is listed, since the proof of the abc conjecture is not effective. In the
statements x, y, n, q, k, l, a, b and p are natural numbers, and the subtraction of natural
numbers is cut off at 0: for x >= 2 the term `x EXP n - 1` is the number x^n - 1. That
`p EXP k divides m` for every prime p that divides m says that m is k-full, and with `p EXP 2`
that it is powerful; the numbers 0 and 1 are so for every k. `rpow` is the power with a real
exponent and `log` the natural logarithm. `fib` is the Fibonacci sequence of HOL Light
(`Examples/gcdrecurrence.ml`): fib 0 = 0, fib 1 = 1 and fib(n + 2) = fib(n + 1) + fib n. In the
count of Silverman the primes that divide a are counted: for them a^(p-1) is 0 modulo p.

Three further consequences of the abc conjecture:

```
ABC_APP_NON_WALL_SUN_SUN_COUNT =
  |- exists c X.
       &0 < c /\
       (forall x.
            X <= x
            ==> c * log x <=
                &(CARD
                 {p | prime p /\
                      &p <= x /\
                      ~(p EXP 2 divides fib (p - 1) * fib (p + 1))}))

ABC_APP_NON_WALL_SUN_SUN =
  |- INFINITE {p | prime p /\ ~(p EXP 2 divides fib (p - 1) * fib (p + 1))}

ABC_APP_NON_WIEFERICH_PROGRESSION =
  |- forall a k.
       2 <= a /\ 1 <= k
       ==> (exists c X.
                &0 < c /\
                (forall x.
                     X <= x
                     ==> c * log x <=
                         &(CARD
                          {p | prime p /\
                               &p <= x /\
                               (p == 1) (mod k) /\
                               ~(a EXP (p - 1) == 1) (mod (p EXP 2))})))
```

These three are printed by the same check file, behind the seventeen. Each is a consequence of
the abc conjecture, which is a theorem of this repository, and none has a hypothesis. They are
counts of primes of the kind of Silverman's count, above, and their proofs use its steps, which
`Extras/abc_app_silverman.ml` states by themselves now (`ABC_APP_SILVERMAN_EXACT_PART`,
`ABC_APP_SILVERMAN_COUNT`, `ABC_APP_SILVERMAN_COUNT_INFINITE`; lemmas here).

- `ABC_APP_NON_WALL_SUN_SUN_COUNT` and `ABC_APP_NON_WALL_SUN_SUN`
  (`Extras/abc_app_wall_sun_sun.ml`), the primes that are not Wall-Sun-Sun primes. Write F(n) for
  the n-th Fibonacci number. A prime p is called a Wall-Sun-Sun prime if p^2 divides F(p - (5/p)),
  where (5/p) is the Legendre symbol; in the statements this is the condition that p^2 divides
  F(p - 1) F(p + 1), without the symbol. There are c > 0 and X such that for all x >= X at least
  c log x primes p <= x are not Wall-Sun-Sun primes, and so these primes are infinitely many. No
  more than c log x is proved. No Wall-Sun-Sun prime is known; the statements do not say that
  there is none. The primes are named after D. D. Wall ("Fibonacci series modulo m", American
  Mathematical Monthly 67 (1960), 525-532) and after Sun and Sun (1992). The argument is that of
  Silverman for the Wieferich primes, with the Fibonacci numbers in the place of the numbers
  a^n - 1 and the rank of p, the least n >= 1 for which p divides F(n), in the place of the order
  of a modulo p;
- `ABC_APP_NON_WIEFERICH_PROGRESSION` (`Extras/abc_app_wieferich_progressions.ml`), the
  non-Wieferich primes in arithmetic progressions: for every a >= 2 and every k >= 1 there are
  c > 0 and X such that for all x >= X at least c log x primes p <= x are congruent to 1 modulo k
  and have a^(p-1) not congruent to 1 modulo p^2. For k = 1 this is Silverman's count. The theorem
  with the bound c log x / log log x is in H. Graves and M. R. Murty, "The abc conjecture and
  non-Wieferich primes in arithmetic progressions", Journal of Number Theory 133 (2013),
  1809-1813; by the head of the file later work has the count c log x (Y. Ding). Only the residue
  1 modulo k is treated.

None of the three comes with a bound: the constants c and X are only said to exist, since the
proof of the abc conjecture is not effective. In the statements p, a and k are natural numbers,
and x, c and X are real numbers; `fib` is the Fibonacci sequence, as above, and for a prime p
the index `p - 1` is at least 1. `(p == 1) (mod k)` is the congruence of natural numbers of HOL
Light: k divides p - 1, which for k = 1 holds for every p. The primes 2 and 5 are not
Wall-Sun-Sun primes, and they are counted: 4 does not divide F(1) F(3) = 2, and 25 does not
divide F(4) F(6) = 24. That the condition of the statements is that of the definition rests on
the law of apparition, that p divides F(p - (5/p)), which is not proved here and is not used:
for a prime p other than 5 the other one of F(p - 1) and F(p + 1) is prime to p, as the two
numbers are coprime.

Mazur's conjecture on the topology of rational points:

```
MAZUR_CONJECTURE_FALSE =
  |- exists n ph.
       (forall j. j IN zvars ph ==> j < n) /\
       INFINITE
       (connected_components_of
       (subtopology (euclidean_space n)
       (euclidean_space n closure_of
        {x | x IN topspace (euclidean_space n) /\
             (forall i. rational (x i)) /\
             zval_real (\j. x (j + 1)) ph = &0})))
```

B. Mazur conjectured in 1992 that for a variety V over Q the closure of V(Q) in V(R) has only
finitely many connected components, and he observed that this would imply that Z is not a
Diophantine subset of Q. Since Z is one (`H10Q_INTEGERS_POLYNOMIAL` above), the conjecture is
false: there are a number n and a polynomial in n variables with integer coefficients such that
the closure in R^n of the set of its rational zeros has infinitely many connected components
(`Extras/mazur_conjecture.ml`). In the statement, `euclidean_space n` is R^n in HOL Light's
general topology (`Multivariate/metric.ml`): its points are the functions x from the natural
numbers to the real numbers that are 0 outside 1..n, and x 1, ..., x n are the coordinates of x.
The polynomial `ph` is a term of the type `zterm`, as in `H10Q_INTEGERS_POLYNOMIAL` above; its
variable with the number j has the value x (j + 1) (`zval_real`), and by the first conjunct the
numbers of its variables (`zvars`) are below n, so it is a polynomial in the n coordinates.
`MAZUR_INTEGERS_POLYNOMIAL` says that every polynomial with the property of
`H10Q_INTEGERS_POLYNOMIAL` is such a counterexample.

Two remarks of the head of the file are not formalized. Nothing is proved on the irreducibility
of the set of the zeros of the polynomial; if it is reducible, one of its irreducible components
is a counterexample as well. And the closure is taken in R^n; it is also the closure in the set
of the real zeros, which is closed.

### Extras: von Koch's and Mertens's theorems, and two classical forms of the Riemann hypothesis

```
VON_KOCH_PSI =
  |- exists C.
       forall x.
           &2 <= x
           ==> abs (sum {n | 1 <= n /\ &n <= x} mangoldt - x) <=
               C * sqrt x * log x pow 2

VON_KOCH_THETA =
  |- exists C.
       forall x.
           &2 <= x
           ==> abs (sum {p | prime p /\ &p <= x} (\p. log (&p)) - x) <=
               C * sqrt x * log x pow 2

VON_KOCH_PI =
  |- exists C.
       forall x.
           &2 <= x
           ==> abs
               (&(CARD {p | prime p /\ &p <= x}) -
                real_integral (real_interval [&2,x]) (\t. inv (log t))) <=
               C * sqrt x * log x

RH_PSI_ERROR_POWER =
  |- forall e.
       &0 < e
       ==> (exists C.
                forall x.
                    &2 <= x
                    ==> abs (sum {n | 1 <= n /\ &n <= x} mangoldt - x) <=
                        C * x rpow (&1 / &2 + e))
```

Von Koch's theorem (`Extras/von_koch.ml`). In the usual notation, for real x >= 2:
psi(x) = x + O(sqrt(x) log(x)^2), theta(x) = x + O(sqrt(x) log(x)^2) and
pi(x) = Li(x) + O(sqrt(x) log(x)); and psi(x) = x + O(x^(1/2 + e)) for every e > 0. H. von Koch
proved in 1901 that the Riemann hypothesis implies these estimates ("Sur la distribution des
nombres premiers", Acta Mathematica 24). The hypothesis is a theorem here
(`RH_MAIN_RIEMANN_HYPOTHESIS`), so they are stated without a hypothesis. Each statement says
that there is a constant C and gives no value for it.

In the statements x is a real number, and psi(x) is the sum of von Mangoldt's function over the
natural numbers from 1 to x: `mangoldt n` (`Examples/mangoldt.ml` of HOL Light) is log p if n is
a power p^k, k >= 1, of a prime p, and 0 otherwise. The function theta(x) is the sum of log p
over the primes p <= x, and pi(x) is the number of these primes. Li(x) is the integral of
1 / log t from 2 to x, written out with `real_integral` (`Multivariate/realanalysis.ml`), since
HOL Light has no constant for the logarithmic integral; the logarithmic integral from 0 differs
from Li(x) by a constant, so putting it in the place of Li(x) changes C only. `rpow` is the
power with a real exponent. HOL Light's library has the prime number theorem (`PNT`,
`100/pnt.ml`) and, for theta, the error term x / log(x)^A for every A (`PNT_THETA_ERROR`,
`Sieve/pnt_error.ml`).

Mertens's theorems with the error term of the Riemann hypothesis:

```
RH_MERTENS_RECIP =
  |- exists M C.
       forall x.
           &2 <= x
           ==> abs
               (sum {p | prime p /\ &p <= x} (\p. inv (&p)) -
                log (log x) -
                M) <=
               C * log x / sqrt x

RH_MERTENS_PRODUCT =
  |- exists c C.
       &0 < c /\
       (forall x.
            &2 <= x
            ==> abs
                (product {p | prime p /\ &p <= x} (\p. &1 - inv (&p)) * log x -
                 c) <=
                C * log x / sqrt x)

RH_MERTENS_FIRST =
  |- exists E C.
       forall x.
           &2 <= x
           ==> abs
               (sum {p | prime p /\ &p <= x} (\p. log (&p) / &p) - log x - E) <=
               C * log x pow 2 / sqrt x
```

Mertens's theorems (`Extras/mertens_theorems.ml`). In the usual notation, for real x >= 2 and
with p running over the primes up to x: the sum of 1/p is log log x + M + O(log(x) / sqrt(x)),
the product of 1 - 1/p is c / log x + O(1 / sqrt(x)), and the sum of log(p)/p is
log x + E + O(log(x)^2 / sqrt(x)), for constants M, c > 0 and E. These are the second, the third
and the first theorem of F. Mertens, who proved them in 1874 with the error terms O(1 / log x),
O(1 / log(x)^2) and O(1) ("Ein Beitrag zur analytischen Zahlentheorie", Journal fuer die reine
und angewandte Mathematik 78). The error terms here are those of the Riemann hypothesis: they
follow by partial summation from von Koch's bound for theta(x), and L. Schoenfeld gave them with
explicit constants ("Sharper bounds for the Chebyshev functions theta(x) and psi(x). II",
Mathematics of Computation 30, 1976). The hypothesis is a theorem here, so the statements have
no hypothesis.

These three statements say that there are such numbers M, c and E, and do not name them. M is
Mertens's constant, and c = exp(-gamma) for Euler's constant gamma, which is the third theorem
of Mertens: the statements of `Extras/mertens_constant.ml`, below, name M and c. HOL Light's
library has forms that do not use the hypothesis: the first statement with 50 / log x on the
right (`MERTENS_RECIP`, `Sieve/primes.ml`), and that the limit E exists (`MERTENS_LIMIT`,
`100/pnt.ml`). `product` is the product over a finite set.

Mertens's third theorem with Euler's constant, and Mertens's constant:

```
RH_MERTENS_THIRD =
  |- exists C.
       forall x.
           &2 <= x
           ==> abs
               (product {p | prime p /\ &p <= x} (\p. &1 - inv (&p)) * log x -
                exp (--euler_mascheroni)) <=
               C * log x / sqrt x

RH_MERTENS_SECOND =
  |- exists B C.
       ((\n.
             sum {p | prime p /\ p <= n} (\p. log (&1 - inv (&p)) + inv (&p))) --->
        B)
       sequentially /\
       (forall x.
            &2 <= x
            ==> abs
                (sum {p | prime p /\ &p <= x} (\p. inv (&p)) -
                 log (log x) -
                 (euler_mascheroni + B)) <=
                C * log x / sqrt x)

MERTENS_THIRD =
  |- ((\n. product {p | prime p /\ p <= n} (\p. &1 - inv (&p)) * log (&n)) --->
    exp (--euler_mascheroni))
   sequentially
```

The constants of Mertens's theorems (`Extras/mertens_constant.ml`; the third statement is of
`Extras/mertens_third.ml`). In the usual notation, with gamma for Euler's constant and with p
running over the primes: for real x >= 2 the product of 1 - 1/p over the p <= x is
exp(-gamma) / log x + O(1 / sqrt(x)), and the sum of 1/p over the p <= x is
log log x + gamma + B + O(log(x) / sqrt(x)), where B is the sum of log(1 - 1/p) + 1/p over all
primes p; and the product of 1 - 1/p over the p <= n, times log n, tends to exp(-gamma) as n
grows. The third statement is the third theorem of Mertens, of the paper of 1874 named above:
the product is asymptotic to exp(-gamma) / log x. The number gamma + B is Mertens's constant,
the M of his second theorem (G. H. Hardy and E. M. Wright, An introduction to the theory of
numbers, chapter XXII).

The third statement uses no hypothesis, and it is proved from HOL Light's library alone: its
file, `Extras/mertens_third.ml`, reads no other file of this repository. It is proved in a
stronger form, with the error term of Mertens for the logarithm of the product: the sum of
-log(1 - 1/p) over the primes p <= x differs from log log x + gamma by at most C / log x
(`MERTENS_PRODUCT_LOG_EULER`). And it is proved along every sequence of real numbers that tends
to infinity, in the place of the sequence of the natural numbers (`MERTENS_THIRD_ALONG`); the
theorems of Landau and of Gronwall, below, take it in that form. The file of Mertens's theorems
reads this file for two lemmas (`RMT_LOG_SERIES`, `RMT_LOG_SQRT`). The first two statements have
the error terms of the Riemann hypothesis. They are `RH_MERTENS_PRODUCT` and `RH_MERTENS_RECIP`,
above, with their constants named: c = exp(-gamma) and M = gamma + B. The hypothesis is a
theorem here, so the statements have none; it enters through those two theorems and nowhere else
in the file `Extras/mertens_constant.ml`. Each of the two error terms is in fact equivalent to
the Riemann hypothesis: by partial summation it gives back von Koch's bound for the sum of log p
over the primes p <= x, which implies the hypothesis. That direction is not proved here.

In the statements `euler_mascheroni` is Euler's constant gamma, a constant of HOL Light
(`Multivariate/gamma.ml`): the limit of 1 + 1/2 + ... + 1/n - log n (`EULER_MASCHERONI`).
`(f ---> l) sequentially` says that the sequence f of real numbers tends to l. The sums and the
products are over the primes p <= x for a real number x, or over the primes p <= n for a natural
number n. In the second statement B is given as the limit of the sums of log(1 - 1/p) + 1/p over
the primes p <= n; there is one such limit only. The constants C are bound by quantifiers, and
no value is given for them.

Two classical forms of the Riemann hypothesis:

```
RH_XI_ZEROS =
  |- forall s. riemann_xi s = Cx (&0) ==> Re s = &1 / &2

RH_ALTERNATING_SERIES =
  |- forall s.
       &0 < Re s /\
       Re s < &1 /\
       ((\n. Cx (-- &1) pow (n + 1) / Cx (&n) cpow s) sums Cx (&0)) (from 1)
       ==> Re s = &1 / &2
```

These are restatements of the Riemann hypothesis for a reader who wants to check the statement
against a textbook without the definition of `riemann_zeta` on the whole plane
(`Extras/riemann_hypothesis_forms.ml`); both are proved from `RH_MAIN_RIEMANN_HYPOTHESIS`. The
first is Riemann's own form of 1859: all the zeros of his function xi lie on the line
Re s = 1/2. Riemann wrote s = 1/2 + t i and said of the roots t of xi(1/2 + t i) = 0 that very
probably all of them are real; `RH_XI_REAL_ROOTS` says that they are. `riemann_xi`
(`Multivariate/zeta_functional_equation.ml`) is his function as a function of s. Which function
it is can be seen without its definition: it is entire (`HOLOMORPHIC_ON_RIEMANN_XI`, of HOL
Light), and for Re s > 1 it is the product of s (s - 1) / 2, pi^(-s/2), Gamma(s/2) and the sum
of the series 1 + 1/2^s + 1/3^s + ... (`RH_XI_RE_GT_1`).

The second form has a convergent series and no analytic continuation. The alternating series
1 - 1/2^s + 1/3^s - 1/4^s + ... converges for Re s > 0; if 0 < Re s < 1 and its sum is 0, then
Re s = 1/2. In the statement `(f sums l) (from 1)` says that the series f 1 + f 2 + ...
converges to l (`sums`, `Multivariate/topology.ml`; `from`, `Multivariate/misc.ml`), and
`Cx (&n) cpow s` is n^s. No zeta function enters the statement.

For each form a lemma that does not use the hypothesis shows that it says no less. The zeros of
xi are exactly the zeros of zeta in the open strip 0 < Re s < 1 (`RH_XI_EQ_0`). For Re s > 0 and
s other than 1 the sum of the series is (1 - 2^(1-s)) zeta(s) (`RH_ALTERNATING_SERIES_SUMS`),
and the factor 1 - 2^(1-s) has no zero off the line Re s = 1: so in the strip the series has the
sum 0 exactly where zeta is 0 (`RH_ALTERNATING_SERIES_ZETA`). The condition Re s < 1 is needed,
for the series has a zero on the line Re s = 1 (`RH_ALTERNATING_SERIES_ZERO_RE_1`).

### Extras: the extreme orders of Euler's function and of the sum of the divisors

```
LANDAU_TOTIENT =
  |- (forall e.
        &0 < e
        ==> (exists N.
                 forall n.
                     N <= n
                     ==> exp (--euler_mascheroni) - e <=
                         &(phi n) * log (log (&n)) / &n)) /\
   (forall e N.
        &0 < e
        ==> (exists n.
                 N <= n /\
                 &(phi n) * log (log (&n)) / &n <=
                 exp (--euler_mascheroni) + e))

GRONWALL_SIGMA =
  |- (forall e.
        &0 < e
        ==> (exists N.
                 forall n.
                     N <= n
                     ==> &(sigma n) <=
                         (exp euler_mascheroni + e) * &n * log (log (&n)))) /\
   (forall e N.
        &0 < e
        ==> (exists n.
                 N <= n /\
                 (exp euler_mascheroni - e) * &n * log (log (&n)) <=
                 &(sigma n)))
```

The theorems of Landau and of Gronwall (`Extras/landau_gronwall.ml`). In the usual notation,
with gamma for Euler's constant: the lower limit of phi(n) log log n / n is exp(-gamma), and the
upper limit of sigma(n) / (n log log n) is exp(gamma), where phi(n) is the number of the m from
1 to n that are coprime to n and sigma(n) is the sum of the divisors of n. The first is the
theorem of E. Landau ("Ueber den Verlauf der zahlentheoretischen Funktion phi(x)", Archiv der
Mathematik und Physik 5, 1903), the second that of T. H. Gronwall ("Some asymptotic expressions
in the theory of numbers", Transactions of the American Mathematical Society 14, 1913); they are
Theorems 328 and 323 of G. H. Hardy and E. M. Wright, An introduction to the theory of numbers,
where they are proved in section 22.9. Each statement has two clauses, which together say what
the limit is, without the notion of a lower or an upper limit: for every e > 0 the quotient
phi(n) log log n / n is at least exp(-gamma) - e from some N on, and it is at most
exp(-gamma) + e at some n beyond any given N; and the same for sigma(n) / (n log log n), with
exp(gamma) + e above and exp(gamma) - e below, the inequalities being multiplied by n log log n.

These theorems need no hypothesis and use none, and they are proved from HOL Light's library
alone: `Extras/check_landau_gronwall.ml` loads `Extras/mertens_third.ml` and
`Extras/landau_gronwall.ml` and no other file of this repository, so its load has none of the
proofs of the repository. Both theorems rest on the third theorem of Mertens with Euler's
constant, displayed above (`MERTENS_THIRD`, which this check file prints as well), in its form
along a sequence of real numbers that tends to infinity (`MERTENS_THIRD_ALONG`,
`Extras/mertens_third.ml`). They are the theorems behind two criteria for the Riemann
hypothesis, that of J.-L. Nicolas (1983) for phi at the products of the first primes and that of
G. Robin (1984), sigma(n) < exp(gamma) n log log n for all n > 5040. Nicolas's inequality for
all large products of the first primes is proved, from the hypothesis, in the next subsection
(`NICOLAS_PRIMORIAL`); for every product, and for Robin's inequality, explicit constants are
needed in every error term, and those are not proved here.

In the statements n and N are natural numbers, `&` embeds them in the real numbers, and e is a
real number. `phi` is Euler's function of HOL Light (`Library/pocklington.ml`), and `sigma` is
the sum of the divisors (`Library/multiplicative.ml`): for n > 0, `sigma n` is the sum of the d
that divide n. `euler_mascheroni` is Euler's constant gamma (`Multivariate/gamma.ml`), as in the
statements of Mertens's theorems above; exp(-gamma) = 0.5614... and exp(gamma) = 1.7810... `log`
is the natural logarithm. For n >= 3 the number log n is greater than 1, and `log (log (&n))` is
the logarithm of a positive number; the first clauses hold from an N on and the second ones
beyond every N, so the values of `log (log (&n))` at n < 3 do not matter.

### Extras: Nicolas's inequality for the products of the first primes

```
NICOLAS_INEQUALITY =
  |- exists X.
       forall x.
           X <= x
           ==> exp euler_mascheroni *
               log (sum {p | prime p /\ &p <= x} (\p. log (&p))) <
               product {p | prime p /\ &p <= x} (\p. inv (&1 - inv (&p)))

NICOLAS_PRIMORIAL =
  |- exists n0.
       forall n.
           n0 <= n
           ==> exp euler_mascheroni *
               log (log (&(nproduct {p | prime p /\ p <= n} (\p. p)))) <
               &(nproduct {p | prime p /\ p <= n} (\p. p)) /
               &(phi (nproduct {p | prime p /\ p <= n} (\p. p)))
```

Nicolas's inequality (`Extras/nicolas_criterion.ml`). In the usual notation, with p running over
the primes, gamma for Euler's constant and theta(x) for the sum of log p over the primes p <= x:
the first statement says that for all large real x the number exp(gamma) log theta(x) is less
than the product of the 1 / (1 - 1/p) over the primes p <= x. The second says the same at the
products of the primes: for all large natural numbers n, with N the product of the primes p <= n
and phi Euler's function, N / phi(N) > exp(gamma) log log N. It is the first at x = n: log N is
theta(n), and N / phi(N) is the product of the 1 / (1 - 1/p) over the primes p <= n. The numbers
N are the products of the first k primes: N is the product of the first k for the n from the
k-th prime up to the next one. By Mertens's third theorem the product of the 1 / (1 - 1/p) over
p <= x is asymptotic to exp(gamma) log x (`MERTENS_THIRD`, above), and log theta(x) is
asymptotic to log x; the statements say which of the two sides is the larger one, from some x
on. The products of the first primes are the numbers at which n / phi(n) is largest for their
size: the lower limit of phi(n) log log n / n is exp(-gamma), by the theorem of Landau of the
subsection above.

This is the inequality of the criterion of J.-L. Nicolas for the Riemann hypothesis ("Petites
valeurs de la fonction d'Euler", Journal of Number Theory 17 (1983), 375-388). Nicolas's theorem
is an equivalence of the inequality at the products of the first primes with the Riemann
hypothesis. Here the direction from the hypothesis is proved, and for all large x and all large
n only: the numbers X and n0 of the statements are only said to exist, no bound for them is
given, and the x and n below them are not covered. The Riemann hypothesis is a theorem of this
repository, so the two statements have no hypothesis. Not proved here: the inequality at every
product of the first primes, which needs an explicit constant in every error term and a
computation for the small ones; the converse, that the inequality implies the hypothesis; and
the inequality of G. Robin (1984), sigma(n) < exp(gamma) n log log n for all n > 5040, for the
sum of the divisors, of which the subsection above has the theorem of Gronwall.

The proof compares the two sides through Mertens's second theorem with its constant and the
error term of the hypothesis (`RH_MERTENS_SECOND`, above) and partial summation against
theta(t) - t. What is left is an integral of (t - theta(t)) (1 + log t) / (t log t)^2 over the
interval from x to x^2, which the explicit formula with the sharp cut (`EXPLICIT_FORMULA_CUT`,
below) bounds from below. The squares of the primes, through psi(t) >= theta(t) + theta(sqrt t),
give it the term 2 / (sqrt(x) log x), and the zeros take away at most
4 (2 + gamma - log(4 pi)) / (sqrt(x) log x), by the second mean value theorem and the sum of the
1 / |rho|^2 over the zeros (`ZETA_ZEROS_INVERSE_SQUARES`, below, in the form that no partial sum
exceeds the limit: `ZIS_PARTIAL_SUMS_BOUND`, a lemma); and 4 (2 + gamma - log(4 pi)) < 2
(`NICOLAS_NUMERICS`, a lemma here, from the rational bounds for e, pi and gamma of HOL Light).
In the statements x is a real number and n a natural number; the sum and the products are over
the primes p <= x, or p <= n, which are finitely many. `euler_mascheroni` is Euler's constant
(`Multivariate/gamma.ml`), `product` is the product of real numbers and `nproduct` that of
natural numbers over a finite set, both of the core of HOL Light, and `phi` is Euler's function
(`Library/pocklington.ml`), as in the statement of Landau's theorem above. For x >= 3 the number
theta(x) is at least log 3 > 1, so that log theta(x) is positive; the statements are about large
x and n, where every logarithm is that of a number greater than 1.

### Extras: Roth's theorem, and Mordell's conjecture for hyperelliptic curves

```
ABC_APP_ROTH =
  |- forall a d x e.
       (forall i. integer (a i)) /\
       ~(a d = &0) /\
       sum (0..d) (\i. a i * x pow i) = &0 /\
       ~rational x /\
       &0 < e
       ==> (exists c.
                &0 < c /\
                (forall p q.
                     integer p /\ integer q /\ &0 < q
                     ==> c / q rpow (&2 + e) <= abs (x - p / q)))

ABC_APP_HYPERELLIPTIC_FALTINGS =
  |- forall a d.
       5 <= d /\
       (forall i. rational (a i)) /\
       ~(a d = &0) /\
       ~(exists z.
             vsum (0..d) (\i. Cx (a i) * z pow i) = Cx (&0) /\
             vsum (1..d) (\i. Cx (&i * a i) * z pow (i - 1)) = Cx (&0))
       ==> FINITE
           {x,y | rational x /\
                  rational y /\
                  y pow 2 = sum (0..d) (\i. a i * x pow i)}
```

Two more consequences of the abc conjecture, proved from it as a theorem by way of Belyi maps
(`Extras/abc_consequences_belyi.ml`); neither statement has the conjecture as a hypothesis. The
first is Roth's theorem (`Extras/abc_app_roth.ml`): if a real number x is irrational and a root
of a nonzero polynomial with integer coefficients, then for every e > 0 there is a constant
c > 0 such that |x - p/q| >= c / q^(2+e) for all integers p and q > 0. The second is Mordell's
conjecture, the theorem of Faltings, for the hyperelliptic curves y^2 = f(x)
(`Extras/abc_app_hyperelliptic.ml`): if f has rational coefficients, degree at least 5 and no
multiple complex root, the equation has only finitely many rational solutions (x, y). Every
curve of genus 2 over Q has such an equation. In the statements the polynomial is the sum of the
`a i` times x^i for i from 0 to `d`, and that it has no multiple root is said by its complex
zeros: none of them is a zero of the derivative.

Two theorems stand beside them. `ABC_APP_LANGEVIN` bounds the radical of the values of a
polynomial: for f of degree d >= 2 with integer coefficients and no multiple root and every
e > 0 there is c > 0 with c n^(d-1-e) <= rad |f(n)| for the natural numbers n with f(n) not 0;
rad is `abc_radical` above. `ABC_APP_BELYI_P1` is Belyi's theorem on the projective line over Q,
which does not need the abc conjecture: for f of degree at least 1 with rational coefficients
there are a number N >= 1 and polynomials u and v with integer coefficients such that u/v is a
map of degree N whose marks, the points over 0, 1 and infinity, are N + 2 in number and contain
the roots of f.

Roth's theorem and the theorem of Faltings have classical proofs, which are not formalized here.
What is proved here is Roth's theorem in full and Mordell's conjecture for these curves only,
both from the abc conjecture. As for the twenty consequences above, nothing comes with a bound:
the constants c have no value and no rational point is listed, since the proof of the abc
conjecture is not effective. The arguments are those of the literature that the heads of the
files name: Bombieri and van Frankenhuijsen for Roth's theorem, Elkies for Mordell's conjecture,
Elkies and Langevin for the radical, and Belyi. The first three pass through one theorem that
the proof for Hilbert's tenth problem has, the bound for the radical of the values of a binary
form (`ABC_APP_LANGEVIN_FORM`, `ABC/abc_app_langevin.ml`); Belyi's theorem on the line comes
from his theorem for polynomials, which that proof has as well (`ABC_APP_BELYI_POLY`,
`ABC/abc_app_belyi.ml`). `Extras/abc_app_restored_belyi.ml` has four theorems of three files of
`ABC/` that were taken out when this repository was cut: `ABC_APP_LANGEVIN`, `ABC_APP_BELYI_P1`
and two lemmas on polynomials that the proof of Roth's theorem uses.

### Extras: Szpiro's conjecture

```
ABC_APP_SZPIRO =
  |- forall e.
       &0 < e
       ==> (exists C.
                forall a1 a2 a3 a4 a6.
                    rational a1 /\
                    rational a2 /\
                    rational a3 /\
                    rational a4 /\
                    rational a6 /\
                    ~(ec_disc (rational_field,a1,a2,a3,a4,a6) = &0)
                    ==> abs (ec_mindisc (a1,a2,a3,a4,a6)) <=
                        C * &(ec_conductor (a1,a2,a3,a4,a6)) rpow (&6 + e))

ABC_APP_SZPIRO_SEMISTABLE =
  |- forall e.
       &0 < e
       ==> (exists C.
                forall a1 a2 a3 a4 a6.
                    rational a1 /\
                    rational a2 /\
                    rational a3 /\
                    rational a4 /\
                    rational a6 /\
                    ~(ec_disc (rational_field,a1,a2,a3,a4,a6) = &0) /\
                    (forall p.
                         prime p ==> ec_semistable_at p (a1,a2,a3,a4,a6))
                    ==> abs (ec_mindisc (a1,a2,a3,a4,a6)) <=
                        C * &(ec_conductor (a1,a2,a3,a4,a6)) rpow (&6 + e))
```

Szpiro's conjecture for elliptic curves over Q (`Extras/abc_app_szpiro.ml`), proved from the abc
conjecture as a theorem; neither statement has the conjecture as a hypothesis. For every e > 0
there is a constant C such that every elliptic curve over Q, given by a Weierstrass equation
with rational coefficients a1, a2, a3, a4, a6 and discriminant not 0, has |D| <= C N^(6+e),
where D is its minimal discriminant (`ec_mindisc`) and N its conductor (`ec_conductor`). The
second statement is the same for the curves that are semistable at every prime. The conjecture
is L. Szpiro's (1981); that it follows from the abc conjecture is due to J. Oesterle. The
constant C has no value, since the proof of the abc conjecture is not effective.

The statements stand on definitions of this repository, and they say what these definitions say.
`ec_mindisc` is the discriminant of a global minimal model of the curve: a model that comes from
the given one by a change of variables with rational u, r, s, t and u not 0 and that is minimal
at every prime p, which means that it is p-integral and that no p-integral model of the curve
has a discriminant of smaller valuation at p. Such models exist and have the same discriminant
(`EC_GLOBAL_MINIMAL_EXISTS`, `EC_MINDISC`). `ec_conductor` is the product of p^f over the primes
p at which the curve does not have good reduction. The exponent f = `ec_conductor_exponent` is
given by definition, at every prime, by Ogg's formula f = v_p(D) + 1 - m, where m is the number
of components of the Kodaira type that Tate's algorithm finds at p. That this is the exponent of
the Artin conductor is the theorem of Ogg and Saito, which is not formalized here. Proved is
(`EC_CONDUCTOR_EXPONENT`) that f is 0 exactly at the primes of good reduction, 1 exactly at the
other primes where the curve is semistable, and at least 2 elsewhere.

The three definitions are in `Extras/tate_algorithm.ml`, with Tate's algorithm at every prime, 2
and 3 included, and the global minimal models over Q. `Extras/check_szpiro.ml` prints, under the
two theorems, 16 definitions on which the statements stand, down to the normal forms at which
Tate's algorithm stops (`tate_model_kodaira`), so that a reader can see them. The theorem has
nine files of `Extras/` with 12,005 lines, the check file among them; more than half of the
lines are Tate's algorithm at a prime of a number field (`Extras/tate_restored_nftate.ml`, 6,090
lines), of which the algorithm over Q is a case. The six files `Extras/tate_restored_*.ml` have
definitions and theorems of eleven files of `Elliptic/` that were taken out when this repository
was cut.

### Extras: powerful values of polynomials, and the prime factors of 2^n - 1

```
ABC_APP_POWERFUL_VALUES =
  |- forall a d.
       3 <= d /\
       (forall i. integer (a i)) /\
       ~(a d = &0) /\
       ~(exists z.
             vsum (0..d) (\i. Cx (a i) * z pow i) = Cx (&0) /\
             vsum (1..d) (\i. Cx (&i * a i) * z pow (i - 1)) = Cx (&0))
       ==> FINITE
           {x | exists m.
                    &m = abs (sum (0..d) (\i. a i * real_of_int x pow i)) /\
                    ~(m = 0) /\
                    (forall p. prime p /\ p divides m ==> p EXP 2 divides m)}

ABC_APP_SCHINZEL_TIJDEMAN_SIMPLE =
  |- forall a d.
       3 <= d /\
       (forall i. integer (a i)) /\
       ~(a d = &0) /\
       ~(exists z.
             vsum (0..d) (\i. Cx (a i) * z pow i) = Cx (&0) /\
             vsum (1..d) (\i. Cx (&i * a i) * z pow (i - 1)) = Cx (&0))
       ==> FINITE
           {x | exists y z.
                    ~(y = &0) /\
                    ~(z = &0) /\
                    real_of_int (y pow 2 * z pow 3) =
                    sum (0..d) (\i. a i * real_of_int x pow i)}

ABC_APP_MERSENNE_PRIME_FACTOR =
  |- forall e.
       &0 < e
       ==> (exists N.
                forall n.
                    N <= n
                    ==> (exists p.
                             prime p /\
                             p divides 2 EXP n - 1 /\
                             &n rpow (&2 - e) <= &p))

ABC_APP_POWERFUL_VALUES_GENERAL =
  |- forall a d.
       (forall i. rational (a i)) /\
       3 <=
       CARD
       {z | vsum (0..d) (\i. Cx (a i) * z pow i) = Cx (&0) /\
            ~(vsum (1..d) (\i. Cx (&i * a i) * z pow (i - 1)) = Cx (&0))}
       ==> FINITE
           {x | exists m.
                    &m = abs (sum (0..d) (\i. a i * real_of_int x pow i)) /\
                    ~(m = 0) /\
                    (forall p. prime p /\ p divides m ==> p EXP 2 divides m)}

ABC_APP_SCHINZEL_TIJDEMAN =
  |- forall a d.
       (forall i. rational (a i)) /\
       3 <=
       CARD
       {z | vsum (0..d) (\i. Cx (a i) * z pow i) = Cx (&0) /\
            ~(vsum (1..d) (\i. Cx (&i * a i) * z pow (i - 1)) = Cx (&0))}
       ==> FINITE
           {x | exists y z.
                    ~(y = &0) /\
                    ~(z = &0) /\
                    real_of_int (y pow 2 * z pow 3) =
                    sum (0..d) (\i. a i * real_of_int x pow i)}
```

Five more consequences of the abc conjecture (`Extras/abc_app_powerful_values.ml`,
`Extras/abc_app_mersenne.ml`), each proved from the abc conjecture as a theorem
(`ABC_RATIONAL_REDUCTION`, `ABC/abc_rational_deduction.ml`); none has the conjecture as a
hypothesis. Let f(x) = a_0 + a_1 x + ... + a_d x^d be a polynomial with integer coefficients, of
degree d >= 3 and without multiple root: no complex number z has f(z) = 0 and f'(z) = 0. A
natural number m is powerful when p^2 divides m for every prime p that divides m. The first
statement: there are only finitely many integers x for which |f(x)| is powerful and not 0. The
second: there are only finitely many integers x for which y^2 z^3 = f(x) has a solution in
integers y and z that are both different from 0.

The fourth and the fifth statement are the same two conclusions for every polynomial f with
rational coefficients that has at least three simple roots, that is, complex numbers z with
f(z) = 0 and f'(z) not 0. The other roots of f may have any multiplicity, and nothing is asked
of the degree: `d` only bounds it. The fifth statement is the conjecture of A. Schinzel and
R. Tijdeman ("On the equation y^m = P(x)", Acta Arithmetica 31 (1976), 199-204) as they state
it: if a polynomial P with rational coefficients has at least three simple zeros, then
y^2 z^3 = P(x) has only finitely many solutions in integers x, y, z with y z different from 0.
It is a consequence of the abc conjecture: P. G. Walsh derived it from that conjecture ("On a
conjecture of Schinzel and Tijdeman", in Number theory in progress (Zakopane 1997), de Gruyter
1999, 577-582). The first two statements are the case in which all the roots of f are simple,
and the first of them is the base of the proof of the fourth: the simple roots of f are the
roots of a factor G of f with rational coefficients that has no multiple root, and the powerful
values of f give powerful values of a multiple of G with integer coefficients ("The proofs in
brief", below). The number three cannot be lowered: x^2 - 2 and x^2 + 1 have two simple roots
and infinitely many powerful values, by equations of Pell's kind. This remark stands in the head
of the file and is not proved there. HOL Light has the theorem of Schinzel and Tijdeman of the
same paper, on the equation y^m = P(x), which needs no abc (`Baker/schinzel_general.ml`); it is
not used here.

The third statement: for every e > 0 and all large n, the number 2^n - 1 has a prime factor
p >= n^(2 - e). M. Ram Murty and S. Wong derived a bound of this kind from the abc conjecture
for a^n - b^n ("The ABC conjecture and prime divisors of the Lucas and Lehmer sequences", in
Number theory for the millennium III (Urbana 2000), A K Peters 2002, 43-54). The proof here is
not taken from their paper: it sorts the prime factors of 2^n - 1 by the order of 2 modulo each
and uses the bound for the number of the divisors of HOL Light's library (`DIVISOR_BOUND`,
`Sieve/waring_major.ml`). P. Erdos conjectured in 1965 that the largest prime factor of 2^n - 1,
divided by n, tends to infinity; C. L. Stewart proved that without hypothesis ("On divisors of
Lucas and Lehmer numbers", Acta Mathematica 211 (2013), 291-314), with a smaller bound than
n^(2 - e).

As for the other consequences of the abc conjecture, nothing comes with a bound: the proof of
abc is not effective, so that "finitely many" and "all large n" come without bounds. The
theorems give no bound for the integers x and no value for N. The abc conjecture enters the
first two of these five statements and the last two through the bound of Langevin for the radical
of the values of a polynomial (`ABC_APP_LANGEVIN`, above), in the proof of the first statement,
and nowhere else, and the third in the form `ABC_APP_COPRIME` (`ABC/abc_app_lib.ml`).

In the statements the polynomial is the sum of the `a i` times x^i for i from 0 to `d`, as in
the statements on Roth's theorem above. In the first two statements the coefficients are real
numbers that are integers (`integer`), `a d` is not 0, and that the polynomial has no multiple
root is said by its complex zeros: none of them is a zero of the derivative. In the last two the
coefficients are rational numbers (`rational`) and `a d` may be 0; the set of the hypothesis is
the set of the simple roots, the complex numbers z at which the polynomial is 0 and its
derivative is not, and `CARD` is the number of its elements: the set is finite for every
polynomial, and empty for the zero polynomial. The variables x, y and z of the sets of the
conclusions are of the type of the integers, and `real_of_int` embeds them in the real numbers;
m, n, p and N are natural numbers. The powerful numbers are written out,
`forall p. prime p /\ p divides m ==> p EXP 2 divides m`, so that 1 is powerful. For a given x
the equation has only finitely many solutions y, z, as |y| and |z| are at most |f(x)|.
`2 EXP n - 1` is the number 2^n - 1, and `x rpow t` is the power of a real number x > 0 with a
real exponent.

The squarefree values of polynomials:

```
ABC_APP_SQUAREFREE_VALUES =
  |- forall a d.
       (forall i. integer (a i)) /\
       ~(exists z.
             vsum (0..d) (\i. Cx (a i) * z pow i) = Cx (&0) /\
             vsum (1..d) (\i. Cx (&i * a i) * z pow (i - 1)) = Cx (&0))
       ==> (exists c.
                ((\z.
                      product {p | prime p /\ p <= z}
                      (\p.
                           &1 -
                           &(CARD
                            {r | r < p EXP 2 /\
                                 (exists m.
                                      &m =
                                      abs (sum (0..d) (\i. a i * &r pow i)) /\
                                      p EXP 2 divides m)}) /
                           &p pow 2)) --->
                 c)
                sequentially /\
                ((\N.
                      &(CARD
                       {n | n IN 1..N /\
                            (exists m.
                                 &m = abs (sum (0..d) (\i. a i * &n pow i)) /\
                                 squarefree m)}) /
                      &N) --->
                 c)
                sequentially /\
                (&0 < c <=>
                 (forall p.
                      prime p
                      ==> (exists n m.
                               &m = abs (sum (0..d) (\i. a i * &n pow i)) /\
                               ~(p EXP 2 divides m)))))

ABC_APP_SQUAREFREE_VALUES_INFINITE =
  |- forall a d.
       (forall i. integer (a i)) /\
       ~(exists z.
             vsum (0..d) (\i. Cx (a i) * z pow i) = Cx (&0) /\
             vsum (1..d) (\i. Cx (&i * a i) * z pow (i - 1)) = Cx (&0)) /\
       (forall p.
            prime p
            ==> (exists n m.
                     &m = abs (sum (0..d) (\i. a i * &n pow i)) /\
                     ~(p EXP 2 divides m)))
       ==> INFINITE
           {n | exists m.
                    &m = abs (sum (0..d) (\i. a i * &n pow i)) /\
                    squarefree m}

SQUAREFREE_VALUES_SMALL_PRIMES =
  |- forall a d.
       (forall i. integer (a i)) /\
       ~(exists z.
             vsum (0..d) (\i. Cx (a i) * z pow i) = Cx (&0) /\
             vsum (1..d) (\i. Cx (&i * a i) * z pow (i - 1)) = Cx (&0))
       ==> (exists c.
                ((\z.
                      product {p | prime p /\ p <= z}
                      (\p.
                           &1 -
                           &(CARD
                            {r | r < p EXP 2 /\
                                 (exists m.
                                      &m =
                                      abs (sum (0..d) (\i. a i * &r pow i)) /\
                                      p EXP 2 divides m)}) /
                           &p pow 2)) --->
                 c)
                sequentially /\
                ((\N.
                      &(CARD
                       {n | n IN 1..N /\
                            (forall p.
                                 prime p /\ p EXP 4 <= n EXP 3
                                 ==> ~(exists m.
                                           &m =
                                           abs
                                           (sum (0..d) (\i. a i * &n pow i)) /\
                                           p EXP 2 divides m))}) /
                      &N) --->
                 c)
                sequentially /\
                (&0 < c <=>
                 (forall p.
                      prime p
                      ==> (exists n m.
                               &m = abs (sum (0..d) (\i. a i * &n pow i)) /\
                               ~(p EXP 2 divides m)))))

ABC_APP_SQUAREFREE_LARGE_SQUARES =
  |- forall a d.
       (forall i. rational (a i)) /\
       ~(exists z.
             vsum (0..d) (\i. Cx (a i) * z pow i) = Cx (&0) /\
             vsum (1..d) (\i. Cx (&i * a i) * z pow (i - 1)) = Cx (&0))
       ==> ((\N.
                 &(CARD
                  {n | n IN 1..N /\
                       (exists q m.
                            n EXP 3 < q EXP 4 /\
                            &m = abs (sum (0..d) (\i. a i * &n pow i)) /\
                            q EXP 2 divides m)}) /
                 &N) --->
            &0)
           sequentially

SQUAREFREE_VALUES_QUADRATIC =
  |- forall a d.
       d <= 2 /\
       (forall i. integer (a i)) /\
       ~(exists z.
             vsum (0..d) (\i. Cx (a i) * z pow i) = Cx (&0) /\
             vsum (1..d) (\i. Cx (&i * a i) * z pow (i - 1)) = Cx (&0))
       ==> (exists c.
                ((\z.
                      product {p | prime p /\ p <= z}
                      (\p.
                           &1 -
                           &(CARD
                            {r | r < p EXP 2 /\
                                 (exists m.
                                      &m =
                                      abs (sum (0..d) (\i. a i * &r pow i)) /\
                                      p EXP 2 divides m)}) /
                           &p pow 2)) --->
                 c)
                sequentially /\
                ((\N.
                      &(CARD
                       {n | n IN 1..N /\
                            (exists m.
                                 &m = abs (sum (0..d) (\i. a i * &n pow i)) /\
                                 squarefree m)}) /
                      &N) --->
                 c)
                sequentially /\
                (&0 < c <=>
                 (forall p.
                      prime p
                      ==> (exists n m.
                               &m = abs (sum (0..d) (\i. a i * &n pow i)) /\
                               ~(p EXP 2 divides m)))))
```

The squarefree values of polynomials (`Extras/abc_app_squarefree_values.ml`, on
`Extras/squarefree_values_sieve.ml` and `Extras/prime_square_sieve.ml`). These five statements
are printed by the same check file, behind the five above. In the usual notation: let
f(x) = a_0 + a_1 x + ... + a_d x^d be a polynomial with integer coefficients and without
multiple root, and for a prime p let w(p) be the number of the residues r modulo p^2 for which
p^2 divides f(r). The first of the five: the products of the 1 - w(p) / p^2 over the primes
p <= z have a limit c as z grows, the value of the infinite product over the primes; the
proportion of the n in 1, ..., N for which f(n) is squarefree tends to c as N grows; and c > 0
if and only if no square of a prime divides all the values f(n). The second: if no square of a
prime divides all the values, then f(n) is squarefree for infinitely many natural numbers n.
Nothing else is asked of f: it need not be irreducible or primitive, `d` only bounds its degree,
and a constant other than 0 is admitted. If the square of a prime divides all the values, then
c = 0 and no value is squarefree.

This is a theorem of A. Granville ("ABC allows us to count squarefrees", International
Mathematics Research Notices 1998, no. 19, 991-1009), a consequence of the abc conjecture, which
is a theorem of this repository. In that paper the theorem is stated for f(n) / B' with a fixed
divisor B'; here it is stated for f(n) itself, with the limit 0 when the square of a prime
divides all the values. No rate is proved for the convergence: the proof of abc is not
effective, and it is used for a family of polynomials that grows as the error shrinks.

The two steps of the proof are printed. The third of the five is the first with the n for which
no p^2 with a prime p <= n^(3/4) divides f(n) in the place of the n for which f(n) is
squarefree: this is a sieve by the squares of the primes (`PRIME_SQUARE_SIEVE`,
`SQUAREFREE_VALUES_SIEVE`). Its proof cites no theorem that depends on the abc conjecture, but
its file reads the proof of abc, for the algebra of polynomials of the earlier files: Bezout's
identity u f + v f' = 1 for a polynomial without multiple root is taken from
`ABC_APP_POWERFUL_BEZOUT` and `ABC_APP_LANGEVIN_SQUAREFREE`. The fourth,
`ABC_APP_SQUAREFREE_LARGE_SQUARES`, is the step that uses abc: for a polynomial f with rational
coefficients and without multiple root, the n for which a square q^2 with q^4 > n^3 divides f(n)
have the density 0, for every natural number q, prime or not; the zeros of f are among these n.
The abc conjecture enters it through the bound of Langevin (`ABC_APP_LANGEVIN`, above), for the
polynomials f(x) f(x + s), in the lemma `ABC_APP_SQUAREFREE_PAIR_BOUND` and nowhere else.

Without the abc conjecture, and from HOL Light's library alone: the fifth of the five
(`SQUAREFREE_VALUES_QUADRATIC`, `Extras/squarefree_values_sieve.ml`) is the first for the
polynomials of degree at most 2. For the degrees up to 3 the theorem is known without the abc
conjecture: T. Estermann, "Einige Saetze ueber quadratfreie Zahlen", Mathematische Annalen 105
(1931), 653-662; G. Ricci, "Ricerche aritmetiche sui polinomi", Rendiconti del Circolo
Matematico di Palermo 57 (1933), 433-475; P. Erdos, "Arithmetical properties of polynomials",
Journal of the London Mathematical Society 28 (1953), 416-425; C. Hooley, "On the power free
values of polynomials", Mathematika 14 (1967), 21-26. Of that only the degrees up to 2 are
proved here, with a proof that is not said to be that of these papers, and without a rate. The
two files of the sieve read no proof of this repository; for the degree at most 2 the large
primes are counted with the prime number theorem of HOL Light's library (`PNT`, `100/pnt.ml`).

In these statements the coefficients are real numbers that are integers (`integer`), in the
fourth rational numbers (`rational`), and that f has no multiple root is said by its complex
zeros, as above. `exists m. &m = abs (...) /\ p EXP 2 divides m` says that p^2 divides f(n): m
is the natural number |f(n)|, which is 0 at a zero of f, and every p^2 divides 0. With
`squarefree m` in the place of the divisibility it says that f(n) is squarefree (`squarefree` of
HOL Light's `Library/pocklington.ml`, for which 0 is not squarefree): so the sign of f(n) does
not matter, and a zero of f is not a squarefree value. The set with `CARD` and `r < p EXP 2` is
the set of the residues that w(p) counts, `product` is the product of real numbers over a finite
set, and `(s ---> c) sequentially` says that the sequence s tends to c: the infinite product is
written as the limit of the products over the primes p <= z. `p EXP 4 <= n EXP 3` says
p <= n^(3/4), and `n EXP 3 < q EXP 4` says q > n^(3/4), in natural numbers.

Squarefree numbers in short intervals:

```
ABC_APP_SQUAREFREE_SHORT_INTERVAL =
  |- forall e.
       &0 < e
       ==> (exists X.
                forall x.
                    X <= x
                    ==> (exists n.
                             squarefree n /\ x < &n /\ &n <= x + x rpow e))
```

Squarefree numbers in short intervals (`Extras/abc_app_squarefree_gaps.ml`, on
`Extras/abc_app_squarefree_values.ml`). For every real number e > 0 there is an X such that for
every real number x >= X some squarefree natural number n has x < n <= x + x^e. So the
squarefree number that follows a large squarefree number s is at most s + s^e: the gaps between
consecutive squarefree numbers are O(s^e), for every e > 0. The statement is about large x only:
for e = 1/2 and x = 7 the interval contains the numbers 8 and 9 alone, and neither is
squarefree. The bound X is only said to exist, and it is not explicit: the proof of the abc
conjecture is not effective.

That the abc conjecture bounds the gaps between the squarefree numbers in this way is in the
paper of A. Granville that is named above ("ABC allows us to count squarefrees"); the details of
the proof here (the product of k consecutive numbers, the count in blocks of k numbers) are
those of the file and are not said to be his. The statement is a consequence of the abc
conjecture, a theorem of this repository, so it has no hypothesis. The conjecture is used
through the bound of Langevin for the radical of the values of a polynomial without multiple
root (`ABC_APP_LANGEVIN`), for the polynomial (x + 1) (x + 2) ... (x + k): if q_i^2 divides
n + i for i = 1, ..., k, then the product of the q_i is at most C n^(1 + e), with an exponent
that does not grow with k (`ABC_APP_SQUARE_FACTORS_CONSECUTIVE`, a lemma here). What the abc
conjecture adds is the small exponents. For e > 1/2 the statement follows from the count of the
squarefree numbers with the error O(sqrt x), which this repository has without any conjecture
(`SQUAREFREE_COUNT_ELEMENTARY`, below), and for e > 2/5 from the count with the error that the
Riemann hypothesis gives (`SQUAREFREE_COUNT`, below); these deductions are not made here.
Without the abc conjecture the statement is known for e > 1/5 (M. Filaseta and O. Trifonov);
that is not proved here. The theorems on the density of the squarefree values of a polynomial,
above, do not give the statement: a density says nothing about one short interval.

In the statement `squarefree` is the predicate of HOL Light (`Library/pocklington.ml`), as
above: no square other than 1 divides n; `&` embeds the natural numbers in the real numbers, and
`x rpow e` is the power of the real number x > 0 with the real exponent e.

### Extras: the theorem of Mason and Stothers, and Fermat for polynomials

```
MASON_STOTHERS =
  |- forall a b c l m n.
       ~(a l = Cx (&0)) /\
       ~(b m = Cx (&0)) /\
       ~(c n = Cx (&0)) /\
       ~(l = 0 /\ m = 0 /\ n = 0) /\
       (forall z.
            vsum (0..l) (\i. a i * z pow i) + vsum (0..m) (\i. b i * z pow i) =
            vsum (0..n) (\i. c i * z pow i)) /\
       ~(exists z.
             vsum (0..l) (\i. a i * z pow i) = Cx (&0) /\
             vsum (0..m) (\i. b i * z pow i) = Cx (&0))
       ==> MAX l (MAX m n) <
           CARD
           {z | vsum (0..l) (\i. a i * z pow i) *
                vsum (0..m) (\i. b i * z pow i) *
                vsum (0..n) (\i. c i * z pow i) =
                Cx (&0)}

POLYNOMIAL_FERMAT =
  |- forall x y z l m n k.
       3 <= k /\
       ~(x l = Cx (&0)) /\
       ~(y m = Cx (&0)) /\
       ~(z n = Cx (&0)) /\
       ~(l = 0 /\ m = 0 /\ n = 0) /\
       ~(exists w.
             vsum (0..l) (\i. x i * w pow i) = Cx (&0) /\
             vsum (0..m) (\i. y i * w pow i) = Cx (&0))
       ==> ~(forall w.
                 vsum (0..l) (\i. x i * w pow i) pow k +
                 vsum (0..m) (\i. y i * w pow i) pow k =
                 vsum (0..n) (\i. z i * w pow i) pow k)
```

The theorem of Mason and Stothers (`Extras/mason_stothers.ml`). In the usual notation: let A, B
and C be polynomials with complex coefficients, of the degrees l, m and n, such that A + B = C,
that A and B have no common zero, and that not all three are constant. Then each of l, m and n
is less than the number of the distinct complex zeros of the product A B C, which is the degree
of the radical of A B C. This is the theorem of Mason and Stothers, the abc conjecture for
polynomials, which is a theorem: W. W. Stothers, "Polynomial identities and Hauptmoduln", The
Quarterly Journal of Mathematics 32 (1981), 349-370; R. C. Mason, Diophantine equations over
function fields, Cambridge University Press, 1984. The second statement is its best known
corollary, Fermat's last theorem for polynomials: for k >= 3 there are no polynomials X, Y and Z
with complex coefficients, not all three constant, X and Y without a common zero, such that
X^k + Y^k = Z^k.

No hypothesis is used, and no theorem of this repository: the file needs HOL Light's library
alone, and the load of its check file has two files of the repository, the file and the check
file, and none of the proofs. The two theorems stand beside the consequences of the abc
conjecture as their classical analogue. They are not consequences of it: the abc conjecture is
about natural numbers (`ABC_RATIONAL_REDUCTION`, above), and these theorems say nothing about
integers. The proof is the one with the Wronskian A B' - A' B: N. Snyder, "An alternate proof of
Mason's theorem", Elemente der Mathematik 55 (2000), 93-94. The classical theorems hold over
every field of characteristic 0; here they are proved for the complex numbers only.

In the statements a polynomial is given by a sequence of complex numbers and a natural number:
`vsum(0..l) (\i. a i * z pow i)` is the value a_0 + a_1 z + ... + a_l z^l at the complex number
z, as in the theorems of HOL Light on polynomial functions. `~(a l = Cx(&0))` says that the
degree is l exactly, so that none of the three is the zero polynomial;
`~(l = 0 /\ m = 0 /\ n = 0)` says that not all three are constant; and the hypothesis on the
common zeros says that A and B are coprime, as the complex numbers are algebraically closed.
`CARD` is the number of the elements of the set of the zeros of A B C, which is finite, and
`MAX` the larger of two natural numbers. The head of the file remarks that neither hypothesis
can be left out (1 + 1 = 2; z^3 + z^3 = 2 z^3), that the inequality cannot be improved
(1 + (z^n - 1) = z^n), and that the exponent 2 must be excluded in the second statement
((z^2 - 1)^2 + (2 z)^2 = (z^2 + 1)^2); these remarks are not proved there.

### Extras: the Lindelof hypothesis, the Mertens and the Liouville function, and Cramer's theorem

```
LINDELOF_HYPOTHESIS =
  |- forall e.
       &0 < e
       ==> (exists C.
                forall t.
                    &1 <= abs t
                    ==> norm (riemann_zeta (Cx (&1 / &2) + ii * Cx t)) <=
                        C * abs t rpow e)

LINDELOF_HYPOTHESIS_HALFPLANE =
  |- forall e.
       &0 < e
       ==> (exists C.
                forall s.
                    &1 / &2 <= Re s /\ &1 <= abs (Im s)
                    ==> norm (riemann_zeta s) <= C * abs (Im s) rpow e)
```

The Lindelof hypothesis (`Extras/lindelof_hypothesis.ml`). In the usual notation, with
s = sigma + it: for every e > 0, zeta(1/2 + it) = O(|t|^e), and zeta(sigma + it) = O(|t|^e)
uniformly in sigma >= 1/2, for real t with |t| >= 1. The first statement is the hypothesis of
E. Lindelof (1908); J. E. Littlewood proved in 1912 that it follows from the Riemann hypothesis
("Quelques consequences de l'hypothese que la fonction zeta(s) de Riemann n'a pas de zeros dans
le demi-plan R(s) > 1/2", Comptes Rendus de l'Academie des Sciences 154). The Riemann hypothesis
is a theorem here (`RH_MAIN_RIEMANN_HYPOTHESIS`), so the statements have no hypothesis. Each
says that there is a constant C, which depends on e only, and gives no value for it. The
condition |t| >= 1 keeps s away from the pole of zeta at 1. The second statement has no upper
bound for Re s: it holds in the whole closed half-plane to the right of the critical line, and
the first is its case Re s = 1/2. `norm` is the absolute value of a complex number, and
`abs t rpow e` is |t|^e.

Two theorems of `Extras/zeta_halfplane.ml` stand beside them, for the half-planes to the right
of the critical line: for all e > 0 and d > 0 there is a constant C such that zeta(s)
(`RH_ZETA_HALFPLANE_BOUND`) and 1 / zeta(s) (`RH_INV_ZETA_HALFPLANE_BOUND`) are at most C |t|^e
in absolute value for sigma >= 1/2 + d and |t| >= 1. These too are consequences of the Riemann
hypothesis that Littlewood proved in 1912 (E. C. Titchmarsh, The Theory of the Riemann
Zeta-function, section 14.2).

`RH_ZETA_LOGDERIV_BOUND` (`Extras/lindelof_hypothesis.ml`) is the estimate for the logarithmic
derivative: for every d > 0 there is a constant C such that zeta'(s) / zeta(s) is at most
C log(|t| + 2) in absolute value for sigma >= 1/2 + d and |t| >= 1; that is,
zeta'/zeta(s) = O(log |t|) uniformly to the right of the line Re s = 1/2 + d. The constant
depends on d only and is of the size of 1/d. Near the line one constant serves:
zeta'/zeta(s) = O(log |t|) for sigma >= 1/2 + 2 / log log |t| is
`LITTLEWOOD_ZETA_LOGDERIV_NEAR_LINE` of the next subsection
(`Extras/littlewood_critical_line.ml`; the head of `Extras/lindelof_hypothesis.ml`, which is
older, still says of the sharper estimates that they are not proved there). The exponent
2 - 2 sigma of log |t| that the books have inside the strip 1/2 < sigma < 1 (Titchmarsh, chapter
XIV) is not proved here. `complex_derivative` (`Multivariate/canal.ml` of HOL Light) is the
derivative of a complex function.

The Mertens function, and the series of the Moebius function:

```
MERTENS_FUNCTION_BOUND =
  |- forall e.
       &0 < e
       ==> (exists C.
                forall x.
                    &1 <= x
                    ==> abs (sum {n | 1 <= n /\ &n <= x} mobius) <=
                        C * x rpow (&1 / &2 + e))

MOBIUS_SERIES_HALFPLANE =
  |- forall s.
       &1 / &2 < Re s /\ ~(s = Cx (&1))
       ==> ((\n. Cx (mobius n) / Cx (&n) cpow s) sums inv (riemann_zeta s))
           (from 1)

MOBIUS_SERIES_AT_1_REAL =
  |- ((\n. mobius n / &n) real_sums &0) (from 1)
```

The Mertens function M(x) is the sum of the Moebius function mu(n) over the natural numbers
n <= x. For every e > 0 there is a constant C such that |M(x)| <= C x^(1/2 + e) for all real
x >= 1 (`Extras/mertens_function.ml`). The series mu(1)/1^s + mu(2)/2^s + mu(3)/3^s + ...
converges for every complex number s with Re s > 1/2, and its sum is 1 / zeta(s); at s = 1 the
sum is 0, that is, 1 - 1/2 - 1/3 - 1/5 + 1/6 - 1/7 + 1/10 - ... = 0 (`Extras/mobius_series.ml`;
`MOBIUS_SERIES_AT_1` is the sum at 1 in complex numbers, the third statement above the same in
real numbers). `mobius` (`Library/multiplicative.ml` of HOL Light) is the Moebius function with
real values: `mobius n` is (-1)^r if n is the product of r different primes, and 0 if the square
of a prime divides n. `real_sums` (`Multivariate/realanalysis.ml`) is `sums` for a series of
real numbers. The point 1 is excluded from the second statement because `riemann_zeta` has a
value at its pole in HOL Light, Euler's constant, so that `inv (riemann_zeta (Cx (&1)))` is not
0; the other two statements give the sum there.

The bound for M(x) and the convergence of the series for Re s > 1/2 are consequences of the
Riemann hypothesis, and each of them is equivalent to it (Littlewood, in the note of 1912 named
above; Titchmarsh, section 14.25). They are stated here without the hypothesis, since it is a
theorem, and the first gives no value for C. That the sum of mu(n) / n is 0 is a theorem of
H. von Mangoldt (1897). It needs no hypothesis, and it is equivalent to the prime number
theorem; here it comes with the rest, from the bound for M(x).

`MOBIUS_RECIPROCAL_SUM_BOUND` (`Extras/mobius_series.ml`) says how fast the series at 1
converges: for every e > 0 the sum of mu(n) / n over the n <= x is O(x^(e - 1/2)). It is the
bound for M(x) again: each follows from the other by partial summation.

The Liouville function:

```
LIOUVILLE_FUNCTION_BOUND =
  |- forall e.
       &0 < e
       ==> (exists C.
                forall x.
                    &1 <= x
                    ==> abs
                        (sum {n | 1 <= n /\ &n <= x}
                        (\n.
                             -- &1 pow
                             nsum {p | prime p /\ p divides n}
                             (\p. index p n))) <=
                        C * x rpow (&1 / &2 + e))
```

The Liouville function is lambda(n) = (-1)^Omega(n), where Omega(n) is the number of the prime
factors of n counted with multiplicity (`Extras/liouville_function.ml`): for every e > 0 the sum
of lambda(n) over the n <= x is O(x^(1/2 + e)). In the statement Omega(n) is written out as the
sum of the exponents of the primes in n, with `index` (`Library/prime.ml` of HOL Light) and
`nsum`. `LIOUVILLE_MULTIPLICATIVE_BOUND` is the same bound, with a constant that depends on e
only, for every function f on the positive numbers with f(m n) = f(m) f(n), f(1) = 1 and
f(p) = -1 at every prime p. The function lambda is the only one with these three properties, so
that this statement says what it is without the sum of the exponents. Like the bound for the
Mertens function, from which it is derived, the estimate is equivalent to the Riemann
hypothesis: the Dirichlet series of lambda is zeta(2s) / zeta(s) (Titchmarsh, chapter I).
G. Polya asked in 1919 whether lambda(1) + ... + lambda(n) <= 0 for all n >= 2, which would
imply the hypothesis; C. B. Haselgrove showed in 1958 that the answer is no.

The determinant of Redheffer's matrix:

```
REDHEFFER_DETERMINANT =
  |- forall n.
       1 <= n
       ==> ring_det real_ring (1..n)
           (\i j. if j = 1 \/ i divides j then &1 else &0) =
           sum (1..n) mobius

REDHEFFER_DETERMINANT_BOUND =
  |- forall e.
       &0 < e
       ==> (exists C.
                forall n.
                    1 <= n
                    ==> abs
                        (ring_det real_ring (1..n)
                        (\i j. if j = 1 \/ i divides j then &1 else &0)) <=
                        C * &n rpow (&1 / &2 + e))
```

Redheffer's matrix (`Extras/redheffer_matrix.ml`). R(n) is the n by n matrix of zeros and ones
that has a one in row i and column j exactly if j = 1 or i divides j. The first statement says
that its determinant is the Mertens function: det R(n) = M(n), the sum of mu(k) over the k from
1 to n; for n = 4 both are -1. This is the theorem of R. M. Redheffer ("Eine explizit loesbare
Optimierungsaufgabe", in Numerische Methoden bei Optimierungsaufgaben, Band 3, Birkhaeuser,
1977). It is an identity and uses no hypothesis. The second statement is the bound for M(n) read
through the identity: for every e > 0 there is a constant C, which depends on e only, such
that |det R(n)| <= C n^(1/2 + e) for all n >= 1. The bound for M(n) follows from the Riemann
hypothesis and is equivalent to it, so that the Riemann hypothesis is equivalent to a statement
on the determinants of matrices of zeros and ones. Here the hypothesis is a theorem, and the
statement has no hypothesis; it enters through the bound for the Mertens function, in the form
`MERTENS_FUNCTION_BOUND_NUM` (`Extras/mertens_function.ml`), and into the second statement only.
The other direction, that the bound for every e > 0 implies the Riemann hypothesis, is not
proved here.

In the statements the matrix is a function of two indices, and `ring_det r s f`
(`Library/ring_det.ml` of HOL Light) is the determinant over the commutative ring r of the
square array f on the finite index set s: the sum over the permutations p of s of the sign of p
times the product of the f i (p i) over the i in s. Here r is `real_ring`, the ring of the real
numbers (`Library/ringtheory.ml`), and s is `1..n`, the set of the natural numbers from 1 to n.
So the size n is a variable of the statements, and the second can say that one constant C serves
for all n; a matrix of the type real^N^N of `Multivariate/determinants.ml` has its size in its
type. The identity is proved in that form as well (`REDHEFFER_DETERMINANT_MATRIX`, with `det`,
for n the dimension of the type N), and for the determinant over the ring of the integers
(`REDHEFFER_DETERMINANT_INT`); these two are not printed. The condition 1 <= n is needed in both
statements: the determinant of the empty array is 1, while M(0) = 0.

Cramer's theorem on the gaps between primes:

```
CRAMER_PRIME_GAP =
  |- exists C.
       forall x.
           &2 <= x
           ==> (exists p. prime p /\ x < &p /\ &p <= x + C * sqrt x * log x)

CRAMER_CONSECUTIVE_PRIMES =
  |- exists C.
       forall p q.
           prime p /\
           prime q /\
           p < q /\
           (forall r. prime r ==> ~(p < r /\ r < q))
           ==> &q - &p <= C * sqrt (&p) * log (&p)

PRIMES_BETWEEN_CUBES =
  |- exists N.
       forall n.
           N <= n ==> (exists p. prime p /\ n EXP 3 < p /\ p < (n + 1) EXP 3)
```

Cramer's theorem (`Extras/prime_gaps.ml`). There is a constant C such that for every real x >= 2
a prime p lies in the interval x < p <= x + C sqrt(x) log(x); so q - p <= C sqrt(p) log(p) for
consecutive primes p < q. In the second statement the primes p < q are consecutive: no prime
lies strictly between them (HOL Light has no constant for the n-th prime). H. Cramer proved in
1920 that the Riemann hypothesis implies this estimate ("Some theorems concerning prime
numbers", Arkiv for Matematik, Astronomi och Fysik 15). It is the bound sqrt(p) log(p) for the
gaps between the primes, not Cramer's conjecture, by which the gaps would be O(log(p)^2). The
statements have no hypothesis and give no value for C.

The third statement: from some point on there is a prime between the cubes of consecutive
numbers, n^3 < p < (n + 1)^3. This is known without any hypothesis (A. E. Ingham, 1937, from a
density estimate for the zeros of zeta). Here it comes from the Riemann hypothesis with the
rest: it follows from the gap x < p <= x + C sqrt(x) log(x)^2 that von Koch's estimate for theta
gives at once (`PRIME_GAP_VON_KOCH`). The statement gives no value for N.

The primes in short intervals, and the n-th prime:

```
PRIMES_SHORT_INTERVAL_COUNT =
  |- forall e.
       &0 < e
       ==> (exists C.
                forall x h.
                    &2 <= x /\ x rpow (&1 / &2 + e) <= h /\ h <= x
                    ==> abs
                        (&(CARD {p | prime p /\ x < &p /\ &p <= x + h}) -
                         h / log x) <=
                        C * h / log x pow 2)

NTH_PRIME_VON_KOCH =
  |- exists C.
       forall n p y.
           prime p /\
           CARD {q | prime q /\ q <= p} = n /\
           &2 <= y /\
           real_integral (real_interval [&2,y]) (\u. inv (log u)) = &n
           ==> abs (&p - y) <= C * sqrt (&p) * log (&p) pow 2
```

The primes in short intervals (`Extras/primes_short_intervals.ml`). In the usual notation, with
pi(x) the number of the primes up to x and Li(x) the integral of 1 / log u from 2 to x. The
first of these two statements: for every e > 0 there is a constant C such
that |pi(x + h) - pi(x) - h / log x| <= C h / log(x)^2 for all real x >= 2 and h with
x^(1/2 + e) <= h <= x. So the number of the primes in (x, x + h] is
(h / log x) (1 + O(1 / log x)): the prime number theorem in short intervals. The second: there
is a constant C such that, if p is the n-th prime and y >= 2 is a real number with Li(y) = n,
then |p - y| <= C sqrt(p) log(p)^2: the n-th prime is the inverse function of Li at n, up to
that error.

Both are consequences of the Riemann hypothesis: they follow from von Koch's theorem
pi(x) = Li(x) + O(sqrt(x) log(x)) (`VON_KOCH_PI`, above). The hypothesis is a theorem of this
repository, so the two statements have no hypothesis; the constants are only said to exist.
Cramer's theorem, above, has a prime in every interval (x, x + C sqrt(x) log(x)] and does not
count the primes; here they are counted, in longer intervals. This is not the theorem of
A. Selberg on the primes in almost all short intervals, which under the hypothesis has the
asymptotic formula in much shorter intervals for almost all x; that theorem is in the subsection
of Selberg's theorem, below (`SELBERG_SHORT_INTERVAL_COUNT`).
The condition x^(1/2 + e) <= h <= x is empty for e > 1/2. HOL Light has no constant for the n-th
prime: p is the n-th prime if p is prime and n is the number of the primes q <= p, as the
statement says with `CARD`. There is no constant for Li either: it is written out with
`real_integral`, as in `VON_KOCH_PI`. The statement speaks of any real y >= 2 with Li(y) = n;
the head of the file remarks that there is one such y for every n >= 1, which the theorem does
not need.

### Extras: Littlewood's bounds near the critical line, and the Mertens function

```
LITTLEWOOD_ZETA_NEAR_LINE =
  |- exists C.
       forall s.
           &3 <= abs (Im s) /\ &1 / &2 + &2 / log (log (abs (Im s))) <= Re s
           ==> exp (--(C * log (abs (Im s)) / log (log (abs (Im s))))) <=
               norm (riemann_zeta s) /\
               norm (riemann_zeta s) <=
               exp (C * log (abs (Im s)) / log (log (abs (Im s))))

LITTLEWOOD_ZETA_LOGDERIV_NEAR_LINE =
  |- exists C.
       forall s.
           &3 <= abs (Im s) /\ &1 / &2 + &2 / log (log (abs (Im s))) <= Re s
           ==> norm (complex_derivative riemann_zeta s / riemann_zeta s) <=
               C * log (abs (Im s))

LITTLEWOOD_ZETA_CRITICAL_LINE =
  |- exists C.
       forall t.
           &3 <= abs t
           ==> norm (riemann_zeta (Cx (&1 / &2) + ii * Cx t)) <=
               exp (C * log (abs t) / log (log (abs t)))

LITTLEWOOD_ZETA_HALFPLANE =
  |- exists C.
       forall s.
           &1 / &2 <= Re s /\ &3 <= abs (Im s)
           ==> norm (riemann_zeta s) <=
               exp (C * log (abs (Im s)) / log (log (abs (Im s))))

MERTENS_FUNCTION_LITTLEWOOD =
  |- exists C.
       forall x.
           &3 <= x
           ==> abs (sum {n | 1 <= n /\ &n <= x} mobius) <=
               sqrt x * exp (C * log x / log (log x))

LIOUVILLE_FUNCTION_LITTLEWOOD =
  |- exists C.
       forall x.
           &3 <= x
           ==> abs
               (sum {n | 1 <= n /\ &n <= x}
               (\n.
                    -- &1 pow
                    nsum {p | prime p /\ p divides n} (\p. index p n))) <=
               sqrt x * exp (C * log x / log (log x))
```

Littlewood's bounds near the critical line (`Extras/littlewood_critical_line.ml`). In the usual
notation, with s = sigma + i t: there is a constant C such that for all real t with |t| >= 3 and
all sigma >= 1/2 + 2 / log log |t| the absolute value of zeta(sigma + i t) is at least
exp(-C log |t| / log log |t|) and at most exp(C log |t| / log log |t|) (the first statement),
and zeta'/zeta(sigma + i t) is at most C log |t| in absolute value (the second). And there is a
constant C such that for |t| >= 3 the absolute value of zeta(1/2 + i t) is at most
exp(C log |t| / log log |t|) (the third), and so is that of zeta(sigma + i t) for all
sigma >= 1/2 (the fourth, of which the third is the case sigma = 1/2). The first statement says
that log |zeta(s)| is O(log |t| / log log |t|) in its range, without a logarithm of zeta in the
statement, and its lower bound says in particular that zeta has no zero there. The first two
statements have no upper bound for Re s. Their condition on Re s reaches into the critical strip
only when log log |t| > 4, that is for |t| > exp(exp 4), which is about 5 10^23; for smaller |t|
it asks for Re s > 1.

These are theorems of J. E. Littlewood of 1924 under the Riemann hypothesis ("On the zeros of
the Riemann zeta-function", Proceedings of the Cambridge Philosophical Society 22 (1924),
295-318); see E. C. Titchmarsh, The theory of the Riemann zeta-function, chapter XIV, and
H. L. Montgomery and R. C. Vaughan, Multiplicative number theory I, chapter 13. The Riemann
hypothesis is a theorem of this repository (`RH_MAIN_RIEMANN_HYPOTHESIS`), so the statements
have no hypothesis: they are consequences of it. The constants C depend on nothing; they are
only said to exist, and no value is proved for any of them. The condition |t| >= 3 makes
log log |t| positive and keeps s away from the pole of zeta at 1.

The third and the fourth statement sharpen `LINDELOF_HYPOTHESIS` and
`LINDELOF_HYPOTHESIS_HALFPLANE` of the subsection above, which have |t|^e for every e > 0:
exp(C log |t| / log log |t|) is |t| to the power C / log log |t|, and that exponent tends to 0.
The second sharpens `RH_ZETA_LOGDERIV_BOUND` in the range near the line: there the constant is
of the size of 1/d for sigma >= 1/2 + d, and here one constant serves down to
sigma = 1/2 + 2 / log log |t|. For Re s >= 1 the sharper bound O(log log |t|) for zeta'/zeta(s)
is `LITTLEWOOD_ZETA_LOGDERIV`, below. What the classical theorems have beyond these statements
is not proved here: the exponent 2 - 2 sigma of log |t| in the bounds for zeta'/zeta and for
log zeta inside the strip, and values of the constants. The same bounds for Dirichlet L-functions
are in the subsection of Littlewood's bounds and counts for Dirichlet L-functions, below
(`GRH_LITTLEWOOD_NEAR_LINE` and the three statements behind it).

The Mertens function and the Liouville function (`Extras/mertens_littlewood.ml`). Let M(x) be
the Mertens function, the sum of the Moebius function mu(n) over the n <= x, and let
lambda(n) = (-1)^Omega(n) be the Liouville function, where Omega(n) is the number of the prime
factors of n counted with multiplicity. The fifth statement: there is a constant C such
that |M(x)| <= sqrt(x) exp(C log x / log log x) for all real x >= 3. The sixth: the sum of
lambda(n) over the n <= x has the same bound, with a constant of its own. The exponent of x
beyond 1/2 is C / log log x, which tends to 0: the bounds are sharper than O(x^(1/2 + e)) for
every e > 0, that is, than `MERTENS_FUNCTION_BOUND` and `LIOUVILLE_FUNCTION_BOUND` of the
subsection above. For M(x) this is the bound of the classical kind (Titchmarsh, chapter XIV); it
rests on Littlewood's bound of 1924 for 1 / zeta(s) near the critical line. Sharper bounds for
M(x) are known under the hypothesis (K. Soundararajan, "Partial sums of the Moebius function",
Journal fuer die reine und angewandte Mathematik 631 (2009)); they are not proved here. The two
statements have no hypothesis either, and their constants are only said to exist.

In the statements `riemann_zeta` is the zeta function of HOL Light on the whole plane, `norm`
the absolute value of a complex number and `complex_derivative riemann_zeta s` the derivative
zeta'(s); t is a real number, and `log (log (abs t))` is log log |t|. `mobius` is the Moebius
function of HOL Light, the sums are over the natural numbers n with 1 <= n <= x, and the
Liouville function is written out with `index` and `nsum`, as in `LIOUVILLE_FUNCTION_BOUND`. For
x >= 3, log x > 1 and log log x > 0. No constant of this repository occurs in the six
statements.

The order of zeta in the left half of the critical strip, and its moments on the critical line:

```
ZETA_ORDER_CRITICAL_STRIP =
  |- forall e.
       &0 < e
       ==> (exists C.
                forall s.
                    &0 <= Re s /\ Re s <= &1 / &2 /\ &1 <= abs (Im s)
                    ==> norm (riemann_zeta s) <=
                        C * abs (Im s) rpow (&1 / &2 - Re s + e))

ZETA_ORDER_LITTLEWOOD =
  |- exists C.
       forall s.
           &0 <= Re s /\ Re s <= &1 / &2 /\ &3 <= abs (Im s)
           ==> norm (riemann_zeta s) <=
               abs (Im s) rpow (&1 / &2 - Re s) *
               exp (C * log (abs (Im s)) / log (log (abs (Im s))))

ZETA_MOMENTS =
  |- forall k e.
       &0 < e
       ==> (exists C.
                forall T.
                    &1 <= T
                    ==> real_integral (real_interval [&0,T])
                        (\t.
                             norm (riemann_zeta (Cx (&1 / &2) + ii * Cx t)) pow
                             (2 * k)) <=
                        C * T rpow (&1 + e))

ZETA_MOMENTS_LITTLEWOOD =
  |- forall k.
       exists C.
           forall T.
               &3 <= T
               ==> real_integral (real_interval [&0,T])
                   (\t. norm (riemann_zeta (Cx (&1 / &2) + ii * Cx t)) pow k) <=
                   T * exp (C * log T / log (log T))
```

The order of zeta in the critical strip (`Extras/zeta_strip_order.ml`). In the usual notation,
with s = sigma + i t: for every e > 0 there is a constant C such
that |zeta(sigma + i t)| <= C |t|^(1/2 - sigma + e) for 0 <= sigma <= 1/2 and |t| >= 1 (the
first of these four statements); and there is a constant C such
that |zeta(sigma + i t)| <= |t|^(1/2 - sigma) exp(C log |t| / log log |t|) for 0 <= sigma <= 1/2
and |t| >= 3 (the second). The second is Littlewood's form of the first: the factor
exp(C log |t| / log log |t|) of his bound on the critical line stands in the place of |t|^e and
is smaller than every power |t|^e. The first statement is about the function mu of E. Lindelof,
the order of zeta on the vertical lines: mu(sigma) is the lower bound of the numbers m with
zeta(sigma + i t) = O(|t|^m). It says that mu(sigma) <= 1/2 - sigma for 0 <= sigma <= 1/2; for
sigma >= 1/2 the Lindelof hypothesis says that mu(sigma) <= 0 (`LINDELOF_HYPOTHESIS_HALFPLANE`).
In the books these are equalities (E. C. Titchmarsh, The theory of the Riemann zeta-function,
chapter V for the order of zeta in the critical strip and chapter XIII for the Lindelof
hypothesis). What is proved here is the upper half of mu(sigma) = 1/2 - sigma: the lower bounds
for mu, which need no hypothesis, and the half-plane Re s < 0 are not proved here.

The moments of zeta on the critical line (the same file). The third statement: for every natural
number k and every e > 0 there is a constant C such that the integral of |zeta(1/2 + i t)|^(2k)
over 0 <= t <= T is at most C T^(1 + e) for all T >= 1. This is the Lindelof hypothesis in the
form of the mean values of G. H. Hardy and J. E. Littlewood ("The approximate functional
equation in the theory of the zeta-function, with applications to the divisor-problems of
Dirichlet and Piltz", Proceedings of the London Mathematical Society (2) 21 (1923), 39-74;
Titchmarsh, chapter XIII): in the books the hypothesis is equivalent to these bounds for all k.
Here only the direction from the bound on the critical line to the mean values is proved, which
is an integration; that the mean values give the hypothesis back is not proved here. No
asymptotic formula is proved for any moment, not for the second moment either, and nothing is
said about lower bounds. The fourth statement: for every natural number k there is a constant C
such that the integral of |zeta(1/2 + i t)|^k over 0 <= t <= T is at most
T exp(C log T / log log T) for all T >= 3. It is stated for every exponent k, and it sharpens
the third as the second sharpens the first.

The Riemann hypothesis is a theorem of this repository, so the four statements have no
hypothesis. They are consequences of it through the bounds for zeta in the closed half-plane
Re s >= 1/2, `LINDELOF_HYPOTHESIS`, `LINDELOF_HYPOTHESIS_HALFPLANE`,
`LITTLEWOOD_ZETA_CRITICAL_LINE` and `LITTLEWOOD_ZETA_HALFPLANE`: the functional equation carries
them to the left half of the critical strip. The constants C depend on e and on k only; they are
only said to exist. In the statements `real_integral (real_interval [&0,T]) f` is the integral
of f over the interval from 0 to T (`Multivariate/realanalysis.ml` of HOL Light); the integrands
are continuous functions of t, as zeta is continuous off its pole at 1, so that the integrals
exist. The condition |t| >= 1 keeps s away from the pole of zeta, and |t| >= 3 makes log log |t|
positive. `rpow` is the power with a real exponent, and `pow` that with a natural number as the
exponent; in `ZETA_MOMENTS` the exponent of |zeta| is 2k, as in the books.

### Extras: the divisor problems of Piltz and of Dirichlet

```
PILTZ_DIVISOR_PROBLEM =
  |- forall k.
       1 <= k
       ==> (exists c.
                c (k - 1) = inv (&(FACT (k - 1))) /\
                (forall e.
                     &0 < e
                     ==> (exists C.
                              forall x.
                                  &1 <= x
                                  ==> abs
                                      (&(CARD
                                        {f | (forall i.
                                                  i IN 1..k ==> 1 <= f i) /\
                                             (forall i.
                                                  ~(i IN 1..k) ==> f i = 0) /\
                                             &(nproduct (1..k) f) <= x}) -
                                       x *
                                       sum (0..k - 1) (\j. c j * log x pow j)) <=
                                      C * x rpow (&1 / &2 + e))))

DIRICHLET_DIVISOR_PROBLEM =
  |- exists C.
       forall x.
           &1 <= x
           ==> abs
               (sum {n | 1 <= n /\ &n <= x} (\n. &(tau n)) -
                (x * log x + (&2 * euler_mascheroni - &1) * x)) <=
               C * sqrt x
```

The divisor problem of Piltz (`Extras/piltz_divisor_problem.ml`, on
`Extras/dirichlet_polar_sums.ml`). For k >= 1 let D_k(x) be the number of the k-tuples of
positive integers with product at most x. It is the sum of d_k(n) over the n <= x, where d_k(n)
is the number of the ways to write n as a product of k factors, in order; d_2(n) is the number
of the divisors of n. The first statement: for every k >= 1 there is a polynomial P of degree
k - 1 with the leading coefficient 1 / (k - 1)! such that D_k(x) = x P(log x) + O(x^(1/2 + e))
for every e > 0, for real x >= 1. The coefficients of P do not depend on e. For k = 1 the tuples
are the positive integers up to x: their number is the integer part of x, and P = 1.

The order of the error term in this sum is the divisor problem of Piltz; for k = 2 it is
Dirichlet's divisor problem. The exponent 1/2 for every k is what the Lindelof hypothesis gives,
and Hardy and Littlewood showed that it is equivalent to the Lindelof hypothesis (the paper of
1923 named in the subsection above; Titchmarsh, chapters XII and XIII). Here the direction from
the hypothesis is proved, and not the converse. The hypothesis is used in the form that zeta(s)
is O(|t|^e) in each half-plane Re s >= 1/2 + d, for all e > 0 and d > 0: this bound of the
Lindelof kind to the right of the critical line is a consequence of the Riemann hypothesis,
which is a theorem of this repository (`ZH_XI_OVER_S_BOUND` of `Extras/zeta_halfplane.ml`), so
the statement has no hypothesis. The bound on the critical line itself, `LINDELOF_HYPOTHESIS`,
is not needed. For small k better exponents are known without any hypothesis: for k = 2 the
exponent 1/3 of Voronoi (1903) and the improvements since. They are not proved here, so that the
first statement at k = 2 is not the best that is known for the divisors.

Dirichlet's theorem (`Extras/dirichlet_divisor_problem.ml`). Let tau(n) be the number of the
divisors of n. The second statement: the sum of tau(n) over the n <= x is
x log x + (2 gamma - 1) x + O(sqrt(x)) for real x >= 1, where gamma is Euler's constant. This is
the theorem of Dirichlet (1849). It needs no hypothesis and is proved without one, by the
hyperbola method: the file reads HOL Light's library and `Extras/kfree_numbers.ml`, a file on
the library alone, and no proof of a hypothesis. The file has the estimate with the constant 8
as a lemma (`DDP_DIVISOR_SUM`); the printed theorem says that a constant exists. (The load of
`Extras/check_piltz.ml` reads the proof of the Riemann hypothesis, for the first statement.)

In the statements a k-tuple is written as a function f on the natural numbers with f(i) >= 1 for
i in 1..k that is 0 outside 1..k, and `nproduct (1..k) f` is the product of its k values; `CARD`
is the number of the elements of a set. The polynomial is written as the sequence c of its
coefficients: `sum (0..k - 1) (\j. c j * log x pow j)` is P(log x), and the first conjunct says
that c(k - 1) is 1 / (k - 1)!. `tau` is the number of the divisors of HOL Light
(`Library/multiplicative.ml`) and `euler_mascheroni` Euler's constant (`Multivariate/gamma.ml`).
`rpow` is the power with a real exponent. The constants, and the coefficients of P below the
leading one, are only said to exist.

### Extras: Cramer's mean value theorem

```
CRAMER_MEAN_VALUE =
  |- exists C.
       forall X.
           &2 <= X
           ==> (\x. (sum {n | 1 <= n /\ &n <= x} mangoldt - x) pow 2) real_integrable_on
               real_interval [X,&2 * X] /\
               real_integral (real_interval [X,&2 * X])
               (\x. (sum {n | 1 <= n /\ &n <= x} mangoldt - x) pow 2) <=
               C * X pow 2
```

Cramer's mean value theorem (`Extras/cramer_mean_value.ml`, on `Extras/zero_pair_sums.ml`). Let
psi(x) be Chebyshev's function, the sum of the von Mangoldt function Lambda(n) over the n <= x.
There is a constant C such that for every X >= 2 the function (psi(x) - x)^2 is integrable over
the interval from X to 2 X, and its integral over that interval is at most C X^2. So the mean of
(psi(x) - x)^2 over the interval is at most C X: in mean square psi(x) - x has the size of
sqrt(x), where von Koch's theorem (`VON_KOCH_PSI`, above) gives sqrt(x) log(x)^2 at every point.

This is the mean value theorem of H. Cramer ("Ein Mittelwertsatz in der Primzahltheorie",
Mathematische Zeitschrift 12 (1922), 147-153), a consequence of the Riemann hypothesis; see
H. L. Montgomery and R. C. Vaughan, Multiplicative number theory I, chapter 13. The Riemann
hypothesis is a theorem of this repository (`RH_MAIN_RIEMANN_HYPOTHESIS`), so the statement has
no hypothesis. No value is proved for the constant C. The classical theory has more than the
bound, the value of a mean of (psi(x) - x)^2 / x as a sum over the zeros of zeta: that value, as
a limit, is the second statement of this subsection, below. Nor is this the theorem of
A. Selberg on the primes in almost all short intervals, which is in the next subsection.

The proof has three parts: the explicit formula of the files of von Koch's theorem for a smooth
weight (`VK_EXPLICIT_ZEROS`), a mean value lemma for sums of powers over the zeros
(`CM_MEAN_SQUARE`), and the sum over the pairs of the zeros (`CM_ZERO_PAIRS`), which is bounded
by the count of the zeros in rings (`VK_LD_ZERO_RING` and `VK_LD_RING_SUM` of
`Extras/von_koch_contour.ml`). In the statement `mangoldt` is the von Mangoldt function of HOL
Light (`Examples/mangoldt.ml`), and the sum over the n with 1 <= n <= x is psi(x).
`real_integrable_on` and `real_integral` are the integral of HOL Light on the real line
(`Multivariate/realanalysis.ml`); the first conjunct says that the integral exists: psi is a
step function.

Cramer's mean value theorem with its constant, and Schmidt's theorem:

```
CRAMER_MEAN_VALUE_LIMIT =
  |- exists A.
       &0 < A /\
       ((\T.
             sum
             {g | abs g <= T /\
                  riemann_zeta (Cx (&1 / &2) + ii * Cx g) = Cx (&0)}
             (\g.
                  &(minimal k.
                        ~(higher_complex_derivative k riemann_zeta
                          (Cx (&1 / &2) + ii * Cx g) =
                          Cx (&0))) pow
                  2 /
                  norm (Cx (&1 / &2) + ii * Cx g) pow 2)) --->
        A)
       at_posinfinity /\
       (forall X.
            &1 <= X
            ==> (\x. ((sum {n | 1 <= n /\ &n <= x} mangoldt - x) / x) pow 2) real_integrable_on
                real_interval [&1,X]) /\
       ((\X.
             real_integral (real_interval [&1,X])
             (\x. ((sum {n | 1 <= n /\ &n <= x} mangoldt - x) / x) pow 2) /
             log X) --->
        A)
       at_posinfinity

SCHMIDT_PSI_OSCILLATION =
  |- exists c.
       &0 < c /\
       (forall X.
            exists x.
                X <= x /\
                c * sqrt x <= sum {n | 1 <= n /\ &n <= x} mangoldt - x) /\
       (forall X.
            exists x.
                X <= x /\
                sum {n | 1 <= n /\ &n <= x} mangoldt - x <= --(c * sqrt x))
```

Cramer's mean value theorem with its constant (`Extras/cramer_mean_limit.ml`, on
`Extras/zero_log_mean.ml`). Call a real number g an ordinate if zeta(1/2 + i g) = 0, let
rho = 1/2 + i g be the zero and m(g) its order. The first of these two statements: there is a
number A > 0 such that the sums of the m(g)^2 / |rho|^2 over the ordinates g with |g| <= T tend
to A as T tends to infinity; the function ((psi(x) - x) / x)^2 is integrable over the interval
from 1 to X for every X >= 1; and 1 / log X times its integral over that interval tends to the
same A as X tends to infinity. So the integral of (psi(x) - x)^2 / x^2 over the interval from 1
to X is asymptotic to A log X: the mean of (psi(x) - x)^2 / x against the weight dx / x is A,
the sum of the |m / rho|^2 over the distinct zeros rho of zeta. This is the mean value theorem
of H. Cramer in the form with its constant, a consequence of the Riemann hypothesis: see his
paper of 1922 that is named above, and Montgomery and Vaughan, chapter 13. The number A is only
said to exist; the second conjunct says which number it is, as a limit is unique. If all the
zeros of zeta are simple, A is the sum of the 1 / |rho|^2 over the zeros, which is
2 + gamma - log(4 pi) (`ZETA_ZEROS_INVERSE_SQUARES`, below). That all the zeros are simple is
not known, and it is not claimed here: the orders m(g) stand in the statement as they are. No
rate of convergence is proved.

Schmidt's theorem (`Extras/schmidt_oscillation.ml`). The second: there is a c > 0 such that
psi(x) - x >= c sqrt(x) for arbitrarily large x and psi(x) - x <= -c sqrt(x) for arbitrarily
large x. So the size sqrt(x) that psi(x) - x has in mean square is reached on both sides, again
and again. This is the theorem of E. Schmidt ("Ueber die Anzahl der Primzahlen unter gegebener
Grenze", Mathematische Annalen 57 (1903), 195-204), in the case of his proof in which the
Riemann hypothesis holds. Schmidt's theorem has no hypothesis; the other case of his proof, in
which the hypothesis fails, is not needed here, where the hypothesis is a theorem. The number c
is only said to exist. The theorem of J. E. Littlewood of 1914, which has the factor
log log log x beside sqrt(x), is not proved here, and neither is the statement that
pi(x) - li(x) changes its sign infinitely often.

The two statements have no hypothesis: the Riemann hypothesis is a theorem of this repository.
Their proofs use it through the explicit formula with the sharp cut (`EXPLICIT_FORMULA_CUT`,
below), taken at one height for all the x of an interval, through von Koch's bound
(`VON_KOCH_PSI`, above) and through sums over the zeros (`Extras/zero_log_mean.ml`; lemmas that
no check file prints): a mean value lemma for sums of powers y^(i g) against the weight dy / y
whose diagonal is exact (`CML_LOG_MEAN_SQUARE`; the lemma `CM_MEAN_SQUARE` of the bound above
has a constant in front of all the pairs, and a limit needs the diagonal), the limit of the
diagonal (`CML_DIAGONAL_LIMIT`), and the tails and the rows of the double series over the pairs
of the zeros (`CML_PAIRS_TAIL`, `CML_ROW_SUM`). Schmidt's theorem comes from the first moments
of (psi(x) - x) / (x sqrt x) against cos(t log x - a), in which only the zero at the height t
resonates (`SCH_FOURIER_MEAN`, a lemma here); the classical proof rests on a theorem of Landau
on Dirichlet integrals, which is not needed. In the statements the sum of `mangoldt` over the n
with 1 <= n <= x is psi(x), as above; `(f ---> l) at_posinfinity` says that the real function f
tends to l at infinity; the order m(g) is written out with `minimal` and
`higher_complex_derivative`, and `norm` is the absolute value of a complex number.
`forall X. exists x. X <= x /\ ...` says "for arbitrarily large x".

### Extras: Selberg's theorem on primes in almost all short intervals

```
SELBERG_MEAN_SQUARE =
  |- exists C.
       forall X h.
           &2 <= X /\ log X pow 2 <= h /\ h <= X
           ==> (\x. (sum {n | x < &n /\ &n <= x + h} mangoldt - h) pow 2) real_integrable_on
               real_interval [X,&2 * X] /\
               real_integral (real_interval [X,&2 * X])
               (\x. (sum {n | x < &n /\ &n <= x + h} mangoldt - h) pow 2) <=
               C * h * X * log (&2 * X / h) pow 2

SELBERG_PRIME_FREE_MEASURE =
  |- exists C.
       forall X h.
           &2 <= X /\ &0 < h /\ h <= X
           ==> real_measurable
               {x | X <= x /\
                    x <= &2 * X /\
                    ~(exists p. prime p /\ x < &p /\ &p <= x + h)} /\
               real_measure
               {x | X <= x /\
                    x <= &2 * X /\
                    ~(exists p. prime p /\ x < &p /\ &p <= x + h)} <=
               C * X * log X pow 2 / h

SELBERG_SHORT_INTERVAL_COUNT =
  |- exists C.
       forall X h e.
           &2 <= X /\ &0 < h /\ h <= sqrt X /\ &0 < e /\ e <= &1
           ==> real_measurable
               {x | X <= x /\
                    x <= &2 * X /\
                    e * h <
                    abs
                    (&(CARD {p | prime p /\ x < &p /\ &p <= x + h}) * log x -
                     h)} /\
               real_measure
               {x | X <= x /\
                    x <= &2 * X /\
                    e * h <
                    abs
                    (&(CARD {p | prime p /\ x < &p /\ &p <= x + h}) * log x -
                     h)} <=
               C * X * log X pow 2 / (e pow 2 * h)

SELBERG_ALMOST_ALL_INTERVALS =
  |- forall f.
       (forall B. exists x0. forall x. x0 <= x ==> B <= f x)
       ==> (forall e.
                &0 < e
                ==> (exists X0.
                         forall X.
                             X0 <= X
                             ==> (exists E.
                                      real_measurable E /\
                                      real_measure E <= e * X /\
                                      (forall x.
                                           X <= x /\ x <= &2 * X /\ ~(x IN E)
                                           ==> (exists p.
                                                    prime p /\
                                                    x < &p /\
                                                    &p <=
                                                    x + f x * log x pow 2)))))
```

Selberg's mean square for the primes in short intervals (`Extras/selberg_mean_square.ml`, on
`Extras/zero_pairs_low_high.ml`, the two files of Cramer's mean value theorem and
`Extras/explicit_formula.ml`). Let psi be Chebyshev's function, so that psi(x + h) - psi(x) is
the sum of the von Mangoldt function Lambda(n) over the n with x < n <= x + h. The first
statement: there is a constant C such that for every X >= 2 and every h with log(X)^2 <= h <= X
the function (psi(x + h) - psi(x) - h)^2 of x is integrable over the interval from X to 2 X, and
its integral over that interval is at most C h X log(2 X / h)^2. So in mean square the primes in
(x, x + h] have the expected weight h up to sqrt(h) log(2 X / h), where von Koch's theorem gives
sqrt(x) log(x)^2 at every point; for h = X the bound has the size X^2 of Cramer's mean value
theorem, above.

The range. The literature has this bound for all 1 <= h <= X. Here it is proved for
h >= log(X)^2, and for smaller h only a weaker bound, C X log(X)^4: for all 0 <= h <= X the file
proves C X (h log(2 X / h)^2 + log(X)^4) (`SMS_MEAN_SQUARE_ALL`, a lemma that no check file
prints). The cause is the error term of the explicit formula with the cut
(`EXPLICIT_FORMULA_CUT`, below), C (x / T + 1) log(x T)^2: however large the height T is taken,
it is at least C log(x T)^2 at each point, where the remainder of the classical formula falls to
O(log x); and an error E at each point costs X E^2 in the mean square over the interval from X
to 2 X.

Primes in almost all short intervals (`Extras/primes_almost_all_intervals.ml`). The second
statement: for X >= 2 and 0 < h <= X the set of the x in the interval from X to 2 X for which
(x, x + h] contains no prime is measurable, and its measure is at most C X log(X)^2 / h. The
third: for 0 < h <= sqrt X and 0 < e <= 1 the set of the x in that interval for which the number
of the primes in (x, x + h], times log x, differs from h by more than e h is measurable, and its
measure is at most C X log(X)^2 / (e^2 h). The interval has the measure X. So if h / log(X)^2 is
large, all x of the interval but a small part have a prime in (x, x + h]; and if
e^2 h / log(X)^2 is large, all but a small part have (h / log x) (1 + O(e)) primes there. The
fourth says the first of these in the words in which it is quoted: if f(x) tends to infinity
with x, then for every e > 0 and all large X the x in the interval from X to 2 X for which (x,
x + f(x) log(x)^2] contains no prime lie in a set of measure at most e X. Almost all intervals
(x, x + f(x) log(x)^2] contain a prime. The three are proved from the first statement by the
inequality of Chebyshev, and they lose nothing by its range: when h is at most a multiple of
log(X)^2 their bounds are at least X, the measure of the interval, and say nothing.

These are the theorems of A. Selberg (1943) on the primes in almost all short intervals,
consequences of the Riemann hypothesis, which is a theorem of this repository: so the four
statements have no hypothesis. For the mean square see B. Saffari and R. C. Vaughan, "On the
fractional parts of x/n and related sequences. II", Annales de l'Institut Fourier 27 (1977), no.
2, 1-30, and Montgomery and Vaughan, chapter 13. The constants are only said to exist. What the
second statement gives for the gaps between consecutive primes and for their squares is at the
end of this subsection; Selberg's own bound for the squares, with the weight 1/p, is not proved
here. Not proved here either: the number of the primes in intervals whose length varies with x:
here h is the same for all x of the interval, and the fourth statement has the existence of a
prime only. For h >= x^(1/2 + e) the number of the primes in (x, x + h] is known for every x
(`PRIMES_SHORT_INTERVAL_COUNT`, above).

In the statements `real_integrable_on` and `real_integral` are the integral of HOL Light on the
real line and `real_measurable` and `real_measure` its Lebesgue measure
(`Multivariate/realanalysis.ml`); the first conjunct of each of the first three statements says
that the integral exists or that the set is measurable. That the interval (x, x + h] contains a
prime is written as in `CRAMER_PRIME_GAP`, and the number of the primes in it with `CARD`, as in
`PRIMES_SHORT_INTERVAL_COUNT`. The hypothesis on f says that f(x) tends to infinity with x: for
every B there is an x0 with f(x) >= B for all x >= x0. Nothing else is asked of f, and the set
of the x without a prime need not be measurable: the statement says that it lies in a measurable
set E of measure at most e X. The Riemann hypothesis enters through the explicit formula and
through two sums over the pairs of the zeros (`ZLH_LOW_PAIRS`, `ZLH_HIGH_PAIRS`,
`Extras/zero_pairs_low_high.ml`; lemmas here).

The gaps between consecutive primes, after Selberg:

```
SELBERG_LARGE_GAPS =
  |- exists C.
       forall x h.
           &2 <= x /\ &0 < h
           ==> sum
               {p | prime p /\
                    &p <= x /\
                    h <= &(minimal q. prime q /\ p < q) - &p}
               (\p. &(minimal q. prime q /\ p < q) - &p) <=
               C * x * log x pow 2 / h

PRIME_GAPS_SQUARE_SUM =
  |- exists C.
       forall x.
           &2 <= x
           ==> sum {p | prime p /\ &p <= x}
               (\p. (&(minimal q. prime q /\ p < q) - &p) pow 2) <=
               C * x * log x pow 3

LEGENDRE_ALMOST_ALL =
  |- exists C.
       forall N.
           1 <= N
           ==> &(CARD
                {n | 1 <= n /\
                     n <= N /\
                     ~(exists p. prime p /\ n EXP 2 < p /\ p < (n + 1) EXP 2)}) <=
               C * log (&N) pow 3
```

The gaps between consecutive primes (`Extras/prime_gaps_squares.ml`). In the usual notation,
with p' for the least prime above p, there are constants C such that: for all real x >= 2 and
h > 0 the gaps p' - p >= h that begin at a prime p <= x add up to at most C x log(x)^2 / h (the
first of these three statements); for all real x >= 2 the squares (p' - p)^2 of the gaps that
begin at the primes p <= x add up to at most C x log(x)^3 (the second); and for every natural
number N >= 1 at most C log(N)^3 of the n with 1 <= n <= N have no prime between n^2 and
(n + 1)^2 (the third). The first says that long gaps are rare: the gaps p' - p >= h with p <= x
are at most C x log(x)^2 / h^2 in number. For h up to a multiple of log(x)^2 it says nothing:
all the gaps that begin at the primes p <= x add up to less than 2 x. The third is about the
conjecture of Legendre, that there is a prime between n^2 and (n + 1)^2 for every n >= 1. That
conjecture is not proved here, and it is not known: what is proved is that it holds for all n up
to N but at most C log(N)^3 of them, with no claim that this count of the exceptions is the best
that is known. The bound C sqrt(p) log(p) for a single gap (`CRAMER_CONSECUTIVE_PRIMES`, above)
says nothing between consecutive squares.

The three are consequences of Selberg's theorem on the intervals without a prime, the second
statement of this subsection (`SELBERG_PRIME_FREE_MEASURE`), and so of the Riemann hypothesis,
which is a theorem of this repository: they have no hypothesis, and their proofs use the Riemann
hypothesis through that statement alone. Selberg's own theorem on the gaps (A. Selberg, 1943),
which is not proved here, is for the sum of the (p' - p)^2 / p over the primes p <= x, which is
O(log(x)^3). What is proved here is the sum without the weight 1/p, which is a little weaker: as
p <= x, Selberg's bound gives it at once, and it gives the sum with the weight only as
O(log(x)^4). For the squares of the gaps under the Riemann hypothesis see also H. Cramer, "On
the order of magnitude of the difference between consecutive prime numbers", Acta Arithmetica 2
(1936), 23-46. The constants are only said to exist.

The proof cuts the primes into the blocks from X to 2 X. For the primes p of a block whose gap
is at least h the intervals (p, p' - h/2) follow one another, and for no x in one of them does
(x, x + h/2] contain a prime: so their lengths add up to at most the measure that Selberg's
theorem bounds (`PGS_BLOCK_GAPS`, a lemma here). The squares come from the first statement at
the lengths h = 2^j, and the count for Legendre's conjecture from the intervals (n^2, n^2 + n).
In the statements `minimal q. prime q /\ p < q` is the least prime above p: `minimal` is the
binder of HOL Light for the least natural number with a property, and there is a prime above
every p. The gap that begins at p is `&(minimal q. prime q /\ p < q) - &p`, a real number. The
sets of the sums are finite: the primes p <= x, and in the first statement those of them whose
gap is at least h. That there is no prime between n^2 and (n + 1)^2 is written as in
`PRIMES_BETWEEN_CUBES`, above; n = 0 is left out, as there is no prime between 0 and 1. At
N = 1, where log N = 0, the third statement says that there is a prime between 1 and 4.

### Extras: the series of Riesz and of Hardy and Littlewood

```
RIESZ_SERIES_BOUND =
  |- forall e.
       &0 < e
       ==> (exists C.
                forall x.
                    &1 <= x
                    ==> (exists r.
                             ((\k.
                                   -- &1 pow (k + 1) *
                                   x pow k /
                                   (&(FACT (k - 1)) *
                                    Re (riemann_zeta (Cx (&(2 * k)))))) real_sums
                              r)
                             (from 1) /\
                             abs r <= C * x rpow (&1 / &4 + e)))

HARDY_LITTLEWOOD_SERIES_BOUND =
  |- forall e.
       &0 < e
       ==> (exists C.
                forall x.
                    &1 <= x
                    ==> (exists r.
                             ((\k.
                                   --x pow k /
                                   (&(FACT k) *
                                    Re (riemann_zeta (Cx (&(2 * k + 1)))))) real_sums
                              r)
                             (from 1) /\
                             abs r <= C * x rpow (e - &1 / &4)))

RIESZ_SERIES_MOBIUS =
  |- forall x.
       real_summable (from 1)
       (\n. mobius n / &n pow 2 * exp (--(x / &n pow 2))) /\
       ((\k.
             -- &1 pow (k + 1) *
             x pow k / (&(FACT (k - 1)) * Re (riemann_zeta (Cx (&(2 * k)))))) real_sums
        x *
        real_infsum (from 1)
        (\n. mobius n / &n pow 2 * exp (--(x / &n pow 2))))
       (from 1)

HARDY_LITTLEWOOD_SERIES_MOBIUS =
  |- forall x.
       real_summable (from 1)
       (\n. mobius n / &n * (exp (--(x / &n pow 2)) - &1)) /\
       ((\k. --x pow k / (&(FACT k) * Re (riemann_zeta (Cx (&(2 * k + 1)))))) real_sums
        real_infsum (from 1)
        (\n. mobius n / &n * (exp (--(x / &n pow 2)) - &1)))
       (from 1)
```

The series of M. Riesz and of Hardy and Littlewood (`Extras/riesz_criterion.ml`,
`Extras/riesz_series.ml`). For a real number x let
F(x) = x/(0! zeta(2)) - x^2/(1! zeta(4)) + x^3/(2! zeta(6)) - ... be the series with the terms
(-1)^(k+1) x^k / ((k-1)! zeta(2k)), and
G(x) = -x/(1! zeta(3)) + x^2/(2! zeta(5)) - x^3/(3! zeta(7)) + ... the series with the terms
(-x)^k / (k! zeta(2k+1)), for k = 1, 2, ... Both converge for every x. The first two statements:
for every e > 0 there is a constant C such that |F(x)| <= C x^(1/4 + e)
and |G(x)| <= C x^(e - 1/4) for all x >= 1. F is the series of M. Riesz ("Sur l'hypothese de
Riemann", Acta Mathematica 40 (1916), 185-190), and G that of G. H. Hardy and J. E. Littlewood
("Contributions to the theory of the Riemann zeta-function and the theory of the distribution of
primes", Acta Mathematica 41, 119-196); see E. C. Titchmarsh, The theory of the Riemann
zeta-function, section 14.32.

The two bounds are consequences of the Riemann hypothesis, which is a theorem of this repository
(`RH_MAIN_RIEMANN_HYPOTHESIS`), so the statements have no hypothesis. It enters through the
bound for the Mertens function (`MERTENS_FUNCTION_BOUND_NUM`, `Extras/mertens_function.ml`) and
through the series of the mu(n) / n, whose sum is 0 (`MOBIUS_SERIES_AT_1_REAL`,
`Extras/mobius_series.ml`), and nowhere else. Each of the two bounds, for every e > 0, is in
fact equivalent to the Riemann hypothesis: these are the criteria of Riesz and of Hardy and
Littlewood. That direction, from a bound to the hypothesis, is not proved here.

The last two statements give the two series as sums over n with the Moebius function mu: for
every real x, F(x) is x times the sum of the (mu(n) / n^2) exp(-x / n^2) over n >= 1, and G(x)
is the sum of the (mu(n) / n) (exp(-x / n^2) - 1) over n >= 1. Each statement has the
convergence of the series over n, the convergence of the power series and the value of its sum.
These two identities use no hypothesis, and their file, `Extras/riesz_series.ml`, reads HOL
Light's library and `Extras/kfree_numbers.ml` alone, a file that reads HOL Light's library
alone. (The load of `Extras/check_riesz.ml` reads the proof of the Riemann hypothesis, for the
two bounds.) The terms of the power series are large for large x; the identities are the first
step of both criteria: they turn the power series into sums over n that can be estimated.

In the statements x, e, C and r are real numbers and k and n natural numbers; `&` embeds the
natural numbers in the real numbers, `FACT` is the factorial, and `k - 1` is the subtraction of
natural numbers. The series start at 1: `from 1` is the set of the natural numbers n >= 1.
`riemann_zeta` is the zeta function of HOL Light, a function on the complex plane; `Cx` embeds
the real numbers in the complex numbers and `Re` is the real part, so that
`Re (riemann_zeta (Cx (&(2 * k))))` is zeta(2k), a real number that is at least 1: no
denominator is 0. `(f real_sums r) (from 1)` says that the series f(1) + f(2) + ... of real
numbers converges and that its sum is r; `real_summable (from 1) f` says that it converges, and
`real_infsum (from 1) f` is then its sum. So each of the first two statements has the
convergence of the series and the bound for its sum in one. `mobius` is the Moebius function of
HOL Light with real values (`Library/multiplicative.ml`), and `x rpow y` is x^y for real x > 0.
The constant C depends on e only, and the statements give no value for it.

The numbers of Maslanka and the criterion of Baez-Duarte:

```
BAEZ_DUARTE_BOUND =
  |- forall e.
       &0 < e
       ==> (exists C.
                forall k.
                    1 <= k
                    ==> abs
                        (sum (0..k)
                        (\j.
                             -- &1 pow j *
                             &(binom (k,j)) /
                             Re (riemann_zeta (Cx (&(2 * j + 2)))))) <=
                        C * &k rpow (--(&3 / &4) + e))

BAEZ_DUARTE_MOBIUS =
  |- forall k.
       ((\n. mobius n / &n pow 2 * (&1 - inv (&n pow 2)) pow k) real_sums
        sum (0..k)
        (\j.
             -- &1 pow j *
             &(binom (k,j)) / Re (riemann_zeta (Cx (&(2 * j + 2))))))
       (from 1)
```

The numbers of Maslanka (`Extras/baez_duarte.ml`). For a natural number k let
c(k) = 1/zeta(2) - k/zeta(4) + (k (k - 1) / 2)/zeta(6) - ... be the sum of the
(-1)^j binom(k,j) / zeta(2j + 2) over j = 0, ..., k. The first of these two statements: for
every e > 0 there is a constant C such that |c(k)| <= C k^(-3/4 + e) for all k >= 1. The second:
for every k the number c(k) is the sum of the series of the (mu(n) / n^2) (1 - 1/n^2)^k over
n >= 1, with mu the Moebius function.

L. Baez-Duarte proved that the Riemann hypothesis is true if and only if c(k) = O(k^(-3/4 + e))
for every e > 0 ("A sequential Riesz-like criterion for the Riemann hypothesis", International
Journal of Mathematics and Mathematical Sciences 2005, 3527-3537); the c(k) are known as the
numbers of Maslanka, after K. Maslanka. It is the criterion of Riesz for a sequence in the place
of a function of a real variable: the kernel (1 - 1/n^2)^k stands in the place of exp(-x / n^2).
What is proved here is the direction from the hypothesis, which is a theorem of this repository,
to the bound; the other direction, from the bound to the Riemann hypothesis, is not proved here.
The hypothesis enters as for the series of Riesz, through the bound for the Mertens function.
The identity of the second statement holds for every k >= 0 and uses no hypothesis: its proof
cites theorems of HOL Light's library and `KFREE_MOBIUS_SERIES` of `Extras/kfree_numbers.ml`. In
the statements `binom (k,j)` is the binomial coefficient (`Library/binomial.ml` of HOL Light),
`sum (0..k) f` is f(0) + ... + f(k), and `Re (riemann_zeta (Cx (&(2 * j + 2))))` is
zeta(2j + 2), a real number that is at least 1. The constant C depends on e and is only said to
exist.

### Extras: the zeros of xi: partial fractions, Hadamard's product, Li's criterion

```
XI_PARTIAL_FRACTIONS =
  |- forall s.
       ~(riemann_xi s = Cx (&0))
       ==> ((\T.
                 vsum
                 {g | abs g <= T /\
                      riemann_zeta (Cx (&1 / &2) + ii * Cx g) = Cx (&0)}
                 (\g.
                      Cx
                      (&(minimal k.
                             ~(higher_complex_derivative k riemann_zeta
                               (Cx (&1 / &2) + ii * Cx g) =
                               Cx (&0)))) /
                      (s - (Cx (&1 / &2) + ii * Cx g)))) -->
            complex_derivative riemann_xi s / riemann_xi s)
           at_posinfinity

XI_HADAMARD_PRODUCT =
  |- forall s.
       ((\T.
             cproduct
             {g | abs g <= T /\
                  riemann_zeta (Cx (&1 / &2) + ii * Cx g) = Cx (&0)}
             (\g.
                  (Cx (&1) - s / (Cx (&1 / &2) + ii * Cx g)) pow
                  (minimal k.
                       ~(higher_complex_derivative k riemann_zeta
                         (Cx (&1 / &2) + ii * Cx g) =
                         Cx (&0))))) -->
        Cx (&2) * riemann_xi s)
       at_posinfinity

ZETA_ZEROS_INVERSE_SQUARES =
  |- ((\T.
         sum
         {g | abs g <= T /\ riemann_zeta (Cx (&1 / &2) + ii * Cx g) = Cx (&0)}
         (\g.
              &(minimal k.
                    ~(higher_complex_derivative k riemann_zeta
                      (Cx (&1 / &2) + ii * Cx g) =
                      Cx (&0))) /
              norm (Cx (&1 / &2) + ii * Cx g) pow 2)) --->
    &2 + euler_mascheroni - log (&4 * pi))
   at_posinfinity

LI_NUMBERS_ZEROS =
  |- forall n.
       1 <= n
       ==> ((\T.
                 vsum
                 {g | abs g <= T /\
                      riemann_zeta (Cx (&1 / &2) + ii * Cx g) = Cx (&0)}
                 (\g.
                      Cx
                      (&(minimal k.
                             ~(higher_complex_derivative k riemann_zeta
                               (Cx (&1 / &2) + ii * Cx g) =
                               Cx (&0)))) *
                      (Cx (&1) -
                       (Cx (&1) - inv (Cx (&1 / &2) + ii * Cx g)) pow n))) -->
            higher_complex_derivative n
            (\s. s pow (n - 1) * clog (riemann_xi s))
            (Cx (&1)) /
            Cx (&(FACT (n - 1))))
           at_posinfinity

LI_CRITERION =
  |- forall n.
       1 <= n
       ==> &0 <=
           Re
           (higher_complex_derivative n
            (\s. s pow (n - 1) * clog (riemann_xi s))
           (Cx (&1)))
```

The partial fractions of xi'/xi (`Extras/xi_partial_fractions.ml`, on
`Extras/xi_local_formula.ml`). xi is Riemann's entire function
xi(s) = (1/2) s (s - 1) pi^(-s/2) Gamma(s/2) zeta(s), `riemann_xi` of HOL Light's library, with
xi(1 - s) = xi(s) and xi(0) = xi(1) = 1/2. Its zeros are the zeros of zeta in the critical
strip, which by the Riemann hypothesis are the points rho = 1/2 + i g for the ordinates g, the
real numbers with zeta(1/2 + i g) = 0; m(g) is the order of the zero. The first statement: for
every s that is no zero of xi, the sums of the m(g) / (s - rho) over the ordinates g
with |g| <= T tend to xi'(s) / xi(s) as T tends to infinity. The sums are cut at the height T on
both sides of the real axis, and that matters: the terms of g and of -g together are
m(g) (2 s - 1) / ((s - 1/2)^2 + g^2), and it is in this sense that the sum over all the zeros
converges. It does not converge absolutely, as the series of the m(g) / |rho| diverges.

Hadamard's product (`Extras/xi_hadamard_product.ml`). The second statement: for every complex
number s the products of the (1 - s/rho)^m(g) over the ordinates g with |g| <= T tend to 2 xi(s)
as T tends to infinity. As xi(0) = 1/2, this is xi(s) = xi(0) times the product of the 1 - s/rho
over the zeros, in the sense of that limit. Here too the symmetric cut matters: it takes the
zeros 1/2 + i g and 1/2 - i g together, and the product of these factors alone does not converge
absolutely. In the books the product is over all the zeros of the critical strip, with factors
exp(s/rho) that make it converge absolutely.

The sum of the inverse squares (`Extras/zeta_zeros_inverse_squares.ml`, with
`Extras/zeta_at_zero.ml`). The third statement: the sums of the m(g) / |rho|^2 over the
ordinates g with |g| <= T tend to 2 + gamma - log(4 pi) as T tends to infinity, with Euler's
constant gamma: this is the sum of 1 / |rho|^2 over all the zeros, each taken as often as its
order says. Its terms are positive, so that here the limit is the sum in any order. It is the
first statement at s = 1, with the value xi'(1) / xi(1) = 1 + gamma/2 - log(4 pi)/2
(`XI_LOGDERIV_AT_1` of `Extras/zeta_at_zero.ml`, a lemma here), which rests on the value of the
derivative of log Gamma at 1/2 (`DIGAMMA_HALF`, `Extras/digamma_values.ml`); the two files are
proved from HOL Light's library alone. No numerical value of the sum is proved.

Li's criterion (`Extras/li_criterion.ml`). For n = 1, 2, ... the n-th number of Li is lambda_n,
1 / (n - 1)! times the n-th derivative of s^(n-1) log xi(s) at s = 1. The fourth statement: for
n >= 1 the sums of the m(g) (1 - (1 - 1/rho)^n) over the ordinates g with |g| <= T tend to
lambda_n as T tends to infinity; here too the symmetric cut matters. The fifth: lambda_n >= 0
for every n >= 1. It is stated for the derivative itself, which is (n - 1)! lambda_n, and for
its real part: the number is real, but the statements do not say so. Li's criterion is an
equivalence: the Riemann hypothesis is true if and only if lambda_n >= 0 for every n >= 1
(X.-J. Li, "The positivity of a sequence of numbers and the Riemann hypothesis", Journal of
Number Theory 65 (1997), 325-333). Here the direction from the hypothesis is proved. The
converse, which is what makes the statement a criterion, is not proved: the hypothesis is a
theorem here, so that the converse could not be stated as a theorem with content. The condition
n >= 1 is needed: for n = 0 the function is log xi(s), with the value log(1/2) < 0 at 1, and the
sums are 0.

The partial fractions and the product are classical, and in the books they have no hypothesis
and are about the zeros of the critical strip: the product is that of J. Hadamard (1893), and
for the partial fractions of the logarithmic derivative see the paper of H. von Mangoldt of 1895
that is named with the explicit formula, below. For Li's numbers see also J. B. Keiper, "Power
series expansions of Riemann's xi function", Mathematics of Computation 58 (1992), and
E. Bombieri and J. C. Lagarias, "Complements to Li's criterion for the Riemann hypothesis",
Journal of Number Theory 77 (1999), 274-287. What is proved here is the form of these formulas
for the zeros on the critical line, which by the Riemann hypothesis, a theorem of this
repository, are all the zeros: so the five statements have no hypothesis. The heads of the files
say where the hypothesis enters: in the local formula (`XI_LOCAL_REMAINDER`,
`Extras/xi_local_formula.ml`), where the zeros of xi in the closed disc of radius
sqrt(T^2 + 1/4) about the point 1 are the points 1/2 + i g with |g| <= T, so that the discs
about 1 cut the zeros at a height, the same on both sides of the real axis; in the product, in
the form that the two open half-planes beside the critical line contain no zero of xi
(`RH_XI_ZEROS`, `Extras/riemann_hypothesis_forms.ml`); in the sum of the inverse squares, where
1 - rho is the conjugate of rho; and in the sign of Li's numbers, where |1 - 1/rho| = 1 for rho
on the line. Not proved here: the converse of Li's criterion; the theorem of Bombieri and
Lagarias; the size of lambda_n as n grows; that lambda_n > 0; the formulas for the zeros of the
strip without the hypothesis, and the product with the factors exp(s/rho); and anything for
L-functions.

In the statements `riemann_xi` is the function xi of HOL Light
(`Multivariate/zeta_functional_equation.ml`) and `riemann_zeta` its zeta function, which occurs
at the points of the critical line only. The set of the ordinates g with |g| <= T is finite
(`CM_ORDINATES_FINITE`); `vsum` and `sum` are sums over it and `cproduct` is the product of
complex numbers over a finite set. `(f --> l) at_posinfinity` says that f(T) tends to l as the
real number T tends to infinity, and `--->` is the same for a real function. The order m(g) is
written out with `minimal` and `higher_complex_derivative`. `clog` is the principal logarithm:
as xi(1) = 1/2, the function `clog(riemann_xi s)` of s is holomorphic on a disc about 1, and
lambda_n does not depend on the branch of the logarithm. `s pow (n - 1)` has the subtraction of
natural numbers, `FACT(n - 1)` is (n - 1)!, and `euler_mascheroni` is Euler's constant
(`Multivariate/gamma.ml`). The file of Hadamard's product defines one constant,
`xi_hadamard_partial`, the product over the ordinates up to a height; it is in no printed
statement.

Values of xi and zeta:

```
ZETA_ZEROS_INVERSE_SUM =
  |- ((\T.
         vsum
         {g | abs g <= T /\ riemann_zeta (Cx (&1 / &2) + ii * Cx g) = Cx (&0)}
         (\g.
              Cx
              (&(minimal k.
                     ~(higher_complex_derivative k riemann_zeta
                       (Cx (&1 / &2) + ii * Cx g) =
                       Cx (&0)))) /
              (Cx (&1 / &2) + ii * Cx g))) -->
    Cx (&1 + euler_mascheroni / &2 - log (&4 * pi) / &2))
   at_posinfinity

LI_NUMBER_ONE =
  |- higher_complex_derivative 1 (\s. s pow (1 - 1) * clog (riemann_xi s))
   (Cx (&1)) =
   Cx (&1 + euler_mascheroni / &2 - log (&4 * pi) / &2)

ZETA_NO_ZERO_LOW =
  |- forall s.
       &0 < Re s /\ Re s < &1 /\ abs (Im s) <= &6
       ==> ~(riemann_zeta s = Cx (&0))

ZETA_DERIV_0 =
  |- complex_derivative riemann_zeta (Cx (&0)) = --Cx (log (&2 * pi) / &2)
```

The sum of the 1/rho and the first of Li's numbers (`Extras/zeta_zeros_inverse_squares.ml`,
`Extras/li_criterion.ml`). The first of these four statements: the sums of the m(g) / rho over
the ordinates g with |g| <= T tend to 1 + gamma/2 - log(4 pi)/2 as T tends to infinity, half the
number of the third statement above. This is the sum of the 1/rho over the zeros in the order in
which rho and its conjugate are taken together: the symmetric cut matters, as the series of the
m(g) / |rho| diverges. It is the partial fractions (`XI_PARTIAL_FRACTIONS`) at s = 0, where
xi'/xi has the negative of its value at 1. The second: the same number is lambda_1, the first of
Li's numbers, which is xi'(1) / xi(1); it is stated in the form of the fourth statement above
for n = 1, with the first derivative of `s pow (1 - 1) * clog (riemann_xi s)` at 1. The head of
the file gives the decimal value 0.0230957... of the number as a remark: no numerical value is
proved.

No zero up to the height 6 (`Extras/zeta_zeros_inverse_squares.ml`). The third: the zeta
function has no zero s with 0 < Re s < 1 and |Im s| <= 6. This is only what the sum of the
1 / |rho|^2 gives: a zero 1/2 + i g comes with its conjugate, so that 2 / (1/4 + g^2) is at most
2 + gamma - log(4 pi), and that number is less than 2 / (1/4 + 36) (`ZIS_LOG_4PI`:
43/17 <= log(4 pi), from the rational bounds for e, pi and gamma of HOL Light). The first zero
of zeta is near 1/2 + 14.13 i: that is not proved here, and no value of zeta is computed.

The derivative of zeta at 0 (`Extras/zeta_at_zero.ml`). The fourth: zeta'(0) = -log(2 pi) / 2.
This statement needs no hypothesis and uses none: its file reads HOL Light's library and the two
files `Extras/von_koch_disc.ml` and `Extras/digamma_values.ml`, which themselves read that
library alone, and so none of the proofs of this repository. The value zeta(0) = -1/2 is in HOL
Light's library (`RIEMANN_ZETA_0`). The file has the values of xi'/xi at 1 and at 0 as well,
1 + gamma/2 - log(4 pi)/2 and its negative (`XI_LOGDERIV_AT_1`, `XI_LOGDERIV_AT_0`; lemmas
here), so that these values, and with them the value of lambda_1, do not depend on the
hypothesis either. The first and the third of the four statements do depend on it: they are
consequences of the Riemann hypothesis, which is a theorem of this repository, and so none of
the four has a hypothesis. These are classical values: see H. Davenport, Multiplicative number
theory, where xi'(0) / xi(0) is the constant B of Hadamard's product with the factors
exp(s/rho). Not proved here: the height of the first zero, or a bound for it beyond 6; the
values of lambda_n for n >= 2; the derivative of zeta at the negative integers; and the higher
derivatives of zeta and of xi at 0 and at 1.

In these statements `complex_derivative f z` is the derivative of f at z, as above, `Re` and
`Im` are the real and the imaginary part of a complex number, and `log` is the natural logarithm
of a positive real number; `higher_complex_derivative 1` is the first derivative, and
`s pow (1 - 1)` is 1.

### Extras: the squarefree numbers

```
SQUAREFREE_COUNT =
  |- forall e.
       &0 < e
       ==> (exists C.
                forall x.
                    &1 <= x
                    ==> abs
                        (&(CARD {n | squarefree n /\ &n <= x}) -
                         &6 / pi pow 2 * x) <=
                        C * x rpow (&2 / &5 + e))

KFREE_COUNT =
  |- forall k e.
       2 <= k /\ &0 < e
       ==> (exists C.
                forall x.
                    &1 <= x
                    ==> abs
                        (&(CARD
                          {n | 1 <= n /\
                               &n <= x /\
                               (forall m. m EXP k divides n ==> m = 1)}) -
                         x / Re (riemann_zeta (Cx (&k)))) <=
                        C * x rpow (&2 / (&2 * &k + &1) + e))

SQUAREFREE_COUNT_ELEMENTARY =
  |- forall x.
       &1 <= x
       ==> abs (&(CARD {n | squarefree n /\ &n <= x}) - &6 / pi pow 2 * x) <=
           &3 * sqrt x

KFREE_COUNT_ELEMENTARY =
  |- forall k.
       2 <= k
       ==> (forall x.
                &1 <= x
                ==> abs
                    (&(CARD
                      {n | 1 <= n /\
                           &n <= x /\
                           (forall m. m EXP k divides n ==> m = 1)}) -
                     x / Re (riemann_zeta (Cx (&k)))) <=
                    &3 * x rpow inv (&k))

SQUAREFREE_DENSITY =
  |- ((\N. &(CARD {n | squarefree n /\ n <= N}) / &N) ---> &6 / pi pow 2)
   sequentially
```

The squarefree numbers and the k-free numbers (`Extras/squarefree_count.ml`,
`Extras/kfree_numbers.ml`). A natural number n >= 1 is squarefree if no square m^2 with m > 1
divides it, and k-free if no k-th power m^k with m > 1 does. Let Q_k(x) be the number of the
k-free numbers n <= x, so that Q_2(x) is the number of the squarefree numbers up to x. The first
two statements: for every e > 0 there is a constant C
with |Q_2(x) - 6 x / pi^2| <= C x^(2/5 + e) for all real x >= 1, and for every k >= 2 and every
e > 0 there is a constant C with |Q_k(x) - x / zeta(k)| <= C x^(2/(2k+1) + e) for all real
x >= 1; zeta(2) = pi^2 / 6.

These two statements are consequences of the Riemann hypothesis, which is a theorem of this
repository, so they have no hypothesis: the exponents 2/5 and 2/(2k+1) come from the bound
O(x^(1/2 + e)) for the Mertens function (`MERTENS_FUNCTION_BOUND`, `MERTENS_FUNCTION_BOUND_NUM`,
`Extras/mertens_function.ml`). The count of the squarefree numbers with the exponent 2/5 under
the hypothesis is A. Axer's (1911). Smaller exponents than 2/5 are known under the hypothesis;
they are not proved here.

The other three statements use no hypothesis, and they are proved from HOL Light's library
alone: their file, `Extras/kfree_numbers.ml`, reads no other file of this repository. They are
the count with a larger error: |Q_k(x) - x / zeta(k)| <= 3 x^(1/k) for k >= 2 and real x >= 1,
and |Q_2(x) - 6 x / pi^2| <= 3 sqrt(x) for real x >= 1; and the density of the squarefree
numbers: Q_2(N) / N tends to 6 / pi^2 = 0.6079... as N tends to infinity. The head of the file
says that the constant 3 is not the best one. (The load of `Extras/check_squarefree.ml` reads
the proof of the Riemann hypothesis, for the first two statements.)

In the statements `squarefree n` is the predicate of HOL Light (`Library/pocklington.ml`): m^2
divides n for m = 1 only, so that 0 is not squarefree and 1 is. The k-free numbers are written
out in the same way, `forall m. m EXP k divides n ==> m = 1`, with 1 <= n beside it, as every
m^k divides 0. `CARD s` is the number of the elements of the set s; the sets here are finite.
`&` embeds the natural numbers in the real numbers, and x is a real number. For a natural number
k >= 2, `Re (riemann_zeta (Cx (&k)))` is the real number zeta(k) = 1 + 1/2^k + 1/3^k + ...
`x rpow y` is the power with a real exponent, so that `x rpow inv (&k)` is the k-th root of x.
`(f ---> l) sequentially` says that the sequence f of real numbers tends to l; the term of the
sequence at N = 0 is 0 / 0, which is 0 in HOL Light. The constants C depend on e, and on k and
e, only; the statements give no value for them.

### Extras: the Riemann-von Mangoldt formula, the zeros in short intervals, and the n-th zero

```
RIEMANN_VON_MANGOLDT =
  |- exists C.
       forall T.
           &2 <= T
           ==> abs
               (sum
                {z | riemann_zeta z = Cx (&0) /\
                     &0 < Re z /\
                     Re z < &1 /\
                     &0 < Im z /\
                     Im z <= T}
                (\z.
                     &(minimal k.
                           ~(higher_complex_derivative k riemann_zeta z =
                             Cx (&0)))) -
                (T / (&2 * pi) * log (T / (&2 * pi)) - T / (&2 * pi))) <=
               C * log T

RIEMANN_VON_MANGOLDT_LINE =
  |- exists C.
       forall T.
           &2 <= T
           ==> abs
               (sum
                {t | &0 < t /\
                     t <= T /\
                     riemann_zeta (Cx (&1 / &2) + ii * Cx t) = Cx (&0)}
                (\t.
                     &(minimal k.
                           ~(higher_complex_derivative k riemann_zeta
                             (Cx (&1 / &2) + ii * Cx t) =
                             Cx (&0)))) -
                (T / (&2 * pi) * log (T / (&2 * pi)) - T / (&2 * pi))) <=
               C * log T
```

The Riemann-von Mangoldt formula (`Extras/zero_counting.ml`). For T >= 2 let N(T) be the number
of the zeros rho of the zeta function with 0 < Re rho < 1 and 0 < Im rho <= T, a zero of order m
counted m times. Then N(T) = (T / 2 pi) log(T / 2 pi) - T / 2 pi + O(log T). The second
statement is the same for the zeros on the critical line: it counts the t in (0,T] such that
1/2 + i t is a zero, each with the order of its zero. By the Riemann hypothesis these are all
the zeros of the first statement, and the two sums are equal. B. Riemann stated the formula in
1859, and H. von Mangoldt proved it ("Zur Verteilung der Nullstellen der Riemannschen Funktion
xi(t)", Mathematische Annalen 60, 1905).

The statements have no hypothesis, and the classical proofs need none. The proof here uses the
Riemann hypothesis, which is a theorem of this repository (`RH_MAIN_RIEMANN_HYPOTHESIS`): the
zeros are counted by a contour integral over a rectangle whose left side lies on the line
Re s = 9/20, to the left of all the zeros. The books have two more terms,
N(T) = (T / 2 pi) log(T / 2 pi) - T / 2 pi + 7/8 + S(T) + O(1/T) with S(T) = O(log T); the
statements here have the remainder O(log T). The remainder O(log T / log log T), which the
Riemann hypothesis gives, is in the next subsection (`RIEMANN_VON_MANGOLDT_LITTLEWOOD`). They
give no value for C.

In the statements the order of a zero is written out, since it is not known whether the zeros
are simple: `minimal k. P k` is the least natural number k with P k, and
`higher_complex_derivative k f z` (`Multivariate/canal.ml` of HOL Light) is the k-th derivative
of f at z, so the summand at z is the least k such that the k-th derivative of zeta at z is not
0, which at a zero is its order. `riemann_zeta` is the zeta function of HOL Light on the whole
plane. The set of the first statement is finite, and the map from t to 1/2 + i t takes the set
of the second one-to-one onto it, so the sums are sums over the zeros. No constant is defined
for the statements.

The file proves the formula first for a general function, and the two statements are a case of
that theorem (`RVM_COUNT_GENERAL`; it is not printed). It is for a function f that a functional
equation ties to a second function g. Let f and g be entire, at most K (|s| + 1)^m in absolute
value in the half-plane Re s >= 1/10, with a constant K >= 1 and an exponent m, and at least 1/4
on the line Re s = 2, let their zeros in the half-plane Re s > 0 lie on the line Re s = 1/2, and
let their logarithmic derivatives be given by Dirichlet series for Re s > 1: e/(s - 1) - g'/g(s)
is the sum of the a(n) n^(-s), with a real number e, |e| <= 1, and numbers a(n) that are at most
Lambda(n) in absolute value, where Lambda is the von Mangoldt function, and the same for f. Let
exp(A(s)) f(s) = w exp(A(1 - s)) g(1 - s) for 0 < Re s < 1, where w is a complex number other
than 0 and A is holomorphic in the half-plane Re s > 0,
with |Im A(x + i t) - ((t/2) log(Q |t| / 2 pi) - t/2)| <= B for x = 9/20 and for x = 11/20 and
all real t with |t| >= 2, for a number Q >= 1. Then for every T >= 2 the number of the zeros z
of f with Re z > 0 and |Im z| <= T, a zero of order k counted k times, is
(T / pi) log(Q T / 2 pi) - T / pi + O(log K + (m + 1) log T + log Q + B + 1), and the constant
of the O is absolute. The zeta function is the case f = g = Z, where Z(s) = (s - 1) zeta(s) is
entire: with m = 2, K = 12, w = 1, Q = 1 and exp(A(s)) = (s/2) pi^(-s/2) Gamma(s/2). The zeros
of Z come in conjugate pairs, which halves the count and the main term. The general theorem
claims no such symmetry and counts the zeros on both sides of the real axis. In it the place of
the zeros is a hypothesis on f and on g; for Z it is the Riemann hypothesis.

The zeros of zeta in short intervals, and the n-th zero:

```
ZETA_ZEROS_UNIT_INTERVAL =
  |- exists C.
       forall T.
           &2 <= T
           ==> sum
               {t | T < t /\
                    t <= T + &1 /\
                    riemann_zeta (Cx (&1 / &2) + ii * Cx t) = Cx (&0)}
               (\t.
                    &(minimal k.
                          ~(higher_complex_derivative k riemann_zeta
                            (Cx (&1 / &2) + ii * Cx t) =
                            Cx (&0)))) <=
               C * log T

ZETA_ZERO_GAP_BOUNDED =
  |- exists C.
       forall T.
           C <= T
           ==> (exists t.
                    T < t /\
                    t <= T + C /\
                    riemann_zeta (Cx (&1 / &2) + ii * Cx t) = Cx (&0))

ZETA_ZERO_ORDINATE_EXISTS =
  |- forall n.
       1 <= n
       ==> (existsunique g.
                &n <=
                sum
                {t | &0 < t /\
                     t <= g /\
                     riemann_zeta (Cx (&1 / &2) + ii * Cx t) = Cx (&0)}
                (\t.
                     &(minimal k.
                           ~(higher_complex_derivative k riemann_zeta
                             (Cx (&1 / &2) + ii * Cx t) =
                             Cx (&0)))) /\
                (forall u.
                     u < g
                     ==> sum
                         {t | &0 < t /\
                              t <= u /\
                              riemann_zeta (Cx (&1 / &2) + ii * Cx t) =
                              Cx (&0)}
                         (\t.
                              &(minimal k.
                                    ~(higher_complex_derivative k
                                      riemann_zeta
                                      (Cx (&1 / &2) + ii * Cx t) =
                                      Cx (&0)))) <
                         &n))

ZETA_ZERO_ORDINATE_ASYMPTOTIC =
  |- forall e.
       &0 < e
       ==> (exists N.
                forall n g.
                    N <= n /\
                    &n <=
                    sum
                    {t | &0 < t /\
                         t <= g /\
                         riemann_zeta (Cx (&1 / &2) + ii * Cx t) = Cx (&0)}
                    (\t.
                         &(minimal k.
                               ~(higher_complex_derivative k riemann_zeta
                                 (Cx (&1 / &2) + ii * Cx t) =
                                 Cx (&0)))) /\
                    (forall u.
                         u < g
                         ==> sum
                             {t | &0 < t /\
                                  t <= u /\
                                  riemann_zeta (Cx (&1 / &2) + ii * Cx t) =
                                  Cx (&0)}
                             (\t.
                                  &(minimal k.
                                        ~(higher_complex_derivative k
                                          riemann_zeta
                                          (Cx (&1 / &2) + ii * Cx t) =
                                          Cx (&0)))) <
                             &n)
                    ==> abs (g * log (&n) / (&2 * pi * &n) - &1) <= e)

ZETA_ZERO_COUNT_LIMIT =
  |- ((\T.
         sum
         {t | &0 < t /\
              t <= T /\
              riemann_zeta (Cx (&1 / &2) + ii * Cx t) = Cx (&0)}
         (\t.
              &(minimal k.
                    ~(higher_complex_derivative k riemann_zeta
                      (Cx (&1 / &2) + ii * Cx t) =
                      Cx (&0)))) /
         (T * log T)) --->
    inv (&2 * pi))
   at_posinfinity
```

Corollaries of the formula for the zeros on the critical line (`Extras/zero_ordinates.ml`). Let
N(T) be the count of `RIEMANN_VON_MANGOLDT_LINE`, above: the number of the real t with
0 < t <= T such that 1/2 + i t is a zero of zeta, a zero of order m counted m times; such t are
called ordinates here. The first statement: N(T + 1) - N(T) <= C log T for T >= 2, so that the
zeros with an ordinate between T and T + 1, with their orders, are O(log T). The second: there
is a constant C such that every interval (T, T + C] with T >= C contains an ordinate; one
constant serves as the threshold and as the length. The third: for every n >= 1 there is exactly
one real number g with N(g) >= n and N(u) < n for all u < g. This g is the n-th positive
ordinate, when the positive ordinates are listed in increasing order, each as often as the order
of its zero says: N is a step function that does not decrease, is continuous from the right, and
jumps at each ordinate by the order of the zero. The fourth: g log n / (2 pi n) tends to 1 as n
tends to infinity, for these g; that is, the n-th ordinate is (2 pi n / log n) (1 + o(1)). The
fifth: N(T) / (T log T) tends to 1 / (2 pi) as T tends to infinity.

The statements have no hypothesis. As they are stated, for the zeros on the critical line, they
use the Riemann hypothesis: they are derived from `RIEMANN_VON_MANGOLDT_LINE`, whose proof here
uses it. The classical theorems, which need no hypothesis, are the same statements for the
ordinates of all the zeros in the critical strip. That the gaps between consecutive ordinates
tend to 0 needs more than a remainder O(log T) in the formula: with the remainder
O(log T / log log T) it is `ZETA_ZERO_GAP_LITTLEWOOD` of the next subsection. The statements
give no values for C and N.

No enumeration of the zeros and no constant is defined for the statements: the fourth speaks of
all n and g with N(g) >= n and N(u) < n for all u < g, and the third says that for every n >= 1
there is exactly one such g (`existsunique g`). The count is written out as in the statements
above, a sum over the ordinates of the orders of the zeros; the sets are finite
(`ZETA_ZERO_ORDINATES_FINITE`). `log` is the natural logarithm, and `(f ---> l) at_posinfinity`
says that f(T) tends to l as the real number T tends to infinity.

### Extras: the zeros counted with Littlewood's remainder, and their gaps

```
RIEMANN_VON_MANGOLDT_LITTLEWOOD =
  |- exists C.
       forall T.
           &3 <= T
           ==> abs
               (sum
                {z | riemann_zeta z = Cx (&0) /\
                     &0 < Re z /\
                     Re z < &1 /\
                     &0 < Im z /\
                     Im z <= T}
                (\z.
                     &(minimal k.
                           ~(higher_complex_derivative k riemann_zeta z =
                             Cx (&0)))) -
                (T / (&2 * pi) * log (T / (&2 * pi)) - T / (&2 * pi))) <=
               C * log T / log (log T)

RIEMANN_VON_MANGOLDT_LITTLEWOOD_LINE =
  |- exists C.
       forall T.
           &3 <= T
           ==> abs
               (sum
                {t | &0 < t /\
                     t <= T /\
                     riemann_zeta (Cx (&1 / &2) + ii * Cx t) = Cx (&0)}
                (\t.
                     &(minimal k.
                           ~(higher_complex_derivative k riemann_zeta
                             (Cx (&1 / &2) + ii * Cx t) =
                             Cx (&0)))) -
                (T / (&2 * pi) * log (T / (&2 * pi)) - T / (&2 * pi))) <=
               C * log T / log (log T)

ZETA_ZEROS_SHORT_INTERVAL =
  |- exists C.
       forall T h.
           &3 <= T /\ &0 <= h /\ h <= &1
           ==> abs
               (sum
                {t | T < t /\
                     t <= T + h /\
                     riemann_zeta (Cx (&1 / &2) + ii * Cx t) = Cx (&0)}
                (\t.
                     &(minimal k.
                           ~(higher_complex_derivative k riemann_zeta
                             (Cx (&1 / &2) + ii * Cx t) =
                             Cx (&0)))) -
                h / (&2 * pi) * log T) <=
               C * log T / log (log T)

ZETA_ZERO_GAP_LITTLEWOOD =
  |- exists C.
       &3 <= C /\
       (forall T.
            C <= T
            ==> (exists t.
                     T < t /\
                     t <= T + C / log (log T) /\
                     riemann_zeta (Cx (&1 / &2) + ii * Cx t) = Cx (&0)))

ZETA_ZERO_ORDER_LITTLEWOOD =
  |- exists C.
       forall t.
           &3 <= t
           ==> &(minimal k.
                     ~(higher_complex_derivative k riemann_zeta
                       (Cx (&1 / &2) + ii * Cx t) =
                       Cx (&0))) <=
               C * log t / log (log t)
```

The Riemann-von Mangoldt formula with Littlewood's remainder
(`Extras/zero_counting_littlewood.ml`). As in the subsection above, let N(T) be the number of
the zeros rho of the zeta function with 0 < Re rho < 1 and 0 < Im rho <= T, a zero of order m
counted m times. Then for T >= 3,
N(T) = (T / 2 pi) log(T / 2 pi) - T / 2 pi + O(log T / log log T). The second statement is the
same for the zeros 1/2 + i t on the critical line with 0 < t <= T. `RIEMANN_VON_MANGOLDT` and
`RIEMANN_VON_MANGOLDT_LINE` of the subsection above have the remainder O(log T), which the
classical proofs give without a hypothesis; the two statements here sharpen them by the factor
log log T. In the usual notation, in which
N(T) = (T / 2 pi) log(T / 2 pi) - T / 2 pi + 7/8 + S(T) + O(1/T), this is the bound
S(T) = O(log T / log log T). The function S(T) does not occur in the statements: they bound the
remainder of the count. The bound is a theorem of J. E. Littlewood of 1924 under the Riemann
hypothesis (the paper named in the subsection of his bounds near the critical line, above;
Titchmarsh, chapter XIV). The Riemann hypothesis is a theorem of this repository, so the
statements have no hypothesis. The constant C is only said to exist. The mean S_1(T) of S(T) is
not treated. The count with this remainder for Dirichlet L-functions is
`GRH_LFUNCTION_ZERO_COUNT_LITTLEWOOD`, below. The condition
T >= 3 makes log log T positive.

The file proves the formula first for a general function (`RVM_COUNT_LITTLEWOOD_GENERAL`; it is
not printed). Its hypotheses are those of `RVM_COUNT_GENERAL`, above, but for one: the condition
on the imaginary part of A is asked on all the vertical lines Re s = x with 9/20 <= x <= 11/20,
not on the first and the last of them only. Then for every T >= 2 the number of the zeros z of f
with Re z > 0 and |Im z| <= T, a zero of order k counted k times, is
(T / pi) log(Q T / 2 pi) - T / pi + O((l + log Q) / log(l + 2) + B + 1), where
l = (m + 1) log(K T), and the constant of the O is absolute. The zeta function is the case
f = g = Z, as there. In the general theorem the place of the zeros is a hypothesis on f and on
g; for Z it is the Riemann hypothesis.

The zeros in short intervals, the gaps, and the order of a zero (`Extras/zero_gaps.ml`). As
above, the real numbers t with zeta(1/2 + i t) = 0 are called ordinates. The third statement:
for T >= 3 and 0 <= h <= 1 the number of the zeros with an ordinate in (T, T + h], a zero of
order m counted m times, differs from (h / 2 pi) log T by at most C log T / log log T. The
fourth: there is a constant C >= 3 such that every interval (T, T + C / log log T] with T >= C
contains an ordinate; one constant serves as the threshold and in the length. So the gaps
between consecutive ordinates tend to 0: after an ordinate g >= C the next ordinate is at most
g + C / log log g. This sharpens `ZETA_ZERO_GAP_BOUNDED` of the subsection above, which has
intervals of a fixed length C. The fifth: the order of zeta at 1/2 + i t is at most
C log t / log log t for t >= 3, which bounds the order of every zero 1/2 + i t with t >= 3.

The three statements are classical consequences of the formula with Littlewood's remainder
(Titchmarsh, chapter XIV; Montgomery and Vaughan, chapter 13). They have no hypothesis. They are
about the zeros on the critical line, which by the Riemann hypothesis are all the zeros of zeta
in the critical strip, and they use the hypothesis: they are derived from
`RIEMANN_VON_MANGOLDT_LITTLEWOOD_LINE`. Without the hypothesis Littlewood proved that the gaps
tend to 0, with log log log T in the place of log log T; that theorem is not proved here. The
three statements for the zeros of Dirichlet L-functions are `GRH_LFUNCTION_ZEROS_SHORT_INTERVAL`,
`GRH_LFUNCTION_ZERO_GAP_LITTLEWOOD` and `GRH_LFUNCTION_ZERO_ORDER_LITTLEWOOD`, below. The constants
are only said to exist.

The statements are written as those of the subsection above: in the first three the summand at a
zero is its order, by `minimal` and the derivatives, and the sets are finite
(`ZETA_ZERO_ORDINATES_FINITE`), so that the sums are sums over the zeros and over the ordinates.
In the fifth statement the order is written out in the same way; where zeta(1/2 + i t) is not 0
it is 0. `log` is the natural logarithm; in the fourth statement the conjunct `&3 <= C` says
that log log T is positive for all T >= C. No constant is defined for the statements.

### Extras: Landau's formula for the zeros of the zeta function

```
LANDAU_FORMULA =
  |- forall x.
       &1 < x
       ==> (exists C.
                forall T.
                    &2 <= T
                    ==> norm
                        (vsum
                         {t | &0 < t /\
                              t <= T /\
                              riemann_zeta (Cx (&1 / &2) + ii * Cx t) =
                              Cx (&0)}
                         (\t.
                              Cx
                              (&(minimal k.
                                     ~(higher_complex_derivative k
                                       riemann_zeta
                                       (Cx (&1 / &2) + ii * Cx t) =
                                       Cx (&0)))) *
                              Cx x cpow (Cx (&1 / &2) + ii * Cx t)) +
                         Cx (T / (&2 * pi) * sum {n | &n = x} mangoldt)) <=
                        C * log T)

LANDAU_FORMULA_ORDINATES =
  |- forall x.
       &1 < x
       ==> (exists C.
                forall T.
                    &2 <= T
                    ==> norm
                        (vsum
                         {t | &0 < t /\
                              t <= T /\
                              riemann_zeta (Cx (&1 / &2) + ii * Cx t) =
                              Cx (&0)}
                         (\t.
                              Cx
                              (&(minimal k.
                                     ~(higher_complex_derivative k
                                       riemann_zeta
                                       (Cx (&1 / &2) + ii * Cx t) =
                                       Cx (&0)))) *
                              cexp (ii * Cx (t * log x))) +
                         Cx
                         (T / (&2 * pi) * sum {n | &n = x} mangoldt / sqrt x)) <=
                        C * log T)

LANDAU_FORMULA_COS =
  |- forall x.
       &1 < x
       ==> (exists C.
                forall T.
                    &2 <= T
                    ==> abs
                        (sum
                         {t | &0 < t /\
                              t <= T /\
                              riemann_zeta (Cx (&1 / &2) + ii * Cx t) =
                              Cx (&0)}
                         (\t.
                              &(minimal k.
                                    ~(higher_complex_derivative k
                                      riemann_zeta
                                      (Cx (&1 / &2) + ii * Cx t) =
                                      Cx (&0))) *
                              cos (t * log x)) +
                         T / (&2 * pi) * sum {n | &n = x} mangoldt / sqrt x) <=
                        C * log T)
```

Landau's formula (`Extras/landau_formula.ml`, on `Extras/landau_contour.ml` and
`Extras/zeta_logderiv_reflection.ml`). In the usual notation: call a real number g an ordinate
if zeta(1/2 + i g) = 0, and let m(g) be the order of that zero. Let x > 1 be a real number, and
let Lambda(x) be log p if x is a power p^k, k >= 1, of a prime p, and 0 otherwise, also for an x
that is no natural number. The first statement: there is a constant C, which depends on x, such
that for every T >= 2 the sum of the m(g) x^(1/2 + i g) over the ordinates g with 0 < g <= T
differs from -(T / 2 pi) Lambda(x) by at most C log T. The second is the first divided by
sqrt x: the sum of the m(g) x^(i g) differs from -(T / 2 pi) Lambda(x) / sqrt x by at most
C log T. The third is the real part of the second, with cos(g log x) in the place of x^(i g). So
the sum of x^(i g) over the ordinates up to T is of the size of T exactly when x is a power of a
prime, and it is O(log T) for every other x.

This is the formula of E. Landau ("Ueber die Nullstellen der Zetafunktion", Mathematische
Annalen 71 (1912), 548-564). Landau's formula needs no hypothesis: in the books the sum is over
all the zeros rho of the critical strip with 0 < Im rho <= T. What is proved here is its form
for the zeros on the critical line, which by the Riemann hypothesis, a theorem of this
repository (`RH_MAIN_RIEMANN_HYPOTHESIS`), are all the zeros of the strip: so the three
statements have no hypothesis, and their proof uses the Riemann hypothesis. The constant C
depends on x, as the quantifiers of the statements say: no uniformity in x is proved, and a form
of the formula that is uniform in x is not proved here. Nothing is proved for 0 < x < 1 either.
The constant is only said to exist.

In the statements the order m(g) is written out with `minimal` and `higher_complex_derivative`,
as in `RIEMANN_VON_MANGOLDT_LINE`: it is the least k such that the k-th derivative of zeta at
1/2 + i g is not 0. The set of the ordinates in (0, T] is finite (`ZETA_ZERO_ORDINATES_FINITE`),
so that `vsum` and `sum` are finite sums of complex and of real numbers. `mangoldt` is the von
Mangoldt function of HOL Light (`Examples/mangoldt.ml`), and `sum {n | &n = x} mangoldt` is
Lambda(x): the set of the natural numbers n equal to the real number x is the one number x, or
it is empty. `Cx x cpow s` is the power x^s, and `cexp(ii * Cx(t * log x))` is x^(i t). The file
of the formula defines one constant, `lf_ordinate_sum`, the sum of the m(t) x^(1/2 + i t) over
the ordinates t of an interval; it serves the proofs and is in no printed statement.

### Extras: the explicit formula of von Mangoldt with a sharp cut

```
EXPLICIT_FORMULA_CUT =
  |- exists C.
       forall x T.
           &2 <= x /\ &2 <= T
           ==> abs
               (sum {n | 1 <= n /\ &n <= x} mangoldt - x +
                Re
                (vsum
                 {t | abs t <= T /\
                      riemann_zeta (Cx (&1 / &2) + ii * Cx t) = Cx (&0)}
                (\t.
                     Cx
                     (&(minimal k.
                            ~(higher_complex_derivative k riemann_zeta
                              (Cx (&1 / &2) + ii * Cx t) =
                              Cx (&0)))) *
                     Cx x cpow (Cx (&1 / &2) + ii * Cx t) /
                     (Cx (&1 / &2) + ii * Cx t)))) <=
               C * (x / T + &1) * log (x * T) pow 2
```

The explicit formula with the sum over the zeros cut at a height (`Extras/explicit_formula.ml`,
on `Extras/perron_sharp_kernel.ml` and `Extras/zeta_logderiv_reflection.ml`). Let psi(x) be
Chebyshev's function, the sum of the von Mangoldt function Lambda(n) over the n <= x, and let
the ordinates g and the orders m(g) be as in the subsection above. There is a constant C such
that for all real x >= 2 and T >= 2 the number psi(x) - x plus the real part of the sum of the
m(g) x^(1/2 + i g) / (1/2 + i g) over the ordinates g with |g| <= T is at most
C (x / T + 1) log(x T)^2 in absolute value. So psi(x) is x minus the sum of the x^rho / rho over
the zeros rho up to the height T, on both sides of the real axis, up to that error, and one
constant serves all x and T.

This is the explicit formula of Riemann and von Mangoldt with the sum over the zeros cut at the
height T (H. von Mangoldt, "Zu Riemanns Abhandlung 'Ueber die Anzahl der Primzahlen unter einer
gegebenen Groesse'", Journal fuer die reine und angewandte Mathematik 114 (1895), 255-305; see
H. Davenport, Multiplicative number theory, chapter 17). The books prove it without hypothesis,
for the zeros of zeta in the critical strip. What is proved here is its form for the zeros on
the critical line, which by the Riemann hypothesis, a theorem of this repository, are all the
zeros: the statement has no hypothesis, and its proof uses the Riemann hypothesis. The error
term is the one that is proved, C (x / T + 1) log(x T)^2. The books have more than is stated
here: the terms -log(2 pi) - log(1 - x^(-2)) / 2 of the formula, the value of psi halved at the
powers of the primes, and a remainder with a smaller second term, log x in the place of
log(x T)^2. Here these terms are inside the bound, and the remainder of the books is not proved.
The constant C is only said to exist. Before this state the repository had the explicit formula
for a smooth weight only, in the files of von Koch's theorem (`VK_EXPLICIT_ZEROS`).

The formula starts from Perron's formula with a sharp cut (`Extras/perron_sharp_kernel.ml`),
which is proved from HOL Light's library alone and uses no hypothesis: for c > 0 and T >= 2 c
the integral of y^s / s over the segment from c - i T to c + i T is 2 pi i for y >= 1 and 0 for
0 < y <= 1, up to 8 y^c / max(1, T |log y|) (`PERRON_SHARP_KERNEL_GE1`,
`PERRON_SHARP_KERNEL_LE1`); a Dirichlet series is integrated term by term against this kernel
(`PERRON_SHARP_SERIES`); and for a sequence bounded by the von Mangoldt function the error is at
most C (x^c / ((c - 1) T) + x log(x)^2 / T + log x) (`PERRON_SHARP_MANGOLDT`). HOL Light's
`Sieve/perron.ml` has the formula for the kernel y^s / (s (s + 1)), which gives the sums with
the weight 1 - n/x; the sharp cut, the weight 1 for n <= x and 0 for n > x, needs the kernel
y^s / s. These are lemmas here: no check file prints them.

In the statement the sum of `mangoldt` over the n with 1 <= n <= x is psi(x). The sum over the
zeros is over the real numbers t with |t| <= T and zeta(1/2 + i t) = 0, which are finitely many
(`CM_ORDINATES_FINITE`), and the order of a zero is written out as in Landau's formula. The
statement has the real part `Re` of the sum: the zeros come in conjugate pairs, so that the sum
is a real number, but that is not proved here. The file defines one constant, `ef_integrand`,
the integrand of the contour integration; it is in no printed statement.

### Extras: the zeros of Dirichlet L-functions counted

```
GRH_LFUNCTION_ZERO_COUNT =
  |- exists C.
       forall q c T.
           primitive_character q c /\ ~(c = chi_0 q) /\ &2 <= T
           ==> abs
               (sum
                {z | dirichlet_lfunction q c z = Cx (&0) /\
                     &0 < Re z /\
                     Re z < &1 /\
                     abs (Im z) <= T}
                (\z.
                     &(minimal k.
                           ~(higher_complex_derivative k
                             (dirichlet_lfunction q c)
                             z =
                             Cx (&0)))) -
                T / pi * log (&q * T / (&2 * pi * exp (&1)))) <=
               C * log (&q * T)

GRH_LFUNCTION_ZERO_COUNT_LINE =
  |- exists C.
       forall q c T.
           primitive_character q c /\ ~(c = chi_0 q) /\ &2 <= T
           ==> abs
               (sum
                {t | abs t <= T /\
                     dirichlet_lfunction q c (Cx (&1 / &2) + ii * Cx t) =
                     Cx (&0)}
                (\t.
                     &(minimal k.
                           ~(higher_complex_derivative k
                             (dirichlet_lfunction q c)
                             (Cx (&1 / &2) + ii * Cx t) =
                             Cx (&0)))) -
                T / pi * log (&q * T / (&2 * pi * exp (&1)))) <=
               C * log (&q * T)
```

The zeros of Dirichlet L-functions counted (`Extras/lfunction_zero_counting.ml`). Let chi be a
primitive character modulo q > 1 and T >= 2, and let N(T, chi) be the number of the zeros rho of
L(s, chi) with 0 < Re rho < 1 and |Im rho| <= T, a zero of order m counted m times. Then
N(T, chi) = (T / pi) log(q T / (2 pi)) - T / pi + O(log(q T)), and the constant of the remainder
does not depend on q, on chi or on T. The statements have the main term as one logarithm:
(T / pi) log(q T / (2 pi)) - T / pi = (T / pi) log(q T / (2 pi e)). The zeros are counted on
both sides of the real axis, |Im rho| <= T, as the books count them: for a character chi that is
not real the zeros of L(s, chi) need not lie symmetrically to the real axis, since the conjugate
of a zero of L(s, chi) is a zero of the L-function of the conjugate character. So the main term
is twice that of the formula for zeta, which counts the zeros with 0 < Im s <= T, with q T in
the place of T in the logarithm. The second statement is the same for the zeros on the critical
line: it counts the t in [-T,T] such that 1/2 + i t is a zero, each with the order of its zero.
By the generalized Riemann hypothesis these are all the zeros of the first statement, and the
two sums are equal. This is the Riemann-von Mangoldt formula for Dirichlet L-functions
(H. Davenport, Multiplicative number theory, chapter 16; H. L. Montgomery and R. C. Vaughan,
Multiplicative number theory I, chapter 14).

The statements have no hypothesis, and the classical proofs need none. The proof here uses the
generalized Riemann hypothesis for Dirichlet L-functions, as the proof of the formula for zeta
uses the Riemann hypothesis. It is a theorem of this repository (`ERH_GRH_DIRICHLET_L_ZEROS`,
`RH/grh_lfun.ml`), and it is used in the form `GRH_LFUNCTION_ZERO_HALF`
(`Extras/grh_character_sums.ml`): a zero of the L-function of a character other than the
principal one in the half-plane Re s > 0 has the real part 1/2. The count is the general theorem
of `Extras/zero_counting.ml` (`RVM_COUNT_GENERAL`, above) for f = L(s, chi) and
g = L(s, conjugate chi), with Q = q: that theorem is stated for two functions whose zeros in the
half-plane Re s > 0 lie on the line Re s = 1/2, and the generalized Riemann hypothesis gives
this for the two L-functions. The modulus enters the general theorem by the two numbers K = 11 q
and Q = q alone, and that theorem has one constant for all K and Q: so the constant C of the
statements does not depend on q or on chi. Characters that are not primitive are not treated in
the two statements. For every character other than the principal one, primitive or not, the file
has an upper bound, N(T, chi) <= C T log(q T) (`GRH_LFUNCTION_ZERO_UPPER`); this theorem is not
printed. The statements give no value for C.

In the statements `primitive_character q c` (`Sieve/characters.ml` of HOL Light) says that c is
a Dirichlet character modulo q that is induced by no character of a smaller modulus, and
`chi_0 q` (`100/dirichlet.ml`) is the principal character modulo q. A primitive character is the
principal one only if q = 1 (`PRIMITIVE_CHARACTER_NONPRINCIPAL`), so that `~(c = chi_0 q)` says
q > 1: this leaves out the zeta function, which has a pole, and which has its own theorem above.
`dirichlet_lfunction q c` (`Multivariate/zeta.ml`) is the L-function of c, a function on the
whole plane; for a character other than the principal one it is entire. The order of a zero is
written out with `minimal` and the derivatives, as for zeta: the summand at z is the least k
such that the k-th derivative of L(s, chi) at z is not 0, which at a zero is its order. The sets
of the two statements are finite, and the map from t to 1/2 + i t takes the set of the second
one-to-one onto the set of the first, so the sums are sums over the zeros. `&q` is the modulus
as a real number. No constant is defined in this file.

The zeros of Dirichlet L-functions in short intervals:

```
GRH_LFUNCTION_ZEROS_UNIT_INTERVAL =
  |- exists C.
       forall q c T.
           primitive_character q c /\ ~(c = chi_0 q) /\ &2 <= T
           ==> sum
               {t | T < abs t /\
                    abs t <= T + &1 /\
                    dirichlet_lfunction q c (Cx (&1 / &2) + ii * Cx t) =
                    Cx (&0)}
               (\t.
                    &(minimal k.
                          ~(higher_complex_derivative k
                            (dirichlet_lfunction q c)
                            (Cx (&1 / &2) + ii * Cx t) =
                            Cx (&0)))) <=
               C * log (&q * T)

GRH_LFUNCTION_ZERO_GAP_BOUNDED =
  |- exists C.
       forall q c T.
           primitive_character q c /\ ~(c = chi_0 q) /\ C <= T
           ==> (exists t.
                    T < abs t /\
                    abs t <= T + C /\
                    dirichlet_lfunction q c (Cx (&1 / &2) + ii * Cx t) =
                    Cx (&0))
```

Corollaries of the formula for the zeros on the critical line
(`Extras/lfunction_zero_ordinates.ml`). Let chi be a primitive character modulo q > 1 and let
N(T, chi) be the count of `GRH_LFUNCTION_ZERO_COUNT_LINE`, above: the number of the real t
with |t| <= T such that 1/2 + i t is a zero of L(s, chi), a zero of order m counted m times;
such t are called ordinates here. The first statement: N(T + 1, chi) - N(T, chi) <= C log(q T)
for T >= 2, so that the zeros with T < |t| <= T + 1, with their orders, are O(log(q T)). The
second: for every T >= C there is an ordinate t with T < |t| <= T + C; one constant serves as
the threshold and as the length. In each of the two statements the constant C is the same for
all moduli q, all primitive characters chi modulo q and all T. The ordinates are taken on both
sides of the real axis, as the formula counts them: the first statement is about the ordinates
in (T, T + 1] and in [-T - 1, -T) together, and the second gives an ordinate in (T, T + C] or in
[-T - C, -T) and does not say in which of the two. For the zeta function these are
`ZETA_ZEROS_UNIT_INTERVAL` and `ZETA_ZERO_GAP_BOUNDED`, above.

The statements have no hypothesis. As they are stated, for the zeros on the critical line, they
use the generalized Riemann hypothesis for Dirichlet L-functions: they are derived from
`GRH_LFUNCTION_ZERO_COUNT_LINE`, whose proof here uses it. The classical theorems, which need no
hypothesis, are the same statements for the ordinates of all the zeros in the critical strip.
The n-th zero of L(s, chi) is not treated. The statements give no value for C.

The two statements are written as those above: the summand of the first is the order of the zero
1/2 + i t, by `minimal` and the derivatives, and its set is finite
(`GRH_LFUNCTION_ZERO_ORDINATES_FINITE`), so that the sum is a sum over the ordinates. `log` is
the natural logarithm. No constant is defined in this file either.

### Extras: Littlewood's bounds and counts for Dirichlet L-functions

```
GRH_LITTLEWOOD_NEAR_LINE =
  |- exists C.
       forall q c s.
           dirichlet_character q c /\
           ~(c = chi_0 q) /\
           &1 / &2 + &2 / log (log (&q * (abs (Im s) + &2))) <= Re s
           ==> exp
               (--(C *
                   log (&q * (abs (Im s) + &2)) /
                   log (log (&q * (abs (Im s) + &2))))) <=
               norm (dirichlet_lfunction q c s) /\
               norm (dirichlet_lfunction q c s) <=
               exp
               (C *
                log (&q * (abs (Im s) + &2)) /
                log (log (&q * (abs (Im s) + &2))))

GRH_LITTLEWOOD_LOGDERIV_NEAR_LINE =
  |- exists C.
       forall q c s.
           dirichlet_character q c /\
           ~(c = chi_0 q) /\
           &1 / &2 + &2 / log (log (&q * (abs (Im s) + &2))) <= Re s
           ==> norm
               (complex_derivative (dirichlet_lfunction q c) s /
                dirichlet_lfunction q c s) <=
               C * log (&q * (abs (Im s) + &2))

GRH_LITTLEWOOD_CRITICAL_LINE =
  |- exists C.
       forall q c t.
           dirichlet_character q c /\ ~(c = chi_0 q)
           ==> norm (dirichlet_lfunction q c (Cx (&1 / &2) + ii * Cx t)) <=
               exp
               (C * log (&q * (abs t + &2)) / log (log (&q * (abs t + &2))))

GRH_LITTLEWOOD_HALFPLANE =
  |- exists C.
       forall q c s.
           dirichlet_character q c /\ ~(c = chi_0 q) /\ &1 / &2 <= Re s
           ==> norm (dirichlet_lfunction q c s) <=
               exp
               (C *
                log (&q * (abs (Im s) + &2)) /
                log (log (&q * (abs (Im s) + &2))))

GRH_LFUNCTION_ZERO_COUNT_LITTLEWOOD =
  |- exists C.
       forall q c T.
           primitive_character q c /\ ~(c = chi_0 q) /\ &2 <= T
           ==> abs
               (sum
                {z | dirichlet_lfunction q c z = Cx (&0) /\
                     &0 < Re z /\
                     Re z < &1 /\
                     abs (Im z) <= T}
                (\z.
                     &(minimal k.
                           ~(higher_complex_derivative k
                             (dirichlet_lfunction q c)
                             z =
                             Cx (&0)))) -
                T / pi * log (&q * T / (&2 * pi * exp (&1)))) <=
               C * log (&q * T) / log (log (&q * T))

GRH_LFUNCTION_ZERO_LINE_LITTLEWOOD =
  |- exists C.
       forall q c T.
           primitive_character q c /\ ~(c = chi_0 q) /\ &2 <= T
           ==> abs
               (sum
                {t | abs t <= T /\
                     dirichlet_lfunction q c (Cx (&1 / &2) + ii * Cx t) =
                     Cx (&0)}
                (\t.
                     &(minimal k.
                           ~(higher_complex_derivative k
                             (dirichlet_lfunction q c)
                             (Cx (&1 / &2) + ii * Cx t) =
                             Cx (&0)))) -
                T / pi * log (&q * T / (&2 * pi * exp (&1)))) <=
               C * log (&q * T) / log (log (&q * T))

GRH_LFUNCTION_ZEROS_SHORT_INTERVAL =
  |- exists C.
       forall q c T h.
           primitive_character q c /\
           ~(c = chi_0 q) /\
           &2 <= T /\
           &0 <= h /\
           h <= &1
           ==> abs
               (sum
                {t | T < abs t /\
                     abs t <= T + h /\
                     dirichlet_lfunction q c (Cx (&1 / &2) + ii * Cx t) =
                     Cx (&0)}
                (\t.
                     &(minimal k.
                           ~(higher_complex_derivative k
                             (dirichlet_lfunction q c)
                             (Cx (&1 / &2) + ii * Cx t) =
                             Cx (&0)))) -
                h / pi * log (&q * T)) <=
               C * log (&q * T) / log (log (&q * T))

GRH_LFUNCTION_ZERO_GAP_LITTLEWOOD =
  |- exists C.
       forall q c T.
           primitive_character q c /\ ~(c = chi_0 q) /\ C <= T
           ==> (exists t.
                    T < abs t /\
                    abs t <= T + C / log (log (&q * T)) /\
                    dirichlet_lfunction q c (Cx (&1 / &2) + ii * Cx t) =
                    Cx (&0))

GRH_LFUNCTION_ZERO_ORDER_LITTLEWOOD =
  |- exists C.
       forall q c t.
           dirichlet_character q c /\ ~(c = chi_0 q)
           ==> &(minimal k.
                     ~(higher_complex_derivative k (dirichlet_lfunction q c)
                       (Cx (&1 / &2) + ii * Cx t) =
                       Cx (&0))) <=
               C * log (&q * (abs t + &2)) / log (log (&q * (abs t + &2)))
```

Littlewood's bounds for Dirichlet L-functions near and on the critical line
(`Extras/littlewood_critical_lfunctions.ml`). In the usual notation, for a Dirichlet character
chi modulo q that is not principal, s = sigma + i t with t real, and y = q (|t| + 2). The first
two statements: there is a constant C such that for all sigma >= 1/2 + 2 / log log y the
absolute value of L(s, chi) lies between exp(-C log y / log log y) and exp(C log y / log log y),
and |L'(s, chi) / L(s, chi)| <= C log y. The third and the fourth: there is a constant C such
that |L(s, chi)| <= exp(C log y / log log y) on the critical line and for all sigma >= 1/2. One
constant serves all moduli, all characters and all heights, and it is only said to exist. The
character need not be primitive: the bounds have q, not the conductor; and they hold for all
real t, the small ones included, as L(s, chi) has no pole. The first statement says that
log |L(s, chi)| is O(log y / log log y) there, without a logarithm of L(s, chi) in the
statement, and its lower bound says in particular that L(s, chi) has no zero there.

The zeros of Dirichlet L-functions after Littlewood (`Extras/lfunction_zero_gaps.ml`). Let chi
be a primitive character modulo q > 1. The fifth and the sixth statement: the number N(T, chi)
of the zeros of L(s, chi) in the critical strip with |Im z| <= T, counted with their orders,
differs from (T / pi) log(q T / (2 pi e)) by at most C log(q T) / log log(q T) for T >= 2, and
the same holds for the zeros 1/2 + i t on the critical line with |t| <= T. The seventh: the
zeros 1/2 + i t with T < |t| <= T + h, counted with their orders, differ from (h / pi) log(q T)
by at most C log(q T) / log log(q T), for T >= 2 and 0 <= h <= 1. The eighth: for every T >= C
there is a zero 1/2 + i t with T < |t| <= T + C / log log(q T); one constant C serves as the
threshold and in the length. The ninth, for every character chi modulo q other than the
principal one, primitive or not: the order of L(s, chi) at 1/2 + i t is at most
C log(q (|t| + 2)) / log log(q (|t| + 2)), for every real t. The constants are the same for all
moduli, all characters and all heights. The zeros are taken on both sides of the real axis, as
`GRH_LFUNCTION_ZERO_COUNT_LINE` counts them: the eighth statement gives a zero with t in (T,
T + h] or in [-T - h, -T), h = C / log log(q T), and does not say in which of the two.

For the zeta function these are the theorems of J. E. Littlewood of 1924 under the Riemann
hypothesis (the paper named in the subsection of his bounds near the critical line, above) and
their classical consequences: `LITTLEWOOD_ZETA_NEAR_LINE`, `LITTLEWOOD_ZETA_LOGDERIV_NEAR_LINE`,
`LITTLEWOOD_ZETA_CRITICAL_LINE`, `LITTLEWOOD_ZETA_HALFPLANE`, `RIEMANN_VON_MANGOLDT_LITTLEWOOD`,
`RIEMANN_VON_MANGOLDT_LITTLEWOOD_LINE`, `ZETA_ZEROS_SHORT_INTERVAL`, `ZETA_ZERO_GAP_LITTLEWOOD`
and `ZETA_ZERO_ORDER_LITTLEWOOD`, above. The forms for L(s, chi), with the modulus in the
bounds, are the classical extension: see H. L. Montgomery and R. C. Vaughan, Multiplicative
number theory I, chapter 13. The nine statements are consequences of the generalized Riemann
hypothesis for Dirichlet L-functions, which is a theorem of this repository
(`ERH_GRH_DIRICHLET_L_ZEROS`, `RH/grh_lfun.ml`): so they have no hypothesis. The remainder
O(log(q T)), which the classical proofs give without a hypothesis, is that of
`GRH_LFUNCTION_ZERO_COUNT`, above. What the classical theorems have beyond these statements is
not proved here: the exponent 2 - 2 sigma of log y in the bounds for L'/L and for log L inside
the strip, values of the constants, and anything on the mean S_1 of the remainder of the count.

In the statements `dirichlet_character q c` says that c is a Dirichlet character modulo q,
`primitive_character q c` that it is a primitive one, `chi_0 q` is the principal character, and
`dirichlet_lfunction q c` is the L-function of c on the whole plane, which is entire for a
character other than the principal one; for a primitive character `~(c = chi_0 q)` says q > 1.
The modulus and the height enter the first four statements through the product y = q (|t| + 2)
only. A character other than the principal one exists only for q >= 3, so that y >= 6 and
log log y is positive. The condition on Re s of the first two statements reaches into the
critical strip only when log log y > 4; for smaller y it asks for Re s > 1. In the counts
q T >= 4, so that log log(q T) is positive. The order is written out with `minimal` and the
derivatives, as for zeta: the least k such that the k-th derivative of L(s, chi) at the point is
not 0, which at a zero is its order. The third and the fourth statement sharpen `GRH_LINDELOF`
and `GRH_LINDELOF_HALFPLANE`, below, and the second sharpens `GRH_LFUNCTION_LOGDERIV_BOUND` in
the range near the line. No constant is defined in the two files.

### Extras: the Farey fractions and the theorem of Franel and Landau

```
FAREY_COS_SUM =
  |- forall n.
       sum {&a / &q | 1 <= a /\ a <= q /\ q <= n} (\x. cos (&2 * pi * x)) =
       sum (1..n) mobius

FRANEL_FORMULA =
  |- forall n.
       1 <= n
       ==> &(CARD {&a / &q | 1 <= a /\ a <= q /\ q <= n}) *
           sum {&a / &q | 1 <= a /\ a <= q /\ q <= n}
           (\f.
                (f -
                 &(CARD
                  {g | g IN {&a / &q | 1 <= a /\ a <= q /\ q <= n} /\ g <= f}) /
                 &(CARD {&a / &q | 1 <= a /\ a <= q /\ q <= n})) pow
                2) =
           (sum (1..n)
            (\a.
                 sum (1..n)
                 (\b.
                      sum (1..n DIV a) mobius *
                      sum (1..n DIV b) mobius *
                      &(gcd (a,b)) pow 2 / (&a * &b))) -
            &1) /
           &12

FRANEL_SQUARES =
  |- forall e.
       &0 < e
       ==> (exists C.
                forall n.
                    1 <= n
                    ==> sum {&a / &q | 1 <= a /\ a <= q /\ q <= n}
                        (\f.
                             (f -
                              &(CARD
                               {g | g IN
                                    {&a / &q | 1 <= a /\ a <= q /\ q <= n} /\
                                    g <= f}) /
                              &(CARD {&a / &q | 1 <= a /\ a <= q /\ q <= n})) pow
                             2) <=
                        C * &n rpow (e - &1))

FRANEL_LANDAU =
  |- forall e.
       &0 < e
       ==> (exists C.
                forall n.
                    1 <= n
                    ==> sum {&a / &q | 1 <= a /\ a <= q /\ q <= n}
                        (\f.
                             abs
                             (f -
                              &(CARD
                               {g | g IN
                                    {&a / &q | 1 <= a /\ a <= q /\ q <= n} /\
                                    g <= f}) /
                              &(CARD {&a / &q | 1 <= a /\ a <= q /\ q <= n}))) <=
                        C * &n rpow (&1 / &2 + e))
```

The Farey fractions of order n are the rational numbers x with 0 < x <= 1 whose denominator is
at most n: the Farey sequence of order n without its first term 0. Those of order 5 are 1/5,
1/4, 1/3, 2/5, 1/2, 3/5, 2/3, 3/4, 4/5 and 1. The first statement (`Extras/farey_sums.ml`): the
sum of cos(2 pi x) over the Farey fractions x of order n is M(n), where
M(y) = mu(1) + ... + mu(y) is the Mertens function, the sum of the Moebius function. It is the
real part of the classical identity that the sum of exp(2 pi i x) over the Farey fractions of
order n is M(n). For the other three statements (`Extras/franel_landau.ml`) let
f_1 < f_2 < ... < f_m be the Farey fractions of order n in their order, so that f_m = 1, and let
d_k = f_k - k/m be the difference between the k-th of them and the k-th of m equally spaced
points of the same interval. The second statement is Franel's formula: for n >= 1,
m (d_1^2 + ... + d_m^2) = (S - 1) / 12, where S is the sum over the a, b <= n of
M([n/a]) M([n/b]) gcd(a,b)^2 / (a b), with the integer part [n/a] of n/a. The third, the form of
Franel: for every e > 0 there is a constant C such that d_1^2 + ... + d_m^2 <= C n^(e - 1) for
all n >= 1. The fourth, the form of Landau: for every e > 0 there is a constant C such
that |d_1| + ... + |d_m| <= C n^(1/2 + e) for all n >= 1.

The two bounds are the theorem of J. Franel and E. Landau (Franel, "Les suites de Farey et le
probleme des nombres premiers", and Landau, "Bemerkungen zu der vorstehenden Abhandlung von
Herrn Franel", Nachrichten von der Gesellschaft der Wissenschaften zu Goettingen, 1924;
H. M. Edwards, Riemann's zeta function, 1974, section 12.2). They are consequences of the
Riemann hypothesis, which is a theorem of this repository (`RH_MAIN_RIEMANN_HYPOTHESIS`), so the
statements have no hypothesis. The hypothesis enters through the bound for the Mertens function
(`MERTENS_FUNCTION_BOUND_NUM`, `Extras/mertens_function.ml`) and nowhere else. Each of the two
bounds is in fact equivalent to the Riemann hypothesis; that direction is not proved here.
Franel's formula and the sum of the cosines are identities and use no hypothesis at all. The
constants C depend on e only, and the statements give no value for them.

In the statements the Farey fractions of order n are a set of real numbers,
`{&a / &q | 1 <= a /\ a <= q /\ q <= n}`: the numbers a/q with natural numbers 1 <= a <= q <= n.
Nothing is said of lowest terms: a set has each of its numbers once, so that it is the same set
with or without the condition that a and q are coprime. No enumeration of the fractions is used.
For a Farey fraction f the statements take the number of the Farey fractions g with `g <= f`, a
`CARD`: it is the number of the fractions that are not larger than f, that is, the place k of
f = f_k among them. The `CARD` of the whole set is m, and f minus the quotient of the two is
d_k. `mobius` is the Moebius function, so that `sum (1..y) mobius` is M(y), `n DIV a` is [n/a],
and `gcd` is the greatest common divisor. The condition 1 <= n: for n = 0 there is no Farey
fraction, and the two sides of Franel's formula would be 0 and -1/12.

`Extras/farey_sums.ml` has the identity behind the first statement (`FAREY_SUM`): for every real
function h the sum of h over the Farey fractions of order n is the sum over the k <= n of
M([n/k]) (h(1/k) + h(2/k) + ... + h(k/k)). With it the file gives the bound O(n^(1/2 + e)) for
the sum of the cosines, which is the bound for M(n) again (`FAREY_COS_BOUND`), the number of the
Farey fractions up to a point t and their number m through the Mertens function (`FAREY_COUNT`,
`FAREY_CARD`), and m >= n^2 / 8 (`FAREY_CARD_LOWER`). `Extras/sawtooth_integral.ml`, a file on
HOL Light's library alone, has the integral on which Franel's formula rests: for natural numbers
a, b >= 1 the integral over [0,1] of {a t} {b t} is 1/4 + gcd(a,b)^2 / (12 a b), where {x} is
the fractional part of x (`FRAC_PRODUCT_INTEGRAL`). These theorems are not printed.

### Extras: primes in arithmetic progressions, the least quadratic non-residue, and Miller's test

```
GRH_PSI_PROGRESSION =
  |- exists C.
       forall q a x.
           1 <= q /\ coprime (a,q) /\ &2 <= x
           ==> abs
               (sum {n | 1 <= n /\ &n <= x /\ (n == a) (mod q)} mangoldt -
                x / &(phi q)) <=
               C * sqrt x * log (&q * x) pow 2

GRH_PI_PROGRESSION =
  |- exists C.
       forall q a x.
           1 <= q /\ coprime (a,q) /\ &2 <= x
           ==> abs
               (&(CARD {p | prime p /\ &p <= x /\ (p == a) (mod q)}) -
                real_integral (real_interval [&2,x]) (\t. inv (log t)) /
                &(phi q)) <=
               C * sqrt x * log (&q * x) pow 2 / log x

GRH_LEAST_PRIME_PROGRESSION =
  |- exists C.
       forall q a.
           2 <= q /\ coprime (a,q)
           ==> (exists p.
                    prime p /\
                    (p == a) (mod q) /\
                    &p <= C * (&(phi q) * log (&q)) pow 2)
```

Primes in arithmetic progressions (`Extras/primes_in_progressions.ml`). In the usual notation,
for a modulus q >= 1, a residue a prime to q and real x >= 2:
psi(x; q, a) = x/phi(q) + O(sqrt(x) log(q x)^2),
theta(x; q, a) = x/phi(q) + O(sqrt(x) log(q x)^2) (`GRH_THETA_PROGRESSION`) and
pi(x; q, a) = Li(x)/phi(q) + O(sqrt(x) log(q x)^2 / log(x)). Here psi(x; q, a) and
theta(x; q, a) are the sums of von Mangoldt's function over the n <= x, and of log p over the
primes p <= x, that are congruent to a modulo q; pi(x; q, a) is the number of these primes, and
phi is Euler's function (`phi`, `Library/pocklington.ml` of HOL Light). These are the estimates
that the generalized Riemann hypothesis gives for the primes in an arithmetic progression
(H. Davenport, Multiplicative Number Theory, chapter 20; Montgomery and Vaughan, section 13.1).
The hypothesis for Dirichlet L-functions is a theorem here (`ERH_GRH_DIRICHLET_L_CRITICAL_LINE`,
above), so the statements have no hypothesis. Each constant C serves all moduli q, all residues
a and all x at once, with no condition between q and x; the statements give no value for it. For
q <= x the error terms are the classical sqrt(x) log(x)^2 and sqrt(x) log(x); for q larger than
x the statements hold and say little; at q = 1 they are von Koch's theorem. HOL Light's library
has the prime number theorem for a progression with the error term x / log(x)^A for every A and
a constant that depends on q (`PRIMES_AP_ERROR`, `Sieve/pnt_ap.ml`), from the theorem of Siegel
and Walfisz.

`GRH_PSI_CHARACTER` (`Extras/grh_character_sums.ml`) is the estimate behind them: for a
Dirichlet character chi modulo q that is not principal, the sum of chi(n) Lambda(n) over the
n <= x is O(sqrt(x) log(q x)^2), with a constant that does not depend on q, on chi or on x. The
third statement above is on the least prime in a progression
(`Extras/least_prime_in_progression.ml`): there is a constant C such that for every modulus
q >= 2 and every a prime to q some prime p congruent to a modulo q has p <= C (phi(q) log q)^2.
Dirichlet's theorem says that such primes exist (`DIRICHLET`, `100/dirichlet.ml` of HOL Light),
and Linnik's theorem bounds the least of them by a power of q without any hypothesis; the bound
here is what the generalized Riemann hypothesis gives (E. Bach and J. Sorenson, "Explicit bounds
for primes in residue classes", Mathematics of Computation 65, 1996, with explicit constants; no
value is given for C here).

The least quadratic non-residue:

```
ANKENY_LEAST_NONRESIDUE =
  |- exists C.
       forall p.
           prime p /\ ~(p = 2)
           ==> (exists n.
                    1 < n /\
                    n < p /\
                    &n <= C * log (&p) pow 2 /\
                    ~(exists x. (x EXP 2 == n) (mod p)))

GRH_LEAST_CHARACTER_NONRESIDUE =
  |- exists C.
       forall q c.
           dirichlet_character q c /\ ~(c = chi_0 q)
           ==> (exists n.
                    1 < n /\
                    n < q /\
                    &n <= C * log (&q) pow 2 /\
                    ~(c n = Cx (&0)) /\
                    ~(c n = Cx (&1)))
```

Ankeny's theorem (`Extras/least_nonresidue.ml`): there is a constant C such that for every odd
prime p some n with 1 < n < p and n <= C log(p)^2 is not a square modulo p. N. C. Ankeny proved
under the generalized Riemann hypothesis that the least quadratic non-residue modulo p is
O(log(p)^2) ("The least quadratic non residue", Annals of Mathematics 55, 1952). The second
statement is what the proof gives: for every Dirichlet character chi modulo q that is not
principal some n with 1 < n < q and n <= C log(q)^2 has a value chi(n) other than 0 and 1; the
statement for a prime is its case of the Legendre symbol. `dirichlet_character q c` says that c
is a Dirichlet character modulo q, and `chi_0 q` is the principal character (`100/dirichlet.ml`
of HOL Light). The constant C is the same for all moduli and all characters, and no value is
given for it; for explicit constants see E. Bach, "Explicit bounds for primality testing and
related problems", Mathematics of Computation 55, 1990. HOL Light's library has Linnik's theorem
that for every e > 0 the number of the primes p <= N without a quadratic non-residue up to N^e
is bounded (`LINNIK_NONRESIDUE`, `Sieve/linnik.ml`).

Miller's primality test:

```
MILLER_PRIMALITY_TEST =
  |- exists C.
       forall n s d.
           ODD n /\ 1 < n /\ ODD d /\ n - 1 = 2 EXP s * d
           ==> (prime n <=>
                (forall a.
                     1 < a /\ a < n /\ &a <= C * log (&n) pow 2
                     ==> (a EXP d == 1) (mod n) \/
                         (exists r.
                              r < s /\ (a EXP (2 EXP r * d) == n - 1) (mod n))))

BACH_UNIT_GENERATORS =
  |- exists C.
       forall q H.
           1 < q /\
           (forall a. a IN H ==> coprime (a,q)) /\
           1 IN H /\
           (forall a b. a IN H /\ b IN H ==> a * b IN H) /\
           (forall a b. a IN H /\ (a == b) (mod q) ==> b IN H) /\
           (exists b. coprime (b,q) /\ ~(b IN H))
           ==> (exists a.
                    1 < a /\
                    a < q /\
                    &a <= C * log (&q) pow 2 /\
                    coprime (a,q) /\
                    ~(a IN H))
```

Miller's primality test (`Extras/miller_test.ml`). Let n > 1 be odd and n - 1 = 2^s d with d
odd. Then n is prime if and only if every a with 1 < a < n and a <= C log(n)^2 has a^d = 1
(mod n) or a^(2^r d) = -1 (mod n) for some r < s: the strong pseudoprime test to these bases
decides whether n is prime. This is the test of G. L. Miller, who proved it under the
generalized Riemann hypothesis ("Riemann's hypothesis and tests for primality", Journal of
Computer and System Sciences 13, 1976). The statement says that there is a constant C with which
the test is a primality test. It does not say which: no value is given for C, and Bach's
explicit form of the theorem, with the bases up to 2 log(n)^2, is not proved here. With a value
for C this would be a deterministic primality test in polynomial time; as it stands, the theorem
says that such a constant exists. In the statement s and d are quantified, with the hypothesis
that says what they are, and `n - 1` on the right of a congruence modulo n is -1.

`MILLER_PRIMALITY_TEST_PSEUDOPRIME` is the same theorem in the words of HOL Light: n passes the
test to the base a if it is a strong pseudoprime to that base (`miller_rabin_pseudoprime`,
`Examples/miller_rabin.ml`). `SOLOVAY_STRASSEN_PRIMALITY_TEST` is the test of R. Solovay and
V. Strassen (1977) with the same bases: n is prime if and only if every such a is prime to n and
the Jacobi symbol (a/n) (`jacobi`, `Library/jacobi.ml`) is congruent to a^((n-1)/2) modulo n.
The last statement above is the theorem behind both: every proper subgroup of the units modulo q
misses a number a with 1 < a < q and a <= C log(q)^2 that is prime to q, so that the units
modulo q are generated by the numbers up to C log(q)^2 (Bach, 1990, with explicit constants). In
it H stands for a subgroup of the units modulo q, as the set of all natural numbers in its
classes. HOL Light's library has the facts that need no hypothesis (`Examples/miller_rabin.ml`):
a prime passes the test to every base prime to it (`PRIME_IMP_MILLER_RABIN_PSEUDOPRIME`), and an
odd number that is not prime passes it to at most a quarter of the bases
(`MILLER_RABIN_PSEUDOPRIME_BOUND`), which is M. O. Rabin's probabilistic test.

### Extras: the least primitive root of a prime

```
LEAST_PRIMITIVE_ROOT_OMEGA =
  |- exists C.
       forall p.
           prime p
           ==> (exists g.
                    prime g /\
                    &g <=
                    C *
                    (&(CARD {l | prime l /\ l divides p - 1}) + &1) pow 6 *
                    log (&p) pow 2 /\
                    order p g = p - 1)

LEAST_PRIME_PRIMITIVE_ROOT =
  |- exists C.
       forall p.
           prime p
           ==> (exists g.
                    prime g /\ &g <= C * log (&p) pow 8 /\ order p g = p - 1)

LEAST_PRIMITIVE_ROOT =
  |- exists C.
       forall p.
           prime p
           ==> (exists g.
                    0 < g /\
                    g < p /\
                    &g <= C * log (&p) pow 8 /\
                    order p g = p - 1)
```

The least primitive root (`Extras/least_primitive_root.ml`). There is a constant C such that
every prime p has a prime primitive root g <= C (omega(p - 1) + 1)^6 log(p)^2, where
omega(p - 1) is the number of the primes that divide p - 1. As omega(p - 1) <= log(p) / log 2,
such a g is at most C log(p)^8 with another constant, and its remainder modulo p is a primitive
root below p with the same bound: the second and the third statement.

These are consequences of the generalized Riemann hypothesis for Dirichlet L-functions, which is
a theorem of this repository (`ERH_GRH_DIRICHLET_L_CRITICAL_LINE`, `RH/grh_main.ml`), so the
statements have no hypothesis. Y. Wang proved under the hypothesis that the least primitive root
of p is O(omega(p - 1)^6 log(p)^2) ("On the least primitive root of a prime", 1959), and V.
Shoup that it is O(omega^4 (log omega + 1)^4 log(p)^2) ("Searching for primitive roots in finite
fields", 1992). What is proved here has Wang's exponents, not Shoup's. The primitive root is a
prime because the argument counts with von Mangoldt's function. The statements give no value for
C.

In the statements `order p g` (`Library/pocklington.ml` of HOL Light) is the order of g modulo
p, and 0 if g is not prime to p, so `order p g = p - 1` says that g is a primitive root modulo
p. `CARD {l | prime l /\ l divides p - 1}` is omega(p - 1); for p = 2 the set is empty. The
first two statements have no "g < p": the least prime primitive root of 2 is 3.

### Extras: the prime ideal theorem with the error term of the extended Riemann hypothesis

```
PRIME_IDEAL_THEOREM =
  |- exists C.
       forall k x.
           number_field k /\ &2 <= x
           ==> abs
               (&(CARD
                 {P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k}) /\
                      &(ideal_norm (ring_of_integers k) P) <= x}) -
                real_integral (real_interval [&2,x]) (\t. inv (log t))) <=
               C *
               sqrt x *
               log
               (abs (real_of_int (number_field_discriminant k)) *
                x pow extension_degree (subfield_generated k {},k) I)

LEAST_PRIME_IDEAL =
  |- exists C.
       forall k.
           number_field k
           ==> (exists P.
                    prime_ideal (ring_of_integers k) P /\
                    ~(P = {ring_0 k}) /\
                    prime (ideal_norm (ring_of_integers k) P) /\
                    &(ideal_norm (ring_of_integers k) P) <=
                    C *
                    (log (abs (real_of_int (number_field_discriminant k))) +
                     &(extension_degree (subfield_generated k {},k) I)) pow
                    2)

SPLIT_PRIMES_COUNT =
  |- exists C.
       forall k x.
           number_field k /\
           galois_extension (subfield_generated k {},k) I /\
           &2 <= x
           ==> abs
               (&(extension_degree (subfield_generated k {},k) I) *
                &(CARD
                 {p | prime p /\
                      &p <= x /\
                      totally_split (integer_ring,ring_of_integers k)
                      (ring_of_int k)
                      (ideal_generated integer_ring {&p})}) -
                real_integral (real_interval [&2,x]) (\t. inv (log t))) <=
               C *
               sqrt x *
               log
               (abs (real_of_int (number_field_discriminant k)) *
                x pow extension_degree (subfield_generated k {},k) I)
```

The prime ideal theorem (`Extras/prime_ideal_theorem.ml`). Let k be a number field of degree n
over the rational numbers, d the absolute value of its discriminant, P the nonzero prime ideals
of its ring of integers and N P the norm of P; let pi_k(x) be the number of the P with N P <= x,
theta_k(x) the sum of log N P over these P, and psi_k(x) the sum of log N P over the powers P^j,
j >= 1, with N P^j <= x. Then, for x >= 2, pi_k(x) = Li(x) + O(sqrt(x) log(d x^n)), and
theta_k(x) (`PRIME_IDEAL_THEOREM_THETA`) and psi_k(x) (`PRIME_IDEAL_THEOREM_PSI`) are
x + O(sqrt(x) log(x) log(d x^n)). The constants depend on nothing: not on the field, and not on
its degree. Here log(d x^n) = log d + n log x. For one field this is
pi_k(x) = Li(x) + O(sqrt(x) log x) with a constant that depends on k
(`PRIME_IDEAL_THEOREM_FIELD`), and for the field of the rational numbers, where n = 1 and d = 1,
the statements are those of von Koch's theorem.

The prime ideal theorem, pi_k(x) ~ x / log x, is E. Landau's ("Neuer Beweis des Primzahlsatzes
und Beweis des Primidealsatzes", Math. Ann. 56, 1903), and it needs no hypothesis. What the
hypothesis gives is the error term, and what is stated here is its form that is uniform in the
field: the case of the trivial extension in the effective form of Chebotarev's density theorem
of J. C. Lagarias and A. M. Odlyzko ("Effective versions of the Chebotarev density theorem", in
Algebraic number fields, Academic Press, 1977), as J.-P. Serre states it ("Quelques applications
du theoreme de densite de Chebotarev", Publ. Math. IHES 54, 1981). The hypothesis, that the
zeros of the Dedekind zeta function of k in the half-plane Re s > 0 lie on the line Re s = 1/2,
is a theorem here for every number field (`ERH_GRH_DEDEKIND_ZETA_ZEROS`,
`RH/grh_strong_erh.ml`), so the statements have no hypothesis. They give no value for C.

In the statements `number_field k` (`ANT/numfield.ml` of HOL Light) says that k is a number
field: a field of characteristic 0 of finite degree over its prime field `subfield_generated k
{}`. `extension_degree (subfield_generated k {},k) I` (`Library/fieldtheory.ml`) is that degree,
and `number_field_discriminant k` (`ANT/discriminant.ml`) the discriminant, an integer other
than 0. `ring_of_integers k` is the ring of integers; the P with `prime_ideal (ring_of_integers
k) P` (`Library/ringtheory.ml`) other than `{ring_0 k}` are its nonzero prime ideals, and
`ideal_norm` (`ANT/ideal_norm.ml`) is the norm, the number of the residues modulo P. Li(x) is
written out with the integral, as in von Koch's theorem.

The second statement is on the least prime ideal (`Extras/least_prime_ideal.ml`): some nonzero
prime ideal of degree one, that is, with a prime number as its norm, has a norm of at most
C (log d + n)^2. The third counts the primes that split completely in a field that is Galois
over Q: n times their number up to x is Li(x) + O(sqrt(x) log(d x^n)). `LEAST_SPLIT_PRIME` says
that in such a field some prime p <= C (log d + n)^2 splits completely. Each has one constant
for all number fields. The count is the case of the trivial class of the theorem of Lagarias and
Odlyzko; for the least prime ideal with a given Frobenius class and bounds of the size of
log(d)^2 see J. C. Lagarias, H. L. Montgomery and A. M. Odlyzko, "A bound for the least prime
ideal in the Chebotarev density theorem", Invent. Math., 1979. The bounds here have log d + n
and not log d alone: for every number field other than Q the degree n is at most a constant
times log d, by Minkowski's bound for the discriminant, but that bound is not used here.
`galois_extension` (`Library/galois.ml`) says that k is a Galois extension of its prime field,
and `totally_split` (`ANT/splitting_types.ml`) that the prime number p splits completely in k:
every prime ideal above p has the ramification index 1 and the residue degree 1.

The theorem of Frobenius with the same error term:

```
FROBENIUS_DENSITY_ERH =
  |- exists C.
       forall h k l a x.
           number_field l /\
           galois_extension (k,l) h /\
           a IN group_carrier (galois_group (k,l) h) /\
           &2 <= x
           ==> abs
               (&(CARD
                 {p | prime_ideal (ring_of_integers k) p /\
                      ~(p = {ring_0 k}) /\
                      &(ideal_norm (ring_of_integers k) p) <= x /\
                      unramified (ring_of_integers k,ring_of_integers l) h p /\
                      (exists Q g.
                           prime_ideal (ring_of_integers l) Q /\
                           IMAGE h p SUBSET Q /\
                           g IN group_carrier (galois_group (k,l) h) /\
                           group_carrier
                           (subgroup_generated (galois_group (k,l) h)
                           {frobenius_element (k,l) h (ring_of_integers l) Q}) =
                           IMAGE (group_conjugation (galois_group (k,l) h) g)
                           (group_carrier
                           (subgroup_generated (galois_group (k,l) h) {a})))}) -
                &(CARD
                 {t | t IN group_carrier (galois_group (k,l) h) /\
                      (exists g.
                           g IN group_carrier (galois_group (k,l) h) /\
                           group_carrier
                           (subgroup_generated (galois_group (k,l) h) {t}) =
                           IMAGE (group_conjugation (galois_group (k,l) h) g)
                           (group_carrier
                           (subgroup_generated (galois_group (k,l) h) {a})))}) /
                &(CARD (group_carrier (galois_group (k,l) h))) *
                real_integral (real_interval [&2,x]) (\t. inv (log t))) <=
               C *
               sqrt x *
               log
               (abs (real_of_int (number_field_discriminant l)) *
                x pow extension_degree (subfield_generated l {},l) I)
```

The theorem of Frobenius (`Extras/frobenius_erh.ml`). Let l be a number field that is Galois
over a subfield k, with the group G; let d be the absolute value of the discriminant of l and n
its degree over the rational numbers. A nonzero prime ideal p of k is unramified in l if every
prime ideal Q of l above p has the ramification index 1; each such Q has a Frobenius element in
G, and the Frobenius elements at the prime ideals above p are the conjugates of one of them. For
an element a of G let pi_a(x) be the number of the unramified p of norm at most x such that the
Frobenius element at some Q above p generates a conjugate of the cyclic group generated by a,
and D_a the number of the t in G that generate a conjugate of that group; these t form the
division of a. Then, for x >= 2, pi_a(x) = (D_a / #G) Li(x) + O(sqrt(x) log(d x^n)), with one
constant for all extensions and all a. For one extension the error is O(sqrt(x) log x), with a
constant that depends on the extension (`FROBENIUS_DENSITY_ERH_FIELD`). For the trivial
extension, l = k, this is the prime ideal theorem above; for a = 1 the p in question are the
prime ideals of norm at most x that split completely in l, and the density is 1 / [l:k].

The density D_a / #G is that of the density theorem of G. Frobenius ("Ueber Beziehungen zwischen
den Primidealen eines algebraischen Koerpers und den Substitutionen seiner Gruppe",
Sitzungsberichte der Koeniglich Preussischen Akademie der Wissenschaften zu Berlin, 1896), which
HOL Light proves for the Dirichlet density (`NUMBER_FIELD_FROBENIUS_DENSITY`,
`ANT/frobenius_density.ml`); the set of the prime ideals and the density are written here as
there, with the clause on the norm added. The statement is on the cyclic subgroups of G up to
conjugacy. It is not Chebotarev's density theorem, which is on the conjugacy class of a: the
division of a is a union of conjugacy classes. Chebotarev's theorem with this error term, the
theorem of Lagarias and Odlyzko named above, implies the statement here; it is not proved here.
What is proved needs no L-functions other than the Dedekind zeta functions: as in the proof of
Frobenius's theorem, the prime ideal theorem for the fixed fields of the subgroups of the group
generated by a is enough. The statement gives no value for C. In it `galois_group (k,l) h`
(`Library/galois.ml`) is the group G of the automorphisms of l that fix the image of k, and
`group_carrier` its set of elements; `subgroup_generated G {t}` (`Library/grouptheory.ml`) is
the cyclic group generated by t, and `group_conjugation G g` the map that takes x to g x g^-1.
`IMAGE h p SUBSET Q` says that the prime ideal Q of l lies above p, `unramified`
(`ANT/splitting_types.ml`) that every prime ideal above p has the ramification index 1 and a
separable extension of residue fields, and `frobenius_element` (`ANT/decomposition.ml`) is the
Frobenius element at Q.

### Extras: prime ideals of degree one in short intervals

```
PRIME_IDEALS_SHORT_SMOOTH =
  |- exists C.
       forall k w w1 w2 W x eta.
           number_field k /\
           (forall v. (w has_real_derivative w1 v) (atreal v)) /\
           (forall v. (w1 has_real_derivative w2 v) (atreal v)) /\
           w2 real_continuous_on (:real) /\
           (forall v. v <= &0 \/ &1 <= v ==> w v = &0) /\
           (forall v. abs (w v) <= W) /\
           (forall v. abs (w2 v) <= W) /\
           &2 <= x /\
           &0 < eta /\
           eta <= &1
           ==> abs
               (sum
                {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\
                     prime (ideal_norm (ring_of_integers k) P) /\
                     x <= &(ideal_norm (ring_of_integers k) P) /\
                     &(ideal_norm (ring_of_integers k) P) <= x + eta * x}
                (\P.
                     w
                     ((&(ideal_norm (ring_of_integers k) P) - x) / (eta * x)) *
                     log (&(ideal_norm (ring_of_integers k) P))) -
                eta * x * real_integral (real_interval [&0,&1]) w) <=
               C *
               W *
               sqrt x *
               (log (abs (real_of_int (number_field_discriminant k))) +
                &(extension_degree (subfield_generated k {},k) I) *
                (&1 + log (inv eta)))

PRIME_IDEALS_SHORT_INTERVAL =
  |- exists c.
       &0 < c /\
       (forall k x h.
            number_field k /\
            &2 <= x /\
            &0 < h /\
            h <= x /\
            c *
            sqrt x *
            (log (&2 * abs (real_of_int (number_field_discriminant k))) +
             &(extension_degree (subfield_generated k {},k) I) *
             log (&3 * x / h)) <=
            h
            ==> h / log (&2 * x) <=
                c *
                &(CARD
                 {P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k}) /\
                      prime (ideal_norm (ring_of_integers k) P) /\
                      x < &(ideal_norm (ring_of_integers k) P) /\
                      &(ideal_norm (ring_of_integers k) P) < x + h}))

PRIMES_SPLIT_SHORT_INTERVAL =
  |- exists c.
       &0 < c /\
       (forall h k l x y.
            number_field l /\
            galois_extension (k,l) h /\
            &2 <= x /\
            &0 < y /\
            y <= x /\
            c *
            sqrt x *
            (log (&2 * abs (real_of_int (number_field_discriminant l))) +
             &(extension_degree (subfield_generated l {},l) I) *
             log (&3 * x / y)) <=
            y
            ==> y / log (&2 * x) <=
                c *
                &(extension_degree (k,l) h) *
                &(CARD
                 {p | prime_ideal (ring_of_integers k) p /\
                      ~(p = {ring_0 k}) /\
                      prime (ideal_norm (ring_of_integers k) p) /\
                      x < &(ideal_norm (ring_of_integers k) p) /\
                      &(ideal_norm (ring_of_integers k) p) < x + y /\
                      ~(&(ideal_norm (ring_of_integers k) p) divides
                        number_field_discriminant l) /\
                      totally_split (ring_of_integers k,ring_of_integers l) h
                      p}))
```

Prime ideals of degree one in short intervals (`Extras/prime_ideals_short.ml`). Let k be a
number field of degree n over the rational numbers and d the absolute value of its discriminant;
a nonzero prime ideal P of its ring of integers has the degree one if its norm N P is a prime
number. Let w be a function on the real line with two derivatives, the second continuous, that
vanishes outside the interval (0,1), and let W be a bound for |w| and for |w''|. Then, for
x >= 2 and 0 < eta <= 1, the sum of w((N P - x) / (eta x)) log N P over the P of degree one with
x <= N P <= x + eta x differs from eta x times the integral of w over [0,1] by at most
C W sqrt(x) (log d + n (1 + log(1/eta))). And if 0 < h <= x and
h >= c sqrt(x) (log(2 d) + n log(3 x/h)), the number of the P of degree one with x < N P < x + h
is at least h / (c log(2 x)). So an interval (x, x + h) with h <= x and h at least a constant
times sqrt(x) (log d + n log x) contains at least h / (c log(2 x)) prime ideals of degree one.
For the field of the rational numbers, where n = 1 and d = 1, this is Cramer's theorem on the
gaps between primes for large x, with a lower bound for the number of the primes in the
interval. For h = x the count says that the interval (x, 2 x) contains at least x / (c log(2 x))
prime ideals of degree one as soon as x >= c^2 (log(2 d) + n log 3)^2; that a prime ideal of
degree one exists up to a bound of this size is `LEAST_PRIME_IDEAL`, with other constants, and
the count says more.

Let l be a number field that is Galois over a subfield k, with the degree [l:k], and let d and n
be those of l. Then the same two statements hold for [l:k] times the sum over, and [l:k] times
the number of, the prime ideals p of degree one of k that split completely in l
(`PRIMES_SPLIT_SHORT_SMOOTH`, and the third statement above); in the count the p whose norm
divides the discriminant of l are left out. If k is Galois over Q, they hold for n times the sum
over, and n times the number of, the prime numbers p that split completely in k, with p in the
place of N P (`SPLIT_PRIMES_SHORT_SMOOTH`, `SPLIT_PRIMES_SHORT_INTERVAL`). C and c are constants
that depend on nothing: not on the fields, not on their degrees, and not on w. These are the
estimates that the extended Riemann hypothesis for the Dedekind zeta function gives; the
hypothesis is a theorem here (`ERH_GRH_DEDEKIND_ZETA_ZEROS`), so the statements have no
hypothesis. They give no values for C and c.

Appendix A of OpenAI's preprint "The extended Riemann hypothesis for Dedekind zeta functions"
(edition of 11 December 2026) has a statement of this kind, Corollary A.1, for a Galois
extension L of F with the group G and a conjugacy class C of G. With delta = |C| / |G|,
n_L = [L:Q], D_L the absolute value of the discriminant of L, H_L = log(2 D_L), and P_C the set
of the primes of F whose norm is a prime number that does not divide D_L and whose Frobenius
lies in C, it states for x >= 2, 0 < eta <= 1 and a smooth w with compact support in (0,1) that
the sum of w((N p - x) / (eta x)) log N p over the p of P_C, divided by delta, is eta x times
the integral of w up to O_w(sqrt(x) (H_L + n_L log(1/eta))); in particular, that the number of
the p of P_C with x < N p < x + h is at least a constant times delta h / log(2 x) whenever
0 < h <= x and h >= c sqrt(x) (H_L + n_L log(x/h)); and that for h = x it suffices that
x >= c^2 H_L^2. What is proved here is on the class of the identity alone, C = {1}, where
delta = 1 / [L:F] and the Frobenius of p is the identity if and only if p splits completely in
L. For a conjugacy class other than that of the identity the corollary is not proved here. For
the class of the identity the theorems stand to it as follows. The first formula is proved for
all the prime ideals of degree one of F that split completely in L, whether their norm divides
D_L or not (`PRIMES_SPLIT_SHORT_SMOOTH`). If F is the field of the rational numbers, these are
the primes of P_C, and `SPLIT_PRIMES_SHORT_SMOOTH` is on the sum of the corollary as it is
written, with the error term and the weight that are said next; for another base field P_C can
be smaller, and the first formula for P_C itself is not proved here. The error term is
C W sqrt(x) (log D_L + n_L (1 + log(1/eta))), with log D_L + n_L in the place of H_L; n_L is at
most a constant times H_L by Minkowski's lower bound for the discriminant, and that bound is not
used here. The weight has two derivatives, the second continuous, and vanishes outside the
interval (0,1); the constant in the error term is C W, with W a bound for |w| and |w''|, in the
place of O_w. The "in particular" is proved for the set P_C itself
(`PRIMES_SPLIT_SHORT_INTERVAL`), and for the base field Q in `SPLIT_PRIMES_SHORT_INTERVAL`; its
hypothesis is h >= c sqrt(x) (log(2 D_L) + n_L log(3 x/h)), with log(3 x/h) in the place of
log(x/h), and at h = x it reads x >= c^2 (H_L + n_L log 3)^2. The first two statements above are
the case L = F: all the prime ideals of degree one of one field, without the condition on the
discriminant; the other theorems are proved from the first of them.

In the statements `(w has_real_derivative w1 v) (atreal v)` (`Multivariate/realanalysis.ml`)
says that w has the derivative w1(v) at v, so that w1 is w' and w2 is w'', and
`real_continuous_on` that w2 is continuous. The clause `~(P = {ring_0 k})` is not idle: the norm
of the zero ideal is the number of the elements of an infinite set, which HOL Light leaves
undetermined. `galois_extension (k,l) h` says that the homomorphism h makes l a Galois extension
of the field k, and `totally_split (ring_of_integers k,ring_of_integers l) h p` that p splits
completely in l; in the third statement h is that homomorphism, and the length of the interval
is y.

### Extras: Artin's conjecture on primitive roots

```
ARTIN_PRIMITIVE_ROOT_HOOLEY =
  |- forall a.
       ~(a = -- &1) /\ ~(exists b. a = b pow 2)
       ==> (exists A C.
                &0 < A /\
                (forall x.
                     &3 <= x
                     ==> abs
                         (&(CARD
                           {p | prime p /\
                                &p <= x /\
                                (forall n.
                                     (a pow n == &1) (mod &p) <=>
                                     p - 1 divides n)}) -
                          A *
                          real_integral (real_interval [&2,x])
                          (\t. inv (log t))) <=
                         C * x * log (log x) / log x pow 2))

ARTIN_PRIMITIVE_ROOT_INFINITE =
  |- forall a.
       INFINITE
       {p | prime p /\
            (forall n. (a pow n == &1) (mod &p) <=> p - 1 divides n)} <=>
       ~(a = -- &1) /\ ~(exists b. a = b pow 2)

ARTIN_PRIMITIVE_ROOT_DENSITY =
  |- forall a h s.
       (forall q. prime q ==> ((exists n. a = n pow q) <=> q divides h)) /\
       ODD h /\
       squarefree (num_of_int (abs s)) /\
       (exists c. a = s * c pow 2)
       ==> (exists A C.
                &0 < A /\
                ((\N.
                      (if (s == &1) (mod &4)
                       then &1 -
                            mobius (num_of_int (abs s)) *
                            product {q | prime q /\ &q divides s}
                            (\q.
                                 &(gcd (h,q)) /
                                 (&q * (&q - &1) - &(gcd (h,q))))
                       else &1) *
                      product {q | prime q /\ q <= N}
                      (\q. &1 - &(gcd (h,q)) / (&q * (&q - &1)))) --->
                 A)
                sequentially /\
                ((\n.
                      &(CARD
                       {p | prime p /\
                            p <= n /\
                            (forall m.
                                 (a pow m == &1) (mod &p) <=> p - 1 divides m)}) *
                      log (&n) / &n) --->
                 A)
                sequentially /\
                (forall x.
                     &3 <= x
                     ==> abs
                         (&(CARD
                           {p | prime p /\
                                &p <= x /\
                                (forall n.
                                     (a pow n == &1) (mod &p) <=>
                                     p - 1 divides n)}) -
                          A *
                          real_integral (real_interval [&2,x])
                          (\t. inv (log t))) <=
                         C * x * log (log x) / log x pow 2))
```

Artin's conjecture on primitive roots (`Extras/artin_conjecture.ml`). An integer a is a
primitive root modulo a prime p if its powers give every residue modulo p that is prime to p,
that is, if a^n == 1 (mod p) holds exactly for the n that p - 1 divides. Let N_a(x) be the
number of the primes p <= x for which a is a primitive root. If a is not -1 and not a square,
there are numbers A > 0 and C such that |N_a(x) - A Li(x)| <= C x log(log x) / log(x)^2 for all
x >= 3, where Li(x) is the integral of 1 / log t from 2 to x. Then N_a(n) log(n) / n tends to A
(`ARTIN_PRIMITIVE_ROOT`): by the prime number theorem, a is a primitive root for the proportion
A of the primes. The second statement is an equivalence: a is a primitive root modulo infinitely
many primes if and only if it is not -1 and not a square. For -1 and for a square the set is
finite: -1 is a primitive root modulo 2 and 3 only, and a square modulo 2 at most.

E. Artin conjectured in 1927 that an integer a other than -1 and the squares is a primitive root
modulo infinitely many primes, and that these primes have a density. C. Hooley proved this, with
the error term above, from the Riemann hypothesis for the Dedekind zeta functions of the fields
Q(zeta_k, a^(1/k)) ("On Artin's conjecture", Journal fuer die reine und angewandte Mathematik
225, 1967). The extended Riemann hypothesis for Dedekind zeta functions is a theorem of this
repository, so the statements have no hypothesis of a conjecture: they are Hooley's theorem with
its hypothesis discharged, for every integer a other than -1 and the squares. The error term is
Hooley's. The statements give no value for C.

The density A = A(a) is given by the third statement, in terms of two numbers that belong to a.
The first is a natural number h whose prime divisors are exactly the primes q for which a is the
q-th power of an integer: in the usual words a is an h-th power and a power of no higher
exponent, and the statement asks only for which primes q the number a is a q-th power. As a is
not a square, h is odd. The second is the squarefree part s of a with its sign: a = s c^2
with |s| squarefree; s == 1 (mod 4) holds exactly if the discriminant of Q(sqrt a) is odd. With
g(q) = gcd(h,q), which is q if q divides h and 1 if not, A(a) is E times the product over all
primes q of 1 - g(q) / (q (q - 1)), where E = 1 if s is not 1 modulo 4, and E = 1 - mu(|s|)
times the product over the primes q that divide s of g(q) / (q (q - 1) - g(q)) if it is, with
the Moebius function mu. This is the classical formula. `ARTIN_PRIMITIVE_ROOT_CONSTANT` says the
same in terms of Artin's constant A0, the product of the 1 - 1/(q (q - 1)) over all primes q,
which is the density in the theorems for the number 2: A(a) = A0 R E, where R is the product
over the primes q that divide h of q (q - 2) / (q^2 - q - 1), and R E is a positive rational
number. So the formula gives Artin's constant itself for a = 2, 3, 6, 7 and 10, 20/19 of it for
a = 5, 6/5 of it for a = -3, and 3/5 of it for a = 8. These values are computed from the
theorem; they are not printed theorems.

In the statements a is an integer, and "a is a primitive root modulo p" is written by
congruences of integers: a^n == 1 (mod p) exactly if p - 1 divides n.
`ARTIN_PRIMITIVE_ROOT_ORDER` (`Extras/hooley_sieve.ml`) says that this is
`order p (num_of_int (a rem &p)) = p - 1`, with the remainder of a modulo p: the form of the
theorems for the number 2 below. The hypotheses on h and s in the third statement say what h and
s are: a is a q-th power exactly for the primes q that divide h, h is odd, |s| is squarefree,
and a is s times a square. They are not hypotheses of a conjecture: every a other than -1 and
the squares has such h and s (`ARTIN_EXPONENT_EXISTS`), and with them the first statement is a
part of the third. A is given by its properties and not as a number: it is positive, and it is
the limit, as N grows, of E times the product of the 1 - g(q) / (q (q - 1)) over the primes
q <= N. `mobius` is the Moebius function (`Library/multiplicative.ml`), `num_of_int (abs s)` the
natural number |s|, and the integral is Li(x). The statements begin at 3: for x <= e the
logarithm of log x is not positive.

The theorems for the number 2, as they were printed before; they are the case a = 2 (h = 1, s = 2):

```
ARTIN_PRIMITIVE_ROOT_2_HOOLEY =
  |- exists A C.
       &0 < A /\
       ((\N. product {q | prime q /\ q <= N} (\q. &1 - inv (&q * (&q - &1)))) --->
        A)
       sequentially /\
       (forall x.
            &3 <= x
            ==> abs
                (&(CARD {p | prime p /\ &p <= x /\ order p 2 = p - 1}) -
                 A * real_integral (real_interval [&2,x]) (\t. inv (log t))) <=
                C * x * log (log x) / log x pow 2)

ARTIN_PRIMITIVE_ROOT_2 =
  |- exists A.
       &0 < A /\
       ((\N. product {q | prime q /\ q <= N} (\q. &1 - inv (&q * (&q - &1)))) --->
        A)
       sequentially /\
       ((\n.
             &(CARD {p | prime p /\ p <= n /\ order p 2 = p - 1}) *
             log (&n) / &n) --->
        A)
       sequentially

ARTIN_PRIMITIVE_ROOT_2_INFINITE =
  |- INFINITE {p | prime p /\ order p 2 = p - 1}
```

The theorems for the number 2 (`Extras/artin_primitive_roots.ml`). Let N(x) be the number of the
primes p <= x such that 2 is a primitive root modulo p, that is, such that the powers of 2 give
every residue modulo p that is prime to p. Then, for all
x >= 3, |N(x) - A Li(x)| <= C x log(log x) / log(x)^2, where Li(x) is the integral of 1 / log t
from 2 to x and A is Artin's constant, the product of the numbers 1 - 1/(q (q - 1)) over all
primes q. So N(n) log(n) / n tends to A: by the prime number theorem, 2 is a primitive root for
the proportion A of the primes. In particular there are infinitely many such primes.

These three statements say for a = 2 what the theorems for every base say, in the words of
`order p 2`, and they are proved as the instance a = 2 of Hooley's sieve, which
`Extras/artin_primitive_roots.ml` states once for a base a (`ARTIN_HOOLEY_SIEVE`). They give no
value for C, and they give A by its property and not as a number: it is positive, and it is the
limit, as N grows, of the product of the 1 - 1/(q (q - 1)) over the primes q <= N.

In the statements `order p 2` (`Library/pocklington.ml` of HOL Light) is the order of 2 in the
group of the residues modulo p that are prime to p; for an odd prime p it is p - 1 exactly if 2
is a primitive root modulo p, and `order 2 2` is 0, so the prime 2 is not counted. `product` is
the product of real numbers over a finite set, `(s ---> A) sequentially` the convergence of a
real sequence (`Multivariate/realanalysis.ml`), and the integral is Li(x). The first statement
begins at 3: for x <= e the logarithm of log x is not positive.

The primes that split completely in the fields Q(zeta_k, a^(1/k)):

```
KUMMER_SPLIT_COUNT =
  |- exists C.
       forall a h s k x.
           (forall q. prime q ==> ((exists n. a = n pow q) <=> q divides h)) /\
           ODD h /\
           squarefree (num_of_int (abs s)) /\
           (exists c. a = s * c pow 2) /\
           squarefree k /\
           &2 <= x
           ==> abs
               (&(CARD
                 {p | prime p /\
                      &p <= x /\
                      (p == 1) (mod k) /\
                      (a pow ((p - 1) DIV k) == &1) (mod &p)}) -
                &(gcd (h,k) *
                  (if EVEN k /\ (s == &1) (mod &4) /\ s divides &k
                   then 2
                   else 1)) /
                &(k * phi k) *
                real_integral (real_interval [&2,x]) (\t. inv (log t))) <=
               C * sqrt x * log (abs (real_of_int a) * &k * x)
```

The hypothesis enters through one statement, `KUMMER_SPLIT_COUNT`
(`Extras/kummer_split_primes.ml`): there is a constant C such that for all a, h and s as above,
every squarefree k >= 1 and every real x >= 2 the number of the primes p <= x with p == 1
(mod k) and a^((p - 1)/k) == 1 (mod p) differs from gcd(h,k) e(k) Li(x) / (k phi(k)) by at most
C sqrt(x) log(|a| k x), where phi is Euler's function, and e(k) = 2 if k is even, s == 1 (mod 4)
and s divides k, and e(k) = 1 if not. One constant serves all a, h, s and k. For a prime p that
does not divide a the two conditions together say that k divides the index (p - 1) / ord_p(a) of
a modulo p. Apart from the primes that divide k a these are the primes that split completely in
the field K = Q(zeta_k, a^(1/k)), whose degree is k phi(k) / (gcd(h,k) e(k)) (`KUMMER_DEGREE`,
below), and this is the estimate that Hooley's proof takes from the Riemann hypothesis for the
Dedekind zeta functions of the fields K. Here it comes from the count of the primes that split
completely in a field that is Galois over Q (`SPLIT_PRIMES_COUNT`, above), whose constant is the
same for all fields. The statement names no field. `KUMMER_2_SPLIT_COUNT` is its case a = 2,
h = 1, s = 2, with the main term Li(x) / (k phi(k)) and the error term C sqrt(x) log(k x); for
k = 1 that is the prime number theorem with the error term sqrt(x) log(x).
In `Extras/kummer_split_primes.ml` the statement `KUMMER_SPLIT_COUNT` is a case of a general
count now, `KUMMER_SPLIT_COUNT_FIELD`, which is not printed: for every Kummer field
K = Q(zeta_k, a^(1/k)), k >= 1 and a not 0, of the degree n, the number of the primes p <= x
with the two congruences differs from Li(x) / n by at most C sqrt(x) log(|a| k x), with one
constant C. For squarefree k the degree is known (`KUMMER_DEGREE`), which gives
`KUMMER_SPLIT_COUNT`. The general count is the statement that cites `SPLIT_PRIMES_COUNT`; it
serves Hasse's densities, in the next subsection.

Its case a = 2, as it was printed before:

```
KUMMER_2_SPLIT_COUNT =
  |- exists C.
       forall k x.
           squarefree k /\ &2 <= x
           ==> abs
               (&(CARD
                 {p | prime p /\
                      &p <= x /\
                      (p == 1) (mod k) /\
                      (2 EXP ((p - 1) DIV k) == 1) (mod p)}) -
                real_integral (real_interval [&2,x]) (\t. inv (log t)) /
                &(k * phi k)) <=
               C * sqrt x * log (&k * x)
```

The Kummer fields Q(zeta_k, a^(1/k)):

```
KUMMER_SPLIT =
  |- forall K z t k a p.
       number_field K /\
       z IN ring_carrier K /\
       ring_order K z = k /\
       ~(k = 0) /\
       t IN ring_carrier K /\
       ring_pow K t k = ring_of_int K a /\
       ~(a = &0) /\
       subfield_generated K {z, t} = K /\
       prime p /\
       ~(&p divides &k * a)
       ==> (totally_split (integer_ring,ring_of_integers K) (ring_of_int K)
            (ideal_generated integer_ring {&p}) <=>
            (p == 1) (mod k) /\ (a pow ((p - 1) DIV k) == &1) (mod &p))

KUMMER_DISCRIMINANT =
  |- forall K z t k a.
       number_field K /\
       z IN ring_carrier K /\
       ring_order K z = k /\
       ~(k = 0) /\
       t IN ring_carrier K /\
       ring_pow K t k = ring_of_int K a /\
       ~(a = &0) /\
       subfield_generated K {z, t} = K
       ==> log (abs (real_of_int (number_field_discriminant K))) <=
           &(extension_degree (subfield_generated K {},K) I) *
           (&2 * log (&k) + log (abs (real_of_int a))) /\
           (forall p.
                prime p /\ &p divides number_field_discriminant K
                ==> &p divides &k * a)
```

The Kummer fields (`Extras/kummer_fields.ml`, `Extras/kummer_discriminant.ml`). Let k >= 1, let
a be an integer other than 0, and let K be a number field that is generated by a primitive k-th
root of unity z and a k-th root t of a: K = Q(z, t), the splitting field of X^k - a. Then K is
Galois over Q (`KUMMER_GALOIS`), and for a = 2 and k not divisible by 4 its degree is k phi(k)
(`KUMMER_2_DEGREE`). A prime number p that does not divide k a splits completely in K if and
only if p == 1 (mod k) and a^((p - 1)/k) == 1 (mod p); for p == 1 (mod k) the second condition
says that a is a k-th power modulo p. The discriminant d of K has
log |d| <= n (2 log k + log |a|), where n is the degree of K, and every prime number that
divides d divides k a. For every k >= 1 the subfield of the complex numbers generated by
exp(2 pi i / k) and the real k-th root of 2 is such a field for a = 2 (`KUMMER_2_COMPLEX`).
These are the facts on the fields that Hooley's proof takes from Kummer theory, there for
squarefree k, and the bound that it needs for the discriminant.

These five theorems are proved from HOL Light's library alone. `Extras/check_kummer_fields.ml`
loads the two files, `Extras/kummer_degree.ml`, the file of the degrees below, and
`Extras/kummer_prime_power.ml`, the file of the fields of prime power index at the end of this
subsection, and no other file of this repository: its load has none of the proofs of the
repository and no zeta function.
In the statements K is any number field with such z and t, as in the cyclotomic theorems of HOL
Light: `ring_order K z = k` says that z has the multiplicative order k,
`ring_pow K t k = ring_of_int K a` that t^k is the image of the integer a in K, and
`subfield_generated K {z, t} = K` that z and t generate K as a field. `totally_split`, as in the
count of the primes that split completely above, says that every prime ideal of K that contains
p has the ramification index 1 and the residue degree 1. `(p == 1) (mod k)` is a congruence of
natural numbers, and the second congruence is one of integers.

The degrees of the Kummer fields:

```
KUMMER_DEGREE =
  |- forall K z t k a h s.
       number_field K /\
       z IN ring_carrier K /\
       ring_order K z = k /\
       t IN ring_carrier K /\
       ring_pow K t k = ring_of_int K a /\
       subfield_generated K {z, t} = K /\
       squarefree k /\
       (forall q. prime q ==> ((exists n. a = n pow q) <=> q divides h)) /\
       ODD h /\
       squarefree (num_of_int (abs s)) /\
       (exists c. a = s * c pow 2)
       ==> extension_degree (subfield_generated K {},K) I *
           gcd (h,k) *
           (if EVEN k /\ (s == &1) (mod &4) /\ s divides &k then 2 else 1) =
           k * phi k
```

The degrees (`Extras/kummer_degree.ml`). Let k be squarefree, let a, h and s be as in the
theorems on Artin's conjecture above (h is odd and its prime divisors are the primes q for which
a is a q-th power; s is the squarefree part of a with its sign), and let K = Q(z, t) be
generated by a primitive k-th root of unity z and a k-th root t of a. Then
[K:Q] gcd(h,k) e = k phi(k), where e = 2 if k is even, s == 1 (mod 4) and s divides k, and e = 1
if not: the degree is k phi(k) divided by gcd(h,k) e. For a = 2 it is k phi(k), as
`KUMMER_2_DEGREE` says for every k not divisible by 4. These are the degrees of the fields in
Hooley's proof for a general base. `KUMMER_POWER_DEGREE`, which the check file prints as well,
is a general theorem of Kummer theory: let L be a field, M a subfield of L that contains n n-th
roots of unity, and t an element of L with t^n in M; then t^m lies in M if and only if the
degree of M(t) over M divides m. Four more general theorems of the file are not printed. Let
M = Q(z) with z of the order k. If q is odd and divides k, an integer that is a q-th power in M
is the q-th power of an integer (`CYCLOTOMIC_FIELD_ODD_ROOT_RATIONAL`). Every integer s == 1
(mod 4) that divides k is a square in M, as in every field with an element of the order k
(`CYCLOTOMIC_FIELD_SQRT`, by the quadratic Gauss sums); and if 4 does not divide k, these are
the only integers with |s| squarefree that are squares in M (`CYCLOTOMIC_FIELD_SQRT_CONVERSE`).
The fourth is on ramification: if a number field contains a root of X^2 - (b X + c), where a
prime number p divides b and c and p^2 does not divide c, then every prime ideal of its integers
that contains p has an even ramification index over p (`NUMBER_FIELD_QUADRATIC_EISENSTEIN`).

The file stands on HOL Light's library and `Extras/kummer_fields.ml` alone, so the load of
`Extras/check_kummer_fields.ml` still reads no other proof of the repository. In the statement
`extension_degree (subfield_generated K {},K) I` is the degree [K:Q], as in the theorems above,
and the hypotheses on h and s say what h and s are, as in the theorems on Artin's conjecture. No
constant is defined for the statements.

The degrees of the Kummer fields whose index is a power of a prime:

```
KUMMER_ODD_PRIME_POWER_DEGREE =
  |- forall K z t q j a.
       number_field K /\
       z IN ring_carrier K /\
       ring_order K z = q EXP j /\
       t IN ring_carrier K /\
       ring_pow K t (q EXP j) = ring_of_int K a /\
       subfield_generated K {z, t} = K /\
       prime q /\
       ODD q /\
       ~(exists n. a = n pow q)
       ==> extension_degree (subfield_generated K {},K) I =
           q EXP j * phi (q EXP j)

KUMMER_ODD_PRIME_POWER_DEGREE_POW =
  |- forall K z t q j a.
       number_field K /\
       z IN ring_carrier K /\
       ring_order K z = q EXP j /\
       t IN ring_carrier K /\
       ring_pow K t (q EXP j) = ring_of_int K (a pow q) /\
       subfield_generated K {z, t} = K /\
       prime q /\
       ODD q /\
       ~(j = 0) /\
       ~(exists n. a = n pow q)
       ==> extension_degree (subfield_generated K {},K) I * q =
           q EXP j * phi (q EXP j)

KUMMER_2_POWER_DEGREE =
  |- forall K z t j.
       number_field K /\
       z IN ring_carrier K /\
       ring_order K z = 2 EXP j /\
       t IN ring_carrier K /\
       ring_pow K t (2 EXP j) = ring_of_num K 2 /\
       subfield_generated K {z, t} = K /\
       ~(j = 0)
       ==> extension_degree (subfield_generated K {},K) I =
           (if j = 1 then 2 else if j = 2 then 8 else 2 EXP (2 * j - 2))

KUMMER_4_POWER_DEGREE =
  |- forall K z t j.
       number_field K /\
       z IN ring_carrier K /\
       ring_order K z = 2 EXP j /\
       t IN ring_carrier K /\
       ring_pow K t (2 EXP j) = ring_of_num K 4 /\
       subfield_generated K {z, t} = K /\
       ~(j = 0)
       ==> extension_degree (subfield_generated K {},K) I =
           (if j = 1 then 1 else if j = 2 then 4 else 2 EXP (2 * j - 3))
```

The degrees for an index that is a power of a prime (`Extras/kummer_prime_power.ml`). Let q be a
prime number, k = q^j, and let K = Q(z, t) be a number field generated by a primitive k-th root
of unity z and a k-th root t of an integer, as above. For q odd and t^k = a, where a is not the
q-th power of an integer, [K:Q] = k phi(k). For q odd, j >= 1 and t^k = a^q, with such an a,
[K:Q] q = k phi(k). For q = 2 and t^k = 2 the degree is 2 for j = 1, 8 for j = 2 and 2^(2j-2)
for j >= 3; for q = 2 and t^k = 4 it is 1 for j = 1, 4 for j = 2 and 2^(2j-3) for j >= 3. For
the prime 2 the degrees drop from j = 3 on because the field of the 8th roots of unity has a
square root of 2 (`CYCLOTOMIC_FIELD_SQRT_2`); below the order 8 the cyclotomic fields of 2-power
order have none, and none of them has a fourth root of 2 (`CYCLOTOMIC_FIELD_NO_SQRT_2`,
`CYCLOTOMIC_FIELD_NO_FOURTH_ROOT_2`). These three and the lemma `KUMMER_PRIME_POWER_ORDER`, of
which the four degrees are cases, are stated in the head of the file and are not printed.

These are the fields of Hasse's computation of the densities of the next subsection. The four
theorems are about number fields alone: they use no hypothesis, and they are proved from HOL
Light's library and the two files `Extras/kummer_fields.ml` and `Extras/kummer_degree.ml`, so
that the load of `Extras/check_kummer_fields.ml` still reads no other proof of the repository.
`KUMMER_DEGREE`, above, has the degree for squarefree k; the degree for every index k and every
base is not proved here. Two lemmas of `Extras/kummer_degree.ml` that stood inside a proof are
stated for themselves now, and the new file cites them too: `CYCLOTOMIC_FIELD_INVERSION_ROOTS`
(the Galois group of the field of the k-th roots of unity has an element that commutes with all
its elements and inverts the q-th roots of unity, for every q that divides k) and
`KUMMER_RATIONAL_ROOT_INTEGER` (a rational number whose q-th power is an integer is an integer).
In the statements `q EXP j` and `phi`, Euler's function, are about natural numbers, and
`a = n pow q` is about integers; `ring_of_num K 2` and `ring_of_num K 4` are the numbers 2 and 4
in K. In `KUMMER_ODD_PRIME_POWER_DEGREE_POW` the base is `a pow q`, and the theorem says what
the degree times q is.

### Extras: Hasse's densities of the primes by the order of a number

```
HASSE_TWO_POWER_PLUS_ONE =
  |- exists C.
       forall x.
           &2 <= x
           ==> abs
               (&(CARD
                 {p | prime p /\ &p <= x /\ (exists n. p divides 2 EXP n + 1)}) -
                &17 / &24 *
                real_integral (real_interval [&2,x]) (\u. inv (log u))) <=
               C * sqrt x * log x pow 2

HASSE_ORDER_DIVISIBLE =
  |- forall q a.
       prime q /\ ODD q /\ ~(exists n. a = n pow q)
       ==> (exists C.
                forall x.
                    &2 <= x
                    ==> abs
                        (&(CARD
                          {p | prime p /\
                               &p <= x /\
                               ~(&p divides a) /\
                               (forall n.
                                    (a pow n == &1) (mod &p) ==> q divides n)}) -
                         &q / (&q pow 2 - &1) *
                         real_integral (real_interval [&2,x])
                         (\u. inv (log u))) <=
                        C * sqrt x * log x pow 2)

HASSE_DENSITY_TWO =
  |- ((\N.
         &(CARD {p | prime p /\ p <= N /\ (exists n. p divides 2 EXP n + 1)}) /
         &(CARD {p | prime p /\ p <= N})) --->
    &17 / &24)
   sequentially

HASSE_DENSITY_ODD =
  |- forall q a.
       prime q /\ ODD q /\ ~(exists n. a = n pow q)
       ==> ((\N.
                 &(CARD
                  {p | prime p /\
                       p <= N /\
                       ~(&p divides a) /\
                       (forall n. (a pow n == &1) (mod &p) ==> q divides n)}) /
                 &(CARD {p | prime p /\ p <= N})) --->
            &q / (&q pow 2 - &1))
           sequentially
```

Hasse's densities (`Extras/hasse_density.ml`, on `Extras/hasse_orders.ml`,
`Extras/kummer_prime_power.ml`, `Extras/kummer_split_primes.ml` and
`Extras/artin_primitive_roots.ml`). Let Li(x) be the integral of 1 / log t from 2 to x. The
first statement: the number of the primes p <= x that divide at least one of the numbers
2^n + 1, n >= 0, is (17/24) Li(x) up to C sqrt(x) log(x)^2. These primes are the prime 2 and the
odd primes for which the order of 2 modulo p is even. The second: let q be an odd prime and a an
integer that is not the q-th power of an integer; the number of the primes p <= x that do not
divide a and for which q divides the order of a modulo p is (q / (q^2 - 1)) Li(x) up to
C sqrt(x) log(x)^2, with a constant C that depends on q and a. The third and the fourth: the
proportion of these primes among the primes up to N tends to 17/24 and to q / (q^2 - 1).

These are the densities of H. Hasse: Mathematische Annalen 162 (1965), 74-76, for the odd primes
q, and Mathematische Annalen 166 (1966), 19-23, for the order of 2 and the primes that divide a
number 2^n + 1. Hasse's densities themselves need no hypothesis: the sets are made of countably
many sets of primes that split completely in number fields, each of which has a density by
Chebotarev's theorem. What this repository proves is the count with the error term that the
extended Riemann hypothesis gives, which is a theorem here, and the densities from it; the proof
without hypothesis is not here. That hypothesis, for the Dedekind zeta functions of the fields
Q(zeta_k, a^(1/k)), enters through `KUMMER_SPLIT_COUNT_FIELD` of
`Extras/kummer_split_primes.ml`, the count of the primes that split completely in a Kummer field
in terms of its degree; the degrees are those of the fields of prime power index, above. So the
four statements have no hypothesis. The constants are only said to exist. Not proved here:
Hasse's densities for the q-th powers a, which are other numbers, and for the even orders of the
bases other than 2; and a form of the second count that is uniform in q and a.

The elementary part is in `Extras/hasse_orders.ml`, which needs `Extras/hooley_sieve.ml` and HOL
Light's library alone: for a prime p that does not divide a, with q^j the exact power of q in
p - 1, q divides the order of a modulo p if and only if a^((p-1)/q^j) is not 1 modulo p
(`HASSE_ORDER_POWER_RESIDUE`); a prime divides some 2^n + 1 if and only if it is 2 or the order
of 2 modulo it is even (`HASSE_EVEN_ORDER`); and the decomposition of the primes by the exact
power of q in p - 1 (`HASSE_ORDER_DECOMPOSITION`). The passage from a count with an error term
to a density is one general lemma now, `ARTIN_DENSITY_LIMIT_GENERAL` of
`Extras/artin_primitive_roots.ml`, for any set of primes; the density of Artin's conjecture is
its case (`ARTIN_DENSITY_LIMIT`). Two files of Artin's conjecture are opened for these proofs,
and no statement of them is changed.

In the statements a is an integer: `a pow n` is the power of an integer,
`(a pow n == &1) (mod &p)` a congruence of integers and `&p divides a` the divisibility of
integers. The clause `forall n. (a pow n == &1) (mod &p) ==> q divides n` says that q divides
every exponent n with a^n == 1 (mod p); for a prime p that does not divide a this says that q
divides the order of a modulo p. `~(exists n. a = n pow q)` says that a is not the q-th power of
an integer; it excludes 0, 1 and -1. `p divides 2 EXP n + 1` is about natural numbers, and n = 0
is allowed. `real_integral (real_interval [&2,x]) (\u. inv (log u))` is Li(x), `CARD` the number
of the elements of a finite set, and `(f ---> l) sequentially` the convergence of a real
sequence.

### Extras: Dirichlet L-functions to the right of the critical line

```
GRH_LFUNCTION_HALFPLANE_BOUND =
  |- forall e d.
       &0 < e /\ &0 < d
       ==> (exists C.
                forall q c s.
                    dirichlet_character q c /\
                    ~(c = chi_0 q) /\
                    &1 / &2 + d <= Re s
                    ==> norm (dirichlet_lfunction q c s) <=
                        C * (&q * (abs (Im s) + &2)) rpow e /\
                        norm (inv (dirichlet_lfunction q c s)) <=
                        C * (&q * (abs (Im s) + &2)) rpow e)

GRH_LINDELOF =
  |- forall e.
       &0 < e
       ==> (exists C.
                forall q c t.
                    dirichlet_character q c /\ ~(c = chi_0 q)
                    ==> norm
                        (dirichlet_lfunction q c (Cx (&1 / &2) + ii * Cx t)) <=
                        C * (&q * (abs t + &2)) rpow e)

GRH_LFUNCTION_AT_1_BOUNDS =
  |- exists C.
       &0 < C /\
       (forall q c.
            dirichlet_character q c /\ ~(c = chi_0 q)
            ==> inv (C * log (&q)) <=
                norm (dirichlet_lfunction q c (Cx (&1))) /\
                norm (dirichlet_lfunction q c (Cx (&1))) <= C * log (&q))

GRH_MOBIUS_CHARACTER_SUM =
  |- forall e.
       &0 < e
       ==> (exists C.
                forall q c x.
                    dirichlet_character q c /\ ~(c = chi_0 q) /\ &1 <= x
                    ==> norm
                        (vsum {n | 1 <= n /\ &n <= x}
                        (\n. Cx (mobius n) * c n)) <=
                        C * &q rpow e * x rpow (&1 / &2 + e))
```

Dirichlet L-functions to the right of the critical line (`Extras/lindelof_lfunctions.ml`). In
the usual notation, for a Dirichlet character chi modulo q that is not principal and
s = sigma + it: for every e > 0 and every d > 0, L(s, chi) and 1 / L(s, chi) are
O((q (|t| + 2))^e) uniformly in sigma >= 1/2 + d; L(s, chi) = O((q (|t| + 2))^e) uniformly in
sigma >= 1/2 (`GRH_LINDELOF_HALFPLANE`), and so on the critical line, which is the Lindelof
hypothesis for L(s, chi) in the modulus and in the height together;
L'/L(s, chi) = O(log(q (|t| + 2))) uniformly in sigma >= 1/2 + d
(`GRH_LFUNCTION_LOGDERIV_BOUND`); and 1 / (C log q) <= |L(1, chi)| <= C log q
(`GRH_LFUNCTION_AT_1_LOWER` is the lower bound alone). The constants depend on e and d only, and
in the last statement on nothing: not on q, on chi or on t. The modulus and the height enter
through the product q (|t| + 2), and the statements hold for all real t, since L(s, chi) has no
pole. The character need not be primitive.

These are consequences of the generalized Riemann hypothesis for Dirichlet L-functions, as the
statements on zeta(s) to the right of the critical line are of the Riemann hypothesis
(Titchmarsh, chapter XIV; for L-functions, with the dependence on the modulus, Montgomery and
Vaughan, Multiplicative Number Theory I, chapter 13). The hypothesis is a theorem here
(`ERH_GRH_DIRICHLET_L_CRITICAL_LINE`, above), so the statements have no hypothesis, and they
give no values for the constants. The lower bound for |L(1, chi)| says that L(1, chi) is not
small: for a real character there is no zero of L(s, chi) close to 1, no Siegel zero. Without a
hypothesis the lower bound for real characters is Siegel's theorem, with q^(-e) and a constant
that cannot be computed (`SIEGEL`, `Sieve/siegel.ml` of HOL Light). J. E. Littlewood has, under
the hypothesis, bounds with log log q in the place of log q ("On the class-number of the corpus
P(sqrt(-k))", Proceedings of the London Mathematical Society (2) 27 (1928), 358-372); they are
proved in the next subsection (`GRH_LITTLEWOOD_AT_1`, `Extras/littlewood_lfunctions.ml`), without
his constants.

The fourth statement is on the Moebius function with a character
(`Extras/mobius_character_sums.ml`): for every e > 0 the sum of mu(n) chi(n) over the n <= x is
O(q^e x^(1/2 + e)), with a constant that depends on e alone. `GRH_MOBIUS_CHARACTER_SERIES` says
that the series of mu(n) chi(n) / n^s converges to 1 / L(s, chi) for Re s > 1/2. These are the
statements on the Mertens function and on the series of the Moebius function with a character;
conversely, the convergence of the series for Re s > 1/2 shows that L(s, chi) has no zero there.

### Extras: Littlewood's bounds on the line 1, and the sums of a character

```
LITTLEWOOD_ZETA_LINE_1 =
  |- exists C.
       &0 < C /\
       (forall t.
            &3 <= abs t
            ==> inv (C * log (log (abs t))) <=
                norm (riemann_zeta (Cx (&1) + ii * Cx t)) /\
                norm (riemann_zeta (Cx (&1) + ii * Cx t)) <=
                C * log (log (abs t)))

LITTLEWOOD_ZETA_LOGDERIV =
  |- exists C.
       forall s.
           &1 <= Re s /\ &3 <= abs (Im s)
           ==> norm (complex_derivative riemann_zeta s / riemann_zeta s) <=
               C * log (log (abs (Im s)))

GRH_LITTLEWOOD_AT_1 =
  |- exists C.
       &0 < C /\
       (forall q c.
            dirichlet_character q c /\ ~(c = chi_0 q)
            ==> inv (C * log (log (&q))) <=
                norm (dirichlet_lfunction q c (Cx (&1))) /\
                norm (dirichlet_lfunction q c (Cx (&1))) <=
                C * log (log (&q)))

GRH_LITTLEWOOD_LINE_1 =
  |- exists C.
       &0 < C /\
       (forall q c t.
            dirichlet_character q c /\ ~(c = chi_0 q)
            ==> inv (C * log (log (&q * (abs t + &2)))) <=
                norm (dirichlet_lfunction q c (Cx (&1) + ii * Cx t)) /\
                norm (dirichlet_lfunction q c (Cx (&1) + ii * Cx t)) <=
                C * log (log (&q * (abs t + &2))))

GRH_LITTLEWOOD_LOGDERIV =
  |- exists C.
       forall q c s.
           dirichlet_character q c /\ ~(c = chi_0 q) /\ &1 <= Re s
           ==> norm
               (complex_derivative (dirichlet_lfunction q c) s /
                dirichlet_lfunction q c s) <=
               C * log (log (&q * (abs (Im s) + &2)))

GRH_CHARACTER_SUM_BOUND =
  |- forall e.
       &0 < e
       ==> (exists C.
                forall q c x.
                    dirichlet_character q c /\ ~(c = chi_0 q) /\ &1 <= x
                    ==> norm (vsum {n | 1 <= n /\ &n <= x} c) <=
                        C * &q rpow e * x rpow (&1 / &2 + e))
```

Littlewood's bounds on the line Re s = 1 (`Extras/littlewood_line_one.ml`,
`Extras/littlewood_lfunctions.ml`). In the usual notation, with s = sigma + i t and with a
Dirichlet character chi modulo q that is not principal: there is a constant C > 0 with
1 / (C log log |t|) <= |zeta(1 + i t)| <= C log log |t| for all real t with |t| >= 3; with
1 / (C log log q) <= |L(1, chi)| <= C log log q; and with
1 / (C log log(q (|t| + 2))) <= |L(1 + i t, chi)| <= C log log(q (|t| + 2)) for all real t. So
zeta(1 + i t) and its reciprocal are O(log log |t|), L(1, chi) and its reciprocal are
O(log log q), and the same holds on the whole line 1 with log log(q (|t| + 2)). The logarithmic
derivatives are O(log log) in the closed half-plane Re s >= 1: |zeta'/zeta(s)| <= C log log |t|
for sigma >= 1 and |t| >= 3, and |L'/L(s, chi)| <= C log log(q (|t| + 2)) for sigma >= 1. The
constants depend on nothing: not on q, on chi or on t.

These are bounds of J. E. Littlewood, under the Riemann hypothesis for zeta and under its
generalized form for the L-functions ("On the Riemann zeta-function", Proceedings of the London
Mathematical Society (2) 24 (1926), 175-201; "Mathematical notes (5): On the function
1/zeta(1 + ti)", the same Proceedings (2) 27 (1928), 349-357; "On the class-number of the corpus
P(sqrt(-k))", the same Proceedings (2) 27 (1928), 358-372); see E. C. Titchmarsh, The theory of
the Riemann zeta-function, chapter XIV, and H. L. Montgomery and R. C. Vaughan, Multiplicative
number theory I, chapter 13. Both hypotheses are theorems of this repository
(`RH_MAIN_RIEMANN_HYPOTHESIS`; `ERH_GRH_DIRICHLET_L_ZEROS`, `RH/grh_lfun.ml`), so the statements
have none. Littlewood's theorems have constants in front of log log, as t or q grows:
2 exp(gamma) for zeta(1 + i t) and for L(1, chi), and 12 exp(gamma) / pi^2 for their
reciprocals, with Euler's constant gamma. These constants are not proved here: the statements
say that there is a C, and nothing about its size. No bound for a class number is derived:
neither this repository nor HOL Light's library has the class number formula.

The third statement is sharper than `GRH_LFUNCTION_AT_1_BOUNDS` of the subsection above, which
has log q in the place of log log q; that theorem and `GRH_LFUNCTION_AT_1_LOWER` stay as they
are. The head of `Extras/lindelof_lfunctions.ml`, which is not changed, still says of
Littlewood's bounds that they are not proved here: they are proved in
`Extras/littlewood_lfunctions.ml` now. The fourth statement says in particular that L(s, chi)
has no zero on the line Re s = 1, which is known without a hypothesis. The character need not be
primitive: the bounds have q, not the conductor. The principal character is excluded: its
L-function has the pole of the zeta function at 1.

The last statement is on the sums of a character (`Extras/character_sums.ml`): for every e > 0
there is a constant C, which depends on e alone, such that the sum of chi(n) over the n <= x is
at most C q^e x^(1/2 + e) in absolute value, for every character chi modulo q that is not
principal and every real x >= 1. It is a consequence of the generalized Riemann hypothesis, and
it is `GRH_MOBIUS_CHARACTER_SUM`, above, without the Moebius function. Without a hypothesis the
sums of such a character are at most q in absolute value, the sum over a period being 0, and at
most 2 sqrt(q) (1 + log q) by the inequality of Polya and Vinogradov; HOL Light's library has
both (`NONPRINCIPAL_PARTIAL_SUM_BOUND`, `Sieve/lfun.ml`; `POLYA_VINOGRADOV`,
`Sieve/polya_vinogradov.ml`). A bound of the order of sqrt(q) log log q is known under the
hypothesis; it is not this statement, and it is not proved here.

In the statements `dirichlet_character q c` says that c is a Dirichlet character modulo q and
`chi_0 q` is the principal character, as above; a character other than `chi_0 q` exists only for
q >= 3, so that the logarithms of logarithms are positive. `dirichlet_lfunction q c` is the
L-function of c as a function on the whole plane, and `complex_derivative f s` is the derivative
of f at s. The condition |t| >= 3 of the statements on zeta makes log log |t| positive and keeps
s away from the pole of zeta at 1; the statements on L(s, chi) hold for all real t. Neither
statement on a logarithmic derivative has an upper bound for Re s. `vsum` is the sum of a finite
family of complex numbers, `norm` the absolute value of a complex number, and `x rpow y` is x^y.

### Extras: the least prime with a given quadratic character, and quadratic fields

```
GRH_LEAST_PRIME_CHARACTER_ONE =
  |- exists C.
       forall q c.
           dirichlet_character q c /\
           ~(c = chi_0 q) /\
           (forall n. real (c n))
           ==> (exists p.
                    prime p /\ &p <= C * log (&q) pow 2 /\ c p = Cx (&1))

QUADRATIC_FIELD_LEAST_SPLIT_PRIME =
  |- exists C.
       forall d.
           ~(exists m. d = m pow 2)
           ==> (exists p.
                    prime p /\
                    ~(p = 2) /\
                    ~(&p divides d) /\
                    &p <= C * log (&4 * abs (real_of_int d)) pow 2 /\
                    (exists x. (x pow 2 == d) (mod &p)))

QUADRATIC_FIELD_LEAST_INERT_PRIME =
  |- exists C.
       forall d.
           ~(exists m. d = m pow 2)
           ==> (exists p.
                    prime p /\
                    ~(p = 2) /\
                    &p <= C * log (&4 * abs (real_of_int d)) pow 2 /\
                    ~(exists x. (x pow 2 == d) (mod &p)))
```

The least prime at which a real character is 1 (`Extras/least_prime_residue.ml`): there is a
constant C such that for every real Dirichlet character chi modulo q that is not principal some
prime p <= C log(q)^2 has chi(p) = 1. `GRH_LEAST_PRIME_CHARACTER_NONRESIDUE` is its companion:
for every character chi modulo q that is not principal, real or not, some prime p < q with
p <= C log(q)^2 has a value chi(p) other than 0 and 1; it is `GRH_LEAST_CHARACTER_NONRESIDUE`,
above, with a prime. For the Legendre symbol modulo an odd prime p they say that some prime
r <= C log(p)^2 other than p is a square modulo p (`LEAST_PRIME_QUADRATIC_RESIDUE`), and that
some prime r < p with r <= C log(p)^2 is not (`LEAST_PRIME_QUADRATIC_NONRESIDUE`: Ankeny's
theorem with a prime). `real` (`Multivariate/complex_algebra.ml` of HOL Light) says that a
complex number is real; a character with real values has the values -1, 0 and 1 only. In the
first statement p need not be below q: for q = 3 the least such prime is 7.

The second and the third statement are on quadratic fields (`Extras/quadratic_field_primes.ml`):
for every integer d that is not a square, some odd prime p <= C log(4 |d|)^2 that does not
divide d has d as a square modulo p, and some odd prime p <= C log(4 |d|)^2 has not. For an odd
prime p that does not divide d, "d is a square modulo p" says that p splits in the field
Q(sqrt d), and "d is not a square modulo p" that p is inert: every quadratic field has a prime
that splits and a prime that is inert up to C log(4 |d|)^2.
`QUADRATIC_FIELD_LEAST_SPLIT_PRIME_IDEAL` and `QUADRATIC_FIELD_LEAST_INERT_PRIME_IDEAL` say this
with the prime ideals of the ring of integers of a quadratic field, by the decomposition law of
HOL Light (`QUADRATIC_FIELD_ODD_PRIME`, `ANT/quadratic_split.ml`). The first pair is for every
integer d that is not a square, not only for a squarefree one; for squarefree d the number 4 |d|
is the absolute value of the discriminant of the field or four times it.

These are cases of the bounds for the least prime ideal with a given Frobenius class under the
generalized Riemann hypothesis, which go back to Lagarias and Odlyzko (1977); for bounds with
explicit constants see Bach and Sorenson (1996). For a quadratic field they need Dirichlet
characters only, and the method is that of Ankeny's theorem. The hypothesis for Dirichlet
L-functions is a theorem here, so the statements have no hypothesis. Each constant C is the same
for all moduli, all characters and all d; no value is given for it.

### What has to be trusted

- HOL Light's kernel and its three axioms.
- The statements, and the definitions of the constants in them. For the Riemann hypothesis,
  the theorem for number fields and the forms for Dirichlet L-functions these are definitions
  of HOL Light's library alone: `riemann_zeta` and `dirichlet_lfunction`
  (`Multivariate/zeta.ml`), `dirichlet_character` (`100/dirichlet.ml`), `primitive_character`
  (`Sieve/characters.ml`), `number_field` (`ANT/numfield.ml`) and `dedekind_zeta`
  (`ANT/dedekind_zeta.ml`). The statements of Beal's conjecture, of Fermat's Last Theorem and
  of Catalan's conjecture use only the arithmetic of the natural numbers, the second form of
  Catalan's conjecture also that of the integers. The abc conjecture adds the two definitions
  shown above, and its third form `abc_quality` (`ABC/abc_conjecture.ml`). Its twenty
  consequences in `Extras/` use constants of HOL Light alone: `FINITE`, `INFINITE`, `FACT`, `prime`
  and `coprime` of its core, `rational` (`Library/floor.ml`) and `rpow`
  (`Multivariate/transcendentals.ml`), and the eleven that are printed last besides them `CARD` and
  `divides` of its core, `log` and `fib` (`Examples/gcdrecurrence.ml`).
  Roth's theorem and the three theorems with it use `integer`, `FINITE` and `CARD` of the core,
  `rational` and `rpow`, and `ABC_APP_LANGEVIN` the definition `abc_radical` shown above.
  The forms for Hecke
  characters and for abelian extensions use HOL Light's `rational_field`
  (`Library/fieldtheory.ml`) and definitions of this repository
  (`finite_order_hecke_character`, `FLT/heckechar.ml`; `erh_hecke_l`, `RH/erh_hecke_l.ml`;
  `artin_abelian_lseries`, `FLT/artinabelian.ml`), and so do the theorems on Diophantine sets
  (`rational_field`; `diophantine`, `Elliptic/diophantine.ml`; `zval_real`,
  `Elliptic/h10nonstd.ml`; for the link to logic `zcode` and `delta1`,
  `Elliptic/h10zundec.ml`) and the criterion for congruent numbers (`congruent_number`,
  `Elliptic/congruent.ml`; `genus_class_number`, `Elliptic/tyzgenus.ml`; `tyz7_genus_sum`,
  `Elliptic/tyzgenus7.ml`). The statement on Mazur's conjecture uses HOL Light's general topology
  (`euclidean_space`, `subtopology`, `closure_of` and `connected_components_of`,
  `Multivariate/metric.ml`), `rational`, and `zvars` and `zval_real` (`Elliptic/h10nonstd.ml`).
  The statements of von Koch's theorem and of the two classical forms use constants of HOL Light
  alone: `sqrt`, `CARD` and `prime` of its core, `mangoldt` (`Examples/mangoldt.ml`), `log`,
  `rpow` and `cpow` (`Multivariate/transcendentals.ml`), `real_integral`
  (`Multivariate/realanalysis.ml`), `real_interval` and `from` (`Multivariate/misc.ml`), `sums`
  (`Multivariate/topology.ml`), `riemann_xi` (`Multivariate/zeta_functional_equation.ml`) and
  `riemann_zeta`.
  The two statements of Szpiro's conjecture stand on definitions of this repository: `ec_disc`
  (`Elliptic/ecgroup.ml`), `ec_mindisc` and `ec_conductor` (`Extras/tate_algorithm.ml`),
  `ec_semistable_at` (`Extras/tate_restored_minimal.ml`), and under them the changes of variables
  of a Weierstrass equation, the minimal models, the reduction types, Tate's algorithm and the
  Kodaira types (`Extras/tate_algorithm.ml`, `Extras/tate_restored_minimal.ml`,
  `Extras/tate_restored_kodaira.ml`, `Extras/tate_restored_misc.ml`, `Elliptic/ecmorph.ml`);
  `Extras/check_szpiro.ml` prints 16 of them. That `ec_conductor` is the conductor of the curve is
  not proved: its exponent is Ogg's formula by definition, and the theorem of Ogg and Saito is not
  formalized here.
  The statements on the Lindelof hypothesis, on the Mertens function and on the gaps between
  primes use constants of HOL Light alone, as those of von Koch's theorem do: besides the
  constants named there, `mobius` (`Library/multiplicative.ml`) and `real_sums`
  (`Multivariate/realanalysis.ml`).
  The statements on primes in arithmetic progressions, on the least quadratic non-residue and on
  Miller's test use constants of HOL Light alone as well: besides those named above, `chi_0`
  (`100/dirichlet.ml`), `phi` (`Library/pocklington.ml`), `miller_rabin_pseudoprime`
  (`Examples/miller_rabin.ml`) and `jacobi` (`Library/jacobi.ml`).
  The statements of Mertens's theorems, on the logarithmic derivative of zeta, on the Liouville
  function, on the L-functions to the right of the critical line and on the least prime with a
  given quadratic character use constants of HOL Light alone as well: besides those named above,
  `product` and `nsum` of its core, `index` (`Library/prime.ml`), `complex_derivative`
  (`Multivariate/canal.ml`), `real` (`Multivariate/complex_algebra.ml`) and the integers. So do
  the statements on prime ideals and on quadratic fields, which stand on HOL Light's algebraic
  number theory: `number_field` and `ring_of_integers` (`ANT/numfield.ml`),
  `number_field_discriminant` (`ANT/discriminant.ml`), `ideal_norm` (`ANT/ideal_norm.ml`),
  `totally_split` (`ANT/splitting_types.ml`), `ideal_prod` (`ANT/ideal_arith.ml`),
  `extension_degree` and `subfield_generated` (`Library/fieldtheory.ml`), `galois_extension`
  (`Library/galois.ml`), `squarefree` (`Library/pocklington.ml`), and `prime_ideal`,
  `ideal_generated`, `integer_ring` and the other constants of rings (`Library/ringtheory.ml`).
  The first statement on the 4-full numbers uses only the arithmetic of the natural numbers; the
  second has one definition of this repository, `beal_full` (`Beal/beal_primitive_sum.ml`).
  The statements on the theorem of Frobenius, on the prime ideals in short intervals, on Artin's
  conjecture and on the Kummer fields use constants of HOL Light alone as well: besides those
  named above, `order` (`Library/pocklington.ml`), `galois_group` (`Library/galois.ml`),
  `group_carrier`, `subgroup_generated` and `group_conjugation` (`Library/grouptheory.ml`),
  `frobenius_element` (`ANT/decomposition.ml`), `unramified` (`ANT/splitting_types.ml`),
  `ring_order` (`Library/ringtheory.ml`), `complex_ring` (`Multivariate/complex_ring.ml`), `root`,
  `cexp` and `pi` (`Multivariate/transcendentals.ml`), `sequentially` (`Multivariate/metric.ml`),
  and `has_real_derivative`, `atreal`, `real_continuous_on` and the limit of a real sequence
  (`Multivariate/realanalysis.ml`).
  The statements on the least primitive root of a prime and of the Riemann-von Mangoldt formula
  use constants of HOL Light alone as well: the first those named above, the second besides them
  `minimal` of its core and `higher_complex_derivative` (`Multivariate/canal.ml`).
  The statements on Artin's conjecture for every base and on the degrees of the Kummer fields use
  constants of HOL Light alone as well: besides those named above, `gcd`, `ODD`, `EVEN` and
  `num_of_int` of its core.
  The statements on the determinant of Redheffer's matrix, on Mertens's third theorem and on the
  Farey fractions use constants of HOL Light alone as well: besides those named above, `ring_det`
  (`Library/ring_det.ml`), `real_ring` (`Library/ringtheory.ml`), `euler_mascheroni`
  (`Multivariate/gamma.ml`), `exp` and `cos` (`Multivariate/transcendentals.ml`), and `divides`
  and `DIV` of its core.
  The statements on the zeros of Dirichlet L-functions use constants of HOL Light alone as well:
  those of the statements of the Riemann-von Mangoldt formula, with `dirichlet_lfunction` in the
  place of `riemann_zeta`, and `primitive_character`, `chi_0` and `exp`, which are named above.
  The statements of the theorems of Landau and of Gronwall use constants of HOL Light alone as
  well: `phi`, `euler_mascheroni`, `exp` and `log`, which are named above, and `sigma`
  (`Library/multiplicative.ml`).
  The statements on the series of Riesz and of Hardy and Littlewood, on the squarefree numbers, on
  the zeros of zeta in short intervals, on Littlewood's bounds, on the sums of a character, on the
  powerful values of polynomials and on the prime factors of 2^n - 1 use constants of HOL Light
  alone as well: besides those named above, `real_summable` and `real_infsum`
  (`Multivariate/realanalysis.ml`), `at_posinfinity` (`Multivariate/topology.ml`) and `vsum`
  (`Multivariate/vectors.ml`).
  The statements on the conjecture of Schinzel and Tijdeman for at least three simple roots and on
  the zeros of Dirichlet L-functions in short intervals use constants of HOL Light alone as well,
  all of them named above: `rational` and `CARD` among them.
  The statements on Littlewood's bounds near the critical line, on the Mertens and the Liouville
  function with his bound, on the zeros counted with his remainder and on their gaps use constants
  of HOL Light alone as well, all of them named above: `riemann_zeta`, `complex_derivative`,
  `mobius`, `index`, `sqrt`, `exp` and `log` among them.
  The statements on the order of zeta in the critical strip and on its moments, on the primes in
  short intervals, on the numbers of Maslanka, of Cramer's mean value theorem, on the Kummer
  fields of prime power index, on Hasse's densities and on the divisor problems of Piltz and of
  Dirichlet use constants of HOL Light alone as well: besides those named above, `binom`
  (`Library/binomial.ml`), `real_integrable_on` (`Multivariate/realanalysis.ml`), `ring_of_num`
  (`Library/ringtheory.ml`), `tau` (`Library/multiplicative.ml`) and `nproduct` of its core.
  The statements on Landau's formula, on the explicit formula with a sharp cut, on the theorem of
  Mason and Stothers, on Littlewood's theorems for Dirichlet L-functions, on Selberg's theorem, on
  the zeros of xi with Li's criterion and on the squarefree values of polynomials use constants of
  HOL Light alone as well: besides those named above (`riemann_xi`, `cexp`, `squarefree`,
  `product` and `sequentially` among them), `real_measurable` and `real_measure`
  (`Multivariate/realanalysis.ml`), `cproduct` (`Multivariate/complex_algebra.ml`), `clog`
  (`Multivariate/transcendentals.ml`), and `MAX` of its core.
  The statements on the gaps between consecutive primes, on the values of xi and zeta, on Cramer's
  mean value theorem with its constant and Schmidt's theorem, on Nicolas's inequality, on the
  primes that are not Wall-Sun-Sun primes, on the non-Wieferich primes in arithmetic progressions
  and on the squarefree numbers in short intervals use constants of HOL Light alone as well, all
  of them named above: `minimal`, `vsum`, `clog`, `riemann_xi`, `complex_derivative`,
  `real_integrable_on`, `mangoldt`, `product`, `nproduct`, `phi`, `fib`, `squarefree`, `rpow` and
  `INFINITE` among them.

### What the check files print

`check.ml` prints these theorems and the others that the top files of the proofs
prove, each with the number of its hypotheses, and then the axioms of the session:

```
BEAL_CONJECTURE =
  |- forall a b c x y z.
       0 < a /\
       0 < b /\
       0 < c /\
       3 <= x /\
       3 <= y /\
       3 <= z /\
       a EXP x + b EXP y = c EXP z
       ==> (exists p. prime p /\ p divides a /\ p divides b /\ p divides c)
hypotheses of the theorem: 0
...
axioms of the session: 3
  |- exists f. ONE_ONE f /\ ~ONTO f
  |- forall P x. P x ==> P ((@) P)
  |- forall t. (\x. t x) = t
```

The table in the next section has the number of the theorems that each check file prints.
`Extras/check_szpiro.ml` prints, after its two theorems, 16 definitions on which their statements
stand.

## Loading the proofs

You need HOL Light at commit `c5a0d88b2` or later,
built in the usual way so that it has its script `hol.sh`. This repository holds only its own
files. The files of HOL Light's library that the proofs read are loaded from HOL Light itself:
HOL Light looks for a file first in the current directory and then in its own, so it must be
started in the root of this repository. No `.ml` file of this repository stands at the path
of a file of HOL Light.

The recommended way loads the proofs while HOL Light starts:

```
cd ATG
HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
```

`init.ml` loads HOL Light and then `check.ml`, which loads the proofs (`make.ml`) and
prints the theorems as above. One proof alone:

```
HOL_CHECK=RH/check.ml                            HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=ABC/check.ml                           HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=H10/check.ml                           HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Beal/check.ml                          HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_fermat.ml                 HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_catalan.ml                HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_abc_consequences.ml       HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_mazur.ml                  HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_von_koch.ml               HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_rh_forms.ml               HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_abc_consequences_belyi.ml HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_szpiro.ml                 HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_lindelof.ml               HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_mertens.ml                HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_prime_gaps.ml             HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_primes_in_progressions.ml HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_least_nonresidue.ml       HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_miller.ml                 HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_prime_ideal.ml            HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_lindelof_lfunctions.ml    HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_quadratic_field_primes.ml HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_consecutive_fourfull.ml   HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_kummer_fields.ml          HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_artin.ml                  HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_prime_ideals_short.ml     HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_least_primitive_root.ml   HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_zero_counting.ml          HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_franel_landau.ml          HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_lfunction_zeros.ml        HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_landau_gronwall.ml        HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_riesz.ml                  HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_squarefree.ml             HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_littlewood.ml             HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_abc_powers.ml             HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_littlewood_critical.ml    HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_zero_gaps.ml              HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_cramer.ml                 HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_hasse.ml                  HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_piltz.ml                  HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_landau.ml                 HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_explicit_formula.ml       HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_mason_stothers.ml         HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_littlewood_lfunctions.ml  HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_selberg.ml                HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_li_criterion.ml           HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
HOL_CHECK=Extras/check_nicolas.ml                HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh
```

The link of Hilbert's tenth problem over Q to logic is not part of these loads: `make.ml`,
`check.ml` and `H10/check.ml` do not read its files. `H10/check_undecidability.ml` loads
`H10/hilbert_tenth_over_q.ml` and then `H10/undecidability.ml` and prints the three theorems
of that file (`HOL_CHECK=H10/check_undecidability.ml` in the line above).

While a load runs, HOL Light prints the progress lines of its provers but not the theorems.
At the end you are at the prompt of HOL Light with the proofs loaded: every theorem can be
used as in any session. If a load fails, the prompt appears as well, with an error in the
place of the theorems. For a batch run give HOL Light an empty standard input
(`... /path/to/hol-light/hol.sh < /dev/null`); it then exits when the load has ended.

The loads and the repository in numbers (OCaml 4.14.1, bytecode, one core for each
load; the machine ran other loads at the same time, at times more of them than it has
cores, so the times are upper bounds; lines are counted as they stand, with comments and
blank lines):

| | check file | theorems printed | files of the repository | their lines | files of HOL Light | their lines | seconds | peak memory |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| the Riemann hypothesis, ERH and the forms of GRH | `RH/check.ml` | 67 | 1,206 | 583,989 | 171 | 707,013 | 5,427 | 1.5 GB |
| the abc conjecture | `ABC/check.ml` | 6 | 528 | 252,638 | 128 | 626,598 | 2,225 | 1.0 GB |
| Hilbert's tenth problem over Q | `H10/check.ml` | 11 | 895 | 452,645 | 266 | 812,682 | 4,766 | 1.4 GB |
| Beal's conjecture | `Beal/check.ml` | 3 | 1,050 | 546,594 | 180 | 701,262 | 10,947 | 5.0 GB |
| Fermat's Last Theorem without the searches | `Extras/check_fermat.ml` | 1 | 902 | 493,880 | 178 | 699,611 | 3,526 | 1.4 GB |
| Catalan's conjecture | `Extras/check_catalan.ml` | 2 | 904 | 495,367 | 232 | 741,123 | 3,886 | 1.4 GB |
| consequences of the abc conjecture | `Extras/check_abc_consequences.ml` | 20 | 544 | 257,763 | 130 | 628,204 | 2,385 | 1.1 GB |
| Mazur's conjecture is false | `Extras/check_mazur.ml` | 2 | 896 | 452,910 | 266 | 812,682 | 4,806 | 1.4 GB |
| von Koch's theorem and Mertens's theorems | `Extras/check_von_koch.ml` | 10 | 836 | 362,273 | 132 | 630,031 | 2,886 | 1.2 GB |
| two classical forms of the Riemann hypothesis | `Extras/check_rh_forms.ml` | 5 | 830 | 353,942 | 128 | 626,598 | 2,845 | 1.1 GB |
| Roth's theorem, and Mordell's conjecture for hyperelliptic curves | `Extras/check_abc_consequences_belyi.ml` | 4 | 538 | 256,770 | 132 | 651,914 | 2,646 | 1.1 GB |
| Szpiro's conjecture | `Extras/check_szpiro.ml` | 2 | 589 | 302,720 | 191 | 713,666 | 3,106 | 1.2 GB |
| the Lindelof hypothesis | `Extras/check_lindelof.ml` | 5 | 834 | 361,230 | 129 | 628,025 | 3,026 | 1.2 GB |
| the Mertens function, the series of the Moebius function, the Liouville function and Redheffer's matrix | `Extras/check_mertens.ml` | 9 | 837 | 362,281 | 129 | 628,025 | 2,966 | 1.1 GB |
| Cramer's theorem on the gaps between primes | `Extras/check_prime_gaps.ml` | 5 | 837 | 362,421 | 132 | 630,031 | 3,066 | 1.2 GB |
| primes in arithmetic progressions | `Extras/check_primes_in_progressions.ml` | 5 | 1,207 | 591,526 | 179 | 716,800 | 4,946 | 1.5 GB |
| the least quadratic non-residue | `Extras/check_least_nonresidue.ml` | 2 | 1,205 | 590,158 | 174 | 709,712 | 4,886 | 1.5 GB |
| Miller's primality test | `Extras/check_miller.ml` | 4 | 1,207 | 591,143 | 176 | 711,460 | 4,926 | 1.5 GB |
| the prime ideal theorem and the theorem of Frobenius | `Extras/check_prime_ideal.ml` | 9 | 1,209 | 595,600 | 177 | 713,762 | 4,327 | 1.5 GB |
| Dirichlet L-functions to the right of the critical line | `Extras/check_lindelof_lfunctions.ml` | 8 | 1,210 | 594,425 | 172 | 708,440 | 4,906 | 1.6 GB |
| the least prime with a given quadratic character | `Extras/check_quadratic_field_primes.ml` | 8 | 1,209 | 592,678 | 182 | 719,588 | 5,046 | 1.5 GB |
| no two consecutive 4-full numbers | `Extras/check_consecutive_fourfull.ml` | 2 | 905 | 496,293 | 232 | 741,123 | 4,808 | 1.5 GB |
| the Kummer fields | `Extras/check_kummer_fields.ml` | 11 | 5 | 4,293 | 96 | 515,254 | 1,145 | 1.2 GB |
| Artin's conjecture on primitive roots | `Extras/check_artin.ml` | 10 | 1,215 | 601,369 | 189 | 724,798 | 4,306 | 1.6 GB |
| prime ideals of degree one in short intervals | `Extras/check_prime_ideals_short.ml` | 6 | 1,210 | 597,495 | 173 | 709,526 | 5,067 | 1.5 GB |
| the least primitive root of a prime | `Extras/check_least_primitive_root.ml` | 3 | 1,206 | 591,935 | 180 | 716,635 | 4,986 | 1.5 GB |
| the Riemann-von Mangoldt formula, the zeros in short intervals, and the n-th zero | `Extras/check_zero_counting.ml` | 7 | 837 | 364,663 | 129 | 628,025 | 3,166 | 1.2 GB |
| the Farey fractions and the theorem of Franel and Landau | `Extras/check_franel_landau.ml` | 4 | 837 | 362,886 | 130 | 629,025 | 3,046 | 1.2 GB |
| the zeros of Dirichlet L-functions counted | `Extras/check_lfunction_zeros.ml` | 4 | 1,211 | 596,594 | 172 | 708,440 | 4,987 | 1.5 GB |
| Mertens's third theorem, and the extreme orders of Euler's function and of the sum of the divisors | `Extras/check_landau_gronwall.ml` | 3 | 3 | 2,402 | 53 | 389,912 | 905 | 0.9 GB |
| the series of Riesz and of Hardy and Littlewood | `Extras/check_riesz.ml` | 6 | 840 | 364,200 | 129 | 628,025 | 3,066 | 1.2 GB |
| the squarefree numbers | `Extras/check_squarefree.ml` | 5 | 837 | 362,763 | 129 | 628,025 | 3,106 | 1.2 GB |
| Littlewood's bounds on the line 1, and the sums of a character | `Extras/check_littlewood.ml` | 6 | 1,213 | 597,085 | 172 | 708,440 | 5,027 | 1.5 GB |
| powerful values of polynomials, and the prime factors of 2^n - 1 | `Extras/check_abc_powers.ml` | 11 | 535 | 260,735 | 157 | 686,176 | 2,945 | 1.2 GB |
| Littlewood's bounds near the critical line, and the Mertens function | `Extras/check_littlewood_critical.ml` | 10 | 847 | 374,622 | 129 | 628,025 | 3,127 | 1.2 GB |
| the zeros counted with Littlewood's remainder, and their gaps | `Extras/check_zero_gaps.ml` | 5 | 846 | 374,669 | 129 | 628,025 | 3,146 | 1.2 GB |
| Cramer's mean value theorem | `Extras/check_cramer.ml` | 3 | 861 | 388,324 | 129 | 628,025 | 3,145 | 1.3 GB |
| Hasse's densities of the primes by the order of a number | `Extras/check_hasse.ml` | 4 | 1,216 | 602,325 | 189 | 724,798 | 4,366 | 1.6 GB |
| the divisor problems of Piltz and of Dirichlet | `Extras/check_piltz.ml` | 2 | 839 | 364,001 | 149 | 655,288 | 3,266 | 1.2 GB |
| Landau's formula for the zeros of the zeta function | `Extras/check_landau.ml` | 3 | 852 | 380,400 | 129 | 628,025 | 3,127 | 1.2 GB |
| the explicit formula of von Mangoldt with a sharp cut | `Extras/check_explicit_formula.ml` | 1 | 851 | 379,967 | 129 | 628,025 | 3,187 | 1.2 GB |
| the theorem of Mason and Stothers, and Fermat for polynomials | `Extras/check_mason_stothers.ml` | 2 | 2 | 986 | 31 | 352,324 | 786 | 0.9 GB |
| Littlewood's bounds and counts for Dirichlet L-functions | `Extras/check_littlewood_lfunctions.ml` | 9 | 1,223 | 607,868 | 172 | 708,440 | 5,047 | 1.5 GB |
| Selberg's theorem on primes in almost all short intervals | `Extras/check_selberg.ml` | 7 | 860 | 387,949 | 132 | 630,031 | 3,165 | 1.3 GB |
| the zeros of xi: partial fractions, Hadamard's product, Li's criterion | `Extras/check_li_criterion.ml` | 9 | 848 | 372,804 | 129 | 628,025 | 3,025 | 1.2 GB |
| Nicolas's inequality for the products of the first primes | `Extras/check_nicolas.ml` | 2 | 862 | 387,844 | 137 | 634,635 | 3,205 | 1.3 GB |
| all the proofs in one session | `check.ml` | 322 | 2,701 | 1,335,326 | 312 | 860,437 | 19,829 | 6.6 GB |
| the link to logic (optional; after `H10/hilbert_tenth_over_q.ml`, which the load has first) | `H10/check_undecidability.ml` | 3 | 901 | 459,852 | 267 | 813,388 | 4,786 | 1.5 GB |
| the files of the repository (`doc/LAYOUT.md`) | | | 2,706 | 1,416,709 | | | | |
| of them cut down | | | 1,244 | | | | | |

HOL Light is kept working back to OCaml 4.05, and the proofs load there as well (OCaml 4.05.0
with camlp5 7.10): each of the forty-eight loads ends with the theorems printed above and the same
three axioms. They need more memory there: between 15 and 30 GB for Beal's conjecture alone and
for all the proofs in one session, and less than 6 GB for each of the other forty-six.
The forty-eight loads have also been made on OCaml 5.4.0, the OCaml of the re-check with HOLTrace
(below): the same theorems and axioms, in about the same time.

The load of `H10/check.ml` contains the proof of the abc conjecture, and `RH/check.ml` loads
the Riemann hypothesis first, then the theorem for number fields and the forms of GRH.
The load of `Extras/check_abc_consequences.ml` is that of the proof of the abc conjecture and
22 seconds more, and the load of `Extras/check_mazur.ml` that of the proof for
Hilbert's tenth problem and less than a second more.
The file of the powerful terms, `Extras/abc_app_powerful_terms.ml`, reads
`Examples/gcdrecurrence.ml` of HOL Light for the Fibonacci sequence and hides the names `fib`,
`pellx` and `pelly` of that file again at its end, since a file that the joint load reads later
has a variable of the name fib; the statement is printed with `fib`.
The file of the primes that are not Wall-Sun-Sun primes, `Extras/abc_app_wall_sun_sun.ml`, does
the same, and its two statements are printed with `fib` as well.
The load of `Extras/check_von_koch.ml` is that of `RH/riemann_hypothesis.ml` and
74 seconds more, for four files of HOL Light's `Sieve/`, the four files of the
proof and the three files of Mertens's theorems, and the load of `Extras/check_rh_forms.ml` that of
`RH/riemann_hypothesis.ml` and about a second more.
The load of `Extras/check_abc_consequences_belyi.ml` is that of the proof of the abc conjecture
and 332 seconds more, most of them for HOL Light's `100/transcendence.ml`: beyond that
proof it reads five files of `ABC/` that the proof for Hilbert's tenth problem loads as well,
four files of HOL Light and five files of `Extras/`.
The load of `Extras/check_szpiro.ml` is that of the proof of the abc conjecture and
731 seconds more: beyond that proof it reads 52 files of the repository that the proof for
Hilbert's tenth problem loads as well, 47 of them of `Elliptic/`, 63 files of HOL Light and
nine files of `Extras/`.
The loads of `Extras/check_lindelof.ml`, `Extras/check_mertens.ml` and `Extras/check_prime_gaps.ml`
are that of `RH/riemann_hypothesis.ml` and 62, 63 and 84 seconds more: the first
reads three of the four files of the proof of von Koch's theorem, HOL Light's `Sieve/perron.ml`
and two files of its own, the second the same and five files of its own, and the third the
whole load of von Koch's theorem and four files of `Extras/`: two of Cramer's theorem,
`Extras/primes_short_intervals.ml` and `Extras/log_power_bound.ml`, a lemma on HOL Light's library
alone.
The loads of `Extras/check_primes_in_progressions.ml`, `Extras/check_least_nonresidue.ml` and
`Extras/check_miller.ml` contain those of `RH/riemann_hypothesis.ml` and of `RH/grh_lfun.ml`,
which has the theorem for number fields under it, and take 145, 78 and 98 seconds more:
beyond them the first reads eight files of `Extras/` and eight of HOL Light, the second six and
three, and the third eight and five. Each reads `Extras/von_koch_cesaro.ml`, and the first all
four files of the proof of von Koch's theorem, the other two three of them.
The load of `Extras/check_prime_ideal.ml` contains those of `RH/riemann_hypothesis.ml` and of
`RH/extended_riemann_hypothesis.ml` and takes 152 seconds more: beyond them it reads
five files of its own, five files of von Koch's theorem, four files of `RH/` with the theorem
for number fields in the form that it cites, and nine files of HOL Light.
The loads of `Extras/check_lindelof_lfunctions.ml` and `Extras/check_quadratic_field_primes.ml`
contain those of `RH/riemann_hypothesis.ml` and of `RH/grh_lfun.ml` and take 91 and 170
seconds more; the first contains the loads of the Lindelof hypothesis and of the series of the
Moebius function, the second those of von Koch's theorem and of the least quadratic non-residue.
The load of `Extras/check_consecutive_fourfull.ml` is that of the proof of Catalan's conjecture
and 70 seconds more, for one file.
The loads of `Extras/check_artin.ml` and `Extras/check_prime_ideals_short.ml` contain that of
`Extras/least_prime_ideal.ml`, the first top file of the prime ideal theorem, and take 131 and 22
seconds more: beyond it the first reads eight files of `Extras/`, the three files of the Kummer
fields among them, and 16 files of HOL Light, the second three files of `Extras/`.
The load of `Extras/check_kummer_fields.ml` contains no other load and none of the proofs: it reads
four files of `Extras/` and 96 files of HOL Light, `ANT/gauss_sum.ml` among them.
The load of `Extras/check_least_primitive_root.ml` contains those of `RH/riemann_hypothesis.ml` and
of `RH/grh_lfun.ml` and takes 146 seconds more: beyond them it reads seven files of `Extras/`
and nine files of HOL Light's `Sieve/`, among them `Sieve/linear.ml`, `Sieve/jurkat.ml` and
`Sieve/dde.ml`, the files of the linear sieve.
The load of `Extras/check_zero_counting.ml` contains that of `Extras/lindelof_hypothesis.ml`, the
top file of the Lindelof hypothesis, and takes 20 seconds more, for three files of `Extras/`.
The load of `Extras/check_franel_landau.ml` is that of `RH/riemann_hypothesis.ml` and
74 seconds more: beyond it the load reads eight files of `Extras/`, five of which the load of
`Extras/check_mertens.ml` reads as well, and two files of HOL Light's `Sieve/`.
The load of `Extras/check_lfunction_zeros.ml` contains those of `Extras/zero_counting.ml`, the top
file of the Riemann-von Mangoldt formula, and of `RH/grh_lfun.ml` and takes 25 seconds more,
for five files of `Extras/`.
The load of `Extras/check_landau_gronwall.ml` contains no other load and none of the proofs: it
reads two files of `Extras/` and 53 files of HOL Light.
The loads of `Extras/check_riesz.ml` and `Extras/check_squarefree.ml` are that of
`RH/riemann_hypothesis.ml` and 75 and 65
seconds more: beyond it the first reads eleven files of `Extras/`, seven of which the load of
`Extras/check_mertens.ml` reads as well, and HOL Light's `Sieve/perron.ml`, the second eight, six
of them of that load, and the same file of HOL Light.
The load of `Extras/check_littlewood.ml` contains those of `RH/riemann_hypothesis.ml` and of
`RH/grh_lfun.ml` and takes 112 seconds more: beyond them it reads 14
files of `Extras/`, nine of which the load of `Extras/check_lindelof_lfunctions.ml` reads as well,
and HOL Light's `Sieve/perron.ml`.
The load of `Extras/check_abc_powers.ml` does not contain that of the proof of the abc conjecture,
as the loads of the other consequences of abc do: its four files reach the conjecture through
`ABC/abc_app_lib.ml`, which needs `ABC/abc_rational_deduction.ml`, the file of the theorem
`ABC_RATIONAL_REDUCTION`, and not the top file `ABC/abc_conjecture.ml`. It contains the load of
`ABC/abc_rational_deduction.ml`, which has 521 of the 527 files of the repository in the load of
`ABC/abc_conjecture.ml`: not that top file and five files below it. Beyond them it reads five
files of `ABC/` that the proof for Hilbert's tenth problem loads as well, eight files of `Extras/`
and 29 files of HOL Light, 22 of them of its `Sieve/`; these files take
561 seconds. Two of the eight, `Extras/prime_square_sieve.ml` and
`Extras/squarefree_values_sieve.ml`, the files of the sieve for the squarefree values, read no
other file of this repository.
The loads of `Extras/check_littlewood_critical.ml` and `Extras/check_zero_gaps.ml` contain that
of `Extras/lindelof_hypothesis.ml`, the top file of the Lindelof hypothesis, and take
80 and 84 seconds more: beyond
it the first reads thirteen files of `Extras/` and the second twelve, and no file of HOL Light.
Nine of these files are the same in both: the three files of Littlewood's bounds near the
critical line, three files of his bounds on the line 1 (`Extras/littlewood_cesaro.ml`,
`Extras/littlewood_line_one.ml`, `Extras/littlewood_summation.ml`), `Extras/von_koch_cesaro.ml`,
and the two files of the Riemann-von Mangoldt formula, `Extras/zero_counting.ml` and
`Extras/gamma_argument.ml`, which the first reads for the order of zeta in the critical strip.
The second contains the load of `Extras/zero_ordinates.ml`, the second top file of the
Riemann-von Mangoldt formula.
The load of `Extras/check_cramer.ml` contains that of `Extras/zero_counting.ml`, the top file of
the Riemann-von Mangoldt formula, and takes 140 seconds more, for 25
files of `Extras/`: with the file of the mean value theorem it reads the two files of the limit
and of Schmidt's theorem, and with them the files of the explicit formula with the sharp cut and
of the partial fractions of xi'/xi.
The load of `Extras/check_hasse.ml` contains that of
`Extras/least_prime_ideal.ml`, as the load of `Extras/check_artin.ml` does, and takes
144 seconds more: beyond it it reads nine files of `Extras/`, six of which
the load of `Extras/check_artin.ml` reads as well, and the 16 files of HOL Light that that load
reads. The load of `Extras/check_piltz.ml` is that of `RH/riemann_hypothesis.ml` and
278 seconds more: beyond it the load reads ten files of `Extras/`, five of
which the load of `Extras/check_mertens.ml` reads as well, and 21 files of HOL Light's `Sieve/`.
The loads of `Extras/check_landau.ml` and `Extras/check_explicit_formula.ml` contain that of
`Extras/zeta_strip_order.ml`, the third top file of the check file of Littlewood's bounds near
the critical line, and take 45 and 45
seconds more: beyond it the first reads eight files of `Extras/` and the second seven, and
neither a file of HOL Light. Five of these files are the same in both:
`Extras/zero_pair_sums.ml`, `Extras/zeta_logderiv_reflection.ml`, `Extras/digamma_bound.ml`,
`Extras/von_koch_smooth.ml` and `Extras/log_power_bound.ml`. The load of
`Extras/check_li_criterion.ml` contains that of `Extras/zero_counting.ml`, the top file of the
Riemann-von Mangoldt formula, and takes 44 seconds more: beyond it
it reads twelve files of `Extras/` and no file of HOL Light. It no longer contains the load of
`Extras/zeta_strip_order.ml`: the value of xi'/xi at 1 comes from `Extras/zeta_at_zero.ml`,
which with `Extras/digamma_values.ml` is among the twelve and reads none of the proofs. The load
of `Extras/check_selberg.ml` contains that of `Extras/explicit_formula.ml`, the top file of the
explicit formula, and takes 56 seconds more: beyond it it reads nine
files of `Extras/`, among them `Extras/cramer_mean_value.ml` and the three files of Cramer's
theorem and of the primes in short intervals, and three files of HOL Light's `Sieve/`. The load
of `Extras/check_nicolas.ml` contains that of `Extras/explicit_formula.ml` as well, and takes
81 seconds more: beyond it it reads eleven files of `Extras/`, among
them `Extras/von_koch.ml`, the three files of Mertens's theorems and
`Extras/zeta_zeros_inverse_squares.ml`, and eight files of HOL Light's `Sieve/`. The load of
`Extras/check_littlewood_lfunctions.ml` contains those of `RH/riemann_hypothesis.ml` and of
`RH/grh_lfun.ml` and takes 184 seconds more: beyond them
it reads 24 files of `Extras/`, 17 of which the load of `Extras/check_zero_gaps.ml` reads as
well and twelve that of `Extras/check_littlewood.ml`, and HOL Light's `Sieve/perron.ml`. The
load of `Extras/check_mason_stothers.ml` contains no other load and none of the proofs: it reads
one file of `Extras/` and 31 files of HOL Light. A
top file can also be loaded by itself (`needs "RH/riemann_hypothesis.ml";;`), and the
proofs can be loaded from a running session of HOL Light that was started in the root of
this repository, by `loadt "check.ml";;` or `loadt "RH/check.ml";;` and so on; that way
needs more memory, since the toplevel of OCaml keeps the typing information of everything
that one phrase loads until the phrase has ended. `doc/timing.tsv` has the seconds of every
file in each load, `doc/timing_sessions.tsv` the totals and the stages of each load.

## The proofs in brief

`doc/ROUTES.md` says in a few pages what is proved and how the proofs stand on one another.
Six route documents follow the proofs from the final statements down to their inputs and
say, step by step, where the formal proof follows its sources and where it goes its own way.

**The foundation** (`Tensor/`; `doc/ROUTE_TENSOR.md`). Arithmetic tensor geometry: a price
gives a real number, or minus infinity, to a tensor whose indices are placed at points of
the plane. The main theorem, `RH_COLD_PRICE_EXISTS_PF` (`Tensor/rh_price_global.ml`), is a
product formula for tensors: one cold price on the field of the algebraic numbers has the
product formula for every number field. The proofs of the Riemann hypothesis and of Beal's
conjecture cite it; the proof of abc uses the product formula over one field at a time.

**The Riemann hypothesis** (`RH/`; `doc/ROUTE_RH.md`). The model is Stepanov's method for
counting the points of a curve over a finite field: primes are counted in the place of
points, and a tensor with integer entries is the auxiliary object. A zero off the line gives
sets on which there are too many primes (`RH_PRIMES_PRIME_TARGET`). Under that excess the
gain per lane of every admissible family of tensors is bounded, by the product formula
(`RH_ARITHMETIC_BOUND`), while a geometric construction gives admissible families of
unbounded gain (`RH_GAIN_LOWER_BOUND`). The two bounds meet in
`RH_CRITICAL_LINE_OF_COMPARISON` (`RH/rh_comparison_critical_line.ml`).

**The extended and the generalized Riemann hypothesis** (`RH/`; `doc/ROUTE_ERH.md`). The same
argument for a number field, with most of the files of the first proof and general versions
of those that depend on the field. Under it is the classical theory that the argument
needs, above all Hecke L-functions of characters of finite order with their continuation and
their nonvanishing on Re s >= 1, and class field theory for abelian extensions in a finite
form, built on the files of `FLT/`. The form for Dirichlet L-functions comes from the
factorization of the zeta function of a cyclotomic field.

**The abc conjecture** (`ABC/`; `doc/ROUTE_ABC.md`). A failure of the conjecture would give
arbitrarily long lists of exceptional triples at widely separated heights;
`ABC_RATIONAL_FORBIDDEN` bounds their length. For such a list an auxiliary polynomial in
Witt coordinates, integral probes with a saving and certificates are built, and the finite
obstruction `ABC_FINITE_OBSTRUCTION` rules them out: the certificates give transport data
(`ABC_ASSEMBLY_ASSEMBLY`), and transport data and a saving exclude each other
(`ABC_COST_NO_TRANSPORT`), by a price for a number field that comes from the foundation.
`ABC_RATIONAL_REDUCTION` is the conjecture; the proof is not effective.

**Hilbert's tenth problem over Q** (`H10/`, `Congruent/`; `doc/ROUTE_H10.md`). The route is
that of Bhargava and Burungale, on the curve of OpenAI's manuscript on the problem (see
"Sources" below). The integers are
modelled by the even multiples of a point on a curve y^2 = x^3 - d^2 x over Q(sqrt 2);
squaring is defined by local tests at primes and the integer behind a point by a congruence. The
soundness of the tests needs a height bound, which is taken from the abc conjecture
(`H10_HEIGHT_BOUND`); their completeness needs rational points on two twists for every pair
of parameters (`CONGRUENT_TWIST_POINTS`), which come from the criterion `TYZ7_GENUS_CRITERION`
of Tian, Yuan and Zhang for congruent numbers that are 7 modulo 8, and arithmetic
progressions of every length among the primes of a residue class
(`GREEN_TAO_CLASS_17_MOD_56`). The criterion is proved with Heegner points of level 64 on
y^2 = x^3 - x. The optional link to logic carries Hilbert's tenth problem over the integers
over to the rationals by that Diophantine definition.

**Beal's conjecture** (`Beal/`; `doc/ROUTE_BEAL.md`). The exponents are reduced to 4 and the
odd primes and sorted into signatures. Height bounds for sums of powerful numbers, all from
one spectral inequality (`BEAL_SPECTRAL_INEQUALITY`, proved with the product formula of the
foundation), bound the solutions of every signature but the four smallest. Four searches by
residue classes then settle the signatures with all exponents at least 4, other than (4,4,4),
and those with one cube and the other exponents at least 5, other than (3,5,5)
(`BEAL_PAIR_EXCLUDE`); the signatures (3,5,5), (3,4,5), (3,4,7), (3,4,k) and (3,3,k) are
treated one by one, each with a finite computation of its own, and the four smallest,
(3,3,3), (3,3,4), (3,4,4) and (4,4,4), by the classical descents. No checking program is
used: every search and every check of a certificate is a proof by inference.

**Fermat's Last Theorem without the searches** (`Extras/beal_fermat_direct.ml`). An exponent
n >= 3 is a multiple of 4 or of an odd prime p; the exponents 4 and 3 are theorems of HOL
Light. For a prime p >= 5 and a solution with x and y coprime, the height bound for sums of
4-full numbers gives z^p < 2^74. By the relations of Barlow and Abel each of z - x, z - y
and x + y is a p-th power or p^(p-1) times a p-th power, so for p >= 11 there is no room
below that bound, and for p = 5 and p = 7 a short list of triples of such values is left,
of which none is a solution: this is evaluated (`BEAL_FERMAT_DIRECT_5`,
`BEAL_FERMAT_DIRECT_7`). No residue class is searched and no certificate is used.

**Catalan's conjecture** (`Extras/catalan_conjecture.ml`). The height bound of this proof is for
two consecutive numbers, one 3-full and the other 5-full: the 5-full one is below 2^132
(`CATALAN_CONJ_BOUND`). The exponents are reduced to primes, and four cases are left. With an
even exponent of y there is no solution, by the theorem of Lebesgue (`LEBESGUE`, of HOL Light).
For odd primes p and q (`CATALAN_CONJ_ODD_PRIMES`) equal exponents are a theorem of HOL Light;
otherwise x^p and y^q are such a pair, and with HOL Light's factorization of Cassels' type for
y + 1 the bound leaves 51 pairs of exponents and 1,583 numbers y, for each of which y^q + 1 lies
strictly between two consecutive p-th powers. For x^2 = y^q + 1 with a prime q >= 5
(`CATALAN_CONJ_KO_CHAO`) HOL Light's descent of Ko Chao's case gives two consecutive numbers
2^(q-2) a^q and b^q, again such a pair, and 72 numbers are left. The equation x^2 = y^3 + 1
(`CATALAN_CONJ_EULER`), which has the solution 3^2 = 2^3 + 1, takes nothing from the bound: it
follows from Euler's theorem on cubes in arithmetic progression, which the proof of Beal's
conjecture has. Nothing is searched: the 1,655 numbers are evaluated when the file is loaded, in
about ten seconds.

**No two consecutive 4-full numbers** (`Extras/consecutive_fourfull.ml`). For the sum t = u + 1
of two consecutive numbers that are both 4-full, the inequality of the heights on a fibre cover
of degree 4 (`BEAL_CYCLIC_FIBER_ON_PRIM_SUM`, a lemma of the proof of Beal's conjecture) reads
.54638 log(n + 1) <= log(sqrt(n) + 1) + 2.020, which is false from n + 1 = 2^63 on
(`FOURFULL_BOUND`). Of two consecutive numbers one is odd, and an even 4-full number is
divisible by 16: so the odd one, m, is 15 modulo 16 if m + 1 is 4-full and 1 modulo 16 if m - 1
is. An odd 4-full number is a^4 b^5 c^6 d^7 with b, c and d squarefree and pairwise coprime
(`FOURFULL_SHAPE`), and modulo 16 it has the residue of its kernel b^5 c^6 d^7, as a^4 is 1
modulo 16. Of the 8,286 kernels below 2^63, 984 have the residue 15 and 1,132 the residue 1; for
these 2,116 kernels one neighbour of each number a^4 b^5 c^6 d^7 below 2^63 has to be shown not
4-full, 43,057 numbers in all. A number is not 4-full if some prime divides it once, twice or
three times, which one division with remainder shows: that is so for 39,342 of them, with a
prime below 1000. From 3,714 others the primes below 1000 are taken out; what is left has no
prime factor below a bound P and is below P^8, so it would be a fourth to seventh power of a
prime, and it lies strictly between two consecutive such powers (with `CATALAN_CONJ_BETWEEN` of
the proof of Catalan's conjecture). The last is 0, the neighbour of 1. The kernels, the primes,
the quotients and the roots are computed when the file is loaded, and a wrong value would make a
step of the check fail.

**Consequences of the abc conjecture** (`Extras/abc_consequences.ml`). The nine proofs are of one
kind, that of the literature. The equation or the condition at hand gives a sum a + b = c of
natural numbers whose radical is small against c; the abc conjecture, as the theorem
`ABC_RATIONAL_REDUCTION` or in a form without coprimality (`ABC_APP_GCD`), then bounds c, and a
set of tuples of bounded numbers is finite. For Hall's conjecture the bound is the
statement, and for the primes that are not Wieferich primes the bound gives the count of the
paragraph below, of which the infinitude is a corollary. The constant of the bound is that of
the abc conjecture, which has no value: so the proofs give no bounds and no lists of solutions.
The nine proofs are those of the first nine consequences.

**Eight more consequences of the abc conjecture** (`Extras/abc_app_nagell_ljunggren.ml`,
`Extras/abc_app_full_numbers.ml`, `Extras/abc_app_same_primes.ml`,
`Extras/abc_app_silverman.ml`, `Extras/abc_app_powerful_terms.ml`). The proofs are of the same
kind; the conjecture is cited in its form for coprime numbers (`ABC_APP_COPRIME`,
`ABC/abc_app_lib.ml`) and, for the Fibonacci numbers, in a form without coprimality
(`ABC_APP_HALL_ABC`, `Extras/abc_app_hall.ml`). For the equation of Nagell and Ljunggren,
1 + (x - 1) y^q = x^n; no solution has n = 3 and q = 2, and for the others the radical of the
product is at most P = x y (x - 1) with P^9 <= (x^n)^8, so that the conjecture with the exponent
21/20 bounds x^n. For the k-full numbers, the radical of a k-full m has rad(m)^k <= m
(`ABC_APP_RADICAL_FULL`), so that rad(n (n + 1)) <= (n + 1)^(5/6) when 1/k + 1/l < 1, and the
conjecture for 1 + n = n + 1 bounds n (`ABC_APP_CONSECUTIVE_RADICALS`, one bound for all k and
l). For two numbers a < b with the same prime factors, a = u g and b = (u + w) g with g their
greatest common divisor, every prime factor of u (u + w) divides g, so that
rad(u w (u + w)) <= g w = b - a, and the conjecture for u + w gives b < C (b - a)^(2 + e). For
the count of Silverman the steps are a lift (`ABC_APP_WIEFERICH_LIFT`: if p is a Wieferich prime
to the base a and p divides a^n - 1, then p^2 divides it), a density
(`ABC_APP_SILVERMAN_DENSITY`: at least one seventh of the n <= N have s(n) <= 7/8, where s(n) is
the sum of 1/q over the primes q that divide n) and, from the conjecture, a prime of the order n
(`ABC_APP_SILVERMAN_PRIMITIVE`: for every large n with s(n) <= 7/8 some prime p divides a^n - 1
exactly once and a has the order n modulo p). Such a p is not a Wieferich prime, by the lift,
and different n give different p, which counts at least log x / (14 log a) primes up to x; the
infinitude is the corollary. The step from the conjecture and the count are stated by themselves
now, for the consequences of the next paragraph: the product u of the primes that divide a^n - 1
exactly once has u^(j+1) > a^(j n) for every j and all large n (`ABC_APP_SILVERMAN_EXACT_PART`),
and the count holds for any property of primes and any function on them that takes the value n
at a prime p <= b^n with the property, for every large n with s(n) <= 7/8
(`ABC_APP_SILVERMAN_COUNT`, with `ABC_APP_SILVERMAN_COUNT_INFINITE` for the infinitude); the
prime of the order n and Silverman's count are their cases. Two older lemmas of the file, which
the route does not use, stay as they were. For the powerful numbers x^n - 1 the bound of
`ABC_APP_CONSECUTIVE_RADICALS` serves, with the exponents 2 and 3. For the Fibonacci numbers,
5 fib(n)^2 + 4 or 5 fib(n)^2 - 4 is the square of a Lucas number (`FIB_LUCAS_SQUARE`); the
conjecture gives f^(1 - e) < K rad(f)^(1 + e) for every f >= 1 in 5 f^2 + 4 = m^2 or
m^2 + 4 = 5 f^2 and every e > 0 (`ABC_APP_POWERFUL_LUCAS_RADICAL`), and with e = 1/6, the
exponent 7/6, this bounds a powerful f (`ABC_APP_POWERFUL_LUCAS_BOUND`); the three lemmas on the
Fibonacci numbers use HOL Light's library alone.

**Three further consequences of the abc conjecture** (`Extras/abc_app_wall_sun_sun.ml`,
`Extras/abc_app_wieferich_progressions.ml`). Both proofs are Silverman's argument in its general
form (`ABC_APP_SILVERMAN_COUNT`): for every large n with s(n) <= 7/8 a prime with the property
at hand is found that is at most b^n and at which a function takes the value n. For the
Fibonacci numbers F(n) the function is the rank of p, the least n >= 1 for which p divides F(n).
F(n (j + 1)) is (j + 1) F(n) F(n + 1)^j modulo F(n)^2 (`FIB_MULTIPLE_CONG`), so that a prime p
that divides F(n) and not j, and whose square divides F(n j), has p^2 dividing F(n)
(`FIB_RANK_LIFT`); hence a prime of the rank n that divides F(n) exactly once is not a
Wall-Sun-Sun prime (`ABC_APP_NON_WSS_PRIME`). The conjecture, through the radical of a number f
in the equation of the Lucas numbers (`ABC_APP_POWERFUL_LUCAS_RADICAL`, with e = 1/50), and the
growth (8/5)^n <= F(n + 2) and F(n) <= (13/8)^n (`FIB_EXP_BOUNDS`) give such a prime for every
large n with s(n) <= 7/8 (`ABC_APP_FIBONACCI_PRIMITIVE`): the primes of a smaller rank that
divide F(n) divide the product of the F(n/q) over the primes q that divide n
(`FIB_PROPER_RANKS`). The lemmas on the Fibonacci numbers and `ABC_APP_NON_WSS_PRIME` use HOL
Light's library alone. For the progressions let b = a^(k^6) and n = k^6 m. By the exact part
with j = 15 the product u of the primes that divide a^n - 1 exactly once has u^16 > a^(15 n) for
large n. Those of these primes modulo which the order of b is not m have a product of at most
b^(m s(m)) (`ABC_APP_SILVERMAN_PROPER_ORDERS`), and those for which k does not divide the order
of a have a product of at most a^(n/16): such an order divides (k/q)^6 m for a prime q that
divides k (`ABC_APP_WIEFERICH_COFACTOR`, `ABC_APP_WIEFERICH_ORDER_MULTIPLES`). So for every
large m with s(m) <= 7/8 some prime p divides a^n - 1 exactly once, with k dividing the order of
a modulo p and with b of the order m (`ABC_APP_WIEFERICH_ORDER_PRIME`). Then k divides p - 1, as
the order divides p - 1, and p is not a Wieferich prime to the base a
(`ABC_APP_SILVERMAN_EXACT_PRIME`).

**Mazur's conjecture** (`Extras/mazur_conjecture.ml`). Let s be the set of the rational zeros in
R^n of the polynomial of `H10Q_INTEGERS_POLYNOMIAL`. The first coordinate is a continuous
function from R^n to R, and its values on s are the integers. The integers are closed in R, so
the first coordinate maps the closure of s into the integers as well. A connected set of integers
has at most one point, so the first coordinate is constant on every connected component of the
closure of s, and the components are at least as many as the integers
(`MAZUR_INFINITE_COMPONENTS`).

**Von Koch's theorem** (`Extras/von_koch.ml`). The estimate for psi comes from an explicit
formula, truncated at a height, for the sum of von Mangoldt's function against the weight that is
1 up to x and falls linearly to 0 at x + 1; this sum differs from psi(x) by at most log(x + 1).
Perron's formula of HOL Light (`PERRON_SERIES`, `Sieve/perron.ml`) gives it, up to an error that
is small when the segment is long, as the integral of -zeta'/zeta against a kernel over a
vertical segment to the right of 1. The residue theorem on a rectangle that crosses the critical
line (`RH_RECTANGLE_RESIDUES`, `RH/rh_rectangle.ml`) turns the integral into x + 1/2, from the
pole at 1, a sum over the zeros rho of zeta in the rectangle, and the integrals over the three
other sides. By the Riemann hypothesis these zeros have the real part 1/2, so each term of the
sum has the size of sqrt(x) / |rho|. The number of the zeros in a window of height one and the
size of zeta'/zeta on the three sides are bounded by powers of the logarithm of the height. These
bounds come from function theory on a disc that `Extras/von_koch_disc.ml` proves: the theorem of
Borel and Caratheodory, a factorization by Blaschke factors with Jensen's inequality for the
number of the zeros, and a local formula for the logarithmic derivative
(`LOG_DERIVATIVE_LOCAL_DISC`). The estimate for theta follows with a bound for the proper powers
of primes, the one for pi by partial summation. The proof in these files stays in the half-plane
Re s > 0 and uses no functional equation. The Riemann hypothesis is cited as the theorem
`RH_MAIN_RIEMANN_HYPOTHESIS`, in one lemma (`VK_XI_ZERO_HALF`, `Extras/von_koch_zeta.ml`).

**Mertens's theorems** (`Extras/mertens_theorems.ml`). Write theta(t) = t + R(t); by von Koch's
theorem |R(t)| <= C sqrt(t) log(t)^2. Partial summation against the main term t turns the sum of
log(p) f(p) over the primes p <= x, for a weight f, into an integral of R against f'
(`RMT_PARTIAL_SUMMATION`, a case of the lemma `VK_PARTIAL_SUMMATION` of `Extras/von_koch.ml`, of
which the step from theta to pi is another case). With f(t) = 1 / (t log t) the sum is that of
1/p, and with f(t) = 1/t that of log(p)/p. In both cases the difference between the sum and its
main term varies beyond x by at most a multiple of log(x)^k / sqrt(x) (`RMT_VARIATION`), so it
has a limit, from which it differs by at most as much (`CAUCHY_RATE_LIMIT`, `Sieve/sums.ml` of
HOL Light). For the product, -log(1 - 1/p) - 1/p lies between 0 and 2/p^2, so the sums of these
numbers over the primes p <= x have a limit, with an error of at most 6/x (`RMT_LOG_SERIES`, a
lemma of `Extras/mertens_third.ml`, which uses no hypothesis); and the product is the
exponential of minus the sum of the -log(1 - 1/p). The Riemann hypothesis enters through
`VON_KOCH_THETA` and nowhere else.

**Mertens's third theorem** (`Extras/mertens_third.ml`). Write U(x) for the sum of -log(1 - 1/p)
over the primes p <= x, so that the product of 1 - 1/p over these primes is exp(-U(x))
(`MERTENS_PRODUCT_EXP`). By Mertens's theorem for the sum of 1/p in HOL Light's library
(`MERTENS_RECIP`, `Sieve/primes.ml`) and a lemma on the difference between -log(1 - 1/p) and 1/p
(`RMT_LOG_SERIES`), U(x) = log log x + K + O(1 / log x) with a constant K that these theorems do
not name, and what has to be shown is K = gamma (`MERTENS_CONSTANT_EULER`). The classical proof
compares the sum of p^(-1-d) over the primes with log zeta(1 + d) as d tends to 0 and takes
gamma from the integral of exp(-t) log t over the positive numbers t. Here the same comparison
is made through Abel's limit theorem (`REAL_ABEL_LIMIT_THEOREM`, `Multivariate/realanalysis.ml`)
against the harmonic series, where gamma is present by its definition, and no integral is
needed. The primes are put into the blocks e^(k-1) < p <= e^k, and A(k) is the part of U of the
k-th block. If A(1) + ... + A(n) - log n tends to K, then the sum of the A(k) r^k, plus
log(1 - r), tends to K - gamma as r tends to 1 from below (`MERTENS_ABEL_HARMONIC`). With
r = e^(-d) that sum is compared with log zeta(1 + d), through the Euler product
(`EULER_PRODUCT`, `100/pnt.ml`), and log zeta(1 + d) + log d tends to 0 by the pole of zeta at 1
(`RIEMANN_ZETA_POLE`, `Multivariate/zeta.ml`): so K = gamma. Hence
U(x) = log log x + gamma + O(1 / log x) (`MERTENS_PRODUCT_LOG_EULER`). The last step is made
once, for a sequence f of real numbers that tends to infinity: 1 / log f(n) tends to 0
(`MERTENS_INV_LOG_ALONG`), so U(f(n)) - log log f(n) tends to gamma (`MERTENS_THIRD_LOG_ALONG`),
and the exponential of its negative, which is the product of 1 - 1/p over the primes p <= f(n)
times log f(n), tends to exp(-gamma) (`MERTENS_THIRD_ALONG`). Mertens's third theorem
(`MERTENS_THIRD`) is the case f(n) = n. The file reads no file of this repository.

**The constants of Mertens's theorems** (`Extras/mertens_constant.ml`). The constants of the
statements with the error term of the hypothesis are identified through the uniqueness of a
limit: the number c of `RH_MERTENS_PRODUCT` is the limit of the product times log n, as
log(n) / sqrt(n) tends to 0 (`MERTENS_LOG_OVER_SQRT`), so c = exp(-gamma) by Mertens's third
theorem; and the number M of `RH_MERTENS_RECIP` is the limit of the sum of 1/p minus log log n,
which is gamma minus the limit of the sums of -log(1 - 1/p) - 1/p (`MERTENS_THIRD_LOG` and
`RMT_LOG_SERIES`, both of `Extras/mertens_third.ml`). No proof of `Extras/mertens_theorems.ml`
or of `Extras/mertens_third.ml` is repeated.

**The theorems of Landau and of Gronwall** (`Extras/landau_gronwall.ml`). Write P(x) for the
product of 1 - 1/p over the primes p <= x, and c = exp(-gamma). If f(n) tends to infinity, then
P(f(n)) log f(n) tends to c (`MERTENS_THIRD_ALONG`, `Extras/mertens_third.ml`); if moreover
g(n) / log f(n) tends to 0, then P(f(n)) (log f(n) + g(n)) tends to c (`EXTREME_MERTENS_ALONG`).
The quotient phi(n) / n is the product of 1 - 1/p over the primes that divide n
(`PHI_PRODUCT_PRIMES`, `Sieve/brun_titchmarsh.ml` of HOL Light). For sigma, with a(p) the
exponent of p in n and both products over the primes p that divide n, sigma(n) times the product
of the 1 - 1/p is n times the product of the 1 - p^-(a(p) + 1) (`GRONWALL_SIGMA_PRODUCT`): sigma
is multiplicative, and (p - 1) sigma(p^a) = p^(a + 1) - 1. Hence sigma(n) phi(n) <= n^2
(`EXTREME_SIGMA_PHI`), and by this inequality a lower bound for phi is an upper bound for sigma,
and conversely (`EXTREME_ORDER_DUAL`). The lower bound for phi is, for n >= 1 and real y > 1,
phi(n) / n >= P(y) (1 - log n / (y log y)) (`LANDAU_PHI_LOWER`): the primes p <= y that divide n
give at least P(y); for the primes p > y that divide n the product of the 1 - 1/p is at least 1
minus the sum of the 1/p, 1/p is at most log p / (y log y), and the sum of log p over the primes
that divide n is at most log n. At y = log n this is
phi(n) log log n / n >= P(log n) (log log n - 1), and the right side tends to c
(`LANDAU_LOG_LIMIT`): the first clause of `LANDAU_TOTIENT`. For sigma the proof takes the
numbers n(k) = ((2^k)!)^(2 k). The primes that divide n(k) are the primes p <= 2^k, at most 2^k
of them, each with an exponent >= 2 k, so that sigma(n(k)) P(2^k) >= n(k) (1 - 2^-(k + 1))
(`GRONWALL_FACT_SIGMA`). As m! <= m^m, log log n(k) <= log(2^k) + log 2 + 2 log k
(`GRONWALL_FACT_SIZE`), and P(2^k) times the right side tends to c (`GRONWALL_FACT_LIMIT`). So
sigma(n(k)) >= (exp(gamma) - e) n(k) log log n(k) for all large k: the second clause of
`GRONWALL_SIGMA`. The other two clauses follow by `EXTREME_ORDER_DUAL`: the first of
`GRONWALL_SIGMA` from the first of `LANDAU_TOTIENT`, and the second of `LANDAU_TOTIENT` from the
second of `GRONWALL_SIGMA`. For the size of n(k) the bound m! <= m^m is enough: the file cites
no bound of Chebyshev for the primes.

**Nicolas's inequality** (`Extras/nicolas_criterion.ml`). Write U(x), S(x) and T(x) for the sums
of -log(1 - 1/p), of 1/p and of -log(1 - 1/p) - 1/p over the primes p <= x, so that the product
of the 1 / (1 - 1/p) is exp(U(x)) (`MERTENS_PRODUCT_EXP`), and
K(x) = U(x) - log log theta(x) - gamma: the claim is K(x) > 0 for all large x. Let
w(t) = (1 + log t) / (t log t)^2, and let I(x) be the integral of (t - theta(t)) w(t) over the
interval from x to x^2. The Mertens side: K(x) >= I(x) - C log(x) / x (`NICOLAS_MERTENS_SIDE`),
by partial summation (`RMT_PARTIAL_SUMMATION`), Mertens's second theorem with its constant
(`RH_MERTENS_SECOND`), von Koch's bound for theta (`VON_KOCH_THETA`) and the inequality
log b <= log a + (b - a) / a, which goes in the right direction, so that no square of
theta(x) - x is met. The integral: the squares of the primes give
psi(t) >= theta(t) + theta(sqrt t) (`NICOLAS_PSI_THETA_SQRT`), and the explicit formula with the
zeros up to the height x^2 gives t - psi(t) on that interval as the real part of the sum of the
m t^rho / rho, up to E log(x)^2; so t - theta(t) is at least that sum plus sqrt(t) minus smaller
terms (`NICOLAS_THETA_LOWER`). For one zero the integral of Re(t^rho / rho) w(t) over an
interval from x to y is at most 4 u(x) / (sqrt(x) |rho|^2) in absolute value, with
u(t) = (1 + log t) / log(t)^2, by the second mean value theorem, and the bound does not depend
on y (`NICOLAS_POWER_INTEGRAL`); summed over the zeros with their orders it is at most
4 u(x) / sqrt(x) times 2 + gamma - log(4 pi), as no partial sum of the m / |rho|^2 exceeds that
number (`ZIS_PARTIAL_SUMS_BOUND`). So I(x) is at least
(2 - 4 (2 + gamma - log(4 pi)) - C / log x) / (sqrt(x) log x) (`NICOLAS_THETA_INTEGRAL`), and
4 (2 + gamma - log(4 pi)) < 2 (`NICOLAS_NUMERICS`): the 2 comes from the squares of the primes
and the other term from the zeros. For the product N of the primes up to n, log N is theta(n),
and phi(N) is N times the product of the 1 - 1/p over these primes (`PHI_PRODUCT_PRIMES` of HOL
Light's library).

**Two classical forms of the Riemann hypothesis** (`Extras/riemann_hypothesis_forms.ml`). For
Re s > 0 the function xi is a product of factors that have no zero there and of a factor that is
(s - 1) zeta(s) but at s = 1, where it is 1; zeta has no zero with Re s >= 1 (`ZETA_NONZERO`, of
HOL Light), and xi(s) = xi(1 - s). So the zeros of xi are the zeros of zeta in the open strip
(`RH_XI_EQ_0`), and the first form is the hypothesis. The coefficients of the alternating series
have bounded partial sums, so the series converges for Re s > 0 and its sum is holomorphic there.
They also have the period 2, and HOL Light has the L-function of a periodic sequence on the whole
plane (`dirichlet_lfunction`, `Multivariate/zeta.ml`): for this sequence it is entire and is
(1 - 2^(1-s)) zeta(s) at every s other than 1. For Re s > 1 it is the sum of the series, and two
holomorphic functions that agree there agree for Re s > 0 (`RH_ALTERNATING_SERIES_SUMS`). The
factor 1 - 2^(1-s) has no zero off the line Re s = 1, so in the strip the series has the sum 0
exactly where zeta is 0 (`RH_ALTERNATING_SERIES_ZETA`), and the second form is the hypothesis as
well.

**Roth's theorem and Mordell's conjecture for hyperelliptic curves**
(`Extras/abc_consequences_belyi.ml`). Both come from one bound, which the proof for Hilbert's
tenth problem has (`ABC_APP_LANGEVIN_FORM`): for a binary form F of degree d with integer
coefficients and no repeated factor and every e > 0 there is c > 0 with
c max(|x|,|y|)^(d-2-e) <= rad |F(x,y)| for coprime integers x and y with F(x,y) not 0. It follows
from the abc conjecture with Belyi's theorem for polynomials (`ABC_APP_BELYI_POLY`). For Roth's
theorem let M be the form of a polynomial of least degree k with integer coefficients that
vanishes at x; it has no repeated factor, and k >= 2. For p/q in lowest terms near x the integer
M(p,q) is not 0 and at most C q^k |x - p/q| in absolute value, and its radical, which is at most
its absolute value, is at least c q^(k-2-e): so |x - p/q| >= (c/C) q^(-2-e). For y^2 = f(x) the
coefficients of f are first made integers. Let G be the form of f, taken with one more factor if
the degree of f is odd, so that its degree D is even and at least 6. At x = p/q in lowest terms
G(p,q) is the square of an integer, so its radical is at most C H^(D/2) with H = max(|p|, q),
while the bound with e = 1/2 gives at least c H^(D-5/2): so H is bounded, and each x has at most
two y. The constants are those of the abc conjecture, which have no value: so the proofs give no
bounds and no list of points.

**Szpiro's conjecture** (`Extras/abc_app_szpiro.ml`). A global minimal model of the curve has
integer coefficients, and c4^3 - c6^2 = 1728 D for its invariants c4 and c6 and its discriminant
D. With x = |c4|, y = |c6| and d = |D| this is a sum of natural numbers: x^3 = y^2 + 1728 d, or
one of its two other arrangements. The abc conjecture, in a form without coprimality
(`ABC_APP_GCD`), gives max(x^3, y^2) < K g R^(1+t) for every t > 0, where g is the greatest
common divisor of x^3 and y^2 and R the radical of 6 x y d. The primes of d are the primes of bad
reduction: each divides the conductor N, and its square divides N where the curve is not
semistable (`EC_CONDUCTOR_EXPONENT`). For semistable curves g divides 1728 and the radical is at
most 6 x y N. For all curves the minimality of the model gives, prime by prime, that g R is at
most 1296 N x y; the primes 2 and 3 go into the factor 1296, so that the conductor exponent is
not used at them. As x y is at most max(x^3, y^2)^(5/6), such a bound gives
max(x^3, y^2) <= C N^(6+e), and d is at most max(x^3, y^2). The curves with c4 = 0 or c6 = 0 are
treated apart. The constant is that of the abc conjecture and has no value.

**Powerful values of polynomials, and the prime factors of 2^n - 1**
(`Extras/abc_app_powerful_values.ml`, `Extras/abc_app_mersenne.ml`). Write rad(m) for the
radical of m, the product of the primes that divide m. Let n >= 1 and let m = |f(n)| be powerful
and not 0. The bound of Langevin (`ABC_APP_LANGEVIN`, `Extras/abc_app_restored_belyi.ml`, with
e = 1/4) gives c n^(d - 5/4) <= rad(m) with a constant c > 0 that depends on f only; a powerful
number has rad(m)^2 <= m (`ABC_APP_RADICAL_POWERFUL`, `Extras/abc_app_restored.ml`), and
m <= A n^d with A the sum of the |a_i|. Together c^4 n^(4 d - 5) <= A^2 n^(2 d), and as
4 d - 5 >= 2 d + 1 this bounds n (`ABC_APP_POWERFUL_BOUND`). The negative integers are the
natural numbers for the polynomial f(-x), which has no multiple root either
(`ABC_APP_POWERFUL_REFLECT`). With at least three simple roots: let f have rational coefficients
and let s be the set of its simple roots. Among the polynomial functions with rational
coefficients that vanish on s and are not zero, let G be one of least degree. By the division
with remainder G divides every such function (`ABC_APP_POWERFUL_IDEAL`), so that f = G H, where
H has rational coefficients. If q has rational coefficients and no zero in s, then U G + V q = 1
with U and V of rational coefficients (`ABC_APP_POWERFUL_BEZOUT`). For q = f' this shows that G
and f' have no common root: the roots of G are the simple roots of f, and as f' = G' H + G H',
neither G' nor H vanishes at a root of G. So G has no multiple root, and U G + V H = 1 for some
U and V (`ABC_APP_POWERFUL_SIMPLE_ROOTS`). Let D be an integer, not 0, for which D G, D H, D U
and D V have integer coefficients (`ABC_POLAR_RATIONAL_COMMON_DENOM`,
`ABC/abc_polar_linear_reduction.ml`), and let x be an integer. The integers g = D G(x),
h = D H(x), u = D U(x) and v = D V(x) satisfy g h = D^2 f(x) and u g + v h = D^2. If |f(x)| is
powerful and not 0, then D^2 |g| is powerful and not 0 (`ABC_APP_POWERFUL_FACTOR`): a prime p
that divides D^2 g and not D divides g, then g h, and then f(x); so p^2 divides f(x), and it
divides D^2 g = u g^2 + v D^2 f(x). The polynomial D^3 G has integer coefficients and no
multiple root, its degree is at least 3 because G has at least three roots, and its value at x
is D^2 g: the theorem without multiple root holds for it, and the x of the fourth theorem are
among its x. For y and z other than 0 the number |y|^2 |z|^3 is powerful and not 0
(`ABC_APP_SCHINZEL_POWERFUL`), so that for every polynomial the set of the equation is a subset
of the set of the powerful values (`ABC_APP_SCHINZEL_SUBSET`), and the two theorems on the
equation follow from the two on the powerful values. For 2^n - 1: a number p divides 2^n - 1
exactly if the order of 2 modulo p divides n. The primes p <= y modulo which 2 has the order d
are distinct divisors of 2^d - 1 and lie among the numbers 1 + j d <= y, so that the sum of
their logarithms is at most min(d log 2, (y/d) log y) (`MERSENNE_ORDER_CLASS`), which is at most
sqrt(y) log y; summed over the divisors d of n, the sum of log p over the prime factors p <= y
of 2^n - 1 is at most tau(n) sqrt(y) log y, where tau(n) is the number of the divisors of n
(`MERSENNE_SMALL_PRIMES`). These two lemmas use no hypothesis. With tau(n) <= C n^(e/8)
(`DIVISOR_BOUND`, `Sieve/waring_major.ml` of HOL Light), at y = n^(2 - e) the sum is at most
K n^(1 - e/4) (`MERSENNE_DIVISORS_RPOW`). The abc conjecture with the exponent 3/2, for
1 + (2^n - 1) = 2^n, gives n log 2 <= C'' + (3/2) log rad(2^n - 1) (`ABC_APP_MERSENNE_RADICAL`).
If every prime factor of 2^n - 1 were below y, the logarithm of the radical would be at most
K n^(1 - e/4), which is false for all large n. The exponent 2 rests on the divisor bound: with
tau(n) <= 2 sqrt(n) in its place the same argument gives the exponent 1 - e only.

**The squarefree values of polynomials** (`Extras/prime_square_sieve.ml`,
`Extras/squarefree_values_sieve.ml`, `Extras/abc_app_squarefree_values.ml`). The sieve
(`PRIME_SQUARE_SIEVE`): for every prime p let S(p) be a set of natural numbers with the period
p^2 that contains w(p) of the residues modulo p^2, with w(p) <= B from some prime on. By the
Chinese remainder theorem the n that lie in no S(p) with p <= z are periodic, and their number
up to N differs from N P(z) by at most the period, P(z) being the product of the 1 - w(p) / p^2
over the primes p <= z. The n <= N that lie in some S(p) with z < p and p^4 <= N^3 are at most
B (N/z + Y(N)) in number, where Y(N), the number of the primes p with p^4 <= N^3, is o(N) by a
count that needs no prime number theory. The products P(z) do not increase and tend to a limit
c, which is positive exactly if no S(p) is the set of all natural numbers. For a polynomial f
with integer coefficients the set of the n with p^2 dividing f(n) has the period p^2, and if
u f + v f' = k at the integers, with a natural number k >= 1, then w(p) <= d for every prime p
that does not divide k: a root modulo p^2 is determined by its residue modulo p
(`INT_POLY_ROOTS_MOD_SQUARE`, from Taylor's formula to the second order and Lagrange's theorem).
This is `SQUAREFREE_VALUES_SIEVE`. A number is squarefree exactly if no p^2 with a prime
p <= n^(3/4) divides it and no q^2 with a prime q > n^(3/4) does; so if the n of the second kind
have the density 0, the squarefree values have the density c (`SQUAREFREE_VALUES_DENSITY`). For
the degree at most 2 the number k comes from the discriminant, and a prime q with q^2 dividing
f(n) is at most K N, so that these n are at most a constant times the number of the primes up to
K N, which is o(N) by the prime number theorem (`SQUAREFREE_VALUES_QUADRATIC`). For every degree
the abc conjecture gives the density 0 of the second kind (`ABC_APP_SQUAREFREE_LARGE_SQUARES`).
If q1^2 divides f(n) and q2^2 divides f(n + s), with q1^4 > n^3 and q2^4 > n^3, then the value m
of the polynomial K f(x) f(x + s) at n, which has no multiple root when f(z) and f(z + s) have
no common root, has rad(m) q1 q2 <= m <= A n^k, and the bound of Langevin,
rad(m) >= C n^(k - 5/4), gives n < (A/C)^4 (`ABC_APP_SQUAREFREE_PAIR_BOUND`). So beyond a bound
no two elements of the set differ by j M with j = 1, ..., J, for a number M above twice the
absolute values of the roots of f, and such a set has at most N/J + n1 + M elements up to N
(`THIN_SET_COUNT`). The constants of Langevin for the J polynomials need not be uniform: J is
fixed before N grows, and this is why no rate comes out. Bezout's identity u f + v f' = 1 with
polynomial functions of rational coefficients (`ABC_APP_SQUAREFREE_BEZOUT_RATPOLY`) stands where
the discriminant of f would.

**Squarefree numbers in short intervals** (`Extras/abc_app_squarefree_gaps.ml`). The product
(x + 1) (x + 2) ... (x + k) is a polynomial with integer coefficients, with the leading
coefficient 1 and without multiple root (`ABC_APP_GAPS_PRODUCT_POLY`), so that the bound of
Langevin gives c n^(k - 1 - e) <= rad((n + 1) ... (n + k)). If q_i^2 divides n + i for i = 1,
..., k, then rad(n + i) q_i <= n + i, and so q_1 ... q_k <= C n^(1 + e)
(`ABC_APP_SQUARE_FACTORS_CONSECUTIVE`): this is the step from the conjecture. Hence of k
consecutive numbers above n fewer than s have a square factor q^2 with q > Y, if
C n^2 < (Y + 1)^s (`ABC_APP_GAPS_BLOCK`); and of M consecutive numbers at most 3 M / 4 + Y have
a square factor d^2 with 2 <= d <= Y, as the sum of the 1 / d^2 over d >= 2 is at most 3/4
(`ABC_APP_GAPS_SMALL_FACTORS`, which uses no conjecture). For t >= 2, k = 24 t and Y the integer
part of the t-th root of a large N, the largest multiple M of k up to Y^2 has 8 Y < M; if none
of the numbers N + 1, ..., N + M were squarefree, the two counts would give M / 8 + M / k <= Y
(`ABC_APP_GAPS_ROOT`). So one of them is squarefree, and Y^2 is at most N^(2/t).

**The theorem of Mason and Stothers** (`Extras/mason_stothers.ml`). Polynomial functions are
entire functions, and the order of a zero is `zero_order` of HOL Light; for a polynomial
function of degree n the orders of its zeros add up to n (`NSUM_ZERO_ORDER_COMPLEX_POLYFUN`).
For two functions f and g let W = f g' - f' g. At a zero of f of order k that is no zero of g, W
has the order k - 1 (`MASON_STOTHERS_WRONSKIAN_ORDER`). An entire function f, not identically 0,
with |z| |f(z)| <= B |z|^n for large |z| is a polynomial function of an exact degree less than n
(`POLYNOMIAL_LIOUVILLE_DEGREE`, from Liouville's theorem), so that the orders of its zeros add
up to less than n. For entire functions f and g without a common zero, W is also the Wronskian
of f + g with g and of f with f + g (`MASON_STOTHERS_WRONSKIAN_SUM`); at a zero of the product
f g (f + g) exactly one of the three vanishes, so that the orders of W at the N zeros add up to
the sum of the orders of the three functions less N, and they add up to less than d
if |z| |W(z)| <= B |z|^d for large |z| (`MASON_STOTHERS_ENTIRE`). For polynomials A, B and
C = A + B of the degrees l, m and n the three forms of W give the exponents l + m, l + n and
n + m (`POLYNOMIAL_WRONSKIAN_BOUND`), and so l + m + n < l + m + N and the two other
inequalities: each of n, m and l is less than N. For Fermat's last theorem: the k-th power of a
polynomial function of degree n is one of degree k n (`POLYNOMIAL_POW_DEGREE`), so that
X^k + Y^k = Z^k gives k l, k m and k n < N <= l + m + n, and with k >= 3 the sum of the three is
3 (l + m + n) <= k (l + m + n) < 3 N <= 3 (l + m + n).

**The Lindelof hypothesis** (`Extras/lindelof_hypothesis.ml`). To the right of the critical line
(`Extras/zeta_halfplane.ml`) the route is that of Titchmarsh, section 14.2. It is taken once,
for a function g that is holomorphic and without a zero in the half-plane Re s > 1/2, at most
K (|s| + 1)^m in absolute value there, and between 1/8 and 7/4 for Re s >= 2
(`ZH_HALFPLANE_BOUND`). Such a g has a holomorphic logarithm h. For real t and c = 3 + it the
theorem of Borel and Caratheodory bounds h(s) - h(c) by a multiple of
L = (m + 1) log(K (|t| + 2)) on a circle about c that reaches to the line Re s = 1/2 + d/2, and
by a constant on a circle to the right of the line Re s = 2. Hadamard's three circles theorem
(`HADAMARD_THREE_CIRCLE_EXPLICIT`, of HOL Light) gives on the circles between them a bound by a
power of L with an exponent below 1, which is at most e L + C. So g and 1/g are
O((K (|t| + 2))^(e (m + 1))) for Re s >= 1/2 + d and all t, with a constant that does not depend
on g, K or m. For the zeta function, g is W(s) = (s - 1) zeta(s) / s, with m = 1 and K = 13: by
the Riemann hypothesis it has no zero for Re s > 1/2 (`ZH_XI_OVER_S_BOUND`), and zeta and 1/zeta
are O(|t|^e) there for |t| >= 1. In the books the step to the critical line is the convexity of
the order of zeta, the theorem of Phragmen and Lindelof. Here it is a monotonicity in the real
part, proved for an entire function f with a growth bound whose zeros in Re s > 0 lie on the
critical line, as in the proof of von Koch's theorem. By the local formula for the logarithmic
derivative of that proof (`VK_LOCAL`, `Extras/von_koch_zeta.ml`), f'/f(s) is a sum of terms
1/(s - rho) over zeros rho of f up to an error of the size of L, and each term has a real part
that is not negative for Re s > 1/2. So |f(sigma + it)| (K (|t| + 2))^(C (m + 1) sigma) does not
decrease as sigma goes from 1/2 to 2 (`LH_MONOTONE`; for Z(s) = (s - 1) zeta(s), where m = 2 and
K = 12, `LH_XI_MONOTONE`), and the bound at sigma = 1/2 + d, with d small against e, gives the
bound on the critical line. The same local formula gives the logarithmic derivative: for
sigma >= 1/2 + d each term 1/(s - rho) is at most 1/d in absolute value, so that |f'/f(s)| is at
most a multiple of (1 + 1/d) L (`LH_LD_BOUND`); and zeta'/zeta(s) is Z'/Z(s) - 1/(s - 1), which
for Re s > 2 is a Dirichlet series that is bounded. Neither that convexity theorem nor a
functional equation is used in these files.

**The Mertens function** (`Extras/mertens_function.ml`, `Extras/mobius_series.ml`). The bound is
proved as von Koch's theorem is, with fewer parts, and for any sequence a(n) with |a(n)| <= 1 in
the place of mu whose Dirichlet series continues to a function G that is holomorphic for
Re s > 1/2 and at most B (|t| + 2)^e in absolute value for Re s >= 1/2 + d
(`MF_PARTIAL_SUMS_HALFPLANE`). The sum of a(n) against the weight that is 1 up to x and falls
linearly to 0 at x + 1 differs from the sum over the n <= x by at most 1. Perron's formula for
this weight, which `Extras/von_koch_contour.ml` has for the Dirichlet series of any sequence
that satisfies the hypotheses of `PERRON_SERIES` (`VK_RIGHT_EDGE_SERIES`), gives it, up to an
error that is small when the segment is long, as the integral of G against the kernel over a
vertical segment of the line Re s = 2. The integrand has no pole in the half-plane Re s > 1/2.
So by Cauchy's theorem the integral is the sum of the integrals over the three other sides of a
rectangle with the left side on the line Re s = 1/2 + d: there is no residue, no sum over the
zeros and no choice of a height (`MF_CONTOUR`). The bound for G bounds the three integrals, the
one over the left side by a multiple of B x^(1/2 + d) times a small power of the height; the
bound for the sums is linear in B. For the Mertens function, a = mu and G(s) = (s - 1) / Z(s)
with Z(s) = (s - 1) zeta(s), which is 1 / zeta(s) off the point 1: by the Riemann hypothesis it
is holomorphic for Re s > 1/2, and the bound for 1/zeta to the right of the critical line
(`ZH_XI_OVER_S_BOUND`) is the bound for G. For the series, partial summation turns a bound
O(n^(1/2 + e)) for the sums of a sequence a into bounded partial sums of a(n) / n^k for every
real k > 1/2, so the series converges for Re s > k, and its sum is holomorphic there
(`DSERIES_SUMS`, `HOLOMORPHIC_DSERIES`, `Sieve/dseries.ml` of HOL Light); two functions that are
holomorphic for Re s > k and agree far to the right agree for Re s > k (`MF_SERIES_HALFPLANE`).
For Re s > 1 the sum of the series of mu is 1 / zeta(s) (`DIRICHLET_SERIES_MOBIUS`, of HOL
Light), which is G(s) (`MOBIUS_SERIES_XI`). The sums of mu(n) / n come by the same partial
summation with k = 1, as the whole series has the sum 0. For the Liouville function
(`Extras/liouville_function.ml`), every n >= 1 is m r^2 with m squarefree, in one way, and a
function f as in `LIOUVILLE_MULTIPLICATIVE_BOUND` has f(m r^2) = mu(m); so the sum of f(n) over
the n <= x is the sum of M(x / r^2) over the r >= 1 with r^2 <= x, and the bound for M bounds
it.

**Redheffer's matrix** (`Extras/redheffer_matrix.ml`). Let T be the n by n array with
T(k,j) = mu(j/k) if k divides j, and 0 otherwise. It is upper triangular with ones on the
diagonal, so its determinant is 1. The product R T has the entry [i = j] + [i >= 2] mu(j) in row
i and column j, where [P] is 1 if P holds and 0 if not (`REDHEFFER_ENTRY`): the sum of mu over
the divisors of m is [m = 1] (`DIVISORSUM_MOBIUS`, `Library/multiplicative.ml` of HOL Light). So
R T is the identity plus the product of a column and a row, and by the Weinstein-Aronszajn
identity, det(I + P Q) = det(I + Q P) for rectangular arrays P and Q
(`RING_DET_WEINSTEIN_ARONSZAJN`, `Library/ring_det.ml`), its determinant is 1 plus the sum of
mu(i) over the i from 2 to n, which is M(n). As det T = 1, this is det R. The bound is
`MERTENS_FUNCTION_BOUND_NUM` for it.

**Littlewood's bounds near the critical line** (`Extras/littlewood_pole_kernel.ml`,
`Extras/littlewood_selberg.ml`, `Extras/littlewood_critical_line.ml`). The proofs are for a
class of functions and have three steps. Let f be an admissible function in the sense of the
files of von Koch's theorem, with an exponent m and a constant K, whose zeros in the half-plane
Re s > 0 lie on the line Re s = 1/2. The first step is an explicit formula for a kernel with a
simple pole (`LWK_POLE_EXPLICIT`): for a function k that is holomorphic in Re s > 0 and a point
p to the right of the critical line, the integral of -f'/f(s) k(s)/(s - p) from 2 - i Th to
2 + i Th is 2 pi i times -f'/f(p) k(p) minus the sum of the m(z) k(z)/(z - p) over the zeros z
of f with |Im z| < Th, m(z) the order of z, up to the contribution of the line Re s = 9/20, at
heights Th beyond every bound. The residue theorem and the bound for the left side of the files
of von Koch's theorem serve as they stand (`VK_LD_RESIDUES`, `VK_LD_LEFT_DECAY`), though they
are for a kernel without a pole: for the residues the pole is taken into the entire function
(1 - f(s)/f(p))/(s - p) and Cauchy's integral formula, and for the left side the kernel is
multiplied by 1 - exp(l (s - p)), which vanishes at p, and l tends to infinity. The contour
stays in the half-plane Re s > 0, as in the files of von Koch's theorem, and no functional
equation is used. The second step is an inequality of the kind of A. Selberg's (`LWK_SELBERG`,
`Extras/littlewood_selberg.ml`), at a real point sg with 1/2 < sg <= 1: if |f'/f| <= M on the
line Re w = 1 + eta, x >= 1, y > 1 and 4 x^(1/2 - sg) <= (sg - 1/2) log y, then |f'/f(sg)| is at
most 2 M (x y)^a / (a log y) plus C x^(1/2 - sg) / ((sg - 1/2) log y) (log K + m + 1), where
a = 1 + eta - sg. The kernel is k(w) = ((x y)^(w - sg) - x^(w - sg)) / ((w - sg) log y), with
k(sg) = 1 (the constant `lwk_kernel`, the only one that the new files define). In the explicit
formula the residue at the pole sg is the logarithmic derivative itself. The sum over the zeros
is bounded by the logarithmic derivative again: for a zero z on the critical line 1/|z - sg|^2
is the real part of 1/(sg - z) divided by sg - 1/2, and the sum of the 1/(sg - z) over the zeros
near sg is f'/f(sg) up to a multiple of log K + m + 1 (`LWK_ZERO_SUM_POISSON`, from the local
formula `VK_LOCAL`); the condition on x and y gives it a factor of at most 1/2, so that it is
absorbed. The integral over the line Re w = 2 is moved to the line Re w = 1 + eta and bounded
there by M times the integral of the absolute value of the kernel (`LWK_RIGHT_SHIFT`). No
Dirichlet series occurs in this step: the sum over the prime powers that the books form, and the
exponent 2 - 2 sigma that they draw from it, are not proved. The third step
(`Extras/littlewood_critical_line.ml`) is for an f whose logarithmic derivative is given by a
Dirichlet series for Re s > 1, as in the Riemann-von Mangoldt formula: e/(s - 1) - f'/f(s) is
the sum of the a(n) n^(-s) with |e| <= 1 and |a(n)| <= Lambda(n). Let L be a number with
L >= (m + 1) log(K (|t| + 2)) + 2. The inequality, used for the function that takes w to
f(w + i t) with x = y = L and eta = (sigma - 1/2)/2,
gives |f'/f(sigma + i t)| <= C L^(3/2 - sigma) for 1/2 + 2 / log L <= sigma <= 1
(`LWC_LOGDERIV_NEAR_LINE`). The integral of f'/f over the segment from sigma + i t to 2 + i t is
then at most C L / log L in absolute value (`LWC_LOG_SEGMENT`), and its real part is the
logarithm of |f(2 + i t)| / |f(sigma + i t)|, so that each of the two absolute values is at most
exp(C L / log L) times the other (`LWC_MODULUS_NEAR_LINE`). From the line
sigma = 1/2 + 2 / log L to the critical line the monotonicity in the real part of the file of
the Lindelof hypothesis (`LH_MONOTONE`) costs a factor of at most exp(2 C L / log L), as the
distance is at most 2 / log L (`LWC_CRITICAL_LINE_GENERAL`). For Z(s) = (s - 1) zeta(s), with
m = 2 and K = 12, the number L = 3 log(12 (|t| + 2)) + 2 lies between log |t| and 32 log |t|
for |t| >= 3 (`LWC_ZETA_HEIGHT`), which gives the four statements; for Re s >= 1 the bound for
zeta'/zeta is that of `LITTLEWOOD_ZETA_LOGDERIV`. The four lemmas are proved from their
hypotheses; the Riemann hypothesis enters as the hypothesis on the zeros, for Z
(`VK_XI_ZERO_HALF`).

**The Mertens function with Littlewood's bound** (`Extras/mertens_littlewood.ml`). The bound for
1 / zeta near the critical line: for every L >= 10, |1 / zeta(s)| <= exp(C L / log L) at all s
with log(|t| + 2) <= L and sigma >= 1/2 + 2 / log L (`LWM_INV_ZETA_XI_BOUND`; from
`LWC_MODULUS_NEAR_LINE` for Z, and for |t| < 1, where the pole of zeta is near, from the bound
for Z'/Z of the file of the Lindelof hypothesis, `LH_LD_BOUND`). The number L is a parameter of
its own because the contour of Perron's formula passes all the small heights: one L serves all t
with |t| + 2 <= e^L. For all s with sigma >= 1/2 + 2 / log L it follows
that |1 / zeta(s)| <= exp(C L / log L) (|t| + 2)^(C / log L) (`LWM_INV_ZETA_XI_HALFPLANE`).
Perron's formula is the general theorem of the file of the Mertens function as it stands
(`MF_PARTIAL_SUMS_HALFPLANE`): if |1 / zeta(s)| <= B (|t| + 2)^e for sigma >= 1/2 + d,
then |M(y)| <= (129 + 30 B / e) (y + 1)^(1/2 + d + 4 e) for y >= 1; the numbers d, e and B need
not be constants. With L = log x, d = 2 / log log x, e = c / log log x and
B = exp(c log x / log log x) it gives |M(y)| <= sqrt(y) exp(C log x / log log x) for x >= 3 and
1 <= y <= x (`LWM_MERTENS_UNIFORM`; where log log x is below the constant c the
bound |M(y)| <= y is enough), and the fifth statement is the case y = x. The sum of lambda(n)
over the n <= x is the sum of the M(x / r^2) over the r >= 1 with r^2 <= x (`LVF_SUM_MERTENS` of
`Extras/liouville_function.ml`); each term is at most (sqrt(x) / r) exp(C log x / log log x) by
the form with y, and the sum of the 1/r is at most 1 + log x.

**The order of zeta in the critical strip, and its moments** (`Extras/zeta_strip_order.ml`). Let
Z(s) = (s - 1) zeta(s) and G(s) = (s/2) pi^(-s/2) Gamma(s/2), so that G Z is Riemann's function
xi. In the strip 0 < Re s < 1 the functional equation is G(s) Z(s) = G(1 - s) Z(1 - s), and
G = exp(A) with the logarithm A of the file of the Riemann-von Mangoldt formula
(`RVM_ZETA_HYPOTHESES`), whose real part is needed here: for 0 <= x <= 1 and |t| >= 2,
Re A(1 - x - i t) - Re A(x + i t) is (1/2 - x) log(|t| / 2 pi) up to 4 (`ZO_GAMMA_LOG_RE`, from
Stirling's formula with a bounded error, `GARG_LGAMMA_STIRLING` of `Extras/gamma_argument.ml`;
the terms pi |y| / 2 of the formula at the two points cancel, `ZO_ARG_PAIR`).
So |zeta(s)| <= C |t|^(1/2 - Re s) |zeta(1 - s)| for 0 < Re s <= 1/2 and |t| >= 2
(`ZO_ZETA_REFLECT`), and the line Re s = 0 follows by continuity (`ZO_ZETA_EDGE`): the
functional equation is used in the open strip only. With the bound of
`LINDELOF_HYPOTHESIS_HALFPLANE` for zeta(1 - s) this is the first statement, and with that of
`LITTLEWOOD_ZETA_HALFPLANE` the second. The moments are an integration:
if |zeta(1/2 + i t)| <= B on the segment, the integral of its k-th power over an interval of the
length b is at most b B^k (`ZO_MOMENT_BOUND`), with the bound of `LINDELOF_HYPOTHESIS` for the
exponent e / (2k + 1) and with that of `LITTLEWOOD_ZETA_CRITICAL_LINE`; for the latter the
function log t / log log t, which is not monotone, is compared at two heights
(`ZO_LOG_LOG_HEIGHTS`).

**The divisor problem of Piltz** (`Extras/dirichlet_polar_sums.ml`,
`Extras/piltz_divisor_problem.ml`). The Dirichlet series of d_k is zeta^k for Re s > 1
(`PD_TUPLES_DSERIES`; d_k is the k-fold convolution of the constant 1, and d_k(n) is O(n^e),
`PD_TUPLES_BOUND`). The file defines one constant, `pd_tuples`, the set of the k-tuples with a
given product; it is in no printed statement. In the books the sum of the d_k(n) is reached from
the integral of zeta(s)^k x^s / s over a vertical line, which is moved to the left across the
pole at 1. Here the pole is taken away first: there are numbers b(0), ..., b(k - 1), with
b(k - 1) = (-1)^(k-1) / (k - 1)!, and an entire function G such that zeta(s)^k is G(s) plus the
sum of the b(j) times the j-th derivative of zeta at s, for all s other than 1
(`PD_POLAR_PART`), and the j-th derivative of zeta is the Dirichlet series of the (-log n)^j
(`PD_ZETA_DERIVATIVE_DSERIES`). So G is the Dirichlet series of a(n) = d_k(n) minus the sum of
the b(j) (-log n)^j, and G is O((|t| + 2)^e) in every half-plane Re s >= 1/2 + d
(`PD_POLAR_GROWTH`): this is where the hypothesis is used, through `ZH_XI_OVER_S_BOUND` and
Cauchy's inequality for the derivatives of zeta (`PD_ZETA_DERIVATIVE_HALFPLANE`). The theorem
for partial sums of the file of the Mertens function, whose contour meets no pole, is applied to
what is left: a sequence that is O(n^e) for every e > 0 and whose Dirichlet series continues to
such a function has partial sums O(x^(1/2 + e)) (`PD_PARTIAL_SUMS_GROWTH`, a general lemma with
hypotheses on a sequence and a function; it is `MF_PARTIAL_SUMS_HALFPLANE`, which asks for a
bounded sequence, after a twist by a small power of n and a partial summation). The main term
comes from the sums of the powers of the logarithm: the sum of the (log n)^j over the n <= x is
x Q(log x) + O((1 + log x)^j) with a polynomial Q of degree j and leading coefficient 1
(`PD_LOG_POWER_SUM`).

**Dirichlet's divisor problem** (`Extras/dirichlet_divisor_problem.ml`). The hyperbola method.
The sum of tau(n) over the n <= N is the sum of the integer parts [N/d] over the d <= N
(`DDP_TAU_SUM`), and with M = [sqrt N] it is twice the sum over the d <= M, minus M^2
(`DDP_HYPERBOLA`): the lattice points under the hyperbola are counted by columns and by rows,
and those of the square are in both counts. The sum of the [x/d] over the d <= M differs from x
times the harmonic number H_M by at most M (`DDP_FLOOR_SUM`), and
log n + gamma <= H_n <= log(n + 1) + gamma (`DDP_HARMONIC_EULER`; gamma is the limit of
H_n - log n, `EULER_MASCHERONI` of HOL Light). Together the error is at most 2 y + 4 y + 2 y
with y = sqrt(x) (`DDP_DIVISOR_SUM`). No hypothesis and no zeta function is used.

**Cramer's mean value theorem** (`Extras/zero_pair_sums.ml`, `Extras/cramer_mean_value.ml`). The
sum of Lambda(n) against the weight that is 1 up to x and falls linearly to 0 at x + 1 differs
from psi(x) by at most log(x + 1) (`CM_TRAPEZOID_AVERAGE`). The explicit formula of the files of
von Koch's theorem for that weight (`VK_EXPLICIT_ZEROS`) gives it as x + 1/2 minus a sum over
the zeros rho of Z with |Im rho| < Th, up to an error; for X >= 2 one height Th near (2 X + 1)^4
serves all x in the interval from X to 2 X, with an error at most C sqrt(x)
(`CM_EXPLICIT_AVERAGE`). By the Riemann hypothesis the zeros are the points 1/2 + i g
(`CM_ZEROS_ORDINATES`, from `VK_XI_ZERO_HALF`), so that a sum over them is a sum over the
ordinates (`CM_ZERO_SUM_ORDINATES`), and the sum over the zeros is the integral over the segment
from x to x + 1 of U(u), the sum of the m(g) u^(1/2 + i g) / (1/2 + i g) (`CM_ZERO_SUM_AVERAGE`;
m(g) is the order of the zero). By the inequality of Cauchy and Schwarz (`CM_SEGMENT_SQUARE`,
for any interval, here for a segment of length one) and an inequality for moving averages
(`CM_MOVING_AVERAGE`, for a window of any length, here of length one; by primitives, with no
theorem on double integrals) the integral of (psi(x) - x)^2 is reduced to the integral of |U|^2
over the interval from X to 2 X + 1. That is at most 24 Y^2 times the sum over the pairs of
ordinates g, h of m(g) m(h) / (|rho| |rho'| (1 + |g - h|)^2) (`CM_MEAN_SQUARE`, a lemma of
analysis without a zeta function; the second power of 1 + |g - h| comes from an average over the
scale, and it is what Selberg's mean square needs). Each term is at most the term with the first
power, and the double series of these over the pairs of the zeros converges (`CM_ZERO_PAIRS`):
the zeros are counted in the rings k <= |Im z| < k + 1 (`VK_LD_ZERO_RING` and `VK_LD_RING_SUM`
of `Extras/von_koch_contour.ml`), and the double sum over the rings is bounded
(`CM_PAIR_SERIES`). The file defines one constant, `cm_zero_sum`, the function U; it is in no
printed statement.

**Cramer's mean value theorem with its constant, and Schmidt's theorem**
(`Extras/zero_log_mean.ml`, `Extras/cramer_mean_limit.ml`, `Extras/schmidt_oscillation.ml`). The
mean value lemma (`CML_LOG_MEAN_SQUARE`): for a finite set S of real numbers, complex numbers
c(g) and 0 < a <= b, the integral over [a, b] of |U(y)|^2 / y, where U(y) is the sum of the
c(g) y^(i g) over S, differs from log(b/a) times the sum of the |c(g)|^2 by at most the sum over
the pairs g, h of different members of S of |c(g)| |c(h)| min(log(b/a), 2 / |g - h|): the
diagonal is exact, which is what a limit needs. For the zeros, with c(g) = m(g) / rho: the sums
of the m(g)^2 / |rho|^2 do not decrease and are bounded by the double series over the pairs of
the zeros (`CM_ZERO_PAIRS`), so that they have a limit A, which is positive as there is a zero
(`CML_DIAGONAL_LIMIT`); the pairs that are not both below a height Z add up to at most e, for a
suitable Z (`CML_PAIRS_TAIL`); and the sum over the ordinates of (m(g) / rho) y^(i g) is real
for y > 0 (`CML_ZERO_SUM_REAL`). The limit: for a large X let L = log X and W = L^6. The
explicit formula with the cut at the one height X gives |(psi(x) - x) / sqrt x + S(X,
x)| <= C L^2 / sqrt x for 2 <= x <= X, where S(X, x) is the sum over the zeros up to X
(`CML_EXPLICIT_UNIFORM`). On the interval from 1 to W von Koch's bound makes the integral of
((psi(x) - x) / x)^2 at most a constant times (log L)^5 (`CML_LOW_RANGE`); on the interval from
W to X it differs from the integral of S(X, y)^2 / y by a part that is small against L
(`CML_MAIN_RANGE`), and the latter is log(X/W) times the diagonal up to K + e log(X/W)
(`CML_PAIRS_BOUND`), so that it is asymptotic to A L (`CML_MAIN_TERM_LIMIT`). Schmidt's theorem:
for real t and a the integral of (psi(x) - x) cos(t log x - a) / (x sqrt x) over the interval
from 1 to X, divided by log X, tends to -Re(m(t) e^(i a) / (1/2 + i t)), where m(t) is the order
of zeta at 1/2 + i t (`SCH_FOURIER_MEAN`): in the sum over the zeros only the term of g = t
resonates, and the rows of the double series bound the others (`CML_ROW_SUM`, `SCH_RESONANCE`).
If psi(x) - x < c sqrt x for all large x, the function
(c sqrt x - (psi(x) - x)) (1 + cos(g log x - a)) / (x sqrt x) is not negative for large x, and
its mean tends to c + Re(m(g) e^(i a) / (1/2 + i g)), which is negative for an ordinate g > 0, a
suitable a and a small c (`SCH_ONE_SIDED`); at the frequency 0 the mean is 0, as zeta(1/2) is
not 0. The other side is the same with -(psi(x) - x). The classical proof rests on a theorem of
Landau on Dirichlet integrals, which is not needed here. The three files define no constant.

**Selberg's theorem on primes in almost all short intervals** (`Extras/zero_pairs_low_high.ml`,
`Extras/selberg_mean_square.ml`, `Extras/primes_almost_all_intervals.ml`). Let X >= 2 and
0 < h <= X. The explicit formula with the cut at the points x + h and x, with the height 3 X,
gives psi(x + h) - psi(x) - h as minus the real part of the sum of the
m(g) ((x + h)^rho - x^rho) / rho over the ordinates |g| <= 3 X, up to C log(X)^2
(`SMS_EXPLICIT_DIFFERENCE`). The ordinates are split at the height X/h. For the low ones the sum
is the integral over the interval from x to x + h of the sum of the m(g) v^(rho - 1), and by the
inequality of Cauchy and Schwarz (`CM_SEGMENT_SQUARE`), the inequality for moving averages
(`CM_MOVING_AVERAGE`) and the mean value lemma `CM_MEAN_SQUARE` its mean square is at most a
constant times h^2 times the sum over the pairs of the low ordinates of
m(g) m(k) / (1 + |g - k|)^2, which is at most C (X/h + 1) log(X/h + 2)^2 (`ZLH_LOW_PAIRS`). For
the high ones the sum is H(x + h) - H(x) with H(y) the sum of the (m(g) / rho) y^rho, and the
mean value lemma gives a constant times X^2 times the sum over the pairs of the high ordinates
of m(g) m(k) / (|rho| |rho'| (1 + |g - k|)^2), which is at most C log(X/h + 2)^2 / (X/h + 1)
(`ZLH_HIGH_PAIRS`). Both parts are at most C h X log(2 X / h)^2, and the error of the explicit
formula costs X log(X)^4 (`SMS_MEAN_SQUARE_ALL`), which is at most 16384 h X log(2 X / h)^2 for
h >= log(X)^2. With the first power of 1 + |g - k| in the mean value lemma a logarithm would be
lost here. The two sums over the pairs are counted in the rings k <= |Im z| < k + 1
(`VK_LD_ZERO_RING`, `CM_RING_PAIRS`). The theorems on almost all intervals follow by the
inequality of Chebyshev for the measure (`SAI_MARKOV`): with D the number of the primes in (x,
x + h] and P = psi(x + h) - psi(x), D log x <= P <= D log(x + h) + Q, where Q, the weight of the
proper powers of primes in the interval, is at most 18 log(X)^2 (h / sqrt X + 1)
(`SAI_PSI_COUNT`, `SAI_POWERS_BOUND`); the sets are measurable (`SAI_PRIME_FREE_MEASURABLE`,
`SAI_COUNT_LEVEL_MEASURABLE`); and when h is at most a multiple of log(X)^2 the bounds are at
least X (`SAI_INTERVAL_BOUND`).

**The gaps between primes after Selberg** (`Extras/prime_gaps_squares.ml`). Write d(p) = p' - p
for the gap that begins at p; 1 <= d(p) <= p by Bertrand's postulate (`PGS_GAP_BOUNDS`). Open
intervals that follow one another in a measurable set have lengths that add up to at most its
measure (`PGS_INTERVALS_MEASURE`). Selberg's theorem for the intervals from X to 2 X and from
2 X to 4 X bounds the measure of the x in [X, 4 X] for which (x, x + h] contains no prime by
C X log(X)^2 / h (`PGS_PRIME_FREE_DOUBLE`). For the primes p in (X, 2 X] with d(p) >= h the
intervals (p, p' - h/2) follow one another, lie in [X, 4 X], and for no x in one of them does
(x, x + h/2] contain a prime; as d(p) <= 2 (d(p) - h/2), these gaps add up to at most
C X log(X)^2 / h (`PGS_BLOCK_GAPS`), and the blocks add up by induction (`SELBERG_LARGE_GAPS`).
The squares: if 2^j <= d(p) < 2^(j + 1), then d(p)^2 <= 2^(j + 1) d(p), and the first statement
at h = 2^j bounds each scale by 2 C x log(x)^2; there are at most 4 log x scales
(`PGS_SQUARES_SCALES`). Legendre: for an n in [M, 2 M) without a prime between n^2 and (n + 1)^2
and an x in (n^2, n^2 + n) the interval (x, x + M] contains no prime; these intervals follow one
another in [M^2, 4 M^2], and each has a length n >= M, so that there are at most C log(M)^2 such
n (`PGS_LEGENDRE_BLOCK`), and the blocks M = 2^k add up to at most C log(N)^3.

**The series of Riesz and of Hardy and Littlewood** (`Extras/riesz_series.ml`,
`Extras/riesz_criterion.ml`). Each power series is written as a double series, with 1 / zeta(j)
as the sum of the mu(n) / n^j (`KFREE_MOBIUS_SERIES`, `Extras/kfree_numbers.ml`, which is
`DIRICHLET_SERIES_MOBIUS` of HOL Light in real numbers), and the order of the two summations is
changed (`RZ_SERIES_SWAP`, `RZ_ZETA_SERIES_SWAP`): the partial sum to N of the series of the
mu(n) / n^j differs from 1 / zeta(j) by at most 1/N, for all j >= 2 and N >= 1
(`RZ_MOBIUS_SERIES_TAIL`), and the series of the coefficients converges absolutely. The inner
sums over k are exponential series (`RZ_EXP_SERIES`), and they give the two identities
(`RIESZ_SERIES_MOBIUS`, `HARDY_LITTLEWOOD_SERIES_MOBIUS`). No contour integral, no bound for
1 / zeta and no hypothesis is needed for them. The bounds are bounds for the sums over n, by the
route of Riesz: summation by parts against the Mertens function M(n), for
which |M(n)| <= C n^(1/2 + e) by the Riemann hypothesis (`MERTENS_FUNCTION_BOUND_NUM`,
`Extras/mertens_function.ml`). If |g(n)| <= A n^(-s) and |g(n + 1) - g(n)| <= B n^(-s) / n for
all n >= 1, where s > 1/2, then the sums of the mu(n) g(n) are at most a constant, which depends
on s only, times A + B (`RZ_MOBIUS_DECAY`). For F the sequence is
g(n) = (x / n^2) exp(-x / n^2), and for G it is g(n) = exp(-x / n^2) / n. The mean value theorem
bounds their steps (`RZ_RIESZ_KERNEL_STEP`, `RZ_HL_KERNEL_STEP`), and min(1, w) <= w^t for
0 <= t <= 1 turns the bounds into powers of n (`RZ_RIESZ_KERNEL_DECAY`, `RZ_HL_KERNEL_DECAY`):
this takes the place of the classical cut of the sum over n at the square root of x. With
t = 1/4 + e for F and t = 1/4 - e for G the partial sums are at most 3 K x^(1/4 + e) and
3 K x^(e - 1/4) in absolute value, K being the constant of `RZ_MOBIUS_DECAY` for s = 1/2 + 2 e,
and so are their limits. For G the term -1 of the kernel is dropped first: the sum of the
mu(n) / n is 0 (`MOBIUS_SERIES_AT_1_REAL`, `Extras/mobius_series.ml`; `RZ_HL_MOBIUS_SERIES`).
The Riemann hypothesis is used for the bound of M(n) and for the sum of the mu(n) / n, and
nowhere else.

**The numbers of Maslanka** (`Extras/baez_duarte.ml`). The route is that of Riesz. By the
binomial theorem the term (mu(n) / n^2) (1 - 1/n^2)^k is the sum over j <= k of the
(-1)^j binom(k,j) mu(n) / n^(2j + 2), and the series of the mu(n) / n^(2j + 2) has the sum
1 / zeta(2j + 2) (`KFREE_MOBIUS_SERIES`): this is the identity. For the bound, the kernel
g(n) = (1/n^2) (1 - 1/n^2)^k and its steps g(n + 1) - g(n) are bounded in powers of k and n
(`BD_KERNEL_DECAY`), and the lemma of the criterion of Riesz on sequences that decay
(`RZ_MOBIUS_DECAY` of `Extras/riesz_criterion.ml`: summation by parts against the Mertens
function) bounds the sums of the mu(n) g(n) by a constant times k^(-3/4 + e). The Riemann
hypothesis is used for the bound of the Mertens function in that lemma and nowhere else.

**The zeros of xi: the partial fractions, Hadamard's product, Li's criterion**
(`Extras/xi_local_formula.ml`, `Extras/xi_partial_fractions.ml`,
`Extras/xi_hadamard_product.ml`, `Extras/digamma_values.ml`, `Extras/zeta_at_zero.ml`,
`Extras/zeta_zeros_inverse_squares.ml`, `Extras/li_criterion.ml`). The local formula: for every
T >= 2 there is a function e, holomorphic on the open disc of radius T about the point 1 and at
most B log T in absolute value on the closed disc of radius T/2, such that xi'/xi is the sum of
the m(g) / (z - rho) over the ordinates |g| <= T plus e, at the points of the open disc that are
no zeros (`XI_LOCAL_REMAINDER`). It is the local formula for the logarithmic derivative of an
entire function of the files of von Koch's theorem (`LOG_DERIVATIVE_LOCAL_DISC`) with its
remainder as one holomorphic function (`XI_LOG_DERIVATIVE_REMAINDER`, by removable
singularities), for xi, which has order at most 1 (`XI_GROWTH`). As xi'/xi and the sums are odd
about the point 1/2, the remainder at s is (e(s) - e(1 - s)) / 2, and Cauchy's inequality on the
disc gains the factor 1/T: the difference is at most C |2 s - 1| log T / T
(`XI_PARTIAL_FRACTIONS_RATE`), which gives the limit and, by Cauchy's inequality again, the
limits for the derivatives of every order (`XI_LOGDERIV_DERIVATIVES`). The product: at a point
that is no zero of xi the product P(T, .) over the ordinates up to T has the logarithmic
derivative F(T, .), the sum of the partial fractions; by the rate, P(T, b) / xi(b) is
exp(w) P(T, a) / xi(a) with w tending to 0, along a segment without zeros (`XI_HADAMARD_STEP`),
and the theorem spreads from 0, where P = 1 = 2 xi(0), to the two half-planes beside the
critical line and through a point of the line that is no zero. The sum of the inverse squares is
the partial fractions at s = 1, where the real part of m / (1 - rho) is (m/2) / |rho|^2, with
the value of xi'/xi at 1, which `Extras/zeta_at_zero.ml` proves on HOL Light's library alone
(`XI_LOGDERIV_AT_1`): in the half-plane Re s > 0, xi = G Z with G(s) = pi^(-s/2) Gamma(s/2 + 1)
and Z(s) = (s - 1) zeta(s), so that xi'/xi(1) = (psi(3/2) - log pi) / 2 + Z'(1) / Z(1) with the
digamma function psi; Z'(1) is Euler's constant (`ZAZ_CONTINUATION_DERIV_1`), and
psi(3/2) = psi(1/2) + 2 = 2 - gamma - 2 log 2 (`DIGAMMA_RECURRENCE`, `DIGAMMA_HALF`, from the
functional equations of the gamma function and the convexity of its logarithm).
Li's numbers: by Leibniz's rule the n-th derivative of
s^(n-1) log xi(s) at 1 is (n - 1)! times the sum over j = 1, ..., n of
binom(n,j) L^(j)(1) / (j - 1)!, with L = log xi (`LI_LEIBNIZ`); the derivatives of L at 1 are
the limits of the sums of the m(g) / (1 - rho)^j (`XI_LOGDERIV_DERIVATIVES` at s = 1), and the
binomial theorem puts them together (`LI_BINOMIAL`, `LI_ZERO_SUMS`; the set of the ordinates
goes into itself under g -> -g: `XI_ORDINATES_SYMMETRIC`). For rho on the line |1 - 1/rho| = 1,
so that every term 1 - (1 - 1/rho)^n has a real part that is not negative (`LI_TERM_POS`), and
so has the limit.

**The values of xi and zeta** (`Extras/zeta_at_zero.ml`, `Extras/zeta_zeros_inverse_squares.ml`,
`Extras/li_criterion.ml`). By the functional equation xi'(1 - s) = -xi'(s) (`XI_DERIV_REFLECT`),
so that xi'/xi(0) is the negative of xi'/xi(1) (`XI_LOGDERIV_AT_0`). On the disc |s| < 1,
xi(s) = (s - 1) G(s) zeta(s), and the factor (s - 1) G(s) has the logarithmic derivative
-1 - (gamma + log pi) / 2 at 0 (`DIGAMMA_ONE`); so zeta'/zeta(0) = log(2 pi)
(`ZETA_LOGDERIV_0`), and zeta(0) = -1/2 gives zeta'(0). The sum of the m / rho is the partial
fractions at s = 0. The first of Li's numbers is the derivative of log xi at 1, the centre of
the disc on which that logarithm is holomorphic (`LI_LOG_NEAR_1`). For the lowest zero: the sums
of the m(g) / |rho|^2 have terms that are not negative, so that none exceeds the limit
(`ZIS_PARTIAL_SUMS_BOUND`); an ordinate g other than 0 comes with -g, of the same order
(`XI_ORDINATES_SYMMETRIC`), and both terms are in the sum for T = |g|, so that
2 m(g) / |rho|^2 <= 2 + gamma - log(4 pi) (`ZIS_ZERO_PAIR_BOUND`). The numbers:
e^43 <= (4 pi)^17, so that 43/17 <= log(4 pi) (`ZIS_LOG_4PI`), and with gamma < 0.5773 the limit
is less than 8/145 = 2 / (1/4 + 36). A zero s of zeta with 0 < Re s < 1 is a zero of xi and has
Re s = 1/2 (`RH_XI_EQ_0`, `RH_XI_ZEROS`); its ordinate is not 0, as zeta has no zero on the real
segment between 0 and 1 (`RH_RIEMANN_ZETA_REAL_NE_ZERO`), and its order is at least 1: so its
ordinate is greater than 6 in absolute value.

**The squarefree numbers** (`Extras/kfree_numbers.ml`, `Extras/squarefree_count.ml`). Let
k >= 1. For n >= 1 the sum of mu(d) over the d with d^k | n is 1 if n is k-free and 0 otherwise
(`KFREE_MOBIUS_SUM`); this is proved without factorizations: these d are the divisors of the
largest of them (`KFREE_DIVISORS`). Summed over the n <= x, with the two summations exchanged,
it gives Q_k(x) as the sum of mu(d) [x / d^k] over the d with d^k <= x, where [u] is the largest
integer <= u (`KFREE_COUNT_MOBIUS`). Without a hypothesis, for k >= 2 and y = x^(1/k): the sum
differs from x times the sum of the mu(d) / d^k over the d <= y by at most y
(`KFREE_FLOOR_SUM`), and that sum differs from 1 / zeta(k) by at most 2 y / x
(`KFREE_MOBIUS_TAIL_ELEMENTARY`), so that |Q_k(x) - x / zeta(k)| <= 3 y
(`KFREE_COUNT_ELEMENTARY`); zeta(2) = pi^2 / 6 (`RIEMANN_ZETA_2`, of HOL Light) gives the
squarefree numbers and their density. With the Riemann hypothesis the sum is cut at a real y
with 1 <= y and y^k <= x. The d <= y are treated as before, and now the sum of the mu(d) / d^k
over the d <= y differs from 1 / zeta(k) by O(y^(1/2 + e - k)) (`KFREE_MOBIUS_TAIL`): by partial
summation (`MF_PARTIAL_SUMS`, `Extras/mobius_series.ml`) from the bound for the Mertens function
M (`MERTENS_FUNCTION_BOUND_NUM`). For the d > y, [x / d^k] is the number of the m >= 1 with
m d^k <= x, and with the two summations exchanged the sum is that over the m <= x / y^k of
M((x / m)^(1/k)) - M(y), which is O(x y^(1/2 + e - k)) by the bound for M
(`MERTENS_FUNCTION_BOUND`; `KFREE_LARGE_DIVISORS`). With y = x^(2/(2k+1)) the three parts are
O(x^(2/(2k+1) + e)) (`KFREE_COUNT`), and k = 2 is `SQUAREFREE_COUNT`. The Riemann hypothesis is
used through the two forms of the bound for the Mertens function, and nowhere else.

**Cramer's theorem** (`Extras/prime_gaps.ml`, `Extras/prime_gaps_explicit.ml`). Von Koch's
estimate for theta gives at once a prime in every interval x < p <= x + C sqrt(x) log(x)^2, and
with it the primes between cubes. Cramer's theorem saves one logarithm. The explicit formula of
the proof of von Koch's theorem is taken with the sum over the zeros kept (`VK_EXPLICIT_ZEROS`,
`Extras/von_koch_contour.ml`), and its second difference is formed before anything is estimated.
For a natural number H, the sum of von Mangoldt's function against the triangle that rises from 0
at x - H to H at x and falls to 0 at x + H is H^2 minus a sum over the zeros rho of a kernel
K(rho), up to an error of the size of H x^(9/20) log(x)^2. By the Riemann hypothesis the zeros
have the real part 1/2, and there |K(rho)| is at most 2 H^2 / sqrt(x) and at most
16 x sqrt(x) / |rho|^2, if 2 H <= x. The proof of von Koch's theorem counts the zeros up to a
height and bounds the sum of the 1 / |rho|^2 from a height on, for every function of its kind
(`VK_LD_ZERO_COUNT`, `VK_LD_ZERO_TAIL`). With these for Z(s) = (s - 1) zeta(s), the first bound
below the height x/H and the second above it bound the sum over the zeros by a multiple of
H sqrt(x) log(x). So
H (psi(x + H) - psi(x - H)) is at least H^2 - C (H sqrt(x) log(x) + H x^(9/20) log(x)^2 + 1)
(`PG_PSI_SHORT_INTERVAL`). If no prime lies between x - H and x + H, only proper powers of primes
are counted, and they are few in a short interval (`PRIME_POWER_SUM_INTERVAL`):
psi(x + H) - psi(x - H) is then at most 8 log(x)^2 (3 H / sqrt(x) + 1). For large x and H a large
multiple of sqrt(x) log(x) the two bounds contradict each other, so the interval has a prime.

**The primes in short intervals, and the n-th prime** (`Extras/primes_short_intervals.ml`). For
2 <= a <= b the difference Li(b) - Li(a) lies between (b - a) / log b and (b - a) / log a
(`PRIMES_SHORT_LI_INCREMENT`), and for b <= 2 a it differs from (b - a) / log a by at most
(b - a) / log(a)^2 (`PRIMES_SHORT_LI_MAIN_TERM`). Von Koch's theorem at x and at y gives the
number of the primes in (x, y] as Li(y) - Li(x) up to 4 |B| sqrt(x) log(x), for x <= y <= 2 x
(`PRIMES_SHORT_COUNT_LI`), and sqrt(x) log(x) is at most a constant times h / log(x)^2 when
h >= x^(1/2 + e) (`LOG_POW_LE_RPOW` of `Extras/log_power_bound.ml`, a lemma on HOL Light's
library alone). For the n-th prime, if |Li(y) - Li(a)| <= d
then |y - a| <= d (log a + 4 d / sqrt a) (`PRIMES_SHORT_LI_INVERSE`), and von Koch's theorem at
the n-th prime gives d = |B| sqrt(p) log(p).

**The Riemann-von Mangoldt formula** (`Extras/gamma_argument.ml`, `Extras/zero_counting.ml`).
The file counts the zeros of a general function first (`RVM_COUNT_GENERAL`): of an admissible
function f in the sense of the files of von Koch's theorem, with an exponent m and a constant K,
whose zeros in the half-plane Re s > 0 lie on the line Re s = 1/2 and which a functional
equation exp(A(s)) f(s) = w exp(A(1 - s)) g(1 - s) ties to a second such function g; the
conditions are in the subsection of the formula, above. The count is by the argument principle.
Let b >= 2 be a height such that f has no zero on the upper and on the lower side of the
rectangle with the corners 9/20 - i b and 2 + i b. The integral of f'/f over the boundary of the
rectangle is 2 pi i times the number of the zeros of f in the half-plane Re s > 0
with |Im s| < b, each counted with its order (`RVM_COUNT_INTEGRAL`, from the residue theorem of
the files of von Koch's theorem), and its imaginary part is the change of the argument of f
around the rectangle. Write L = log K + (m + 1) log b. On the right side, Re s = 2, the change
is at most pi + 2 in absolute value, by the Dirichlet series of f'/f. On the lower and the upper
side it is O(L): near the height b the logarithmic derivative is, up to O(L), a sum of O(L)
partial fractions 1/(s - rho), and each of them changes the argument along a segment by less
than pi (`RVM_HORIZONTAL_ARG`); this is the estimate that the books state as S(T) = O(log T). On
the left side, Re s = 9/20, the functional equation gives a logarithm of f from a logarithm of g
to the right of the critical line and from A, and the condition on the imaginary part of A gives
2 b log(Q b / 2 pi) - 2 b + O(L), up to 4 B (`RVM_LEFT_SIDE`). A height b without a zero on the
two sides lies in every interval [T, T + 1], the zeros between the heights T and b are
O(log K + (m + 1) log T) with their orders, and the main term moves by at most log Q + 6 log T
between T and b. The order of a zero of f is the least k such that the k-th derivative of f is
not 0 there (`RVM_ORDER_ENTIRE`). For the zeta function, f = g = Z with Z(s) = (s - 1) zeta(s),
and A is a logarithm of the factor (s/2) pi^(-s/2) Gamma(s/2) of Riemann's function xi;
Stirling's formula gives the imaginary part of the logarithm of the gamma function:
Im log Gamma(x + i y) = y log |y| - y + O(1) for 0 <= x <= 1 and |y| >= 1 (`GARG_IM_LGAMMA`,
`Extras/gamma_argument.ml`, a file on HOL Light's library alone). The zeros of Z come in
conjugate pairs, so the number of those with 0 < Im s <= T is half of the count, up to the order
of Z at 1/2. The hypothesis on the zeros of f and of g is used in the count by the contour,
whose left side is to the left of all the zeros, in the logarithm of g to the right of the
critical line, which the left side takes, and in the passage from the count on the rectangle to
the count of the theorem; for Z it is the Riemann hypothesis, which enters also in the passage
to the zeros of zeta in the strip and in the second statement. The order of a zero of zeta is
the least k such that the k-th derivative of zeta is not 0 there (`RVM_ORDER_DERIVATIVE`).

**The zeros of zeta in short intervals, and the n-th zero** (`Extras/zero_ordinates.ml`). All
five statements are real analysis on `RIEMANN_VON_MANGOLDT_LINE`: with a constant B and
F(T) = (T / 2 pi) log(T / 2 pi) - T / 2 pi, |N(T) - F(T)| <= B log T for T >= 2. The ordinates
in (0,b] are finitely many (`ZETA_ZERO_ORDINATES_FINITE`, from `RVM_ZEROS_FINITE` of
`Extras/zero_counting.ml`), so that a sum over the ordinates in (a,b] is a difference of two
counts (`ZETA_ZERO_COUNT_WINDOW`), and N does not decrease (`ZETA_ZERO_COUNT_MONO`). The unit
interval: F moves by at most 3 log T from T to T + 1 (`RVM_MAIN_TERM_STEP`,
`Extras/zero_counting.ml`), and each of the two remainders B log(T + 1) and B log T is at most
3 |B| log T (`RVM_ABSORB` of the same file), so that C = 6 |B| + 3 serves. The gap: x log x - x
lies above its tangents (`ZETA_ZERO_MAIN_TERM_STEP`), so that
F(T + C) - F(T) >= (C / 2 pi) log(T / 2 pi); with C = 48 |B| + 64 and T >= C, and with two
bounds for logarithms (`ZETA_ZERO_GAP_LOG_BOUNDS`), this gives N(T + C) - N(T) >= 4 log T > 0.
For the last three statements a weaker form of the formula is
enough: |2 pi N(T) - T log T| <= A T for T >= 2 (`ZETA_ZERO_COUNT_LINEAR`). The n-th ordinate
exists: by the linear form N(b) >= n at some b; if N(b) is not 0, the largest ordinate g in
(0,b] has N(g) = N(b) (`ZETA_ZERO_COUNT_ATTAINED`), so that the set of the ordinates t <= b with
N(t) >= n is finite and not empty, and its least element is the g of the statement; two numbers
with the two properties cannot differ. The asymptotic formula is proved for a counting function
in general (`ZETA_ZERO_ORDINATE_GENERAL`): if N does not decrease and |b N(t) - t log t| <= A t
for t >= 2, with b > 0, then for all large n every g with N(g) >= n and N(u) < n for all u < g
has |g log n / (b n) - 1| <= e. Under it is an inversion: if |b x - g log g| <= C g, then
g log x / (b x) is within e of 1 for all large g (`ZETA_ZERO_ORDINATE_INVERSION`). The
limit: |N(T) / (T log T) - 1 / (2 pi)| <= |A| / (2 pi log T). The Riemann hypothesis enters
through `RIEMANN_VON_MANGOLDT_LINE` and, for the finiteness of the sets, through
`VK_XI_ZERO_HALF`.

**The zeros counted with Littlewood's remainder** (`Extras/zero_counting_littlewood.ml`). The
general theorem (`RVM_COUNT_LITTLEWOOD_GENERAL`) is that of the Riemann-von Mangoldt formula,
above, with the change of the argument of f on the horizontal sides bounded by O(L / log L) in
the place of O(L), where L >= (m + 1) log(K (|t| + 2)) + 2 at the height t; write d = 2 / log L.
From 1/2 + d + i t to 2 + i t the change is the imaginary part of the integral of
`LWC_LOG_SEGMENT`, in the paragraph on Littlewood's bounds near the critical line. What is added
is the passage across the line. The local formula of the files of von Koch's theorem
(`VK_LOCAL`) gives f'/f(s), up to a multiple of L, as the sum of the 1/(s - rho) over a list of
the zeros rho near 2 + i t; by the hypothesis they are rho = 1/2 + i g, and at the point
s1 = 1/2 + d + i t the bound |f'/f(s1)| <= C L (`LWC_LOGDERIV_NEAR_LINE`) says that the sum of
the d / (d^2 + (t - g)^2) over the list is at most C L (`LWC_LOCAL_NEAR_LINE`). On the segment
from 1/2 - d + i t to 1/2 + d + i t the value at s1 is subtracted from every partial fraction,
which is the device of A. Selberg: for one zero the imaginary part of the integral of
1/(s - rho) - 1/(s1 - rho) is at most (2 pi + 4) d^2 / (d^2 + (t - g)^2) in absolute value
(`LWC_ARG_ZERO`), so that the argument of f changes by O(d L) = O(L / log L) across the line if
f has no zero at 1/2 + i t (`LWC_ARG_CROSSING`); nothing is asked of the spacing of the zeros.
The count at a height b without a zero (`RVM_COUNT_LITTLEWOOD_HEIGHT`) is by the four sides of
the rectangle (`RVM_COUNT_SIDES` of `Extras/zero_counting.ml`); to the left of the line
Re s = 1/2 - d the functional equation gives a logarithm of f (`RVM_LEFT_SEGMENT`), and this is
where the condition on A is used on the lines Re s = 1/2 - d and Re s = 1/2 + d. For every T
there is a height b with T < b <= T + d and no zero between the heights T and b
(`RVM_ZERO_FREE_ABOVE`), and the main term moves by at most d (log Q + 6 log T) between them
(`RVM_MAIN_TERM_SHORT_STEP`). This is for d <= 1/20; for the other L, which are below e^40, the
theorem `RVM_COUNT_GENERAL` with its remainder is enough. For the zeta function f = g = Z, with
the hypotheses of the formula with the remainder O(log T) (`RVM_ZETA_HYPOTHESES`).

**The zeros in short intervals, the gaps, and the order of a zero** (`Extras/zero_gaps.ml`). All
three statements are real analysis on `RIEMANN_VON_MANGOLDT_LITTLEWOOD_LINE`: with a constant A,
F(T) = (T / 2 pi) log(T / 2 pi) - T / 2 pi and
phi(T) = log T / log log T, |N(T) - F(T)| <= A phi(T) for T >= 3. For 3 <= a <= b <= 2 a,
phi(b) <= 2 phi(a) (`ZETA_ZERO_LOG_LOG_COMPARE`), and the sum of the orders over the ordinates
in (a, b] is N(b) - N(a) (`ZETA_ZERO_COUNT_WINDOW` of `Extras/zero_ordinates.ml`). As
x log x - x lies above its tangents (`ZETA_ZERO_MAIN_TERM_STEP` of the same file), with
B = 3 |A| the difference N(b) - N(a) lies between ((b - a) / 2 pi) (log a - log 2 pi) - B phi(a)
and ((b - a) / 2 pi) log a + B phi(a) (`ZETA_ZERO_WINDOW_BOUNDS`). This step is made for a main
term with two parameters, (T / p) log(Q T / 2 pi) - T / p, of which zeta is the case p = 2 pi,
Q = 1 (`ZETA_ZERO_WINDOW_GENERAL`), so that it serves Dirichlet L-functions too. The short
interval is the
window from T to T + h: C = B + 1 serves. The gap: with C = 16 B + 64, T >= C and
h = C / log log T, the lower bound gives N(T + h) - N(T) >= 4 phi(T) > 0 (with
`ZETA_ZERO_GAP_LOG_BOUNDS`), while a sum over an empty set of ordinates is 0. The order: the
order of a zero is one term of the sum over a window, and no term is negative
(`ZETA_ZERO_COUNT_TERM`); for t <= 10 the window is (0, t], and for t > 10 it is (t - 1 / log t,
t], which gives at most 1 / (2 pi) + 2 B phi(t), so that C = |A| + 2 B + 1 serves.

**Landau's formula** (`Extras/landau_contour.ml`, `Extras/zeta_logderiv_reflection.ml`,
`Extras/digamma_bound.ml`, `Extras/landau_formula.ml`). Write Z(s) = (s - 1) zeta(s), and A for
the logarithm of the factor (s/2) pi^(-s/2) Gamma(s/2) of the functional equation
(`rvm_gamma_log`). For 2 <= c < d such that Z has no zero on the segments from 9/20 + i c and
from 9/20 + i d to the line Re s = 2, the residue theorem on the box [9/20, 2] x [c, d] with the
kernel x^s (`LF_BOX_RESIDUES`, the residue theorem of the files of von Koch's theorem moved up)
gives 2 pi i times the sum of the m(g) x^(1/2 + i g) over the ordinates in (c, d] as the
integral of Z'/Z(s) x^s over the boundary of the box (`LF_BOX_FORMULA`). The lower and the upper
side are O(log d) (`LF_HORIZONTAL`, from the local formula `VK_LOCAL`). On the right side
Z'/Z(s) = 1/(s - 1) - D(s) with the Dirichlet series D of Lambda, and the integral of D(s) y^s
from 2 + i c to 2 + i d is i (d - c) Lambda(y) + O(1) for every y > 0 (`LF_RIGHT_SIDE`, by a
primitive; no Perron formula is used): for y = x this is the main term (`LF_RIGHT_SIDE_ZETA`).
The left side, on the line Re s = 9/20, is where the work is: the trivial bound is d log d. By
the functional equation in the form of the logarithmic derivative,
Z'/Z(s) = -Z'/Z(1 - s) - A'(1 - s) - A'(s) for 0 < Re s < 1/2 (`LF_LOGDERIV_REFLECT`), the first
term is moved by Cauchy's theorem to the line Re w = 2, where x^(1 - w) = x (1/x)^w and the
right side for y = 1/x has no main term, as no natural number equals 1/x (`LF_LEFT_REFLECTED`);
and the two terms of the gamma factor are log(t / 2 pi) + O(1/t) (`LF_GAMMA_FACTOR_DERIV`, from
the bound `LF_DIGAMMA` for the digamma function off the real axis, Stirling's formula with a
remainder that is small far from the real axis), whose integral against x^s is O(log d) by one
partial integration (`LF_GAMMA_SIDE`). Then the heights: a height c in [2, 3] is fixed, for
T >= 2 there is a height d in [T + 2, T + 3] without a zero on its segment
(`VK_XI_LD_GOOD_HEIGHT`), and the ordinates in (T, d] are O(log T) with their orders
(`LF_ORDINATES_SHORT`, from `ZETA_ZEROS_UNIT_INTERVAL`). The Riemann hypothesis enters in the
residue theorem and in the horizontal sides, which are lemmas for functions whose zeros lie on
the line, in the functional equation for Z'/Z, in the reflected left side, and in the passage
from the zeros of Z to the ordinates (`CM_ZERO_SUM_ORDINATES`).

**The explicit formula with a sharp cut** (`Extras/perron_sharp_kernel.ml`,
`Extras/explicit_formula.ml`). Perron's formula with the kernel y^s / s
(`PERRON_SHARP_KERNEL_GE1`, `PERRON_SHARP_KERNEL_LE1`): the segment from c - i T to c + i T is
closed to a triangle, with the corner c - T for y >= 1, around which Cauchy's integral formula
gives 2 pi i, and with the corner c + T for y <= 1, where the integral around it is 0; on the
slanting sides the integrand decays exponentially (`PERRON_SHARP_SIDE`). A Dirichlet series is
integrated term by term (`PERRON_SHARP_TERMWISE`), and for coefficients bounded by Lambda(n) the
terms with n near x are summed with the harmonic sum and the others with Chebyshev's bound
(`PERRON_SHARP_MANGOLDT`). For the formula let x >= 2, c = 1 + 1/(2 log x) and a = 1/(8 log x),
and let Th >= 4 be a height such that Z has no zero on the segment from 9/20 + i Th to 2 + i Th.
The integral of G(s) = (1/(s - 1) - Z'/Z(s)) x^s / s (`ef_integrand`) from c - i Th to c + i Th
is 2 pi i psi(x) up to C (x log(x)^2 / Th + log x) (`EF_RIGHT_SIDE`). The residue theorem
`VK_LD_RESIDUES` for the rectangle [9/20, 2] x [-Th, Th] has the pole 1 with the residue x and
the zeros rho with the residues -m(rho) x^rho / rho; its right side is moved to the line
Re s = c and its left side to the line Re s = a, as G is holomorphic in the half-plane Re s > 1
and in the strip 0 < Re s < 1/2 (`EF_CONTOUR`): on the line Re s = 9/20 the left side would cost
x^(9/20) log(Th)^2, on the line Re s = a it costs log x + log(Th)^2 (`EF_LEFT_SIDE`). To the
left of the critical line |Z'/Z(s)| <= C log(|Im s| + 2) for 0 < Re s <= 9/20
(`EF_LOGDERIV_STRIP`), by the functional equation for the logarithmic derivative
(`LF_LOGDERIV_REFLECT`, `LF_GAMMA_FACTOR_DERIV`) and the bound `LH_LD_BOUND` to the right of the
line. The formula at such a height (`EF_CUT_HEIGHT`) gives the theorem for every T >= 2, with a
height Th between T + 2 and T + 3 (`VK_XI_LD_GOOD_HEIGHT`): the zeros with T < |Im rho| < Th lie
in four rings, in each of which the sum of the m(rho) / |rho| is at most C log(k + 3) / (k + 1)
(`VK_LD_ZERO_RING`, `VK_LD_RING_SUM`). The Riemann hypothesis is used in the residue theorem,
for the strip 0 < Re s < 1/2 without zeros, in `LH_LD_BOUND`, for the size sqrt x of x^rho, and
in the passage from the zeros of Z to the ordinates (`CM_ZERO_SUM_ORDINATES`).

**The zeros of Dirichlet L-functions counted** (`Extras/lfunction_zero_counting.ml`). The
general theorem of the file of the Riemann-von Mangoldt formula (`RVM_COUNT_GENERAL`) is used
for f = L(s, chi) and g = L(s, conjugate chi), for a primitive character chi modulo q > 1. The
conjugate of a primitive character modulo q is one (`PRIMITIVE_CHARACTER_CNJ`,
`Sieve/characters.ml` of HOL Light), and for q > 1 it is not principal. The L-function of a
character other than the principal one is admissible with m = 2 and K = 11 q, its zeros in the
half-plane Re s > 0 have the real part 1/2, and for Re s > 1 its logarithmic derivative is minus
the Dirichlet series of chi(n) Lambda(n) (`GCS_LFUNCTION_HYPOTHESES`,
`Extras/grh_character_sums.ml`). The functional equation (`LZC_FUNCTIONAL_EQUATION`): let a = 0
if chi(-1) = 1 and a = 1 if chi(-1) = -1, and G(s) = (q / pi)^((s + a)/2) Gamma((s + a)/2). Then
G(s) L(s, chi) = w G(1 - s) L(1 - s, conjugate chi) for 0 < Re s < 1, where w = tau / sqrt q if
a = 0 and w = -i tau / sqrt q if a = 1, and tau is the Gauss sum of chi, which is not 0; these
are the functional equations of `Sieve/lfun_continuation.ml` for the two parities, in one
statement. The function A(s) = ((s + a)/2) log(q / pi) + lgamma((s + a)/2), with HOL Light's
logarithm lgamma of the gamma function, is holomorphic in the half-plane Re s > 0, and
exp(A) = G there (`LZC_GAMMA_LOG_EXP`, `LZC_GAMMA_LOG_HOLOMORPHIC`). Stirling's formula
(`GARG_IM_LGAMMA`) gives Im A(x + i t) = (t/2) log(q |t| / (2 pi)) - t/2 + O(1) for 0 < x <= 1
and |t| >= 2, with one constant for all q, a, x and t (`LZC_GAMMA_FACTOR_IM`). So Q = q, and B
is an absolute constant; the hypotheses of the general theorem are one lemma
(`LZC_LFUNCTION_HYPOTHESES`), which serves the count with Littlewood's remainder as well. The
general theorem gives the formula for the zeros of L(s, chi) with
Re z > 0 and |Im z| <= T with an error of at most C (log(11 q) + 3 log T + log q + B + 1), which
is at most (6 + 2 B) |C| log(q T) (`LZC_COUNT_ORDER`). The zeros of the count are the zeros of
the strip (`LZC_ZERO_STRIP`), their orders are written by derivatives (`RVM_ORDER_ENTIRE`), and
the main term with the number e (`LZC_MAIN_TERM`); the sums of the two statements are the sum of
the count (`LZC_STRIP_SUM`, `LZC_LINE_SUM`). The generalized Riemann hypothesis enters in
the count, as the hypothesis of the general theorem on the zeros of the two functions, in the
passage to the zeros of the strip, in the second statement, and in the finiteness of the sets
and the upper bound for every character that is not principal (`LZC_ZEROS_FINITE`,
`GRH_LFUNCTION_ZERO_UPPER`), which come from the count of the zeros of an admissible function up
to a height in the files of von Koch's theorem (`VK_LD_ZEROS_FINITE`, `VK_LD_ZERO_COUNT`).

**The zeros of Dirichlet L-functions in short intervals**
(`Extras/lfunction_zero_ordinates.ml`). Both statements are real analysis on
`GRH_LFUNCTION_ZERO_COUNT_LINE`: with a constant B and
M(T) = (T / pi) log(q T / (2 pi)) - T / pi, |N(T, chi) - M(T)| <= B log(q T) for T >= 2; the
main term of that theorem, which is written there as one logarithm, is M(T) (`LZC_MAIN_TERM`).
The ordinates t with |t| <= b are finitely many (`GRH_LFUNCTION_ZERO_ORDINATES_FINITE`, from
`LZC_ZEROS_FINITE` of `Extras/lfunction_zero_counting.ml`), so that a sum over the ordinates
with a < |t| <= b is a difference of two counts (`GRH_LFUNCTION_ZERO_COUNT_WINDOW`). The unit
interval: M moves by at most log q + 6 log T <= 6 log(q T) from T to T + 1 (`RVM_MAIN_TERM_STEP`
of `Extras/zero_counting.ml` with Q = q), and each of the two remainders is at most
3 |B| log(q T) (`RVM_ABSORB` of the same file), so that C = 6 |B| + 6 serves. The gap: with
F(x) = x log x - x, which lies above its tangents (`ZETA_ZERO_MAIN_TERM_STEP` of
`Extras/zero_ordinates.ml`), M(T) = F(T / pi) + (T / pi) (log q + log pi - log(2 pi)), so that
M(T + C) - M(T) >= (C / pi) log(q T / (2 pi)); with C = 24 |B| + 64 and T >= C, and with the two
bounds for logarithms of the file of the zeros of zeta (`ZETA_ZERO_GAP_LOG_BOUNDS`), this gives
N(T + C, chi) - N(T, chi) >= 8 log(q T) > 0, while a sum over an empty set of ordinates is 0.
The generalized Riemann hypothesis enters through `GRH_LFUNCTION_ZERO_COUNT_LINE` and, for the
finiteness of the sets, through `LZC_ZEROS_FINITE`.

**Littlewood's theorems for Dirichlet L-functions** (`Extras/littlewood_critical_lfunctions.ml`,
`Extras/lfunction_zero_gaps.ml`). The four bounds are cases of the three general lemmas of the
file of Littlewood's bounds near the critical line (`LWC_LOGDERIV_NEAR_LINE`,
`LWC_MODULUS_NEAR_LINE`, `LWC_CRITICAL_LINE_GENERAL`), which are for an admissible function
whose zeros in the half-plane Re s > 0 lie on the line Re s = 1/2 and whose logarithmic
derivative is a Dirichlet series with coefficients bounded by Lambda(n). The L-function of a
character chi modulo q other than the principal one is such a function with m = 2 and K = 11 q
(`GRH_LFUNCTION_ADMISSIBLE`, `GCS_LFUNCTION_HYPOTHESES`), and the lemmas are uniform in K: this
is the uniformity in q. They are used with L = 3 log(12 (y + 2)) + 2, the number that the file
for zeta takes at the height y (`LCL_HEIGHT`, `LWC_ZETA_HEIGHT`, `LWC_ZETA_EXP`), and with 1/4
<= |L(s, chi)| <= 7/4 for Re s >= 2 (`LFL_LFUNCTION_RIGHT`). The count: the general theorem
`RVM_COUNT_LITTLEWOOD_GENERAL` applies to f = L(s, chi) and g = L(s, conjugate chi) with m = 2,
K = 11 q and Q = q (`LZC_LFUNCTION_HYPOTHESES`), and its error is at most a constant times
log(q T) / log log(q T); the sums of the statements are those of the count (`LZC_STRIP_SUM`,
`LZC_LINE_SUM`). The short interval and the gap are real analysis on two values of the count
(`LZG_WINDOW_BOUNDS`, the case p = pi and Q = q of `ZETA_ZERO_WINDOW_GENERAL`): with a constant
C = 8 B + 64 and h = C / log log(q T) the window from T to T + h has at least
8 log(q T) / log log(q T) zeros with their orders, which is more than 0. The order of a zero is
local (`LZG_ORDER_GENERAL`): the count does not give it for the zeros near the real axis. The
local formula `LWC_LOCAL_NEAR_LINE` at the point s1 = 1/2 + d + i t, d = 2 / log L, bounds the
sum of the Re(1 / (s1 - rho)) over the zeros near by C L; every term is at least 0, and a zero
at 1/2 + i t gives 1/d as often as its order says. The generalized Riemann hypothesis enters as
the condition of the general lemmas on the zeros: for L(s, chi) it is `GRH_LFUNCTION_ZERO_HALF`
(from `ERH_GRH_DIRICHLET_L_ZEROS`).

**The Farey fractions and the theorem of Franel and Landau** (`Extras/farey_sums.ml`,
`Extras/sawtooth_integral.ml`, `Extras/franel_landau.ml`). No coprime pairs, no lowest terms and
no enumeration of the fractions are used: "k x is an integer" stands where the books have "the
denominator of x divides k". For a Farey fraction x of order n the sum of M([n/k]) over the
k <= n such that k x is an integer is 1 (`FAREY_UNIT`), and for 1 <= k <= n the points j/k with
1 <= j <= k are the Farey fractions x of order n such that k x is an integer
(`FAREY_MULTIPLES`); this gives `FAREY_SUM`. For h(x) = cos(2 pi x) the inner sums are the real
parts of the sums of the k-th roots of unity, and the term k = 1 alone is left, which is M(n).
For the function that is 1 up to t and 0 beyond it, the identity gives the number N(t) of the
Farey fractions x <= t: N(t) - m t is minus the sum over the k <= n of M([n/k]) {k t}, with the
fractional part {y} (`FAREY_COUNT`). Franel's formula is the integral of (N(t) - m t)^2 over
[0,1] in two ways. For any finite nonempty set of m numbers in [0,1], with N(t) the number of
those up to t, the integral is m times the sum of the squares of the differences between the
numbers and their places divided by m, plus the sum of the numbers, minus m/2 and minus 1/6
(`RANK_SQUARE_INTEGRAL`, by an induction that adjoins a number above all the others); for the
Farey fractions the sum of the numbers is (m + 1) / 2. In the second way the square of the sum
of the M([n/k]) {k t} is integrated term by term, with the integral of {a t} {b t}
(`FRAC_PRODUCT_INTEGRAL`), which `Extras/sawtooth_integral.ml` computes on cells of the length
1 / (a b) with the Chinese remainder theorem, without Fourier series. The bounds follow from a
bound C n^(1 + e) for the double sum S with absolute values (`FRANEL_SUM_BOUND`), the one place
where the Riemann hypothesis is used, through `MERTENS_FUNCTION_BOUND_NUM`: the form of Franel
with m >= n^2 / 8, the form of Landau by Cauchy's inequality.

**Primes in arithmetic progressions** (`Extras/primes_in_progressions.ml`,
`Extras/least_prime_in_progression.ml`). The files of von Koch's theorem prove it for an entire
function f in the place of (s - 1) zeta(s). Let K >= 1, let f be at most K (|s| + 1)^m in
absolute value for Re s >= 1/10 and at least 1/4 on the line Re s = 2, let its zeros with
Re s > 0 have the real part 1/2, and let e/(s - 1) - f'/f(s), for a real number e with |e| <= 1,
be for Re s > 1 the Dirichlet series of a sequence a(n) with |a(n)| <= Lambda(n). Then the sum of
the a(n) over the n <= x is e x + O(sqrt(x) ((m + 1) log(K x))^2), with a constant that does not
depend on f, m or K (`VON_KOCH_GENERAL`, `Extras/von_koch_contour.ml`). This is a lemma, with the
hypothesis on the zeros of f; von Koch's theorem is its case of the zeta function, with e = 1,
m = 2 and K = 12. For a character chi modulo q that is not principal, f is the L-function of chi
(`dirichlet_lfunction`), with e = 0, m = 2 and K = 11 q: it is entire, its growth is bounded
through the partial sums of chi, which are at most q, and the sequence is chi(n) Lambda(n)
(`Extras/grh_character_sums.ml`). The hypothesis on the zeros is the generalized Riemann
hypothesis, cited as the theorem `ERH_GRH_DIRICHLET_L_ZEROS` (`RH/grh_lfun.ml`) in one lemma
(`GRH_LFUNCTION_ZERO_HALF`). The modulus enters through K and nowhere else: the estimate is
uniform in q because the general theorem is uniform in K (`GRH_PSI_CHARACTER`). The principal
character is treated without its L-function: its sum is psi(x) without the powers of the primes
that divide q, and von Koch's theorem gives it. By the orthogonality of the characters
(`DIRICHLET_CHARACTER_SUM_CNJ_MUL`, of HOL Light) phi(q) times the sum over a progression is a
combination of the sums for the characters modulo q; theta and pi follow by lemmas of
`Extras/von_koch.ml`, which are stated for the primes in a set. For the least prime the error
sqrt(x) log(q x)^2 would give phi(q)^2 log(q)^4. The same proof with the Cesaro weight 1 - n/x
has an error with one logarithm, sqrt(x) (m + 1) log(2 K) (`VON_KOCH_GENERAL_CESARO`,
`Extras/von_koch_cesaro.ml`); if no prime up to x were in the progression, the weighted sum would
have proper powers of primes only, which is false for x a large multiple of (phi(q) log q)^2. The
contour integrations stay in the half-plane Re s > 0, and these files use no functional equation
and no gamma function.

**The least quadratic non-residue** (`Extras/least_nonresidue.ml`). Let chi be a character modulo
q that is not principal, and suppose that chi(n) is 0 or 1 for every n up to x. Then chi agrees
there with the principal character chi_0, and the sums of chi(n) Lambda(n) (1 - n/x) and of
chi_0(n) Lambda(n) (1 - n/x) over the n <= x are equal. The first is at most C sqrt(x) log(q) in
absolute value, by the general theorem with the Cesaro weight and the generalized Riemann
hypothesis (`GRH_CESARO_CHARACTER`). The second differs from x/2 by at most C sqrt(x) log(2 q),
by the same estimate for the zeta function and a bound for the powers of the primes that divide q
(`GCS_CESARO_PRINCIPAL`). So x/2 <= a sqrt(x) log(q) with a constant a, which is false for
x = ((2 a + 2) log q)^2: some n up to that x has chi(n) other than 0 and 1. The weight 1 - n/x
gives an error with one logarithm, of q alone; that is what the bound C log(q)^2 needs. For an
odd prime p the Legendre symbol is a character modulo p that is not principal
(`jacobi_character`, `Sieve/jacobi_character.ml` of HOL Light), and an n at which it is not 0 and
not 1 is not a square modulo p.

**Miller's primality test** (`Extras/miller_test.ml`). The analysis is in the theorem on the
least non-residue of a character; the rest is algebra. A proper subgroup H of the units modulo q
lies in the kernel of a character that is not principal (`SUBGROUP_CHARACTER`). This comes from
the orthogonality of the characters that are 1 on H: the sum of their values at a number n is
phi(q) divided by the number of the members of H below q if n is in H, and 0 if not
(`PRS_SUBGROUP_CHARACTER_SUM`, `Extras/power_residue_sums.ml`). That is proved by counting, with
the sum of the values of all the characters at a number
(`DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS`, of HOL Light), and without the structure of the
group. The number that the theorem on the least non-residue gives for this character is prime to
q and not in H (`BACH_UNIT_GENERATORS`). For an odd n the bases to which n is an Euler-Jacobi
pseudoprime form such a subgroup of the units modulo n, and a proper one if n > 1 is not prime
(`ABSOLUTE_EULER_JACOBI_PSEUDOPRIME`, `Examples/pseudoprime.ml` of HOL Light). So some base
a <= C log(n)^2 is prime to n and fails the test of Solovay and Strassen; it fails the strong
pseudoprime test as well, since a strong pseudoprime is an Euler-Jacobi pseudoprime
(`MILLER_RABIN_IMP_EULER_JACOBI_PSEUDOPRIME`). A prime passes both tests to every base below it.
`MILLER_PRIMALITY_TEST` is `MILLER_PRIMALITY_TEST_PSEUDOPRIME` with the definition of
`miller_rabin_pseudoprime` written out for n - 1 = 2^s d.

**The least primitive root** (`Extras/power_residue_sums.ml`, `Extras/least_primitive_root.ml`).
Let p be a prime, x >= 1 and w(n) = Lambda(n) (1 - n/x) for n <= x. A number n prime to p is a
primitive root modulo p exactly if it is an l-th power residue for no prime l that divides p - 1
(`PRS_PRIMITIVE_ROOT_CRITERION`). For d dividing p - 1 the sum of w(n) over the n <= x prime to
p that are d-th power residues is x / (2 d) up to C sqrt(x) log(2 p), with one constant for all
d (`PRS_POWER_RESIDUE_SUM`): this is where the generalized Riemann hypothesis is used, for the d
characters modulo p that are 1 at the d-th powers. They share the remainder, by a lemma on the
weighted sums against a finite set of characters (`GCS_CESARO_CHARACTERS`,
`Extras/grh_character_sums.ml`) and the orthogonality of the characters that are 1 on a subgroup
(`PRS_SUBGROUP_CHARACTER_SUM`). The sum of w over the primitive roots is what is left when the
l-th power residues are taken away for every prime l that divides p - 1. Inclusion and exclusion
over all the products of these primes has too many remainders, so the primes l are split at a
point z. Those below z are sifted by the linear sieve of HOL Light's library, the theorem of
Jurkat and Richert for Rosser's sieve (`JURKAT_RICHERT`, `Sieve/jurkat.ml`), with the density
1/l at the primes l that divide p - 1 and the level z^(5/2): the sifted sum is at least
c x / log z - C z^(5/2) sqrt(x) log(2 p) (`PROOT_SIFTED_LOWER`). The primes l >= z are taken
away one at a time: each takes at most x / (2 z) + C sqrt(x) log(2 p), and there are at most
omega(p - 1) of them (`PROOT_LARGE_PRIMES`). With z of the size of k (1 + log k),
k = omega(p - 1) + 1, the sum is positive as soon as x is a large multiple of k^6 log(2 p)^2
(`PROOT_WEIGHTED_POSITIVE`). A positive sum has a term that is not 0: a power of a prime that is
a primitive root, and then the prime is one (`PROOT_PRIME_POWER`).

**The prime ideal theorem** (`Extras/prime_ideal_theorem.ml`, `Extras/least_prime_ideal.ml`).
The general form of von Koch's theorem has a sharper form, with an error that is linear in log K
and in m: for an entire function f as in the paragraph on the primes in arithmetic progressions
and a sequence with |a(n)| <= (m + 1) Lambda(n), the sum of the a(n) over the n <= x is
e x + O(sqrt(x) log(x) (log K + (m + 1) log x)) (`VON_KOCH_GENERAL_SHARP`,
`Extras/von_koch_contour.ml`), and with the weight 1 - n/x the error is
O(sqrt(x) (log K + m + 1)) (`VON_KOCH_GENERAL_CESARO_SHARP`, `Extras/von_koch_cesaro.ml`). These
are lemmas, with the hypothesis on the zeros of f; `VON_KOCH_GENERAL` and
`VON_KOCH_GENERAL_CESARO` are cases of them. For a number field k of degree n with the
discriminant d, f is exp(n) times the entire function g(s) = (s - 1) zeta_k(s), with e = 1,
m = n + 1 and K = |d| C^n for a constant C that is the same for all fields
(`DEDEKIND_ZETA_ADMISSIBLE`, `Extras/dedekind_zeta_growth.ml`): this growth is where the
uniformity in the field comes from. It is proved in the classical way. The functional equation
gives the bound on the line Re s = -1/2, the Euler product on the line Re s = 3/2, and the
theorem of Phragmen and Lindelof for a strip (`PHRAGMEN_LINDELOF_VERTICAL_STRIP`, of HOL Light)
carries it between them. The functional equation is that of Tate's thesis as the proof of the
theorem for number fields has it. One file of that proof, `RH/erh_tate_polar.ml`, now states
what it had inside it: the equation with the discriminant in it and the growth of its entire
factor (`ERH_TATE_POLAR_TRIVIAL_DATA_GROWTH`). The constants of the equation are not evaluated;
its absolute value at two points is enough. The Gamma factors are bounded on one line by the
reflection and the duplication formula, without Stirling's formula. The hypothesis on the zeros
is the extended Riemann hypothesis, cited as the theorem `ERH_GRH_DEDEKIND_ZETA_ZEROS`
(`RH/grh_strong_erh.ml`) in one lemma (`DEDEKIND_ZETA_ZERO_HALF`). The sequence is the von
Mangoldt function of k, at m the sum of log N P over the prime ideals P with a power of norm m:
its Dirichlet series is 1/(s - 1) - g'/g(s) (`DEDEKIND_ZETA_LOGDERIV`), and it is at most
n Lambda(m), since the residue degrees of the prime ideals above a prime add up to at most n
(`DEDEKIND_MANGOLDT_BOUND`). This gives psi_k; theta_k follows with the bound for the proper
powers of primes, and pi_k by partial summation, with a lemma of `Extras/von_koch.ml` for a
weight, here the number of the prime ideals of norm m (`VK_PI_OF_THETA_WEIGHT`). For the least
prime ideal, the sum with the weight 1 - m/x is at least x/2 - C sqrt(x) (log d + n)
(`PRIME_IDEAL_CESARO`), and the prime ideals whose norm is not a prime contribute at most
36 n sqrt(x) to it, by Chebyshev's bound: so for x a large multiple of (log d + n)^2 some prime
ideal has a prime norm up to x. In a field that is Galois over Q the Galois group permutes the
prime ideals above a prime p transitively, so a prime ideal of norm p lies above a prime that
splits completely or is ramified, and the ramified ones above p are at most as many as the
exponent of p in the discriminant (`LPI_GALOIS_NORM_PRIME_CARD`): this gives the count and the
least prime that splits completely.

**The theorem of Frobenius** (`Extras/frobenius_erh.ml`, `Extras/ramified_primes.ml`). The route
is that of the proof of the density theorem in HOL Light's `ANT/frobenius_density.ml`, with the
numbers of the prime ideals of norm at most x in the place of Dirichlet series, the prime ideal
theorem with its error term in the place of the pole of the Dedekind zeta function, and Moebius
inversion in the place of an induction over the divisors. Let H be a subgroup of the Galois
group G and M its fixed field. The prime ideals of M of a prime norm lie above the prime ideals
p of k of that norm, and above an unramified p their number is that of the g in G that conjugate
the Frobenius element of p into H, divided by the order of H (`FROB_SUBGROUP_IDENTITY`). So the
prime ideal theorem for M counts these pairs of a prime ideal p and an element g, and as the
degree and the logarithm of the discriminant of M, multiplied by the order of H, are at most
those of l, the error is the same for every subgroup (`FROB_SUBGROUP_COUNT`). For the subgroups
of the cyclic group generated by a, Moebius inversion gives the pairs for which the conjugate
has the order of a, with the error multiplied by at most that order (`FROB_MOBIUS`); a count in
the group turns the pairs into the prime ideals, divides by the order of the normalizer of that
cyclic group, and so loses nothing in the constant (`FROB_COUNT_CYCLIC`). The ramified prime
ideals are few: in a Galois extension the number of the prime ideals of norm q of the lower
field that are not unramified, times the degree, is at most twice the exponent of q in the
discriminant of the upper field (`RMP_GALOIS_RAMIFIED_CARD`, from Dedekind's theorem on the
discriminant as HOL Light has it), and these exponents add up to little, so the error term needs
no term for the primes that divide the discriminant.

**Prime ideals in short intervals** (`Extras/von_koch_smooth.ml`,
`Extras/prime_ideals_short.ml`). The general form of von Koch's theorem has a form for a weight
on a window. Let f be an entire function as in the paragraph on the primes in arithmetic
progressions, a(n) a sequence with |a(n)| <= (m + 1) Lambda(n) whose Dirichlet series is
e/(s - 1) - f'/f(s), and w a function with two derivatives, the second continuous, that vanishes
outside (0,1), with W a bound for |w| and |w''|. Then, for x >= 2 and 0 < eta <= 1, the sum of
the a(n) w((n - x) / (eta x)) over the n of the window [x, x + eta x] is e eta x times the
integral of w, up to C W sqrt(x) (log K + (m + 1) (1 + log(1/eta))) (`VON_KOCH_GENERAL_SMOOTH`,
`Extras/von_koch_smooth.ml`; `VON_KOCH_GENERAL_WEIGHT` is its form for a weight on an interval).
For the zeta function it says that the sum of Lambda(n) w((n - x) / (eta x)) is eta x times the
integral of w up to O(sqrt(x) (1 + log(1/eta))). It stands on a theorem for a kernel
(`VON_KOCH_GENERAL_KERNEL`, `Extras/von_koch_cesaro.ml`), of which the theorem with the weight
1 - n/x of the paragraph on the prime ideal theorem is a case now: the explicit formula on a
rectangle for a function k(s) that is holomorphic in Re s > 0 and at most A N / (N + |s|)^2 in
absolute value on the lines Re s = 9/20 and Re s = 1/2, with an error of at most
C A (log K + (m + 1) log(N + 1)). These three are lemmas, with the hypothesis on the zeros of f,
and no check file prints them. N is the height up to which the kernel does not decay; the zeros
up to that height are counted, and the others are summed with the decay. The Mellin transform of
a weight with two derivatives on a window [x, x + eta x] is such a kernel, with N = 1/eta and A
of the size of sqrt(x): two integrations by parts give the decay 1 / |s|^2, which is enough,
since the sum of the 1 / |rho|^2 over the zeros converges. Perron's formula for it comes from
that of the weights 1 - n/y by an integral over y, with one exchange of two integrals. The
contour stays in the half-plane Re s > 0, as in the other files of von Koch's theorem: no
functional equation and no gamma function. For a number field the function is that of the prime
ideal theorem (`PIT_HYPOTHESES`), with log K at most log d plus a constant times n and with
m = n + 1, and its zeros are on the line by the theorem for number fields: this gives the error
with log d + n (1 + log(1/eta)), where the weight 1 - n/x alone would give 1/eta in the place of
the logarithm. The prime ideals of degree one are those of the sum but for the powers of primes,
which change it by at most 72 n W sqrt(x). The counts take the weight 64 max(v (1 - v),0)^3,
which has two derivatives, lies between 0 and 1 and has the integral 16/35 (`PIS_BUMP`). For a
Galois extension, the degree times the number of the prime ideals of norm q of the lower field
that split completely differs from the number of the prime ideals of norm q of the upper field
by at most the exponent of q in its discriminant (`RMP_GALOIS_NORM_PRIME_CARD`,
`Extras/ramified_primes.ml`), and the sum of these exponents over the primes q >= x, times
log x, is at most log d.

**Artin's conjecture: the Kummer fields** (`Extras/kummer_fields.ml`,
`Extras/kummer_discriminant.ml`, `Extras/kummer_degree.ml`, `Extras/kummer_split_primes.ml`).
Let a be an integer. For a prime p that does not divide a let i(p) = (p - 1) / ord_p(a) be the
index of a modulo p. Then a is a primitive root modulo p exactly if p does not divide a and
i(p) = 1 (`ARTIN_PRIMITIVE_INDEX`), and a number k >= 1 divides i(p) exactly if p == 1 (mod k)
and a^((p - 1)/k) == 1 (mod p) (`ARTIN_INDEX`); apart from the primes that divide k a these are
the primes that split completely in K = Q(zeta_k, a^(1/k)). The facts on K come from HOL Light's
algebraic number theory. K is generated by the k roots of X^k - a, so it is Galois over Q. At a
prime ideal above a prime p that does not divide k a the inertia group is trivial, and the
Frobenius element is the identity exactly if it fixes zeta_k and the root, which are the two
congruences (`KUMMER_SPLIT`). The different of K over the cyclotomic field contains the
derivative of X^k - a at the root t and so k a, and with the discriminant of the cyclotomic
field this gives |d| <= (k^2 |a|)^n (`KUMMER_DISCRIMINANT_LE`). The degree, for squarefree k:
the degree D of K over the cyclotomic field M divides m exactly if t^m lies in M
(`KUMMER_POWER_DEGREE`, from the theorems on Kummer extensions of the library), so a prime q
that divides k divides D exactly if t^(k/q) is not in M. For an odd q, t^(k/q) lies in M exactly
if a is the q-th power of an integer: an odd root of an integer in a cyclotomic field is
rational, as the Galois group is abelian and has the automorphism that inverts the roots of
unity (`CYCLOTOMIC_FIELD_ODD_ROOT_RATIONAL`). For q = 2, t^(k/2) lies in M exactly if s == 1
(mod 4) and s divides k: such s are squares in M by the quadratic Gauss sums of the library
(`CYCLOTOMIC_FIELD_SQRT`), and for another s a square root y in M would make y or y - 1 a root
of an Eisenstein polynomial at a prime where M is not ramified
(`NUMBER_FIELD_QUADRATIC_EISENSTEIN`, `CYCLOTOMIC_FIELD_SQRT_CONVERSE`). This gives the degree
k phi(k) / (gcd(h,k) e(k)) (`KUMMER_DEGREE`). For a = 2 and every k that 4 does not divide the
degree k phi(k) is found by ramification at 2, without a criterion of irreducibility
(`KUMMER_2_DEGREE`). With the degree and the bound for the discriminant, the count of the primes
that split completely in a field that is Galois over Q (`SPLIT_PRIMES_COUNT`) gives the number
of the primes p <= x with k | i(p) as d(k) Li(x) + O(sqrt(x) log(|a| k x)),
d(k) = gcd(h,k) e(k) / (k phi(k)), with one constant for all a and all squarefree k
(`KUMMER_SPLIT_COUNT`). The count is proved first for every Kummer field, with its degree n in
the main term Li(x) / n (`KUMMER_SPLIT_COUNT_FIELD`): that statement is the one place where the
extended Riemann hypothesis enters, and the count for squarefree k is its case.

**The Kummer fields of prime power index** (`Extras/kummer_prime_power.ml`). Let k = q^j,
M = Q(z) the cyclotomic subfield of K and D = [K:M], so that [K:Q] = phi(k) D, and t^m lies in M
if and only if D divides m (`KUMMER_POWER_CYCLOTOMIC`). If t^(q^i) lies in M and, for i >= 1,
t^(q^(i-1)) does not, then D = q^i (`KUMMER_PRIME_POWER_ORDER`); the four degrees are cases of
this. For an odd q the power t^(k/q) lies in M exactly if the base is a q-th power
(`KUMMER_ROOT_IN_CYCLOTOMIC_ODD`): i = j for the base a, and i = j - 1 for the base a^q. For
q = 2 three facts on the cyclotomic fields of 2-power order decide: from the order 8 on they
have a square root of 2, as (c + c^7)^2 = 2 for an element c with c^4 = -1
(`CYCLOTOMIC_FIELD_SQRT_2`); below the order 8 they have none (`CYCLOTOMIC_FIELD_NO_SQRT_2`);
and none of them has a fourth root of 2 (`CYCLOTOMIC_FIELD_NO_FOURTH_ROOT_2`: the inversion of
the Galois group, which commutes with every automorphism, would make a rational number whose
fourth power is 4). So i = j for j <= 2 and i = j - 1 for j >= 3 with the base 2, and i = 0, 1
and j - 2 with the base 4.

**Artin's conjecture: the sieve and the density** (`Extras/hooley_sieve.ml`,
`Extras/artin_primitive_roots.ml`, `Extras/artin_density.ml`, `Extras/artin_conjecture.ml`).
Hooley's sieve is stated once, for a base a with |a| >= 2 and a function d that gives the main
terms of the counts (`ARTIN_HOOLEY_SIEVE`); it sorts the primes q that may divide i(p), for
p <= x, into four ranges. For q <= log(x) / 6 it is inclusion and exclusion over the squarefree
numbers k composed of these q (`ARTIN_SIEVE_IDENTITY`): they are at most x^(1/4) in number, and
the main terms add up to Li(x) times the sum of the mu(k) d(k). For q up to sqrt(x) / log(x)^3
the counts for k = q are added up. For q up to sqrt(x) log(x) only p == 1 (mod q) is used, with
the theorem of Brun and Titchmarsh for each q and Mertens's theorem for the sum of the 1/q, both
of HOL Light's library (`ARTIN_RANGE_3`); the factor log(log x) of the error term comes from
this range. For larger q the order of a modulo p is at most sqrt(x) / log(x), and p divides one
of the numbers a^j - 1 with j up to that bound, which are not 0 as |a| >= 2 (`ARTIN_RANGE_4`).
Hooley divides the second range from the third at sqrt(x) / log(x)^2; with the cube the number
of the primes q of the second range needs no estimate. The main term: for m >= 2 |s| the sum of
the mu(k) d(k) over the divisors k of the product of the primes up to m is E times the product
of the 1 - gcd(h,q) / (q (q - 1)) over the primes q <= m (`ARTIN_MAIN_TERM`); from m = h on that
product is the rational number R times the product of the 1 - 1/(q (q - 1)), which decreases to
Artin's constant A0 > 0 and exceeds it by at most 1/m (`ARTIN_CONSTANT`); and E is at least 2/3
(`ARTIN_CORRECTION_POS`). So the sums are within a constant over m of A = E R A0 > 0
(`ARTIN_DENSITY_CONSTANT`), which gives the formula; the density follows with the prime number
theorem and von Koch's estimate for pi(x). That a is not a square is used twice: h is odd, so
that the factor at 2 is 1/2 and not 0, and s is not 1, so that E is not 0. The converse is
elementary: -1 has the square 1, and if a square b^2 were a primitive root modulo an odd prime
p = 2 m + 1, its m-th power b^(p - 1) would be 1 modulo p (`ARTIN_MINUS_ONE_FINITE`,
`ARTIN_SQUARE_FINITE`). The theorems for the number 2 are the instance a = 2,
d(k) = 1 / (k phi(k)) of the sieve. `Extras/hooley_sieve.ml` and `Extras/artin_density.ml` have
the parts that need no number field and no zeta function: like the three files on the fields,
they stand on HOL Light's library alone.

**Hasse's densities** (`Extras/hasse_orders.ml`, `Extras/hasse_density.ml`). Let q be a prime, a
an integer and x >= 2, and for j >= 1 let S_j be the set of the primes p <= x with p == 1 (mod
q^j) and a^((p-1)/q^j) == 1 (mod p), and T_j that with p == 1 (mod q^j) and a^((p-1)/q^(j-1)) ==
1 (mod p). For a prime p that does not divide a, with q^j the exact power of q in p - 1, q
divides the order of a modulo p exactly if a^((p-1)/q^j) is not 1 modulo p
(`HASSE_ORDER_POWER_RESIDUE`); so if q^(J+1) > x the number of the p <= x, not dividing a, for
which q divides the order is |T_1| + ... + |T_(J+1)| - |S_1| - ... - |S_J|
(`HASSE_ORDER_DECOMPOSITION`). This part is elementary: `Extras/hasse_orders.ml` needs
`Extras/hooley_sieve.ml` and HOL Light's library alone. S_j is the set of
`KUMMER_SPLIT_COUNT_FIELD` for the index k = q^j and the base a, and T_j that for the same index
and the base a^q (`HASSE_SPLIT_BASE_POW`), so that no field with two indices is needed: each is
Li(x) / n up to C sqrt(x) log(|b| k x), with the degree n of the field and its base b. The
degrees are those of the paragraph on the Kummer fields of prime power index. There are
2 J + 1 <= 4 log x + 1 sets, which together give the error O(sqrt(x) log(x)^2)
(`HASSE_COUNT_SUM`), and the coefficients of Li(x) add up to
q / (q^2 - 1) + 1 / ((q^2 - 1) q^(2J)) for an odd q (`HASSE_COEFFICIENTS_ODD`) and to
17/24 + (2/3) / 4^J for q = 2 and the base 2 (`HASSE_COEFFICIENTS_TWO`). For q = 2 the primes
counted are the odd primes for which the order of 2 is even, and with the prime 2 they are the
primes that divide some 2^n + 1 (`HASSE_TWO_POWER_PLUS_ONE_ORDER`). The densities follow by
`ARTIN_DENSITY_LIMIT_GENERAL`, as log(n)^3 / sqrt(n) tends to 0.

**Dirichlet L-functions to the right of the critical line** (`Extras/lindelof_lfunctions.ml`,
`Extras/mobius_character_sums.ml`). The general theorems are those of the files for the zeta
function, which are stated there for functions with the properties that the proofs use. The
L-function of a character chi modulo q that is not principal has them with the exponent m = 2
and the constant K = 11 q, and the theorems are uniform in K: this is the uniformity in q. It
lies between 1/4 and 7/4 in absolute value for Re s >= 2 (`GCS_LFUN_RIGHT`), and it has no zero
for Re s > 1/2 by the generalized Riemann hypothesis (`GRH_LFUNCTION_ZERO_HALF`). So the lemma
of the paragraph on the Lindelof hypothesis for a function on the half-plane gives L and 1/L to
the right of the critical line, the monotonicity in the real part gives the critical line
(`LH_HALFPLANE`), and the local formula the logarithmic derivative (`LH_LD_BOUND`). The three
circles give less than the two bounds at s = 1; they come from the logarithmic derivative. For
real x > 1 every L(x, chi) lies between (x - 1)/x and x/(x - 1) in absolute value, the lower
bound by the inequality with the coefficients 3, 4 and 1 (`THREE_FOUR_ONE`, `Sieve/lfun.ml` of
HOL Light); and with x = 1 + 1/(2 log q) the logarithm of L changes by a bounded amount between
1 and x, since L'/L is O(log q) on that segment. For the Moebius function, mu(n) chi(n) is a
sequence and 1 / L(s, chi) a function as in the paragraph on the Mertens function, with
B = C q^e: the modulus enters there and nowhere else, and the bound for the sums is linear in B.

**Littlewood's bounds on the line 1** (`Extras/littlewood_cesaro.ml`,
`Extras/littlewood_summation.ml`, `Extras/littlewood_line_one.ml`,
`Extras/littlewood_lfunctions.ml`). The theorems are cases of two general theorems for the
admissible functions of the proof of von Koch's theorem (`vk_admissible m K f`,
`Extras/von_koch_zeta.ml`: f is entire, |f(s)| <= K (|s| + 1)^m for Re s >= 1/10, K >= 1,
and |f(2 + i t)| >= 1/4). Let f be such a function whose zeros in Re s > 0 lie on the line
Re s = 1/2, and let e / (s - 1) - f'/f(s) be, for Re s > 1, the sum of the a(n) n^(-s), with a
real e, |e| <= 1, and |a(n)| <= Lambda(n), where Lambda is von Mangoldt's function. Write
X = log K + (m + 1) log(|t| + 2). Then |e / (s - 1) - f'/f(s)| <= C log(X + 2) for Re s >= 1,
where t = Im s (`LW_LOGDERIV_GENERAL`), and each of |f(1 + i t)| and |f(2 + i t)| is at most
C log(X + 2) times the other (`LW_LINE_ONE_GENERAL`); if e is not 0, |t| >= 1 is asked. The
constants C are chosen before m, K, f, e and a. The classical proofs reach the Dirichlet series
from sums of its coefficients with a smooth weight; here the weight is that of Cesaro, 1 - n/x,
for which `Extras/von_koch_cesaro.ml` has the estimate, and the contour stays in the half-plane
Re s > 0: no functional equation and no gamma function. First, the sum of the
a(n) n^(-i t) (1 - n/x) over the n <= x is e x^b / (b (b + 1)), with b = 1 - i t, up to
C sqrt(x) X (`LW_CESARO_TWIST`): the theorem of von Koch's kind for a kernel
(`VON_KOCH_GENERAL_KERNEL`), applied to the function s |-> f(s + i t), with the pole that the
shift moves from 1 to b treated by Cauchy's integral formula on a rectangle (`LW_POLE_PERRON`).
Second, summation by parts twice (`LW_SECOND_ABEL`) bounds the Dirichlet series at the real
points 1 < sigma <= 2 by A (1 + log(E + 2)) when the sums of the c(n) (N - n) over n <= N are
the main term up to E N^(3/2) (`LW_DSERIES_LINE`); their file, `Extras/littlewood_summation.ml`,
reads HOL Light's library alone and uses no hypothesis. Together they bound the logarithmic
derivative for Re s > 1 (`LW_LOGDERIV_OPEN`), and by continuity on the line. For the function
itself, f = exp(h) in the half-plane Re s > 1/2 (`LH_LOG`, `Extras/lindelof_hypothesis.ml`):
from 1 + i t to 1 + d + i t, with d = 1 / (2 log(X + 2)), h changes by a bounded amount, and
from there to 2 + i t the real part of h changes by at most log(1/d) + B, by the mean value
theorem against a logarithm (`LW_LOG_SEGMENT`). The zeta function is the case of
Z(s) = (s - 1) zeta(s), with m = 2, K = 12, e = 1 and a = Lambda, in which the condition on the
zeros is the Riemann hypothesis (`VK_XI_ZERO_HALF`); the L-function of a character chi modulo q
that is not principal is the case m = 2, K = 11 q, e = 0 and a(n) = chi(n) Lambda(n), in which
it is the generalized Riemann hypothesis (`GRH_LFUNCTION_ZERO_HALF`, in
`GCS_LFUNCTION_HYPOTHESES` of `Extras/grh_character_sums.ml`). The general theorems are uniform
in K: this is the uniformity in q. The point 1 is the case t = 0 of the line, with
log log(2 q) <= 7 log log q (`GRH_LITTLEWOOD_LOG_AT_1`). The proof of `LW_DSERIES_LINE` has the
constant A = 503; the order log log follows from it, but not Littlewood's constants.

**The sums of a character** (`Extras/character_sums.ml`). The theorem is a case of the general
theorem on the partial sums of a sequence a(n) with |a(n)| <= 1 whose Dirichlet series continues
to a function G that is holomorphic in the half-plane Re s > 1/2 with |G(s)| <= B (|t| + 2)^e
for Re s >= 1/2 + d (`MF_PARTIAL_SUMS_HALFPLANE`, of the file of the Mertens function,
`Extras/mertens_function.ml`: Perron's formula for a trapezoid weight, and Cauchy's theorem on a
rectangle). Here a(n) = chi(n) and G(s) = L(s, chi), with the
bound |L(s, chi)| <= C (q (|t| + 2))^e in these half-planes (`GRH_LFUNCTION_HALFPLANE_BOUND`,
`Extras/lindelof_lfunctions.ml`), so that B = |C| q^e. The modulus enters here and nowhere else,
and the general theorem is linear in B: so the sums are uniform in q. The generalized Riemann
hypothesis is used for that bound of L(s, chi), and nowhere else in the file.

**The least prime with a given quadratic character** (`Extras/least_prime_residue.ml`,
`Extras/quadratic_field_primes.ml`). Let chi be a real character modulo q that is not principal,
and chi_0 the principal one. The sums of chi(n) Lambda(n) (1 - n/x) and of
chi_0(n) Lambda(n) (1 - n/x) over the n <= x are O(sqrt(x) log q) and x/2 + O(sqrt(x) log q), as
in the paragraph on the least quadratic non-residue. Now chi_0(n) + chi(n) is 2 where chi(n) = 1
and 0 elsewhere. If no prime p <= x had chi(p) = 1, the sum of the two would count proper powers
of primes only and be at most 2 sqrt(x) log(x), which is false for x a large multiple of
log(q)^2. A value other than 0 and 1 at a number is one at a prime divisor of it, since a
character is multiplicative. For an integer d that is not a square, let c(n) be 0 for even n and
the Jacobi symbol (d/n) for odd n (`int_jacobi`, `Library/jacobi.ml` of HOL Light). It is a real
Dirichlet character modulo 4 |d| that is not principal (`QFP_KRONECKER_CHARACTER`); that it has
the period 4 |d| is the law of quadratic reciprocity (`JACOBI_RECIPROCITY`, of HOL Light). At an
odd prime p it is the Legendre symbol of d: 1 where p does not divide d and d is a square modulo
p, and -1 where d is not a square modulo p. The two theorems on characters give the two primes;
for the prime ideals of a quadratic field HOL Light's decomposition law says what the squares
mean.

**How the proofs stand on one another.** The Riemann hypothesis, abc and Beal's conjecture
each stand on the foundation. The theorem for number fields takes the route and most of the
files of the Riemann hypothesis, and the forms of GRH are derived from it. The proof for
Hilbert's tenth problem takes the abc conjecture and nothing of the foundation directly, so
it rests on the foundation through abc alone.
The proofs of abc and of Beal's conjecture do not rest on the Riemann hypothesis, and that
of Beal's conjecture does not rest on abc. The proof of Fermat's Last Theorem without the
searches takes the height bound, and with it the spectral inequality and the foundation, from
the proof of Beal's conjecture, and none of its searches. The proof of Catalan's conjecture
takes another height bound of that proof in the same way, with Euler's theorem on cubes in
arithmetic progression from its files and a lemma on lists of values from the direct proof of
Fermat's Last Theorem, and none of its searches. The consequences of the abc conjecture stand
on the proof of abc alone, and the statement on Mazur's conjecture stands on the theorem for
Hilbert's tenth problem. Von Koch's theorem and the two classical forms stand on the proof of
the Riemann hypothesis in `RH/riemann_hypothesis.ml` alone, not on the theorem for number
fields: both cite its theorem, and von Koch's theorem takes from its files also the residue
theorem on a rectangle and what they prove on the zeros of (s - 1) zeta(s). Roth's theorem
and Mordell's conjecture for hyperelliptic curves stand on the proof of abc and on five files
of `ABC/` that take the radical bound for binary forms from it; the proof for Hilbert's tenth
problem uses these files too. They stand neither on that proof nor on the twenty consequences,
of which they take only lemmas of `Extras/abc_app_restored.ml`. Szpiro's conjecture stands on
the proof of abc in the same way, and for the curves on 47 files of `Elliptic/` that the proof
for Hilbert's tenth problem uses too; Tate's algorithm, the minimal models and the conductor
are in `Extras/`. The Lindelof hypothesis, the bound for the Mertens function and Cramer's
theorem stand on the proof of the Riemann hypothesis through files of the proof of von Koch's
theorem: all three on the lemma that cites the hypothesis (`VK_XI_ZERO_HALF`) and on the
function theory on a disc, the second and the third also on the contour integration, of which
they take lemmas in a general form, and the third on von Koch's estimate for theta. The
primes in arithmetic progressions, the least quadratic non-residue and Miller's test stand on
two proofs: on the forms of the generalized Riemann hypothesis for Dirichlet L-functions
(`RH/grh_lfun.ml`), and so on the theorem for number fields, for the characters that are not
principal; and on the proof of the Riemann hypothesis, through von Koch's theorem, for the
principal character. From the files of von Koch's theorem they take its general form for an
entire function; Miller's test stands on the theorem on the least non-residue.
Mertens's theorems stand on von Koch's estimate for theta, and the bound for the Liouville
function on that for the Mertens function. The statement on the 4-full numbers stands on the
proof of Beal's conjecture as the proof of Catalan's conjecture does, through one lemma on
the heights and none of the searches, and it takes a lemma and a tactic on roots from the
proof of Catalan's conjecture. The prime ideal theorem stands on the theorem for number
fields, in the form `ERH_GRH_DEDEKIND_ZETA_ZEROS` of `RH/grh_strong_erh.ml`, and on the
functional equation inside its proof, which `RH/erh_tate_polar.ml` now states with the growth
that the estimate needs; from the files of von Koch's theorem it takes the general form for
an entire function and lemmas on sums over primes, not the statements on the zeta function.
The L-functions to the right of the critical line and the least prime with a given quadratic
character stand on the forms of the generalized Riemann hypothesis for Dirichlet L-functions,
as the three results before them: the first through the general forms of the lemmas on the
Lindelof hypothesis and on the Mertens function, the second through the theorem on the least
non-residue of a character and, for the principal character, through the Riemann hypothesis.
The theorem of Frobenius and the prime ideals in short intervals stand on the theorem for
number fields as the prime ideal theorem does: the first through the prime ideal theorem
itself, for the fixed fields of the cyclic subgroups, the second through the same function
for the Dedekind zeta function and a theorem of von Koch's kind for a weight on a window, a
lemma with the hypothesis on the zeros. Artin's conjecture, for every base, stands on the
prime ideal theorem through one statement, the count of the primes that split completely in a
field that is Galois over Q, and takes von Koch's estimate for pi(x) for the density. The
facts on the Kummer fields, their degrees among them, the parts of Hooley's sieve that need
no number field and the arithmetic of the density stand on none of the proofs of this
repository: their five files load, besides one another, HOL Light's library alone.
The least primitive root stands on the same two proofs as the primes in arithmetic
progressions, through the sums of von Mangoldt's function with the weight 1 - n/x against a
finite set of characters (`GCS_CESARO_CHARACTERS`, `Extras/grh_character_sums.ml`): on the
forms of the generalized Riemann hypothesis for the characters that are not principal, and on
the Riemann hypothesis for the principal one; the linear sieve is taken from HOL Light's
library. The Riemann-von Mangoldt formula stands on the proof of the Riemann hypothesis
through `VK_XI_ZERO_HALF`, and the theorem itself is cited once, in the lemma
`RVM_ZETA_LINE_SUM` under its second statement; it takes lemmas of the files of von Koch's
theorem and of the Lindelof hypothesis, and Stirling's formula for the gamma function from HOL
Light's library.
The bound for the determinant of Redheffer's matrix and the two bounds of Franel and Landau
stand on the proof of the Riemann hypothesis through one statement, the bound for the Mertens
function (`MERTENS_FUNCTION_BOUND_NUM`, `Extras/mertens_function.ml`), which the files of the
determinant, of the sums over the Farey fractions and of the theorem of Franel and Landau cite
once each; the identities beside them, the determinant itself, Franel's formula and the sum of
the cosines, do not use it, and the integral of the product of two sawtooth functions stands in
a file that loads HOL Light's library alone. The two statements of Mertens's theorems with their
constants named stand on the two statements with the error term of the hypothesis whose
constants they name, and on Mertens's third theorem; that theorem stands on HOL Light's library
alone, in a file that reads no other file of this repository, and the file of Mertens's theorems
takes two lemmas from it (`RMT_LOG_SERIES`, `RMT_LOG_SQRT`), which do not use the hypothesis.
The count of the zeros of Dirichlet L-functions stands on the forms of the generalized Riemann
hypothesis through `GRH_LFUNCTION_ZERO_HALF` (`Extras/grh_character_sums.ml`), as the primes in
arithmetic progressions do, and on the general theorem of the file of the Riemann-von Mangoldt
formula (`RVM_COUNT_GENERAL`), in which the place of the zeros is a hypothesis on the two
functions: the file of the L-functions names neither `VK_XI_ZERO_HALF` nor the theorem of the
Riemann hypothesis, and of `Extras/zero_counting.ml` it cites `RVM_COUNT_GENERAL` and
`RVM_ORDER_ENTIRE` alone. Its load contains that of the Riemann-von Mangoldt formula, and with
it the proof of the Riemann hypothesis. The functional equation of the L-function of a primitive
character is that of `Sieve/lfun_continuation.ml`, and Stirling's formula is taken from
`Extras/gamma_argument.ml`.
The theorems of Landau and of Gronwall stand on none of the proofs of this repository: their
file loads `Extras/mertens_third.ml` and HOL Light's library alone, and it takes from that file
Mertens's third theorem along a sequence that tends to infinity (`MERTENS_THIRD_ALONG`) and
three lemmas beside it. No hypothesis is used.
The two bounds for the series of Riesz and of Hardy and Littlewood and the two counts of the
squarefree and the k-free numbers with the error term of the hypothesis stand on the proof of
the Riemann hypothesis through the bound for the Mertens function (`MERTENS_FUNCTION_BOUND_NUM`;
the counts also `MERTENS_FUNCTION_BOUND`), the first also through the sum of the mu(n) / n. The
two identities for the series and the three statements on the squarefree numbers without the
hypothesis stand on none of the proofs of this repository: `Extras/kfree_numbers.ml` loads HOL
Light's library alone, and `Extras/riesz_series.ml` loads that file and HOL Light's library
alone. The zeros of zeta in short intervals and the n-th zero stand on the Riemann-von Mangoldt
formula for the zeros on the critical line (`RIEMANN_VON_MANGOLDT_LINE`), and so on the proof of
the Riemann hypothesis. Littlewood's bounds stand on two general theorems, in which the place of
the zeros is a hypothesis on the function: for zeta it is the Riemann hypothesis, through
`VK_XI_ZERO_HALF`, and for the L-functions the generalized Riemann hypothesis for Dirichlet
L-functions, through `GRH_LFUNCTION_ZERO_HALF`, as for the primes in arithmetic progressions.
They take the theorem for a kernel from `Extras/von_koch_cesaro.ml`, and the summation by parts
stands in a file that loads HOL Light's library alone (`Extras/littlewood_summation.ml`). The
bound for the sums of a character stands on the bound for L(s, chi) to the right of the critical
line and on the general theorem under the bound for the Mertens function. The powerful values of
polynomials stand on the proof of abc through the bound of Langevin, and so on the files of
Belyi's theorem, as Roth's theorem does; the prime factors of 2^n - 1 stand on it in the form
`ABC_APP_COPRIME`, and take the bound for the number of the divisors from HOL Light's library.
Neither file loads the top file of the proof of abc: each reads 521 of the 527 files of its
load, which are those of the load of `ABC/abc_rational_deduction.ml`, and `ABC/abc_app_lib.ml`
cites the theorem of that file, `ABC_RATIONAL_REDUCTION`.
The conjecture of Schinzel and Tijdeman for at least three simple roots stands on the theorem
for the polynomials without multiple root (`ABC_APP_POWERFUL_VALUES`), and through it on the
proof of abc: the bound of Langevin is cited once in the file, in the lemma
`ABC_APP_POWERFUL_BOUND` under that theorem. The step from the one to the other is algebra of
polynomials with rational coefficients, with the polynomial functions of the files of Belyi's
theorem (`ABC/abc_app_belyi_lib.ml`) and a common denominator
(`ABC/abc_polar_linear_reduction.ml`); the load of the file is the one that it had. The zeros of
Dirichlet L-functions in short intervals stand on the Riemann-von Mangoldt formula for Dirichlet
L-functions for the zeros on the critical line (`GRH_LFUNCTION_ZERO_COUNT_LINE`), and so on the
forms of the generalized Riemann hypothesis; their file takes two lemmas of real analysis from
the file of the zeros of zeta in short intervals (`ZETA_ZERO_MAIN_TERM_STEP`,
`ZETA_ZERO_GAP_LOG_BOUNDS`) and two from the file of the formula for zeta (`RVM_MAIN_TERM_STEP`,
`RVM_ABSORB`), so that its load contains those of both files.
Littlewood's bounds near the critical line stand on the proof of the Riemann hypothesis through
the lemma `VK_XI_ZERO_HALF`, which is the hypothesis on the zeros of the four general lemmas of
`Extras/littlewood_critical_line.ml` for the function Z. Under them stand the inequality
`LWK_SELBERG` (`Extras/littlewood_selberg.ml`) and the explicit formula for a kernel with a
simple pole `LWK_POLE_EXPLICIT` (`Extras/littlewood_pole_kernel.ml`), which are statements about
a general function and use no proof of a Riemann hypothesis. The residue theorem and the bound
for the left side of the files of von Koch's theorem (`VK_LD_RESIDUES`, `VK_LD_LEFT_DECAY`)
serve as they stand: no file of that family is opened. The bounds for the Mertens and the
Liouville function stand on `LWC_MODULUS_NEAR_LINE` and on the general theorem
`MF_PARTIAL_SUMS_HALFPLANE` of `Extras/mertens_function.ml`, the formula with Littlewood's
remainder on `LWC_LOGDERIV_NEAR_LINE` and `LWC_LOG_SEGMENT` and on the lemmas of
`Extras/zero_counting.ml`, and the gaps on `RIEMANN_VON_MANGOLDT_LITTLEWOOD_LINE` and on four
lemmas of `Extras/zero_ordinates.ml`. The file of the formula names no theorem of the hypothesis
itself: for the function Z the hypothesis on the zeros comes with `RVM_ZETA_HYPOTHESES` of
`Extras/zero_counting.ml`, which cites `VK_XI_ZERO_HALF`, and the statement for the zeros on the
line cites `RVM_ZETA_LINE_SUM` of the same file. Four files of the earlier theorems are opened
for these proofs, and no statement of them is changed: `Extras/littlewood_cesaro.ml` and
`Extras/littlewood_line_one.ml` state four lemmas that stood inside proofs
(`LW_SHIFT_DERIVATIVE`; `LW_DSERIES_MAJORANT`, `LW_DSERIES_RIGHT`, `LW_XI_LINE_2`),
`Extras/zero_counting.ml` has three general forms (`RVM_COUNT_SIDES`, `RVM_LEFT_SEGMENT`,
`RVM_MAIN_TERM_SHORT_STEP`) of which three of its lemmas are cases, the lemma
`RVM_ZETA_HYPOTHESES` and three lemmas that stood inside proofs, and the head of
`Extras/zero_ordinates.ml` says where the gaps are proved now. Nothing of ERH.
The order of zeta in the critical strip and its moments stand on the four bounds for zeta in the
closed half-plane Re s >= 1/2 (`LINDELOF_HYPOTHESIS`, `LINDELOF_HYPOTHESIS_HALFPLANE`,
`LITTLEWOOD_ZETA_CRITICAL_LINE`, `LITTLEWOOD_ZETA_HALFPLANE`), on the functional equation in the
form of `RVM_ZETA_HYPOTHESES` (`Extras/zero_counting.ml`) and on Stirling's formula
(`Extras/gamma_argument.ml`); their file names no theorem of the hypothesis itself. The primes
in short intervals and the n-th prime stand on `VON_KOCH_PI`. The bound for the numbers of
Maslanka stands on `RZ_MOBIUS_DECAY` of the file of the criterion of Riesz, and so on the bound
for the Mertens function; the identity stands on HOL Light's library and
`Extras/kfree_numbers.ml`. Cramer's mean value theorem stands on the proof of the Riemann
hypothesis through the lemma `VK_XI_ZERO_HALF`, which is cited in three lemmas of
`Extras/zero_pair_sums.ml` (`CM_ZEROS_ORDINATES`, `CM_ORDINATES_FINITE`,
`CM_ZERO_PAIRS_SUBSET`), and on the explicit formula and the count of the zeros in rings of the
files of von Koch's theorem, which serve as they stand. The divisor problem of Piltz stands on
the bound `ZH_XI_OVER_S_BOUND` of `Extras/zeta_halfplane.ml` and on the general theorem
`MF_PARTIAL_SUMS_HALFPLANE` of `Extras/mertens_function.ml`; Dirichlet's theorem stands on HOL
Light's library and `Extras/kfree_numbers.ml` alone. The eight further consequences of abc stand
on the proof of abc as the nine do, through `ABC_APP_COPRIME` and `ABC_APP_HALL_ABC`. The two
counts with their error term stand on the extended Riemann hypothesis through
`SPLIT_PRIMES_COUNT`, which is cited in `KUMMER_SPLIT_COUNT_FIELD` and nowhere else in
`Extras/kummer_split_primes.ml`, and the two densities of Hasse are derived from the counts; the
degrees of the Kummer fields of prime power index and the decomposition by the order use no
hypothesis. Five files of the earlier theorems are opened for these proofs, and no statement of
them is changed: `Extras/abc_app_silverman.ml` proves the count first and the infinitude from
it; `Extras/abc_consequences.ml` loads the four new files; `Extras/kummer_degree.ml` states two
lemmas that stood inside a proof (`CYCLOTOMIC_FIELD_INVERSION_ROOTS`,
`KUMMER_RATIONAL_ROOT_INTEGER`); `Extras/kummer_split_primes.ml` has the count for a general
Kummer field and a field inside the complex numbers for every index (`KUMMER_SPLIT_COUNT_FIELD`,
`KUMMER_COMPLEX_FIELD_EXISTS`), of which `KUMMER_SPLIT_COUNT` and `KUMMER_FIELD_EXISTS` are
cases; and `Extras/artin_primitive_roots.ml` has the passage to the density as a general lemma
(`ARTIN_DENSITY_LIMIT_GENERAL`), of which `ARTIN_DENSITY_LIMIT` is a case.
Landau's formula and the explicit formula with the sharp cut stand on the proof of the Riemann
hypothesis through the lemma `VK_XI_ZERO_HALF`, which `Extras/landau_formula.ml`,
`Extras/zeta_logderiv_reflection.ml` and `Extras/explicit_formula.ml` cite, through the bound
`LH_LD_BOUND` of the file of the Lindelof hypothesis, and through the lemmas of
`Extras/zero_pair_sums.ml` that pass from the zeros to the ordinates (`CM_ZERO_SUM_ORDINATES`);
their contour is the residue theorem of the files of von Koch's theorem (`VK_LD_RESIDUES`),
which serves as it stands. Perron's formula with the sharp kernel stands on HOL Light's library
alone, and the bound for the digamma function on that library and `Extras/gamma_argument.ml`.
Selberg's theorem stands on the explicit formula, on the two sums over the pairs of the zeros
(`ZLH_LOW_PAIRS`, `ZLH_HIGH_PAIRS`), whose file cites `VK_XI_ZERO_HALF`, and on lemmas of the
two files of Cramer's mean value theorem. These two files are opened for it, and four lemmas of
them have other statements than in the state before: `CM_MEAN_SQUARE` has the kernel
1 / (1 + |g - h|)^2 with the constant 24, where it had 1 / (1 + |g - h|) with 4;
`CM_RING_WEIGHT` is for any weight that is not negative and for the rings from M to N;
`CM_SEGMENT_SQUARE` is for any interval; and `CM_MOVING_AVERAGE` is for a window of any length.
No check file prints one of the four, and `CRAMER_MEAN_VALUE` and every other theorem of the two
files keep name and statement. The zeros of xi stand on the Riemann hypothesis in the form
`RH_XI_ZEROS` of the file of its two classical forms, which `Extras/xi_local_formula.ml` and
`Extras/xi_hadamard_product.ml` cite, and on the local formula for the logarithmic derivative of
the files of von Koch's theorem (`LOG_DERIVATIVE_LOCAL_DISC`); the values of the digamma
function stand on HOL Light's library alone. Littlewood's theorems for Dirichlet L-functions
stand on the forms of the generalized Riemann hypothesis through `GRH_LFUNCTION_ZERO_HALF`,
which their two files do not name: it comes with `GCS_LFUNCTION_HYPOTHESES` of
`Extras/grh_character_sums.ml` and with the lemmas of the file of the count of the zeros of
Dirichlet L-functions; and they stand on the general lemmas of the files of Littlewood's
theorems for zeta (`LWC_LOGDERIV_NEAR_LINE`, `LWC_MODULUS_NEAR_LINE`,
`LWC_CRITICAL_LINE_GENERAL`, `RVM_COUNT_LITTLEWOOD_GENERAL`, `LWC_LOCAL_NEAR_LINE`), which serve
as they stand. Two files are opened for them, and no statement of them is changed:
`Extras/lfunction_zero_counting.ml` has the hypotheses of the general count for L(s, chi) as one
lemma (`LZC_LFUNCTION_HYPOTHESES`) and the equality of the sums of its two theorems with the sum
of the count as lemmas (`LZC_STRIP_SUM`, `LZC_LINE_SUM`), and `Extras/zero_gaps.ml` has the real
analysis of the zeros in a window as a general lemma (`ZETA_ZERO_WINDOW_GENERAL`), of which the
window for zeta (`ZETA_ZERO_WINDOW_BOUNDS`) is a case. The squarefree values of polynomials
stand on the proof of abc through the bound of Langevin (`ABC_APP_LANGEVIN`), which is cited in
`ABC_APP_SQUAREFREE_PAIR_BOUND` and nowhere else in `Extras/abc_app_squarefree_values.ml`; the
two files of the sieve, and with them the theorem for the degrees up to 2, stand on HOL Light's
library alone. The theorem of Mason and Stothers stands on HOL Light's library alone: its file
reads no other file of this repository.
The gaps between the primes after Selberg stand on the proof of the Riemann hypothesis through
`SELBERG_PRIME_FREE_MEASURE` alone. The values of zeta'(0) and of xi'/xi at 0 and at 1 stand on
HOL Light's library alone: `Extras/zeta_at_zero.ml` reads `Extras/von_koch_disc.ml` and
`Extras/digamma_values.ml` and no other file of this repository. Three files are opened for it.
In the state before, the value of xi'/xi at 1 was a lemma of
`Extras/zeta_zeros_inverse_squares.ml`, with a second lemma on the derivative of (s - 1) zeta(s)
at 1, proved there with lemmas of files that read the proof of the hypothesis; it is
`XI_LOGDERIV_AT_1` of the new file now, with the same statement, and the second lemma is
`ZAZ_CONTINUATION_DERIV_1` there, for the function written out. One lemma of the file of the
partial fractions has moved to the new file with name and statement (`XI_DERIV_REFLECT`). No
check file printed one of these lemmas, and every other theorem of the three files keeps name
and statement. The sum of the 1/rho stands on the partial fractions, and so does the statement
that zeta has no zero up to the height 6, which cites the Riemann hypothesis in the form
`RH_XI_ZEROS` as well. Cramer's mean value theorem with its constant and Schmidt's theorem stand
on the explicit formula with the sharp cut, on von Koch's theorem and, through the lemmas of
`Extras/zero_log_mean.ml`, on the sum over the pairs of the zeros of the file of Cramer's mean
value theorem (`CM_ZERO_PAIRS`) and on the ordinate of a zero (`ZETA_ZERO_ORDINATE_EXISTS`);
none of the three new files names `VK_XI_ZERO_HALF`. Nicolas's inequality stands on the explicit
formula, on von Koch's bound for theta (`VON_KOCH_THETA`), on Mertens's second theorem with its
constant (`RH_MERTENS_SECOND`) and on the sum of the inverse squares of the zeros
(`ZIS_PARTIAL_SUMS_BOUND`). The theorems of Landau and of Gronwall stand on HOL Light's library
alone as before: a sentence of the head of their file is changed, and no theorem. The primes
that are not Wall-Sun-Sun primes and the non-Wieferich primes in arithmetic progressions stand
on the proof of abc through the files of Silverman's count and of the powerful terms, which are
opened for them: the step from the conjecture and the count are general lemmas now
(`ABC_APP_SILVERMAN_EXACT_PART`, `ABC_APP_SILVERMAN_EXACT_PRIME`, `ABC_APP_SILVERMAN_COUNT`,
`ABC_APP_SILVERMAN_COUNT_INFINITE`, `ABC_APP_POWERFUL_LUCAS_RADICAL`), and the older theorems
are their cases; no statement of these files is changed. `ABC_APP_COPRIME` is cited in
`ABC_APP_SILVERMAN_EXACT_PART` now, and `ABC_APP_HALL_ABC` in `ABC_APP_POWERFUL_LUCAS_RADICAL`.
The squarefree numbers in short intervals stand on the proof of abc through the bound of
Langevin (`ABC_APP_LANGEVIN`), which is cited in `ABC_APP_SQUARE_FACTORS_CONSECUTIVE` and
nowhere else in `Extras/abc_app_squarefree_gaps.ml`.

**Sources.** The foundation and the proofs of the Riemann hypothesis, of the theorem for
number fields, of abc and of Beal's conjecture were formalized in December 2026 from the
preprints of the repository `github.com/openai/math` and from the Lean library that
accompanies them. In the main the proofs follow the Lean library, which follows the
preprints with changes of its own: the rule of the work was one file for one Lean file and
one theorem for one Lean theorem. They leave it where HOL Light and its library offer a
shorter way. The classical theory under the theorem for number fields (Hecke L-functions,
class field theory for abelian extensions, a Tauberian theorem) is not ported: it is proved
from HOL Light's library and from the files of `FLT/`. No checking program of the Lean
proof of Beal's conjecture is ported: every search and every check of a certificate is a
proof by inference. For Beal's conjecture the preprint and the Lean proof take different
routes, and both were worked on: the proof here takes the route of the Lean proof, and 46
of its files (`Beal/pbeal_*.ml`) were first written for the route of the preprint, whose
two height bounds have no formal proof, here or in the Lean library. The forms of the
generalized Riemann hypothesis are derived here from the theorem for number fields, for
the rationals and for abelian extensions; the Lean library proves them for the Hecke
characters of every number field and for Artin L-functions. The route documents compare
each proof, step by step, with its preprint and with the Lean proof.

The proof for Hilbert's tenth problem over Q is not a port of a formal proof: it was
formalized from the literature. Its architecture is that of M. Bhargava and A. Burungale,
"A Diophantine definition of Z in Q" (arXiv:2611.16130), a proof that is, in the words of
its abstract, "inspired by OpenAI's approach to Hilbert's tenth problem over Q, but does
not rely on the 2-converse or 2-adic Fontaine-Mazur results announced and invoked by
OpenAI". Several steps have the form that they take in "Hilbert's tenth problem over number
fields" (arXiv:2612.08971) by the same authors, and the curve is that of OpenAI's manuscript
"Hilbert's tenth problem over the rational numbers" of 6 October 2026. The height bound is
taken from the abc conjecture, as in the second paper for general number fields, in the
place of the height estimate of the first. So the formal proof stands on the proof of abc
and, through it, on arithmetic tensor geometry, which the published proofs for Q do not
need. The rational points come from the criterion of Tian, Yuan and Zhang for congruent
numbers; its proof here keeps their induction and proves the Galois action on the Heegner
points and their comparison with the trace by other means. `doc/ROUTE_H10.md` compares
every step with the papers (section 8 has their list).

The proof of Fermat's Last Theorem without the searches is this repository's own, on the
idea of D. J. Bernstein named above. The proof of Catalan's conjecture is this repository's
own as well; the classical theorems that it cites are in HOL Light's `Baker/`, but for Euler's
theorem on cubes in arithmetic progression, which the proof of Beal's conjecture has.
The first nine consequences of the abc conjecture were formalized from the arguments of the
literature that their files name (the survey of Granville and Tucker; Silverman, Overholt,
Dabrowski, Langevin, Darmon and Granville): they are not ports of a formal proof. The proof
on Mazur's conjecture is this repository's own; the conjecture (1992) and the observation
that it would imply that Z is not a Diophantine subset of Q are B. Mazur's, and Bhargava and
Burungale remark on this consequence in the first of their papers named above.
The proof of von Koch's theorem is this repository's own as well, along classical lines, and
not a port of a formal proof; its lemmas on holomorphic functions on a disc are those of
section 6.1 of H. L. Montgomery and R. C. Vaughan, Multiplicative Number Theory I (compare
section 3.9 of E. C. Titchmarsh, The Theory of the Riemann Zeta-function), with explicit
constants. The two classical forms are derived here from the theorem with HOL Light's
library; the first is that of Riemann's paper of 1859, which the head of the file quotes.
Roth's theorem, Mordell's conjecture for hyperelliptic curves, the bound for the radical of
the values of a polynomial and Belyi's theorem on the projective line were formalized from
the arguments of the literature that their files name (Bombieri and van Frankenhuijsen;
Elkies; Langevin; Belyi; the survey of Granville and Tucker): they are not ports of a formal
proof.
Szpiro's conjecture follows the argument of the literature that its file names (Oesterle; the
survey of Granville and Tucker), and Tate's algorithm follows Silverman, Advanced Topics in
the Arithmetic of Elliptic Curves (IV.9), as the heads of the files say.
The Lindelof hypothesis, the bound for the Mertens function with the series of the Moebius
function, and Cramer's theorem are proved along classical lines, on the lemmas of the proof
of von Koch's theorem. The heads of their files name the literature (Littlewood; Titchmarsh,
The Theory of the Riemann Zeta-function, chapter XIV; Cramer; Montgomery and Vaughan,
Multiplicative Number Theory I, chapter 13) and say where the proofs here take another way,
as in the step from the half-planes to the critical line.
The primes in arithmetic progressions, the least quadratic non-residue and Miller's test are
proved along the classical arguments that the heads of their files name (Davenport,
Multiplicative Number Theory; Montgomery and Vaughan, chapter 13; Ankeny, 1952; Miller, 1976;
Bach, 1990; Bach and Sorenson, 1996), on one general theorem for an entire function with a
growth bound, which is proved as von Koch's theorem is; the algebra of Miller's test stands
on HOL Light's `Examples/miller_rabin.ml` and `Examples/pseudoprime.ml`.
Mertens's theorems, the bound for the Liouville function, the prime ideal theorem with the
least prime ideal and the primes that split completely, the estimates for Dirichlet
L-functions to the right of the critical line and the bounds for the least prime with a given
quadratic character are proved along the classical arguments that the heads of their files
name (Mertens, 1874; Titchmarsh; Landau, 1903; Rademacher, 1959; Lagarias and Odlyzko, 1977;
Serre, 1981; Littlewood, 1928; Montgomery and Vaughan, chapter 13; Ankeny, 1952), on the
general forms of the lemmas of von Koch's theorem, of the Lindelof hypothesis and of the
Mertens function. The proof that no two consecutive numbers are both 4-full is not from the
literature: it is made as the proof of Catalan's conjecture here, from one bound of the proof
of Beal's conjecture and a certified search.
The theorem of Frobenius with the error term, the prime ideals in short intervals and Artin's
conjecture are proved along the arguments that the heads of their files name (Frobenius,
1896, and the proof of his density theorem in HOL Light's library; Iwaniec and Kowalski,
Analytic number theory, chapter 5, for the explicit formula with a smooth weight; Dedekind,
1882, and Hilbert, 1894, for the ramified primes; Hooley, 1967, for Artin's conjecture; Lang
and Neukirch for the Kummer fields; Ireland and Rosen, chapter 6, for the quadratic Gauss
sums), and the heads say where the proofs here take another way: the contour stays in the
half-plane Re s > 0, the degree of the Kummer fields for the number 2 is found by
ramification at 2, and the second range of Hooley's sieve ends at sqrt(x) / log(x)^3. The
head of `Extras/prime_ideals_short.ml` compares its theorems with Corollary A.1 of the
preprint on the extended Riemann hypothesis.
The least primitive root is proved by the route that the head of its file describes: weighted
sums over the power residues, and the linear sieve of Jurkat and Richert, as HOL Light's
library has it, for the small primes that divide p - 1. The head names Wang (1959) and Shoup
(1992) for the result; the bound has Wang's exponents. The Riemann-von Mangoldt formula is
proved along the classical argument that the head of its file names (von Mangoldt, 1905;
Davenport, chapter 15; Titchmarsh, chapter IX; Backlund, 1918, for the change of the argument
on the horizontal sides), and the head says where the proof here takes another way: the count
of the zeros uses the Riemann hypothesis.
The determinant of Redheffer's matrix, the constants of Mertens's theorems and the theorem of
Franel and Landau are proved by the routes that the heads of their files describe, with the
literature that they name (Redheffer, 1977; Mertens, 1874; Hardy and Wright, An introduction to
the theory of numbers, chapter XXII; Franel and Landau, 1924; Edwards, Riemann's zeta function,
1974, section 12.2): the determinant by the Weinstein-Aronszajn identity of HOL Light's library,
Mertens's third theorem by Abel's limit theorem against the harmonic series, where the classical
proof has an integral, and Franel's formula as an integral that is computed in two ways, by
elementary means.
The count of the zeros of Dirichlet L-functions is proved along the classical argument that the
head of its file names (Davenport, Multiplicative number theory, chapter 16; Montgomery and
Vaughan, Multiplicative number theory I, chapter 14), as the formula for zeta is: the argument
principle, the functional equation of a primitive character and Stirling's formula; and the
count of the zeros uses the generalized Riemann hypothesis, where the books need none. Both
formulas are cases of one theorem for a function with a functional equation, which the head of
`Extras/zero_counting.ml` states.
The theorems of Landau and of Gronwall are proved by the route that the head of their file
describes, with the literature that it names (Landau, 1903; Gronwall, 1913; Hardy and Wright, An
introduction to the theory of numbers, Theorems 328 and 323, proved in section 22.9): from
Mertens's third theorem along a sequence, with the numbers ((2^k)!)^(2 k) for the sum of the
divisors; for the size of these numbers the bound m! <= m^m is enough, and the file cites no
bound of Chebyshev for the primes.
The series of Riesz and of Hardy and Littlewood, the counts of the squarefree numbers, the zeros
of zeta in short intervals with the n-th zero, Littlewood's bounds on the line 1 with the sums
of a character, and the two consequences of the abc conjecture for powerful values and for
2^n - 1 are proved by the routes that the heads of their files describe, with literature that
they name (Riesz, 1916; Hardy and Littlewood, Acta Mathematica 41; Titchmarsh, The theory of the
Riemann zeta-function, section 14.32, chapter IX and chapter XIV; Axer, 1911; Littlewood, 1926
and 1928; Montgomery and Vaughan, Multiplicative number theory I, chapter 13; Schinzel and
Tijdeman, 1976; Walsh, 1999; Murty and Wong, 2002; Stewart, 2013). The heads say where the
proofs here take another way: the series are turned into sums over n by a change of the order of
two summations, and the bounds use powers of n in the place of a cut of the sum; the bounds on
the line 1 use the weight 1 - n/x of Cesaro and summation by parts twice, where the books use a
smooth weight and the gamma function; and the proof for 2^n - 1 is not taken from the paper of
Murty and Wong.
The conjecture of Schinzel and Tijdeman for at least three simple roots and the zeros of
Dirichlet L-functions in short intervals are proved by the routes that the heads of their files
describe, with the literature that they name (Schinzel and Tijdeman, 1976, where the conjecture
is stated; Walsh, 1999, where it is derived from the abc conjecture; Davenport, Multiplicative
number theory, chapter 16, and Montgomery and Vaughan, Multiplicative number theory I, chapter
14, for the Riemann-von Mangoldt formula for L(s, chi)). The head of the first file gives its
route: the factor of the simple roots, an identity of Bezout for it, a common denominator, and
the theorem for the polynomials without multiple root.
Littlewood's bounds near the critical line, the bounds for the Mertens and the Liouville
function, the formula with Littlewood's remainder and the gaps between the zeros are proved by
the routes that the heads of their files describe, with the literature that they name
(Littlewood, 1924; Titchmarsh, chapter XIV; Montgomery and Vaughan, Multiplicative number theory
I, chapter 13; A. Selberg, "On the remainder in the formula for N(T), the number of zeros of
zeta(s) in the strip 0 < t < T", Avh. Norske Vid. Akad. Oslo, 1944, for the kernel with a pole
at the point where the logarithmic derivative is wanted and for the subtraction across the line;
Soundararajan, 2009, for the sharper bounds for M(x), which are not proved). The heads say where
the route leaves the books: the contour stays in the half-plane Re s > 0 and no functional
equation is used for the explicit formula, and the integral over the line Re w = 2 is moved to
the line Re w = 1 + eta, so that no sum over the prime powers is formed.
The order of zeta in the critical strip and its moments, the primes in short intervals, the
numbers of Maslanka, Cramer's mean value theorem, the eight further consequences of abc, Hasse's
densities and the two divisor problems are proved by the routes that the heads of their files
describe, with the literature that they name: for the order of zeta and its moments Titchmarsh,
chapters V and XIII, and Hardy and Littlewood (1923); for the primes in short intervals and for
Cramer's mean value theorem Montgomery and Vaughan, Multiplicative number theory I, chapter 13,
and Cramer (1922); for the numbers of Maslanka Baez-Duarte (2005); for the consequences of abc
Cochrane and Dressler (1999), Silverman (1988), Ribenboim and Walsh (1999) and, for the k-full
numbers, the argument of Granville and Tucker for three consecutive powerful numbers; for
Hasse's densities Hasse (1965, 1966); for the divisor problem of Piltz Hardy and Littlewood
(1923) and Titchmarsh, chapters XII and XIII; and for Dirichlet's theorem Montgomery and
Vaughan, chapter 2. They are not ports of a formal proof. The heads say where a route leaves the
books: for the divisor problem of Piltz the pole of zeta^k is taken away by derivatives of zeta
before the contour is moved, so that the contour meets no pole; and Hasse's densities are proved
here from the count with the error term of the extended Riemann hypothesis, not by the theorem
of Chebotarev, by which they need no hypothesis.
Landau's formula, the explicit formula with the sharp cut, the theorem of Mason and Stothers,
Littlewood's theorems for Dirichlet L-functions, Selberg's theorem, the zeros of xi with Li's
criterion and the squarefree values of polynomials are proved by the routes that the heads of
their files describe, with the literature that they name: for Landau's formula his paper in the
Mathematische Annalen; for the explicit formula von Mangoldt (1895) and Davenport,
Multiplicative number theory, chapter 17, and for the gamma function the chapter of that book on
it; for the theorem of Mason and Stothers Stothers (1981), Mason (1984) and, for the proof,
Snyder (2000); for Littlewood's theorems for L-functions Littlewood (1924) and Montgomery and
Vaughan, Multiplicative number theory I, chapter 13; for Selberg's theorem Selberg (1943),
Saffari and Vaughan (1977) and the same chapter; for the zeros of xi Hadamard (1893), von
Mangoldt (1895) and the books of Titchmarsh and of Davenport, and for Li's numbers Li (1997),
Keiper (1992), and Bombieri and Lagarias (1999); and for the squarefree values Granville (1998).
They are not ports of a formal proof. The heads say where a route leaves the books: Landau's
formula and the explicit formula are proved for the zeros on the critical line, with the Riemann
hypothesis, where the books need none; the error term of the explicit formula is larger than
that of the books, and so the range of Selberg's mean square is smaller than that of the
literature; the partial fractions and the product for xi are limits over symmetric cuts, without
the factors exp(s/rho) of the books; and the details of the proof of Granville's theorem (the
pairs f(x) f(x + j M), the cut at n^(3/4), Bezout's identity in the place of the discriminant)
are those of its file and are not said to be his.
The gaps between the primes after Selberg, the values of xi and zeta, Cramer's mean value
theorem with its constant, Schmidt's theorem, Nicolas's inequality, the primes that are not
Wall-Sun-Sun primes, the non-Wieferich primes in arithmetic progressions and the squarefree
numbers in short intervals are proved by the routes that the heads of their files describe, with
the literature that they name: for the gaps Selberg (1943) and Cramer (1936); for the values of
xi and zeta Davenport, Multiplicative number theory; for Cramer's theorem his paper of 1922 and
Montgomery and Vaughan, Multiplicative number theory I, chapter 13; for Schmidt's theorem
Schmidt (1903) and chapter 15 of the same book; for Nicolas's inequality Nicolas (1983); for the
Wall-Sun-Sun primes Wall (1960), Sun and Sun (1992), Silverman (1988), and Ribenboim and Walsh
(1999); for the progressions Graves and Murty (2013) and Silverman (1988); and for the
squarefree numbers in short intervals Granville (1998). They are not ports of a formal proof.
The heads say where a route leaves the books: what is proved for the squares of the gaps is
their sum without the weight 1/p of Selberg's theorem; the constant of Cramer's theorem is
proved as a limit A, which is the number 2 + gamma - log(4 pi) if all the zeros are simple,
which is not known; Schmidt's theorem is proved from the first moments of
(psi(x) - x) / (x sqrt x), without Landau's theorem on Dirichlet integrals; Nicolas's inequality
is obtained for all large x only, without explicit constants; and the details of the proof for
the squarefree numbers in short intervals (the product of k consecutive numbers, the count in
blocks) are those of its file and are not said to be Granville's.

The classical number theory
under the proofs is in HOL Light's library, in `Elliptic/` and `Modular/`, and in the files
of `FLT/`, which come from the proof of
[Fermat's Last Theorem in HOL Light](https://github.com/hol-light-family/Fermat).
The formalization was produced in December 2026 with Claude (Anthropic) through Claude Code,
as a multi-agent project directed by its initiator.

**Size.** The last rows of the table above have the files and the lines of the repository
and the number of the files that are cut down to what the theorems that the check files
print depend on (each says so in a notice at its head); `doc/LAYOUT.md` has the directories
and the groups of files. The consequences of the abc conjecture were added later and need
lemmas that had been taken out of two files of `ABC/`: `Extras/abc_app_restored.ml` has them
again. In the same way `Extras/abc_app_restored_belyi.ml` has four theorems that had been taken
out of three more files of `ABC/`, and the six files `Extras/tate_restored_*.ml` have 349
definitions, theorems and tactics that had been taken out of eleven files of `Elliptic/`.
One file of the proof of the theorem for number fields is longer than it was:
`RH/erh_tate_polar.ml` has three theorems more, on the growth of the continuation of the
Dedekind zeta function, which the prime ideal theorem needs; the theorems that it had keep
their statements, and its notice says what was added.

## Independent re-checking

`holtrace/` re-checks forty-six of the loads with [HOLTrace](https://holtrace.cr.yp.to/) (D. J.
Bernstein): `RH/check.ml`, `ABC/check.ml`, `H10/check.ml`, `H10/check_undecidability.ml`,
`Extras/check_fermat.ml`, `Extras/check_catalan.ml`, `Extras/check_abc_consequences.ml`,
`Extras/check_mazur.ml`, `Extras/check_von_koch.ml`, `Extras/check_rh_forms.ml`,
`Extras/check_abc_consequences_belyi.ml`, `Extras/check_szpiro.ml`, `Extras/check_lindelof.ml`,
`Extras/check_mertens.ml`, `Extras/check_prime_gaps.ml`, `Extras/check_primes_in_progressions.ml`,
`Extras/check_least_nonresidue.ml`, `Extras/check_miller.ml`, `Extras/check_prime_ideal.ml`,
`Extras/check_lindelof_lfunctions.ml`, `Extras/check_quadratic_field_primes.ml`,
`Extras/check_consecutive_fourfull.ml`, `Extras/check_kummer_fields.ml`, `Extras/check_artin.ml`,
`Extras/check_prime_ideals_short.ml`, `Extras/check_least_primitive_root.ml`,
`Extras/check_zero_counting.ml`, `Extras/check_franel_landau.ml`,
`Extras/check_lfunction_zeros.ml`, `Extras/check_landau_gronwall.ml`, `Extras/check_riesz.ml`,
`Extras/check_squarefree.ml`, `Extras/check_littlewood.ml`, `Extras/check_abc_powers.ml`,
`Extras/check_littlewood_critical.ml`, `Extras/check_zero_gaps.ml`, `Extras/check_cramer.ml`,
`Extras/check_hasse.ml`, `Extras/check_piltz.ml`, `Extras/check_landau.ml`,
`Extras/check_explicit_formula.ml`, `Extras/check_mason_stothers.ml`,
`Extras/check_littlewood_lfunctions.ml`, `Extras/check_selberg.ml`,
`Extras/check_li_criterion.ml` and `Extras/check_nicolas.ml`,
that is 319 of the 322 theorems that `check.ml` prints and the three of
the link to logic. For each load one session of HOL Light loads the proof while a tracer
records the inferences of the kernel, cut into segments: in all 2,694 segments, 147.8 GB,
4,896,723,754 inferences, 91 h 49 min of tracing (OCaml 5.4.0). HOLTrace's C checker, which is
independent of HOL Light, verified every segment; one fresh session of HOL Light with its
kernel unchanged replayed the segments of each run through that kernel and restored the
theorems without hypotheses, with the three axioms only and with the statements of the traced
load (compared by digests that reach down through every definition); a link check without HOL
Light joined the segments. Method, results and the commands to repeat it:
`holtrace/README.md`.

**Not re-checked:** `Beal/check.ml`, that is `BEAL_CONJECTURE`, `BEAL_FERMAT` and
`BEAL_SPECTRAL_INEQUALITY`. These three have the check of HOL Light's kernel in the ordinary
load and no check by HOLTrace: the trace of the finite searches of that proof would be 1.3 to
2 TB. Fermat's Last Theorem is re-checked, through its direct proof (`BEAL_FERMAT_DIRECT`).

## What is in the repository

- `Tensor/`: the common foundation of the proofs of the Riemann hypothesis, of abc and of
  Beal's conjecture: arithmetic tensor geometry (layouts of tensors, prices, the places of
  number fields, the product formula for tensors).
- `RH/`: the Riemann hypothesis, the extended Riemann hypothesis for number fields and the
  forms of the generalized Riemann hypothesis. The top files are `RH/riemann_hypothesis.ml`,
  `RH/extended_riemann_hypothesis.ml` and six files `RH/grh_*.ml`.
- `ABC/`: the abc conjecture, and the consequences of it that the proof in `H10/` uses. The top
  file is `ABC/abc_conjecture.ml`.
- `Beal/`: Beal's conjecture, with Fermat's Last Theorem as a corollary. The top file is
  `Beal/beal_conjecture.ml`.
- `Extras/`: further results proved on the same machinery: Fermat's Last Theorem without the
  searches, Catalan's conjecture, that no two consecutive numbers are both 4-full, twenty
  consequences of the abc conjecture (without bounds), that Mazur's conjecture on the topology of
  rational points is false, von Koch's theorem (the prime number theorem with the error term of
  the Riemann hypothesis) with Mertens's theorems, two classical forms of the Riemann hypothesis,
  Roth's theorem and Mordell's conjecture for hyperelliptic curves from the abc conjecture
  (without bounds), Szpiro's conjecture for elliptic curves over Q from the abc conjecture
  (without a bound), with Tate's algorithm and the conductor, and three more consequences of the
  Riemann hypothesis: the Lindelof hypothesis, the bounds for the Mertens function and for the
  Liouville function with the series of the Moebius function, and Cramer's theorem on the gaps
  between primes, and three consequences of the generalized Riemann hypothesis for Dirichlet
  L-functions, uniform in the modulus: primes in arithmetic progressions with the error term of
  the hypothesis, the least quadratic non-residue (Ankeny's theorem), and Miller's primality test,
  and three more consequences of the extended and the generalized Riemann hypothesis: the prime
  ideal theorem with the error term of the hypothesis, uniform in the field, Dirichlet L-functions
  to the right of the critical line, and the least prime with a given quadratic character, with
  the least prime that splits and the least that is inert in a quadratic field, and three more on
  the extended Riemann hypothesis: the theorem of Frobenius with the same error term, prime ideals
  of degree one in short intervals, and Artin's conjecture on primitive roots for every base
  (after Hooley), with the Kummer fields Q(zeta_k, a^(1/k)) and their degrees, which stand on HOL
  Light's library alone, and two more: the least primitive root of a prime, a consequence of the
  generalized Riemann hypothesis for Dirichlet L-functions, and the Riemann-von Mangoldt formula
  for the number of the zeros of the zeta function, and three more on the Riemann hypothesis: the
  determinant of Redheffer's matrix, which is the Mertens function, Mertens's third theorem with
  Euler's constant, and the theorem of Franel and Landau on the Farey fractions, and one more on
  the generalized Riemann hypothesis for Dirichlet L-functions: the count of the zeros of the
  L-function of a primitive character, the Riemann-von Mangoldt formula for Dirichlet L-functions,
  and two theorems that need no hypothesis and stand on HOL Light's library alone, with Mertens's
  third theorem, on which they rest: the theorems of Landau and of Gronwall on the extreme orders
  of Euler's function and of the sum of the divisors, and five more: on the Riemann hypothesis the
  series of Riesz and of Hardy and Littlewood, the count of the squarefree numbers with the
  exponent 2/5, and the zeros of zeta in short intervals with the n-th zero; on the Riemann
  hypothesis and its generalized form Littlewood's bounds on the line 1, with the sums of a
  character; and on the abc conjecture the powerful values of polynomials, with the conjecture of
  Schinzel and Tijdeman, and the prime factors of 2^n - 1; and with the count of the zeros of
  Dirichlet L-functions their zeros in short intervals; and on the Riemann hypothesis Littlewood's
  theorems of 1924: his bounds near the critical line, with the Mertens function, and the zeros
  counted with his remainder, with their gaps; and on the Riemann hypothesis the order of zeta in
  the critical strip with its moments, the primes in short intervals, the numbers of Maslanka,
  Cramer's mean value theorem and the divisor problem of Piltz, with Dirichlet's theorem on the
  number of the divisors, which needs no hypothesis; and Hasse's densities, with the count and the
  error term of the extended Riemann hypothesis and with the degrees of the Kummer fields of prime
  power index; and on the Riemann hypothesis Landau's formula, the explicit formula of von
  Mangoldt with a sharp cut, Selberg's theorem on primes in almost all short intervals, and the
  partial fractions and Hadamard's product for Riemann's function xi, with Li's criterion in the
  direction from the hypothesis; on its generalized form Littlewood's bounds and counts for
  Dirichlet L-functions; on the abc conjecture Granville's theorem on the squarefree values of
  polynomials; and, without a hypothesis and from HOL Light's library alone, the theorem of Mason
  and Stothers with Fermat's last theorem for polynomials; and on the Riemann hypothesis the gaps
  between primes after Selberg, the limit in Cramer's mean value theorem with Schmidt's theorem,
  and Nicolas's inequality for the products of the first primes; on the abc conjecture the
  squarefree numbers in short intervals; and, from HOL Light's library alone, the derivative of
  the zeta function at 0. The top files are `Extras/beal_fermat_direct.ml`,
  `Extras/catalan_conjecture.ml`, `Extras/abc_consequences.ml`, `Extras/mazur_conjecture.ml`,
  `Extras/von_koch.ml`, `Extras/riemann_hypothesis_forms.ml`, `Extras/abc_consequences_belyi.ml`,
  `Extras/abc_app_szpiro.ml`, `Extras/lindelof_hypothesis.ml`, `Extras/mobius_series.ml`,
  `Extras/prime_gaps.ml`, `Extras/least_prime_in_progression.ml`, `Extras/least_nonresidue.ml`,
  `Extras/miller_test.ml`, `Extras/consecutive_fourfull.ml`, `Extras/least_prime_ideal.ml`,
  `Extras/mobius_character_sums.ml`, `Extras/quadratic_field_primes.ml`,
  `Extras/mertens_theorems.ml`, `Extras/liouville_function.ml`, `Extras/kummer_discriminant.ml`,
  `Extras/artin_primitive_roots.ml`, `Extras/prime_ideals_short.ml`, `Extras/frobenius_erh.ml`,
  `Extras/least_primitive_root.ml`, `Extras/zero_counting.ml`, `Extras/kummer_degree.ml`,
  `Extras/artin_conjecture.ml`, `Extras/redheffer_matrix.ml`, `Extras/mertens_constant.ml`,
  `Extras/franel_landau.ml`, `Extras/lfunction_zero_counting.ml`, `Extras/mertens_third.ml`,
  `Extras/landau_gronwall.ml`, `Extras/riesz_criterion.ml`, `Extras/squarefree_count.ml`,
  `Extras/zero_ordinates.ml`, `Extras/littlewood_lfunctions.ml`, `Extras/character_sums.ml`,
  `Extras/abc_app_powerful_values.ml`, `Extras/abc_app_mersenne.ml`,
  `Extras/lfunction_zero_ordinates.ml`, `Extras/littlewood_critical_line.ml`,
  `Extras/mertens_littlewood.ml`, `Extras/zero_counting_littlewood.ml`, `Extras/zero_gaps.ml`,
  `Extras/zeta_strip_order.ml`, `Extras/primes_short_intervals.ml`, `Extras/baez_duarte.ml`,
  `Extras/cramer_mean_value.ml`, `Extras/kummer_prime_power.ml`, `Extras/hasse_density.ml`,
  `Extras/piltz_divisor_problem.ml`, `Extras/dirichlet_divisor_problem.ml`,
  `Extras/landau_formula.ml`, `Extras/explicit_formula.ml`, `Extras/mason_stothers.ml`,
  `Extras/littlewood_critical_lfunctions.ml`, `Extras/lfunction_zero_gaps.ml`,
  `Extras/selberg_mean_square.ml`, `Extras/primes_almost_all_intervals.ml`,
  `Extras/li_criterion.ml`, `Extras/xi_hadamard_product.ml`,
  `Extras/zeta_zeros_inverse_squares.ml`, `Extras/abc_app_squarefree_values.ml`,
  `Extras/prime_gaps_squares.ml`, `Extras/zeta_at_zero.ml`, `Extras/cramer_mean_limit.ml`,
  `Extras/schmidt_oscillation.ml`, `Extras/nicolas_criterion.ml` and
  `Extras/abc_app_squarefree_gaps.ml`.
- `H10/`: the integers are a Diophantine subset of the rationals. The top file is
  `H10/hilbert_tenth_over_q.ml`; `H10/undecidability.ml` is the top file of the optional link
  to logic.
- `Congruent/`: the criterion for congruent numbers that the proof in `H10/` uses.
- `FLT/`: number theory from the proof of Fermat's Last Theorem in HOL Light (adeles and
  ideles, Hecke characters, class field theory, Witt vectors and more), cut down to what the
  proofs here use.
- `Elliptic/`: elliptic curves, Diophantine sets, Hilbert's tenth problem over the integers and
  the theory under the criterion for congruent numbers, cut down in the same way.
- `Modular/`: modular forms and theta functions, cut down in the same way.
- `ANT/`: algebraic number theory that HOL Light's `ANT/` does not have (the field of algebraic
  numbers, local fields and local reciprocity, quadratic fields and the genera of quadratic
  forms, Picard groups, discrete subgroups), at the paths that the files would have in HOL
  Light, cut down in the same way.
- `Algebra/`: the cohomology of Galois groups and the theorem of Tate and Nakayama: two files
  beside HOL Light's `Algebra/`, cut down in the same way.
- `Library/`: matrices over a commutative ring, the modular group and a count of the zeros of
  polynomials: files beside HOL Light's `Library/`, cut down in the same way.
- `Multivariate/`: sums of Gaussians, the characters of finite cyclic groups, Euler factors and
  matrices indexed by sets: files beside HOL Light's `Multivariate/`, cut down in the same way.
- `Sieve/`: Dirichlet L-functions on the whole plane, the theorem of Green and Tao in a residue
  class and a lemma on logarithmic derivatives: files beside HOL Light's `Sieve/`.
- `Baker/`: the theorem of Schneider and Lang and its use for elliptic functions of the third
  kind: files beside HOL Light's `Baker/`.
- `make.ml` loads the proofs; `check.ml` loads them and prints the theorems, their
  hypotheses and the axioms; `init.ml` does the same while HOL Light starts; `RH/check.ml`,
  `ABC/check.ml`, `H10/check.ml`, `Beal/check.ml`, `Extras/check_fermat.ml`,
  `Extras/check_catalan.ml`, `Extras/check_abc_consequences.ml`, `Extras/check_mazur.ml`,
  `Extras/check_von_koch.ml`, `Extras/check_rh_forms.ml`,
  `Extras/check_abc_consequences_belyi.ml`, `Extras/check_szpiro.ml`, `Extras/check_lindelof.ml`,
  `Extras/check_mertens.ml`, `Extras/check_prime_gaps.ml`, `Extras/check_primes_in_progressions.ml`,
  `Extras/check_least_nonresidue.ml`, `Extras/check_miller.ml`, `Extras/check_prime_ideal.ml`,
  `Extras/check_lindelof_lfunctions.ml`, `Extras/check_quadratic_field_primes.ml`,
  `Extras/check_consecutive_fourfull.ml`, `Extras/check_kummer_fields.ml`, `Extras/check_artin.ml`,
  `Extras/check_prime_ideals_short.ml`, `Extras/check_least_primitive_root.ml`,
  `Extras/check_zero_counting.ml`, `Extras/check_franel_landau.ml`,
  `Extras/check_lfunction_zeros.ml`, `Extras/check_landau_gronwall.ml`, `Extras/check_riesz.ml`,
  `Extras/check_squarefree.ml`, `Extras/check_littlewood.ml`, `Extras/check_abc_powers.ml`,
  `Extras/check_littlewood_critical.ml`, `Extras/check_zero_gaps.ml`, `Extras/check_cramer.ml`,
  `Extras/check_hasse.ml`, `Extras/check_piltz.ml`, `Extras/check_landau.ml`,
  `Extras/check_explicit_formula.ml`, `Extras/check_mason_stothers.ml`,
  `Extras/check_littlewood_lfunctions.ml`, `Extras/check_selberg.ml`,
  `Extras/check_li_criterion.ml` and `Extras/check_nicolas.ml` load one proof each, and
  `H10/check_undecidability.ml` the optional link to logic.
- `doc/`: `ROUTES.md` and the six route documents; `LAYOUT.md`, the directories and the
  groups of files; `timing.tsv` and `timing_sessions.tsv`, the times of the loads.
- `holtrace/`: the scripts that re-check forty-six of the loads with HOLTrace, and the results of
  our runs; see `holtrace/README.md`.

## Licence

The licence is that of HOL Light: see `LICENSE`.
