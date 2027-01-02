# The route documents: what is proved, and how the proofs stand on one another

Six documents follow the large proofs of this repository from their final
statements down to their inputs. Each says, step by step, where the proof in
HOL Light follows the papers, where the Lean proof from which it was ported
(doc/ROUTE_H10.md: the literature alone), and where it goes its own way. This
file says what is proved, how the proofs stand on one another, where the
sizes of the loads are, where each document is, and how the documents were
checked.

## 1. What is proved

Each theorem has no hypothesis; each load ends with the three axioms of HOL
Light. (`check.ml` prints the theorems of the first forty-eight items with
the number of their hypotheses, and the axioms.)

- The Riemann hypothesis. `RH_MAIN_RIEMANN_HYPOTHESIS`
  (`RH/riemann_hypothesis.ml`): every zero of the Riemann zeta function with
  0 < Re s < 1 has Re s = 1/2. `RH_MAIN_RIEMANN_ZETA_ZEROS`, derived from it
  in the same file, is the form for all zeros: every zero other than -2, -4,
  ... has Re s = 1/2.
- The extended Riemann hypothesis. `ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE`
  (`RH/extended_riemann_hypothesis.ml`): for every number field k the
  function (s - 1) zeta_k(s) has an entire continuation whose zeros in that
  strip lie on the line. `ERH_MAIN_RIEMANN_HYPOTHESIS` is the case of Q, a
  second proof of the Riemann hypothesis.
- Forms of the generalized Riemann hypothesis, derived from that theorem.
  `ERH_GRH_DIRICHLET_L_CRITICAL_LINE` (`RH/grh_main.ml`): the zeros in the
  strip of the L-function of every Dirichlet character lie on the line.
  That file and the five other top files `RH/grh_*.ml` have the forms for
  all zeros of the zeta function, of primitive L-functions and of Dedekind
  zeta functions, for the Hecke characters of Q, and for abelian extensions.
- The abc conjecture. `ABC_ABC` (`ABC/abc_conjecture.ml`): for every e > 0
  only finitely many triples of pairwise coprime positive integers
  a + b = c have rad(abc)^(1+e) < c. Two variants are in the same file; the
  constant of `ABC_ABC_VARIANTS_LT_CONSTANT_MUL` has no value.
- Hilbert's tenth problem over Q. `H10Q_INTEGERS_DIOPHANTINE`
  (`H10/hilbert_tenth_over_q.ml`): Z is a Diophantine subset of Q. The
  rational points of the construction come from a criterion for congruent
  numbers, `TYZ7_GENUS_CRITERION` (`Congruent/comparison.ml`). An optional
  file, `H10/undecidability.ml`, which `check.ml` does not load, derives
  with Hilbert's tenth problem over Z `H10Q_NOT_DELTA1`: the set of the
  codes of the integer polynomials that have a rational zero is not
  Delta-1 (`H10/check_undecidability.ml` loads that file and prints it).
  Unlike the proofs of the Riemann hypothesis and its extensions, of abc
  and of Beal's conjecture, this one is not a port of a formal proof: it
  was formalized from the literature, above all from two papers of
  Bhargava and Burungale (doc/ROUTE_H10.md says in its head and in its
  section 3 what comes from which source).
- Beal's conjecture. `BEAL_CONJECTURE` (`Beal/beal_conjecture.ml`): if
  a^x + b^y = c^z with positive a, b, c and x, y, z >= 3, a prime divides
  a, b and c. Its corollary `BEAL_FERMAT` is Fermat's Last Theorem.
- Fermat's Last Theorem without the searches. `BEAL_FERMAT_DIRECT`
  (`Extras/beal_fermat_direct.ml`): the statement of `BEAL_FERMAT`, from one
  height bound of the proof of Beal's conjecture and elementary number
  theory, with none of the finite searches of that proof. The idea of
  such a proof is D. J. Bernstein's (doc/ROUTE_BEAL.md, section 3).
- Catalan's conjecture. `CATALAN_CONJECTURE`
  (`Extras/catalan_conjecture.ml`): if x^m = y^n + 1 with y >= 1 and
  m, n >= 2, then x = 3, y = 2, m = 2 and n = 3, so that 8 and 9 are the
  only consecutive perfect powers (the theorem of Mihailescu).
  `CATALAN_CONJECTURE_INT` is the form over the integers. The proof takes
  one height bound of the proof of Beal's conjecture and classical number
  theory, most of it in the library of HOL Light, with none of the finite
  searches of that proof; the head of the file has its route.
- No two consecutive 4-full numbers. `CONSECUTIVE_FOURFULL`
  (`Extras/consecutive_fourfull.ml`): if n >= 1 and every prime that divides
  n divides it at least four times, then some prime divides n + 1 and its
  fourth power does not. `CONSECUTIVE_FOURFULL_BEAL` is the same with
  `beal_full`. The proof takes one bound of the proof of Beal's conjecture
  (n + 1 < 2^63) and none of its searches, and a search over 43,057 numbers
  whose every step is checked in the logic. The question whether three
  pairwise coprime 4-full numbers can add up is not settled.
- Consequences of the abc conjecture. Twenty classical ones, each from the
  theorem `ABC_RATIONAL_REDUCTION` (`Extras/abc_consequences.ml` loads their
  thirteen files), among them `ABC_APP_PILLAI` (for every k > 0 the equation
  x^m = y^n + k has finitely many solutions with x, y, m, n >= 2),
  `ABC_APP_FERMAT_CATALAN` (x^p + y^q = z^r has finitely many solutions with
  coprime x, y >= 2, positive exponents and 1/p + 1/q + 1/r < 1) and
  `ABC_APP_NON_WIEFERICH` (to every base a >= 2 infinitely many primes p with
  a^(p-1) not 1 modulo p^2). Eight came later: `ABC_APP_NAGELL_LJUNGGREN` (the
  equation (x^n - 1) / (x - 1) = y^q has finitely many solutions with x,
  y >= 2, n >= 3 and q >= 2), `ABC_APP_CONSECUTIVE_FULL` and
  `ABC_APP_CONSECUTIVE_THREEFULL` (if 1/k + 1/l < 1, finitely many n have n
  k-full and n + 1 l-full; finitely many n have n and n + 1 both 3-full),
  `ABC_APP_COCHRANE_DRESSLER` (two numbers a < b with the same prime factors
  differ by at least C a^(1/2 - e)), `ABC_APP_NON_WIEFERICH_COUNT`
  (Silverman's count: at least c log x primes p <= x with a^(p-1) not 1 modulo
  p^2, and no more than that is proved; `ABC_APP_NON_WIEFERICH` is its
  corollary now), and `ABC_APP_POWERFUL_POWER_MINUS_ONE`,
  `ABC_APP_POWERFUL_MERSENNE` and `ABC_APP_POWERFUL_FIBONACCI` (finitely many
  powerful numbers x^n - 1 with x >= 2 and n >= 3, finitely many powerful
  a^n - 1 for each a >= 2, finitely many powerful Fibonacci numbers).
  Three more came after them: `ABC_APP_NON_WALL_SUN_SUN_COUNT` and
  `ABC_APP_NON_WALL_SUN_SUN` (`Extras/abc_app_wall_sun_sun.ml`: at least
  c log x primes p <= x are not Wall-Sun-Sun primes, that is, p^2 does not
  divide F(p - 1) F(p + 1) for the Fibonacci numbers F(n); so there are
  infinitely many such primes) and `ABC_APP_NON_WIEFERICH_PROGRESSION`
  (`Extras/abc_app_wieferich_progressions.ml`: for a >= 2 and k >= 1 at least
  c log x primes p <= x with p = 1 modulo k have a^(p-1) not 1 modulo p^2).
  Their proofs are Silverman's argument, whose steps
  `Extras/abc_app_silverman.ml` states in a general form now
  (`ABC_APP_SILVERMAN_EXACT_PART`, `ABC_APP_SILVERMAN_COUNT`; lemmas here).
  None has a bound or a list of solutions: the proof of abc is not effective.
  The head of the file lists the twenty with their sources in the literature.
- Mazur's conjecture on the topology of rational points is false.
  `MAZUR_CONJECTURE_FALSE` (`Extras/mazur_conjecture.ml`): there are n and
  a polynomial in n variables with integer coefficients such that the
  closure in R^n of the set of its rational zeros has infinitely many
  connected components. A corollary of `H10Q_INTEGERS_POLYNOMIAL`, in the
  general topology of HOL Light; nothing is proved on the irreducibility
  of the set of zeros (the head of the file says what is not formalized).
- Von Koch's theorem, the prime number theorem with the error term of the
  Riemann hypothesis. `VON_KOCH_PSI` (`Extras/von_koch_contour.ml`, below the
  top file `Extras/von_koch.ml`): there is a constant C such that psi(x)
  differs from x by at most C sqrt(x) log(x)^2 for all real x >= 2, where
  psi(x) is the sum of von Mangoldt's function over the natural numbers up to
  x. `VON_KOCH_THETA` is the same for theta(x), `VON_KOCH_PI` the estimate
  for pi(x) against the integral of 1 / log t from 2 to x, with
  C sqrt(x) log(x), and `RH_PSI_ERROR_POWER` the form with x^(1/2 + e) for
  every e > 0. The statements give no value for C. The Riemann hypothesis is
  cited as the theorem `RH_MAIN_RIEMANN_HYPOTHESIS`, in one lemma; the rest
  is Perron's formula, the residue theorem on a rectangle and function theory
  on a disc (the heads of the four files have the route).
  `RH_MERTENS_RECIP`, `RH_MERTENS_PRODUCT` and `RH_MERTENS_FIRST`
  (`Extras/mertens_theorems.ml`) are Mertens's theorems with the error
  terms of the hypothesis: the sum of 1/p over the primes p <= x is
  log log x + M + O(log(x) / sqrt(x)), the product of 1 - 1/p times log x
  is c + O(log(x) / sqrt(x)), and the sum of log(p)/p is
  log x + E + O(log(x)^2 / sqrt(x)); the statements say that such
  constants M, c > 0 and E exist and do not name them. From `VON_KOCH_THETA`
  by partial summation.
  `RH_MERTENS_THIRD` and `RH_MERTENS_SECOND` (`Extras/mertens_constant.ml`)
  are the theorems on the product and on the sum of 1/p with their constants
  named: the product of 1 - 1/p times log x is
  exp(-gamma) + O(log(x) / sqrt(x)), with Euler's constant gamma
  (`euler_mascheroni` of HOL Light), and the sum of 1/p is
  log log x + gamma + B + O(log(x) / sqrt(x)), where B is the limit of the
  sums of log(1 - 1/p) + 1/p over the primes p <= n. `MERTENS_THIRD`
  (`Extras/mertens_third.ml`): the product over the primes p <= n, times
  log n, tends to exp(-gamma). This is the third theorem of Mertens; it is
  proved without the hypothesis, from HOL Light's library alone, by Abel's
  limit theorem against the harmonic series. Each of the two error terms is
  equivalent to the Riemann hypothesis; that direction is not proved.
- Two classical forms of the Riemann hypothesis. `RH_XI_ZEROS`
  (`Extras/riemann_hypothesis_forms.ml`): every zero of Riemann's function xi
  has Re s = 1/2 (`RH_XI_REAL_ROOTS`: the roots t of xi(1/2 + t i) = 0 are
  real). `RH_ALTERNATING_SERIES`: if 0 < Re s < 1 and the series
  1 - 1/2^s + 1/3^s - ... has the sum 0, then Re s = 1/2. They are
  restatements of `RH_MAIN_RIEMANN_HYPOTHESIS` that can be checked against a
  textbook without the definition of the zeta function on the whole plane;
  `RH_XI_EQ_0` and `RH_ALTERNATING_SERIES_ZETA`, proved without the
  hypothesis, show that they say no less.
- The theorems of Landau and of Gronwall. `LANDAU_TOTIENT`
  (`Extras/landau_gronwall.ml`): the lower limit of phi(n) log log n / n is
  exp(-gamma), for Euler's function phi and Euler's constant gamma.
  `GRONWALL_SIGMA`: the upper limit of sigma(n) / (n log log n) is exp(gamma),
  for the sum of the divisors sigma. Each statement has two clauses, which say
  what the limit is without the notion of a lower or an upper limit: from some
  N on the quotient is at least exp(-gamma) - e, and beyond every N it is
  somewhere at most exp(-gamma) + e; and the same for sigma, with the
  inequalities multiplied out. These are Theorems 328 and 323 of Hardy and
  Wright (Landau, 1903; Gronwall, 1913). They need no hypothesis and use none,
  and they are proved from HOL Light's library alone: the load reads
  `Extras/mertens_third.ml`, for Mertens's third theorem along a sequence that
  tends to infinity (`MERTENS_THIRD_ALONG`), and no other file of this
  repository. They are the theorems behind the criteria of Nicolas (1983) and
  of Robin (1984) for the Riemann hypothesis. Nicolas's inequality for all
  large products of the first primes is the next item; for every product, and
  for Robin's inequality, explicit constants are needed in every error term,
  and those are not proved here.
- Nicolas's inequality. `NICOLAS_INEQUALITY` and `NICOLAS_PRIMORIAL`
  (`Extras/nicolas_criterion.ml`): for all large x, exp(gamma) log theta(x) is
  less than the product of the 1 / (1 - 1/p) over the primes p <= x, where
  theta(x) is the sum of log p over these primes; and for all large n,
  N / phi(N) > exp(gamma) log log N for the product N of the primes up to n.
  This is the inequality of the criterion of Nicolas (1983), which is an
  equivalence with the Riemann hypothesis. The direction from the hypothesis
  is proved, and for all large x and n only: no bound for "large" is given,
  and the small ones are not covered. The converse and Robin's inequality are
  not proved. From the Riemann hypothesis, through `EXPLICIT_FORMULA_CUT`,
  `VON_KOCH_THETA`, `RH_MERTENS_SECOND` and the sum of the 1 / |rho|^2 over
  the zeros (`ZIS_PARTIAL_SUMS_BOUND`, a lemma of
  `Extras/zeta_zeros_inverse_squares.ml`): 4 (2 + gamma - log(4 pi)) < 2.
- Roth's theorem, and Mordell's conjecture for hyperelliptic curves:
  consequences of the abc conjecture by way of Belyi maps
  (`Extras/abc_consequences_belyi.ml` loads their three files).
  `ABC_APP_ROTH`: for a real irrational root x of a nonzero polynomial with
  integer coefficients and every e > 0 there is c > 0 such that x and p/q
  differ by at least c / q^(2+e) for all integers p and q > 0.
  `ABC_APP_HYPERELLIPTIC_FALTINGS`: y^2 = f(x) has finitely many rational
  solutions if f has rational coefficients, degree at least 5 and no multiple
  root. `ABC_APP_LANGEVIN` is the bound for the radical of the values of a
  polynomial, and `ABC_APP_BELYI_P1` Belyi's theorem on the projective line
  over Q, which does not need abc. No constant has a value and no point is
  listed: the proof of abc is not effective. The classical proofs of Roth's
  theorem and of the theorem of Faltings are not formalized here: the first
  is proved in full, the second for these curves only, both from abc.
- Szpiro's conjecture. `ABC_APP_SZPIRO` (`Extras/abc_app_szpiro.ml`): for
  every e > 0 there is C such that the minimal discriminant of every elliptic
  curve over Q is at most C N^(6+e) in absolute value, N the conductor of the
  curve. `ABC_APP_SZPIRO_SEMISTABLE` is the case of the semistable curves.
  From abc, by the argument of Oesterle; C has no value. The minimal
  discriminant and the conductor are definitions of
  `Extras/tate_algorithm.ml`: the exponent of the conductor is Ogg's formula
  by definition, with the Kodaira type that Tate's algorithm finds, and the
  theorem of Ogg and Saito, by which it is the exponent of the Artin
  conductor, is not formalized. `Extras/check_szpiro.ml` prints 16
  definitions under the two statements.
- Powerful values of polynomials, and the prime factors of 2^n - 1.
  `ABC_APP_POWERFUL_VALUES` (`Extras/abc_app_powerful_values.ml`): a
  polynomial f with integer coefficients, of degree at least 3 and without
  multiple root, has only finitely many integers x at which |f(x)| is powerful
  and not 0. `ABC_APP_SCHINZEL_TIJDEMAN_SIMPLE`: for such f only finitely many
  integers x have integers y and z other than 0 with y^2 z^3 = f(x).
  `ABC_APP_POWERFUL_VALUES_GENERAL` and `ABC_APP_SCHINZEL_TIJDEMAN`: the same
  two conclusions for every polynomial f with rational coefficients that has
  at least three simple roots, complex numbers z with f(z) = 0 and f'(z) not
  0; the other roots may have any multiplicity. The last is the conjecture of
  Schinzel and Tijdeman (1976) as they state it; Walsh (1999) derived it from
  abc. The proof here takes the factor G of f whose roots are the simple roots
  of f, which has rational coefficients and no multiple root, and applies the
  first theorem to a multiple of G with integer coefficients: where |f(x)| is
  powerful and not 0, the value of that multiple is so. That three simple
  roots cannot be lowered to two (x^2 - 2, x^2 + 1) is a remark of the head
  and is not proved. `ABC_APP_MERSENNE_PRIME_FACTOR`
  (`Extras/abc_app_mersenne.ml`): for every e > 0 and all large n the number
  2^n - 1 has a prime factor of at least n^(2 - e). Murty and Wong (2002)
  derived such a bound from abc for a^n - b^n; the proof here is not taken
  from their paper: it sorts the prime factors by the order of 2 and uses the
  bound for the number of the divisors of HOL Light's library
  (`DIVISOR_BOUND`, `Sieve/waring_major.ml`). All five from the theorem
  `ABC_RATIONAL_REDUCTION`; nothing comes with a bound, as the proof of abc is
  not effective.
  `ABC_APP_SQUAREFREE_VALUES` and `ABC_APP_SQUAREFREE_VALUES_INFINITE`
  (`Extras/abc_app_squarefree_values.ml`), which the same check file prints:
  for a polynomial f with integer coefficients and without multiple root the
  proportion of the n <= N for which f(n) is squarefree tends to the limit c
  of the products over the primes p <= z of 1 - w(p) / p^2, where w(p) is the
  number of the residues r modulo p^2 with p^2 dividing f(r); c > 0 if and
  only if no square of a prime divides all the values, and then f takes
  infinitely many squarefree values. A theorem of Granville (1998), from abc;
  there it is stated for f(n) / B' with a fixed divisor B', here for f(n)
  itself. No rate is proved. The two steps are printed:
  `SQUAREFREE_VALUES_SMALL_PRIMES`, the same for the n at which no p^2 with a
  prime p <= n^(3/4) divides f(n), a sieve whose proof cites no theorem that
  depends on abc (its file reads the proof of abc, for the algebra of
  polynomials of the earlier files); and `ABC_APP_SQUAREFREE_LARGE_SQUARES`,
  the step that uses abc: the n at which a square q^2 with q^4 > n^3 divides
  f(n) have the density 0, for rational coefficients and every q. Without abc,
  and from HOL Light's library alone: `SQUAREFREE_VALUES_QUADRATIC`
  (`Extras/squarefree_values_sieve.ml`, on `Extras/prime_square_sieve.ml`),
  the first statement for the degrees up to 2. For the degrees up to 3 the
  theorem is known without abc (Estermann, 1931; Ricci, 1933; Erdos, 1953;
  Hooley, 1967); of that only the degrees up to 2 are proved here.
  `ABC_APP_SQUAREFREE_SHORT_INTERVAL` (`Extras/abc_app_squarefree_gaps.ml`),
  which the same check file prints: for every e > 0 and all large x there is a
  squarefree number n with x < n <= x + x^e. From abc, through the bound of
  Langevin for the product of k consecutive numbers
  (`ABC_APP_SQUARE_FACTORS_CONSECUTIVE`, a lemma here). For e > 1/2 the
  statement follows without any conjecture from the count of the squarefree
  numbers, and for e > 2/5 from the count under the Riemann hypothesis; these
  deductions are not made. What abc adds is the small exponents.
- The theorem of Mason and Stothers, and Fermat for polynomials.
  `MASON_STOTHERS` (`Extras/mason_stothers.ml`): if A + B = C for polynomials
  with complex coefficients of the degrees l, m and n, not all three constant,
  and A and B have no common zero, then each of l, m and n is less than the
  number of the distinct zeros of A B C. `POLYNOMIAL_FERMAT`: for k >= 3 there
  are no such polynomials X, Y and Z with X^k + Y^k = Z^k. This is the abc
  conjecture for polynomials, which is a theorem (Stothers, 1981; Mason, 1984;
  the proof after Snyder, 2000). It is the classical analogue of the abc
  conjecture and not a consequence of it: no hypothesis and no theorem of this
  repository is used, and the file reads HOL Light's library alone. Over the
  complex numbers only.
- The Lindelof hypothesis. `LINDELOF_HYPOTHESIS`
  (`Extras/lindelof_hypothesis.ml`): for every e > 0 there is C such that
  zeta(1/2 + it) is at most C |t|^e in absolute value for all real t
  with |t| >= 1. `LINDELOF_HYPOTHESIS_HALFPLANE` is the same bound for
  zeta(s), uniform in Re s >= 1/2. `RH_ZETA_HALFPLANE_BOUND` and
  `RH_INV_ZETA_HALFPLANE_BOUND` (`Extras/zeta_halfplane.ml`) bound zeta(s)
  and 1/zeta(s) in the same way for Re s >= 1/2 + d, for every d > 0. They
  are consequences of the Riemann hypothesis (Littlewood), proved by the
  theorem of Borel and Caratheodory and Hadamard's three circles theorem for
  a logarithm and, on the critical line, by a monotonicity in the real part
  in the place of the convexity theorem of Phragmen and Lindelof; no
  functional equation is used. The statements give no value for C.
  `RH_ZETA_LOGDERIV_BOUND`: for every d > 0, zeta'/zeta(s) is at most
  C log(|t| + 2) in absolute value for Re s >= 1/2 + d and |t| >= 1.
- The Mertens function. `MERTENS_FUNCTION_BOUND`
  (`Extras/mertens_function.ml`): for every e > 0 there is C such that the
  sum of the Moebius function mu(n) over the n <= x is at most C x^(1/2 + e)
  in absolute value, for all real x >= 1. `MOBIUS_SERIES_HALFPLANE`
  (`Extras/mobius_series.ml`): the series of mu(n) / n^s converges to
  1/zeta(s) for Re s > 1/2 and s other than 1. `MOBIUS_SERIES_AT_1` and
  `MOBIUS_SERIES_AT_1_REAL`: the sum of mu(n) / n is 0. The first two are
  consequences of the Riemann hypothesis, each equivalent to it (Littlewood);
  the third is a theorem of von Mangoldt that needs no hypothesis, and comes
  here with the rest. The proofs are Perron's formula and Cauchy's theorem on
  a rectangle with no pole, then partial summation and analytic continuation.
  `MOBIUS_RECIPROCAL_SUM_BOUND`: the sums of mu(n) / n up to x are at most
  C x^(e - 1/2). `LIOUVILLE_FUNCTION_BOUND` (`Extras/liouville_function.ml`):
  the sum of the Liouville function over the n <= x is at most
  C x^(1/2 + e), a bound that is equivalent to the Riemann hypothesis as
  that for the Mertens function is; `LIOUVILLE_MULTIPLICATIVE_BOUND` is the
  same for every completely multiplicative f with f(p) = -1 at the primes.
  `REDHEFFER_DETERMINANT` (`Extras/redheffer_matrix.ml`): for n >= 1 the
  determinant of Redheffer's matrix, the n by n matrix with the entry 1 where
  j = 1 or i divides j and 0 elsewhere, is the sum of mu(k) over the k from 1
  to n; an identity without a hypothesis (Redheffer, 1977), written with
  `ring_det` of HOL Light over the index set 1..n.
  `REDHEFFER_DETERMINANT_BOUND`: so for every e > 0 the determinant is at most
  C n^(1/2 + e) in absolute value. That this bound implies the Riemann
  hypothesis is not proved.
- Cramer's theorem on the gaps between primes. `CRAMER_PRIME_GAP`
  (`Extras/prime_gaps.ml`): there is C such that for every real x >= 2 a
  prime p has x < p <= x + C sqrt(x) log(x). `CRAMER_CONSECUTIVE_PRIMES`:
  q - p <= C sqrt(p) log(p) for consecutive primes p < q. It is a consequence
  of the Riemann hypothesis (Cramer), and not Cramer's conjecture. The proof
  takes the explicit formula with the sum over the zeros kept, in a second
  difference (`Extras/prime_gaps_explicit.ml`), and a count of the proper
  powers of primes in a short interval. `PRIMES_BETWEEN_CUBES`: for all large
  n a prime lies between n^3 and (n + 1)^3; this is known without a
  hypothesis (Ingham) and follows here from von Koch's theorem. The
  statements give no value for C or N.
  `PRIMES_SHORT_INTERVAL_COUNT` and `NTH_PRIME_VON_KOCH`
  (`Extras/primes_short_intervals.ml`), which the same check file prints: for
  every e > 0 the number of the primes in (x, x + h] differs from h / log x by
  at most C h / log(x)^2 for x^(1/2 + e) <= h <= x, and the n-th prime p
  differs from the y with Li(y) = n by at most C sqrt(p) log(p)^2. Both follow
  from `VON_KOCH_PI`. Selberg's theorem on almost all short intervals is in the
  item of Selberg's theorem, below.
- Littlewood's bounds near the critical line, and the Mertens function.
  `LITTLEWOOD_ZETA_NEAR_LINE` (`Extras/littlewood_critical_line.ml`): there is
  C such that for |t| >= 3 and Re s >= 1/2 + 2 / log log |t| the absolute
  value of zeta(s) lies between exp(-C log |t| / log log |t|) and
  exp(C log |t| / log log |t|). `LITTLEWOOD_ZETA_LOGDERIV_NEAR_LINE`: in the
  same range zeta'/zeta(s) is at most C log |t| in absolute value.
  `LITTLEWOOD_ZETA_CRITICAL_LINE` and `LITTLEWOOD_ZETA_HALFPLANE`: the
  absolute value of zeta(s) is at most exp(C log |t| / log log |t|) on the
  critical line and in Re s >= 1/2, for |t| >= 3; they sharpen
  `LINDELOF_HYPOTHESIS` and `LINDELOF_HYPOTHESIS_HALFPLANE`.
  `MERTENS_FUNCTION_LITTLEWOOD` and `LIOUVILLE_FUNCTION_LITTLEWOOD`
  (`Extras/mertens_littlewood.ml`): the sums of the Moebius function and of
  the Liouville function over the n <= x are at most
  sqrt(x) exp(C log x / log log x) in absolute value, for real x >= 3; they
  sharpen `MERTENS_FUNCTION_BOUND` and `LIOUVILLE_FUNCTION_BOUND`. These are
  theorems of Littlewood (1924) under the Riemann hypothesis, and for M(x) the
  bound of the classical kind (Titchmarsh, chapter XIV); sharper bounds for
  M(x) are known under the hypothesis (Soundararajan, 2009) and are not
  proved. The proofs are an explicit formula for a kernel with a simple pole
  (`LWK_POLE_EXPLICIT`, `Extras/littlewood_pole_kernel.ml`), an inequality of
  the kind of A. Selberg's for the logarithmic derivative (`LWK_SELBERG`,
  `Extras/littlewood_selberg.ml`) and four general lemmas for an admissible
  function whose zeros in Re s > 0 lie on the line Re s = 1/2; all of them
  lemmas here. The exponent 2 - 2 sigma of the books inside the strip and
  values of the constants are not proved; the same bounds for Dirichlet
  L-functions are in the item of Littlewood's bounds and counts for Dirichlet
  L-functions, below.
  `ZETA_ORDER_CRITICAL_STRIP`, `ZETA_ORDER_LITTLEWOOD`, `ZETA_MOMENTS` and
  `ZETA_MOMENTS_LITTLEWOOD` (`Extras/zeta_strip_order.ml`), which the same
  check file prints: for 0 <= Re s <= 1/2 and |t| >= 1 the absolute value of
  zeta(s) is at most C |t|^(1/2 - Re s + e), for every e > 0, and for |t| >= 3
  at most |t|^(1/2 - Re s) exp(C log |t| / log log |t|); the integral
  of |zeta(1/2 + i t)|^(2k) over [0, T] is at most C T^(1 + e) for every k and
  every e > 0, and that of |zeta(1/2 + i t)|^k at most
  T exp(C log T / log log T) for T >= 3. The first is the upper half of
  mu(sigma) = 1/2 - sigma for Lindelof's function mu; that it is an equality
  is not proved. The third is the Lindelof hypothesis in the form of the mean
  values (Hardy and Littlewood, 1923); that this form gives the hypothesis
  back is not proved, and no asymptotic formula for a moment is proved.
- The divisor problems of Piltz and of Dirichlet. `PILTZ_DIVISOR_PROBLEM`
  (`Extras/piltz_divisor_problem.ml`): for every k >= 1 there is a polynomial
  P of degree k - 1 with the leading coefficient 1 / (k - 1)! such that the
  number of the k-tuples of positive integers with product at most x is
  x P(log x) + O(x^(1/2 + e)) for every e > 0. This is the divisor problem of
  Piltz with the exponent 1/2, which Hardy and Littlewood (1923) showed to be
  equivalent to the Lindelof hypothesis; here the direction from the
  hypothesis, in the form of the bound O(|t|^e) for zeta in the half-planes
  Re s >= 1/2 + d (`ZH_XI_OVER_S_BOUND`, `Extras/zeta_halfplane.ml`), a
  consequence of the Riemann hypothesis. The converse is not proved, and for
  small k better exponents are known without hypothesis (for k = 2 Voronoi's
  1/3 of 1903 and later improvements), which are not proved.
  `DIRICHLET_DIVISOR_PROBLEM` (`Extras/dirichlet_divisor_problem.ml`): the sum
  of the number of the divisors tau(n) over the n <= x is
  x log x + (2 gamma - 1) x + O(sqrt(x)), Dirichlet's theorem (1849), by the
  hyperbola method; it uses no hypothesis and reads HOL Light's library and
  `Extras/kfree_numbers.ml` alone. No values are given for the constants; the
  file of the second statement has the constant 8 in a lemma.
- Cramer's mean value theorem. `CRAMER_MEAN_VALUE`
  (`Extras/cramer_mean_value.ml`): there is C such that for every X >= 2 the
  function (psi(x) - x)^2 is integrable over [X, 2 X] and its integral is at
  most C X^2, where psi(x) is the sum of von Mangoldt's function over the
  n <= x: psi(x) - x is O(sqrt(x)) in mean square (Cramer, 1922). A
  consequence of the Riemann hypothesis, by the explicit formula of the files
  of von Koch's theorem for a smooth weight, a mean value lemma for sums over
  the zeros and the sum over the pairs of the zeros (`CM_MEAN_SQUARE`,
  `CM_ZERO_PAIRS`, `Extras/zero_pair_sums.ml`; lemmas here). No value of the
  constant C is proved.
  `CRAMER_MEAN_VALUE_LIMIT` (`Extras/cramer_mean_limit.ml`, on
  `Extras/zero_log_mean.ml`) and `SCHMIDT_PSI_OSCILLATION`
  (`Extras/schmidt_oscillation.ml`), which the same check file prints. The
  first: there is A > 0 such that the sums of the m^2 / |rho|^2 over the zeros
  rho = 1/2 + i g of zeta with |g| <= T, m being the order, tend to A, and
  1 / log X times the integral of ((psi(x) - x) / x)^2 over [1, X] tends to
  the same A: Cramer's theorem with its constant. A is 2 + gamma - log(4 pi),
  the number of `ZETA_ZEROS_INVERSE_SQUARES`, if all the zeros are simple,
  which is not known and not claimed. The second: there is c > 0 such that
  psi(x) - x >= c sqrt x for arbitrarily large x and psi(x) - x <= -c sqrt x
  for arbitrarily large x (Schmidt, 1903, in the case that the hypothesis
  holds). Both from the Riemann hypothesis, through `EXPLICIT_FORMULA_CUT`,
  `VON_KOCH_PSI` and the sum over the pairs of the zeros (`CM_ZERO_PAIRS`; the
  lemmas of `Extras/zero_log_mean.ml`). Littlewood's theorem of 1914, with the
  factor log log log x, and the changes of sign of pi(x) - li(x) are not
  proved. Selberg's theorem on the primes in almost all short intervals is the
  next item.
- Selberg's theorem on primes in almost all short intervals.
  `SELBERG_MEAN_SQUARE` (`Extras/selberg_mean_square.ml`): there is C such
  that for X >= 2 and log(X)^2 <= h <= X the integral of
  (psi(x + h) - psi(x) - h)^2 over [X, 2 X] is at most C h X log(2 X / h)^2.
  The literature has this bound for all 1 <= h <= X; here it is proved for
  h >= log(X)^2, and for smaller h only C X log(X)^4 (`SMS_MEAN_SQUARE_ALL`, a
  lemma here): the cause is the error term of the explicit formula with the
  cut. `SELBERG_PRIME_FREE_MEASURE`, `SELBERG_SHORT_INTERVAL_COUNT` and
  `SELBERG_ALMOST_ALL_INTERVALS` (`Extras/primes_almost_all_intervals.ml`):
  the x in [X, 2 X] for which (x, x + h] has no prime form a set of measure at
  most C X log(X)^2 / h, for 0 < h <= X; those for which the number of the
  primes in (x, x + h] times log x differs from h by more than e h form a set
  of measure at most C X log(X)^2 / (e^2 h), for 0 < h <= sqrt X and
  0 < e <= 1; and for every f that tends to infinity and every e > 0, for all
  large X every x in [X, 2 X] outside a set of measure at most e X has a prime
  in (x, x + f(x) log(x)^2]. The three follow from the first and lose nothing
  by its range. From the Riemann hypothesis (Selberg, 1943; see Saffari and
  Vaughan, 1977), through `EXPLICIT_FORMULA_CUT`, the mean value lemma
  `CM_MEAN_SQUARE` and two sums over the pairs of the zeros (`ZLH_LOW_PAIRS`,
  `ZLH_HIGH_PAIRS`, `Extras/zero_pairs_low_high.ml`; lemmas here).
  `SELBERG_LARGE_GAPS`, `PRIME_GAPS_SQUARE_SUM` and `LEGENDRE_ALMOST_ALL`
  (`Extras/prime_gaps_squares.ml`), which the same check file prints: with p'
  the least prime above p, the gaps p' - p >= h that begin at the primes
  p <= x add up to at most C x log(x)^2 / h; the squares of the gaps that
  begin at the primes p <= x add up to at most C x log(x)^3; and at most
  C log(N)^3 of the n <= N have no prime between n^2 and (n + 1)^2. From
  `SELBERG_PRIME_FREE_MEASURE` alone. Selberg's own theorem is for the sum of
  the (p' - p)^2 / p, which is O(log(x)^3); what is proved here is the sum
  without the weight, which is a little weaker. Legendre's conjecture is not
  proved: only that the exceptions are few.
- The series of Riesz and of Hardy and Littlewood. `RIESZ_SERIES_BOUND`
  (`Extras/riesz_criterion.ml`): for every e > 0 there is C such that for real
  x >= 1 the series of the (-1)^(k+1) x^k / ((k-1)! zeta(2k)) over k >= 1
  converges and its sum is at most C x^(1/4 + e) in absolute value.
  `HARDY_LITTLEWOOD_SERIES_BOUND`: the series of the (-x)^k / (k! zeta(2k+1))
  converges and its sum is at most C x^(e - 1/4). `RIESZ_SERIES_MOBIUS` and
  `HARDY_LITTLEWOOD_SERIES_MOBIUS` (`Extras/riesz_series.ml`): for every real
  x the first series is x times the sum of the (mu(n) / n^2) exp(-x / n^2)
  over n >= 1, and the second the sum of the (mu(n) / n) (exp(-x / n^2) - 1).
  The two bounds are consequences of the Riemann hypothesis, by summation by
  parts against the Mertens function; each is in fact equivalent to it (the
  criteria of M. Riesz, 1916, and of Hardy and Littlewood), and that direction
  is not proved. The two identities use no hypothesis and are proved from HOL
  Light's library and `Extras/kfree_numbers.ml` alone, by a change of the
  order of two summations. No value is given for C.
  `BAEZ_DUARTE_BOUND` and `BAEZ_DUARTE_MOBIUS` (`Extras/baez_duarte.ml`), which
  the same check file prints: the numbers of Maslanka, the sums c(k) of the
  (-1)^j binom(k,j) / zeta(2j + 2) over j <= k, are at most C k^(-3/4 + e) in
  absolute value for every e > 0, and c(k) is the sum of the
  (mu(n) / n^2) (1 - 1/n^2)^k over n >= 1. The bound is the direction from the
  hypothesis of the criterion of Baez-Duarte (2005); the other direction is
  not proved. The identity uses no hypothesis.
- The zeros of xi: partial fractions, Hadamard's product, Li's criterion.
  `XI_PARTIAL_FRACTIONS` (`Extras/xi_partial_fractions.ml`): for every s that
  is no zero of Riemann's function xi, the sums of the m / (s - rho) over the
  zeros rho = 1/2 + i g of zeta with |g| <= T, m being the order, tend to
  xi'(s) / xi(s) as T grows. `XI_HADAMARD_PRODUCT`
  (`Extras/xi_hadamard_product.ml`): the products of the (1 - s/rho)^m over
  the same zeros tend to 2 xi(s). `ZETA_ZEROS_INVERSE_SQUARES`
  (`Extras/zeta_zeros_inverse_squares.ml`): the sums of the m / |rho|^2 tend
  to 2 + gamma - log(4 pi). `LI_NUMBERS_ZEROS` and `LI_CRITERION`
  (`Extras/li_criterion.ml`): for n >= 1 the sums of the m (1 - (1 - 1/rho)^n)
  tend to Li's number lambda_n, 1 / (n - 1)! times the n-th derivative of
  s^(n-1) log xi(s) at 1, and lambda_n >= 0. The sums and the product are
  limits over the zeros up to a height on both sides of the real axis: the
  symmetric cut matters. The partial fractions and the product are classical
  without hypothesis for the zeros of the strip (Hadamard, 1893; von Mangoldt,
  1895); what is proved here is their form for the zeros on the critical line,
  which by the Riemann hypothesis are all the zeros. Li's criterion (Li, 1997)
  is an equivalence; here the direction from the hypothesis is proved, and the
  converse is not. Not proved either: the theorem of Bombieri and Lagarias
  (1999), the size of lambda_n, that lambda_n > 0, anything for L-functions.
  `ZETA_ZEROS_INVERSE_SUM` (`Extras/zeta_zeros_inverse_squares.ml`) and
  `LI_NUMBER_ONE` (`Extras/li_criterion.ml`), which the same check file
  prints: the sums of the m / rho over the same zeros tend to
  1 + gamma/2 - log(4 pi)/2, and that number is lambda_1. `ZETA_NO_ZERO_LOW`
  (`Extras/zeta_zeros_inverse_squares.ml`): zeta has no zero s with
  0 < Re s < 1 and |Im s| <= 6; this is only what the sum of the 1 / |rho|^2
  gives, and the height of the first zero, near 14.13, is not proved.
  `ZETA_DERIV_0` (`Extras/zeta_at_zero.ml`): zeta'(0) = -log(2 pi) / 2,
  without hypothesis and from HOL Light's library alone, as are the values of
  xi'/xi at 0 and at 1 (`XI_LOGDERIV_AT_1`, `XI_LOGDERIV_AT_0`; lemmas here).
- The squarefree numbers. `SQUAREFREE_COUNT` (`Extras/squarefree_count.ml`):
  for every e > 0 there is C such that the number of the squarefree n <= x
  differs from 6 x / pi^2 by at most C x^(2/5 + e), for real x >= 1.
  `KFREE_COUNT`: for k >= 2 the number of the k-free n <= x differs from
  x / zeta(k) by at most C x^(2/(2k+1) + e). These are consequences of the
  Riemann hypothesis, through the bound for the Mertens function (Axer, 1911,
  for the squarefree numbers); smaller exponents than 2/5 are known under the
  hypothesis and are not proved here. `SQUAREFREE_COUNT_ELEMENTARY`,
  `KFREE_COUNT_ELEMENTARY` and `SQUAREFREE_DENSITY`
  (`Extras/kfree_numbers.ml`): without a hypothesis, and from HOL Light's
  library alone, the two counts with the errors 3 sqrt(x) and 3 x^(1/k), and
  the density 6 / pi^2 of the squarefree numbers. In the statements the k-free
  numbers are written out.
- The Riemann-von Mangoldt formula. `RIEMANN_VON_MANGOLDT`
  (`Extras/zero_counting.ml`): there is C such that for every real T >= 2 the
  number N(T) of the zeros of zeta with 0 < Re s < 1 and 0 < Im s <= T, each
  counted with its order, differs from (T / 2 pi) log(T / 2 pi) - T / 2 pi by
  at most C log T. `RIEMANN_VON_MANGOLDT_LINE` is the same for the zeros
  1/2 + i t on the critical line with 0 < t <= T, which by the Riemann
  hypothesis are all the zeros of the first. Riemann stated the formula and
  von Mangoldt proved it; it has no hypothesis in the books, and the classical
  proofs need none. The proof here uses the Riemann hypothesis: it counts the
  zeros by the argument principle on a rectangle whose left side is on the
  line Re s = 9/20, to the left of all the zeros, and takes the functional
  equation and Stirling's formula for the argument of the gamma function
  (`GARG_IM_LGAMMA`, `Extras/gamma_argument.ml`) on that side. The file proves
  the count for a general function first (`RVM_COUNT_GENERAL`, a lemma: for
  two entire functions with a growth bound that a functional equation ties to
  one another, with the hypothesis that their zeros in Re s > 0 lie on the
  line); the two statements are its case of (s - 1) zeta(s). The order of a
  zero is written out with the derivatives of zeta, since it is not known
  whether the zeros are simple. The remainder is O(log T); the remainder that
  the Riemann hypothesis gives is in the item below. No value is given for C.
  `ZETA_ZEROS_UNIT_INTERVAL`, `ZETA_ZERO_GAP_BOUNDED`,
  `ZETA_ZERO_ORDINATE_EXISTS`, `ZETA_ZERO_ORDINATE_ASYMPTOTIC` and
  `ZETA_ZERO_COUNT_LIMIT` (`Extras/zero_ordinates.ml`) are corollaries of the
  second statement, for the zeros 1/2 + i t on the critical line: those with
  T < t <= T + 1 are O(log T) with their orders; there is C such that every
  interval (T, T + C] with T >= C has the ordinate of a zero; for every n >= 1
  there is exactly one n-th positive ordinate, counted with multiplicity, and
  it is (2 pi n / log n) (1 + o(1)); and N(T) / (T log T) tends to 1 / (2 pi).
  As they are stated, for the zeros on the line, they use the Riemann
  hypothesis; the classical theorems without hypothesis are about all the
  zeros of the strip. That the gaps between the ordinates tend to 0 is
  `ZETA_ZERO_GAP_LITTLEWOOD`, in the item below.
- The zeros counted with Littlewood's remainder, and their gaps.
  `RIEMANN_VON_MANGOLDT_LITTLEWOOD` (`Extras/zero_counting_littlewood.ml`):
  there is C such that for real T >= 3 the number of the zeros of zeta with
  0 < Re s < 1 and 0 < Im s <= T, each counted with its order, differs from
  (T / 2 pi) log(T / 2 pi) - T / 2 pi by at most C log T / log log T.
  `RIEMANN_VON_MANGOLDT_LITTLEWOOD_LINE` is the same for the zeros 1/2 + i t
  on the critical line. They sharpen `RIEMANN_VON_MANGOLDT` and
  `RIEMANN_VON_MANGOLDT_LINE`. In the usual notation this is
  S(T) = O(log T / log log T), a theorem of Littlewood (1924) under the
  Riemann hypothesis; S(T) does not occur in the statements. The file proves
  the count for a general function first (`RVM_COUNT_LITTLEWOOD_GENERAL`, a
  lemma). `ZETA_ZEROS_SHORT_INTERVAL`, `ZETA_ZERO_GAP_LITTLEWOOD` and
  `ZETA_ZERO_ORDER_LITTLEWOOD` (`Extras/zero_gaps.ml`) are corollaries of the
  second statement: the zeros with an ordinate in (T, T + h], with their
  orders, are (h / 2 pi) log T + O(log T / log log T) for T >= 3 and
  0 <= h <= 1; there is C >= 3 such that every interval (T, T + C / log log T]
  with T >= C has the ordinate of a zero, so that the gaps between the
  ordinates tend to 0, which sharpens `ZETA_ZERO_GAP_BOUNDED`; and the order
  of zeta at 1/2 + i t is at most C log t / log log t for t >= 3. As they are
  stated, for the zeros on the line, they use the Riemann hypothesis.
  Littlewood's theorem without hypothesis on the gaps, with log log log T, is
  not proved, and S_1(T) is not treated; the count with this remainder for
  Dirichlet L-functions is in the item of Littlewood's bounds and counts for
  Dirichlet L-functions, below. No values are given for the constants.
- Landau's formula. `LANDAU_FORMULA`, `LANDAU_FORMULA_ORDINATES` and
  `LANDAU_FORMULA_COS` (`Extras/landau_formula.ml`): for a real x > 1 there is
  C such that for T >= 2 the sum of the m x^(1/2 + i g) over the zeros
  1/2 + i g of zeta with 0 < g <= T, m being the order, differs
  from -(T / 2 pi) Lambda(x) by at most C log T, where Lambda(x) is the von
  Mangoldt function at x if x is a natural number and 0 otherwise; the same
  for the sum of the m x^(i g), with Lambda(x) / sqrt x, and for its real
  part, with cos(g log x). The constant depends on x: no uniformity in x is
  proved, and nothing for 0 < x < 1. Landau's formula needs no hypothesis for
  the zeros of the strip; what is proved here is its form for the zeros on the
  critical line, which by the Riemann hypothesis are all the zeros. The proof
  is a contour integration on a box to the right of the line Re s = 9/20
  (`Extras/landau_contour.ml`), with the functional equation in the form of
  the logarithmic derivative on its left side
  (`Extras/zeta_logderiv_reflection.ml`) and a bound for the digamma function
  off the real axis (`Extras/digamma_bound.ml`); lemmas here.
- The explicit formula with a sharp cut. `EXPLICIT_FORMULA_CUT`
  (`Extras/explicit_formula.ml`): there is C such that for x >= 2 and T >= 2
  the number psi(x) - x plus the real part of the sum of the m x^rho / rho
  over the zeros rho = 1/2 + i g of zeta with |g| <= T is at most
  C (x / T + 1) log(x T)^2 in absolute value. This is the explicit formula of
  von Mangoldt (1895) with the sum cut at the height T. The error term is the
  one that is proved: the books have a smaller second term, which is not
  proved. In the books the formula has no hypothesis and is about the zeros of
  the strip; here it is proved for the zeros on the critical line, from the
  Riemann hypothesis. Perron's formula with a sharp cut and an explicit error
  (`PERRON_SHARP_KERNEL_GE1`, `PERRON_SHARP_KERNEL_LE1`,
  `PERRON_SHARP_MANGOLDT`, `Extras/perron_sharp_kernel.ml`; lemmas here) is
  proved from HOL Light's library alone.
- The zeros of Dirichlet L-functions counted. `GRH_LFUNCTION_ZERO_COUNT`
  (`Extras/lfunction_zero_counting.ml`): there is C such that for every
  primitive character chi modulo q > 1 and every real T >= 2 the number
  N(T, chi) of the zeros of L(s, chi) with 0 < Re s < 1 and |Im s| <= T, each
  counted with its order, differs from (T / pi) log(q T / (2 pi e)) by at most
  C log(q T); one constant serves all q, chi and T.
  `GRH_LFUNCTION_ZERO_COUNT_LINE` is the same for the zeros 1/2 + i t on the
  critical line with |t| <= T, which by the generalized Riemann hypothesis are
  all the zeros of the first. The zeros on both sides of the real axis are
  counted, since those of a character that is not real need not lie
  symmetrically: the main term is twice that of the formula for zeta, with q T
  in the logarithm. This is the Riemann-von Mangoldt formula for Dirichlet
  L-functions (Davenport, chapter 16); it has no hypothesis in the books, and
  the classical proofs need none. The proof here uses GRH for Dirichlet
  L-functions (`GRH_LFUNCTION_ZERO_HALF`, `Extras/grh_character_sums.ml`): it
  is the general theorem `RVM_COUNT_GENERAL` for L(s, chi) and the L-function
  of the conjugate character, with the functional equation of a primitive
  character (`Sieve/lfun_continuation.ml`). Characters that are not primitive
  are not treated; for every character that is not principal the file has the
  upper bound C T log(q T) (`GRH_LFUNCTION_ZERO_UPPER`), which is not printed.
  The orders are written out with the derivatives, as for zeta. No value is
  given for C.
  `GRH_LFUNCTION_ZEROS_UNIT_INTERVAL` and `GRH_LFUNCTION_ZERO_GAP_BOUNDED`
  (`Extras/lfunction_zero_ordinates.ml`) are corollaries of the second
  statement, for the zeros 1/2 + i t on the critical line: those with
  T < |t| <= T + 1 are at most C log(q T) with their orders, for T >= 2; and
  for every T >= C there is one with T < |t| <= T + C; one constant C serves
  all q and chi. As they are stated, for the zeros on the line, they use the
  generalized Riemann hypothesis; the classical theorems without hypothesis
  are about all the zeros of the strip. The n-th zero of L(s, chi) is not
  treated.
- Littlewood's bounds and counts for Dirichlet L-functions.
  `GRH_LITTLEWOOD_NEAR_LINE`, `GRH_LITTLEWOOD_LOGDERIV_NEAR_LINE`,
  `GRH_LITTLEWOOD_CRITICAL_LINE` and `GRH_LITTLEWOOD_HALFPLANE`
  (`Extras/littlewood_critical_lfunctions.ml`): for a character chi modulo q
  that is not principal, with y = q (|t| + 2), the absolute value of L(s, chi)
  lies between exp(-C log y / log log y) and exp(C log y / log log y) and
  L'/L(s, chi) is at most C log y in absolute value for
  Re s >= 1/2 + 2 / log log y, and |L(s, chi)| <= exp(C log y / log log y) on
  the critical line and in the half-plane Re s >= 1/2.
  `GRH_LFUNCTION_ZERO_COUNT_LITTLEWOOD`, `GRH_LFUNCTION_ZERO_LINE_LITTLEWOOD`,
  `GRH_LFUNCTION_ZEROS_SHORT_INTERVAL`, `GRH_LFUNCTION_ZERO_GAP_LITTLEWOOD`
  and `GRH_LFUNCTION_ZERO_ORDER_LITTLEWOOD` (`Extras/lfunction_zero_gaps.ml`):
  for a primitive character modulo q > 1 the zeros with |Im z| <= T, counted
  with their orders, are
  (T / pi) log(q T / (2 pi e)) + O(log(q T) / log log(q T)), in the strip and
  on the line; those with T < |t| <= T + h are (h / pi) log(q T) up to the
  same error, for 0 <= h <= 1; for every T >= C some zero has T
  < |t| <= T + C / log log(q T); and the order of a zero at 1/2 + i t is at
  most C log y / log log y, for every character that is not principal. One
  constant serves all moduli, characters and heights. From GRH for Dirichlet
  L-functions, as cases of the general lemmas of the files of Littlewood's
  theorems for zeta: for zeta these are Littlewood's of 1924, and for L(s,
  chi) the classical extension (Montgomery and Vaughan, chapter 13). No values
  are given for the constants, and nothing is proved on S_1.
- The Farey fractions and the theorem of Franel and Landau. With the Farey
  fractions of order n as the set of the real numbers a/q with
  1 <= a <= q <= n: `FAREY_COS_SUM` (`Extras/farey_sums.ml`): the sum of
  cos(2 pi x) over the Farey fractions x of order n is the sum of mu(k) over
  the k from 1 to n. `FRANEL_FORMULA` (`Extras/franel_landau.ml`): for n >= 1,
  with m the number of the Farey fractions and d(f) the difference between a
  fraction f and its place among them divided by m, m times the sum of the
  d(f)^2 is (S - 1) / 12, where S is the sum over a, b <= n of
  M([n/a]) M([n/b]) gcd(a,b)^2 / (a b), with the Mertens function M. These two
  are identities without a hypothesis. `FRANEL_SQUARES`: for every e > 0 the
  sum of the d(f)^2 is at most C n^(e - 1). `FRANEL_LANDAU`: the sum of
  the |d(f)| is at most C n^(1/2 + e). The two bounds are consequences of the
  Riemann hypothesis (Franel and Landau, 1924), each equivalent to it; that
  direction is not proved. The proof takes the integral of a product of two
  sawtooth functions (`FRAC_PRODUCT_INTEGRAL`, `Extras/sawtooth_integral.ml`,
  a file on HOL Light's library alone) and the bound for the Mertens function.
  No values are given for the constants C.
- Primes in arithmetic progressions, with the error term of GRH.
  `GRH_PSI_PROGRESSION` (`Extras/primes_in_progressions.ml`): there is C such
  that the sum of von Mangoldt's function over the n <= x that are congruent
  to a modulo q differs from x/phi(q) by at most C sqrt(x) log(q x)^2, for
  all moduli q >= 1, all a prime to q and all real x >= 2.
  `GRH_THETA_PROGRESSION` and `GRH_PI_PROGRESSION` are the forms for theta
  and pi, `GRH_PSI_CHARACTER` (`Extras/grh_character_sums.ml`) the estimate
  for a character that is not principal, and `GRH_LEAST_PRIME_PROGRESSION`
  (`Extras/least_prime_in_progression.ml`) the bound C (phi(q) log q)^2 for
  the least prime that is congruent to a modulo q. One constant serves all
  moduli; at q = 1 the first three are von Koch's theorem. They are
  consequences of GRH for Dirichlet L-functions
  (`ERH_GRH_DIRICHLET_L_CRITICAL_LINE`), proved by the proof of von Koch's
  theorem for an entire function with a growth bound and by the orthogonality
  of the characters. The statements give no value for C.
- The least quadratic non-residue. `ANKENY_LEAST_NONRESIDUE`
  (`Extras/least_nonresidue.ml`): there is C such that every odd prime p has
  a quadratic non-residue n <= C log(p)^2 (Ankeny).
  `GRH_LEAST_CHARACTER_NONRESIDUE`: every Dirichlet character modulo q that
  is not principal has a value other than 0 and 1 at some n <= C log(q)^2.
  From GRH for Dirichlet L-functions, by the same general theorem with the
  weight 1 - n/x. No value is given for C.
- Miller's primality test. `MILLER_PRIMALITY_TEST` (`Extras/miller_test.ml`):
  there is C such that an odd n > 1 is prime if and only if it passes the
  strong pseudoprime test to every base a with 1 < a < n and a <= C log(n)^2
  (Miller). The statement gives no value for C: it says that such a constant
  exists, and Bach's explicit bound for the bases is not proved.
  `MILLER_PRIMALITY_TEST_PSEUDOPRIME` is the same in HOL Light's
  `miller_rabin_pseudoprime`, `SOLOVAY_STRASSEN_PRIMALITY_TEST` the test of
  Solovay and Strassen with the same bases, and `BACH_UNIT_GENERATORS` the
  theorem behind both: every proper subgroup of the units modulo q misses a
  number up to C log(q)^2 that is prime to q. From the least non-residue of a
  character, by algebra.
- The least primitive root of a prime. `LEAST_PRIMITIVE_ROOT_OMEGA`
  (`Extras/least_primitive_root.ml`): there is C such that every prime p has a
  prime primitive root g <= C (omega(p - 1) + 1)^6 log(p)^2, where
  omega(p - 1) is the number of the primes that divide p - 1.
  `LEAST_PRIME_PRIMITIVE_ROOT`: a prime primitive root g <= C log(p)^8.
  `LEAST_PRIMITIVE_ROOT`: a primitive root g < p with the same bound. From GRH
  for Dirichlet L-functions (`ERH_GRH_DIRICHLET_L_CRITICAL_LINE`), with the
  exponents of Wang (1959), not those of Shoup (1992). The proof takes the
  sums of von Mangoldt's function with the weight 1 - n/x over the d-th power
  residues modulo p (`PRS_POWER_RESIDUE_SUM`, `Extras/power_residue_sums.ml`),
  sifts the primes below a point z that divide p - 1 by the linear sieve of
  HOL Light's library (`JURKAT_RICHERT`, `Sieve/jurkat.ml`), and takes the
  larger ones one at a time. No value is given for C.
- The prime ideal theorem with the error term of ERH. `PRIME_IDEAL_THEOREM`
  (`Extras/prime_ideal_theorem.ml`): there is C such that for every number
  field k of degree n with the discriminant d and every real x >= 2 the
  number of the prime ideals of norm at most x differs from the integral of
  1 / log t from 2 to x by at most C sqrt(x) log(|d| x^n).
  `PRIME_IDEAL_THEOREM_PSI` and `PRIME_IDEAL_THEOREM_THETA` are the forms
  with log N P, `PRIME_IDEAL_THEOREM_FIELD` the form for one field.
  `LEAST_PRIME_IDEAL` (`Extras/least_prime_ideal.ml`): some prime ideal of
  degree one has a norm of at most C (log |d| + n)^2. `SPLIT_PRIMES_COUNT`
  and `LEAST_SPLIT_PRIME`: in a field that is Galois over Q, the count of
  the primes that split completely, and such a prime up to
  C (log |d| + n)^2. One constant serves all number fields. The prime ideal
  theorem is Landau's and needs no hypothesis; the error term is that of
  ERH for the Dedekind zeta function (`ERH_GRH_DEDEKIND_ZETA_ZEROS`), in the
  uniform form of Lagarias and Odlyzko. The statements give no value for C.
  `FROBENIUS_DENSITY_ERH` (`Extras/frobenius_erh.ml`) is the theorem of
  Frobenius with the same error term: for a Galois extension of number
  fields with the group G and an element a of G, the number of the
  unramified prime ideals of the lower field of norm at most x whose
  Frobenius elements generate a conjugate of the cyclic group generated by a
  differs from (D / #G) times the integral by at most
  C sqrt(x) log(|d| x^n), where D is the number of the t in G that generate
  a conjugate of that group, and d and n are those of the upper field;
  `FROBENIUS_DENSITY_ERH_FIELD` is the form for one extension. It is on the
  cyclic subgroups up to conjugacy, not on a conjugacy class: Chebotarev's
  density theorem with this error term is not proved.
- Prime ideals of degree one in short intervals. `PRIME_IDEALS_SHORT_SMOOTH`
  (`Extras/prime_ideals_short.ml`): there is C such that for every number
  field k of degree n with the discriminant d, every function w on the line
  with two derivatives, the second continuous, that vanishes outside (0,1),
  and x >= 2, 0 < eta <= 1, the sum of w((N P - x) / (eta x)) log N P over the
  prime ideals P of prime norm with x <= N P <= x + eta x differs from eta x
  times the integral of w by at most
  C W sqrt(x) (log |d| + n (1 + log(1/eta))), where W bounds |w| and |w''|.
  `PRIME_IDEALS_SHORT_INTERVAL`: if 0 < h <= x and
  h >= c sqrt(x) (log(2 |d|) + n log(3 x/h)), at least h / (c log(2 x)) of
  these P have x < N P < x + h. `PRIMES_SPLIT_SHORT_SMOOTH` and
  `PRIMES_SPLIT_SHORT_INTERVAL` are the same for the degree [l:k] times the
  prime ideals of degree one of k that split completely in a Galois extension
  l, with d and n those of l; `SPLIT_PRIMES_SHORT_SMOOTH` and
  `SPLIT_PRIMES_SHORT_INTERVAL` for the prime numbers that split completely in
  a field that is Galois over Q. Under them is `VON_KOCH_GENERAL_SMOOTH`
  (`Extras/von_koch_smooth.ml`), von Koch's theorem for a weight on a window:
  a lemma for an entire function with a growth bound, with the hypothesis that
  its zeros in Re s > 0 lie on the line, which is not printed. The preprint on
  ERH has a statement of this kind for a conjugacy class of the Galois group
  (Corollary A.1 of its Appendix A). These theorems are on the class of the
  identity only, in forms that the head of the file compares with the
  corollary; for another conjugacy class the corollary is not proved. No
  values are given for the constants.
- Artin's conjecture on primitive roots. `ARTIN_PRIMITIVE_ROOT_HOOLEY`
  (`Extras/artin_conjecture.ml`): for every integer a other than -1 and the
  squares there are A > 0 and C such that for every real x >= 3 the number of
  the primes p <= x that have a as a primitive root differs from A times the
  integral of 1 / log t from 2 to x by at most C x log(log x) / log(x)^2.
  `ARTIN_PRIMITIVE_ROOT`: the number of these primes up to n, times
  log(n) / n, tends to A. `ARTIN_PRIMITIVE_ROOT_INFINITE`: a is a primitive
  root modulo infinitely many primes if and only if it is not -1 and not a
  square. `ARTIN_PRIMITIVE_ROOT_DENSITY` gives A: for an odd h whose prime
  divisors are the primes q for which a is a q-th power, and the squarefree
  part s of a with its sign, A is the limit of E times the products of
  1 - gcd(h,q)/(q (q - 1)) over the primes q <= N, where E = 1 unless s == 1
  (mod 4), and then E is 1 minus mu(|s|) times the product of
  gcd(h,q) / (q (q - 1) - gcd(h,q)) over the primes q that divide s.
  `ARTIN_PRIMITIVE_ROOT_CONSTANT`: A is Artin's constant, the limit of the
  products of 1 - 1/(q (q - 1)), times a positive rational number.
  `KUMMER_SPLIT_COUNT` (`Extras/kummer_split_primes.ml`): for squarefree k the
  number of the primes p <= x with p == 1 (mod k) and a^((p - 1)/k) == 1
  (mod p) differs from gcd(h,k) e / (k phi(k)) times the integral by at most
  C sqrt(x) log(|a| k x), with e = 2 if k is even, s == 1 (mod 4) and s
  divides k, and e = 1 if not, and with one constant for all a, h, s and k.
  This is the theorem of Hooley (1967), who proved Artin's conjecture under
  the Riemann hypothesis for the Dedekind zeta functions of the fields
  Q(zeta_k, a^(1/k)); that hypothesis is a theorem here
  (`ERH_GRH_DEDEKIND_ZETA_ZEROS`), so the statements have none: the hypotheses
  on h and s say what these numbers are. `ARTIN_PRIMITIVE_ROOT_2_HOOLEY`,
  `ARTIN_PRIMITIVE_ROOT_2`, `ARTIN_PRIMITIVE_ROOT_2_INFINITE`
  (`Extras/artin_primitive_roots.ml`) and `KUMMER_2_SPLIT_COUNT` are the case
  a = 2, where A is Artin's constant. No values are given for the constants C.
- The Kummer fields Q(zeta_k, a^(1/k)). For a number field K that is generated
  by a primitive k-th root of unity and a k-th root of an integer a other than
  0: `KUMMER_GALOIS` (`Extras/kummer_fields.ml`): K is Galois over Q.
  `KUMMER_2_DEGREE`: for a = 2 and k not divisible by 4 its degree is
  k phi(k). `KUMMER_SPLIT`: a prime p that does not divide k a splits
  completely in K if and only if p == 1 (mod k) and a^((p - 1)/k) == 1 (mod
  p). `KUMMER_DISCRIMINANT` (`Extras/kummer_discriminant.ml`): the
  discriminant d of K has log |d| <= n (2 log k + log |a|), with n the degree,
  and the primes that divide d divide k a. `KUMMER_2_COMPLEX`: the subfield of
  the complex numbers generated by exp(2 pi i / k) and the real k-th root of 2
  is such a field. `KUMMER_DEGREE` (`Extras/kummer_degree.ml`): for squarefree
  k, and h and s as in the item on Artin's conjecture, the degree of K times
  gcd(h,k) e is k phi(k). `KUMMER_POWER_DEGREE`: a general theorem of Kummer
  theory, the degree of the extension by a root as the order of the root
  modulo the base field. These are the facts on the fields in Hooley's proof.
  They are proved from HOL Light's library alone: the load reads no other file
  of this repository.
  `KUMMER_ODD_PRIME_POWER_DEGREE`, `KUMMER_ODD_PRIME_POWER_DEGREE_POW`,
  `KUMMER_2_POWER_DEGREE` and `KUMMER_4_POWER_DEGREE`
  (`Extras/kummer_prime_power.ml`), which the same check file prints: the
  degrees for k = q^j a power of a prime: k phi(k) for q odd and a not a q-th
  power, k phi(k) / q for the base a^q, and for q = 2 the degrees 2, 8 and
  2^(2j-2) for the base 2 and 1, 4 and 2^(2j-3) for the base 4 (j = 1, j = 2,
  j >= 3). They use no hypothesis; the degree for every index and every base
  is not proved.
- Hasse's densities. `HASSE_TWO_POWER_PLUS_ONE` (`Extras/hasse_density.ml`):
  the number of the primes p <= x that divide some number 2^n + 1 differs from
  (17/24) times the integral of 1 / log t from 2 to x by at most
  C sqrt(x) log(x)^2. `HASSE_ORDER_DIVISIBLE`: for an odd prime q and an
  integer a that is not a q-th power the number of the primes p <= x, not
  dividing a, for which q divides the order of a modulo p differs from
  q / (q^2 - 1) times the integral by at most C sqrt(x) log(x)^2, with C
  depending on q and a. `HASSE_DENSITY_TWO` and `HASSE_DENSITY_ODD`: the
  proportions of these primes among the primes up to N tend to 17/24 and to
  q / (q^2 - 1). Hasse's densities (1965, 1966) themselves need no hypothesis;
  what is proved here is the count with the error term of the extended Riemann
  hypothesis, which is a theorem here, and the densities from it; the proof
  without hypothesis is not here. The hypothesis enters through
  `KUMMER_SPLIT_COUNT_FIELD` (`Extras/kummer_split_primes.ml`), the count of
  the primes that split completely in a Kummer field in terms of its degree, a
  lemma here; the elementary part is `Extras/hasse_orders.ml`, and the passage
  to the density `ARTIN_DENSITY_LIMIT_GENERAL`
  (`Extras/artin_primitive_roots.ml`).
- Dirichlet L-functions to the right of the critical line.
  `GRH_LFUNCTION_HALFPLANE_BOUND` (`Extras/lindelof_lfunctions.ml`): for a
  character chi modulo q that is not principal, L(s, chi) and 1/L(s, chi)
  are at most C (q (|t| + 2))^e in absolute value for Re s >= 1/2 + d.
  `GRH_LINDELOF_HALFPLANE` and `GRH_LINDELOF`: the same bound for L(s, chi)
  in Re s >= 1/2 and on the critical line, the Lindelof hypothesis in the
  modulus and in the height. `GRH_LFUNCTION_LOGDERIV_BOUND`: L'/L(s, chi) is
  at most C log(q (|t| + 2)) for Re s >= 1/2 + d.
  `GRH_LFUNCTION_AT_1_BOUNDS` and `GRH_LFUNCTION_AT_1_LOWER`: |L(1, chi)|
  lies between 1 / (C log q) and C log q. `GRH_MOBIUS_CHARACTER_SUM` and
  `GRH_MOBIUS_CHARACTER_SERIES` (`Extras/mobius_character_sums.ml`): the
  sums of mu(n) chi(n) up to x are at most C q^e x^(1/2 + e), and the series
  of mu(n) chi(n) / n^s converges to 1/L(s, chi) for Re s > 1/2. From GRH
  for Dirichlet L-functions, by the lemmas of the Lindelof hypothesis and of
  the Mertens function in a general form. No values are given for the
  constants.
- Littlewood's bounds on the line 1, and the sums of a character.
  `LITTLEWOOD_ZETA_LINE_1` (`Extras/littlewood_line_one.ml`): there is C > 0
  such that |zeta(1 + i t)| lies between 1 / (C log log |t|) and C log log |t|
  for real t with |t| >= 3. `LITTLEWOOD_ZETA_LOGDERIV`: zeta'/zeta(s) is at
  most C log log |t| in absolute value for Re s >= 1 and |t| >= 3.
  `GRH_LITTLEWOOD_AT_1` and `GRH_LITTLEWOOD_LINE_1`
  (`Extras/littlewood_lfunctions.ml`): for a character chi modulo q that is
  not principal, |L(1, chi)| lies between 1 / (C log log q) and C log log q,
  and |L(1 + i t, chi)| between 1 / (C log log(q (|t| + 2))) and
  C log log(q (|t| + 2)) for all real t. `GRH_LITTLEWOOD_LOGDERIV`:
  L'/L(s, chi) is at most C log log(q (|t| + 2)) for Re s >= 1. From RH for
  zeta and from GRH for Dirichlet L-functions. These are bounds of Littlewood
  (1926, 1928), whose theorems have constants in front of log log
  (2 exp(gamma), and 12 exp(gamma) / pi^2 for the reciprocals): the constants
  are not proved, and no bound for a class number is derived. The proofs are
  two general theorems for an admissible function whose zeros in Re s > 0 lie
  on the line Re s = 1/2 (`LW_LOGDERIV_GENERAL`, `LW_LINE_ONE_GENERAL`; lemmas
  here), by the sums with the weight 1 - n/x (`Extras/littlewood_cesaro.ml`)
  and summation by parts twice (`Extras/littlewood_summation.ml`, on HOL
  Light's library alone). `GRH_CHARACTER_SUM_BOUND`
  (`Extras/character_sums.ml`): for every e > 0 the sums of chi(n) up to x are
  at most C q^e x^(1/2 + e), uniformly in the characters that are not
  principal of all moduli; from GRH, as `GRH_MOBIUS_CHARACTER_SUM`. A bound of
  the order of sqrt(q) log log q is known under the hypothesis; it is not
  proved here. No values are given for the constants.
- The least prime with a given quadratic character.
  `GRH_LEAST_PRIME_CHARACTER_ONE` (`Extras/least_prime_residue.ml`): there is
  C such that for every real character chi modulo q that is not principal
  some prime p <= C log(q)^2 has chi(p) = 1.
  `GRH_LEAST_PRIME_CHARACTER_NONRESIDUE`: for every character that is not
  principal some prime p <= C log(q)^2 has chi(p) other than 0 and 1.
  `LEAST_PRIME_QUADRATIC_RESIDUE` and `LEAST_PRIME_QUADRATIC_NONRESIDUE` are
  their cases for the Legendre symbol modulo an odd prime.
  `QUADRATIC_FIELD_LEAST_SPLIT_PRIME` and `QUADRATIC_FIELD_LEAST_INERT_PRIME`
  (`Extras/quadratic_field_primes.ml`): for every integer d that is not a
  square some odd prime p <= C log(4 |d|)^2 not dividing d has d as a square
  modulo p, and some has not; `QUADRATIC_FIELD_LEAST_SPLIT_PRIME_IDEAL` and
  `QUADRATIC_FIELD_LEAST_INERT_PRIME_IDEAL` say it with the prime ideals of
  a quadratic field. From GRH for Dirichlet L-functions, by the method of
  Ankeny's theorem. No value is given for C.
- The foundation, arithmetic tensor geometry. `RH_COLD_PRICE_EXISTS_PF`
  (`Tensor/rh_price_global.ml`): one cold price (a geometric tensor
  functional) on the algebraic numbers has the product formula for every
  number field. It stands below the top files and is not printed.

## 2. How the proofs stand on one another

    GRH forms                          H10
     |  ERH for a cyclotomic field      |  a height bound
     |  or for the field at hand        |
    ERH                                abc                    Beal
     |  the route of RH, and 535        |                      |
     |  of the 552 files of its proof   |                      |
    RH                                  |                      |
    the foundation: 284 files of tensors, prices and places of number fields

The foundation is the directory `Tensor/`. The directory `RH/` has the
proof of RH (552 files: the top file, 526 files `RH/rh_*.ml` and 25 files
`RH/oai_*.ml`), of ERH (the top file and 122 of the 126 files
`RH/erh_*.ml`) and of the GRH forms (the six top files `RH/grh_*.ml` and
the other four, `RH/erh_grh_*.ml`). What each proof takes from the one
below:

- RH from the foundation: the product formula `RH_COLD_PRICE_EXISTS_PF`,
  cited once, in the arithmetic bound, and layouts, views and prices.
- ERH from RH: the route and most of the files; the files `RH/erh_*.ml`
  are added, general versions of the files that depend on the field and a
  classical layer. New under it is theory of the files of `FLT/` and of
  `ANT/` and `Algebra/`, here and in HOL Light: Hecke L-functions, and
  class field theory for abelian extensions.
- The GRH forms from ERH: `ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE`.
- abc from the foundation: `RH_PRICE_HEIGHT_EXISTS_OF_HEIGHT_OBSTRUCTION` and
  `RH_ENVELOPE_THERMALIZE`, the product formula over one field at a time;
  the price on the algebraic numbers is not used.
- H10 from abc: the theorem `ABC_RATIONAL_REDUCTION`, for the height bound
  `H10_HEIGHT_BOUND` (`H10/squaring.ml`); nothing of the foundation directly,
  so H10 rests on the foundation through abc alone.
- Beal from the foundation: `RH_COLD_PRICE_EXISTS_PF`, cited once.
- Fermat without the searches from Beal: the height bound
  `BEAL_CYCLIC_RATIONAL_BOUNDS` (`Beal/beal_cyclic_rational.ml`), with the
  spectral inequality and the foundation under it; none of the files of
  the finite computations.
- Catalan from Beal: another conjunct of `BEAL_CYCLIC_RATIONAL_BOUNDS`, in
  the same way, and Euler's theorem on cubes in arithmetic progression
  (`PBEAL_AP_DESCENT`, `Beal/pbeal_progression.ml`); from Fermat without
  the searches a lemma on lists of values (`BEAL_FERMAT_DIRECT_VALUES`);
  none of the files of the finite computations.
- The consequences of abc from abc: the theorem `ABC_RATIONAL_REDUCTION`,
  cited as it is or in the forms `ABC_APP_COPRIME` (`ABC/abc_app_lib.ml`)
  and `ABC_APP_GCD` (`Extras/abc_app_restored.ml`).
- Mazur from H10: the theorem `H10Q_INTEGERS_POLYNOMIAL`, with the terms
  of polynomials of `Elliptic/h10nonstd.ml`.
- Von Koch's theorem from RH: the theorem `RH_MAIN_RIEMANN_HYPOTHESIS`, the
  residue theorem `RH_RECTANGLE_RESIDUES` (`RH/rh_rectangle.ml`) and the
  facts on the zeros of (s - 1) zeta(s) of `RH/rh_primes_zeta.ml`; nothing of
  ERH.
- The two classical forms from RH: the theorem `RH_MAIN_RIEMANN_HYPOTHESIS`;
  nothing of ERH.
- Roth's theorem and Mordell's conjecture for hyperelliptic curves from abc:
  the theorem `ABC_RATIONAL_REDUCTION` through the radical bound for binary
  forms, `ABC_APP_LANGEVIN_FORM` (`ABC/abc_app_langevin.ml`), which rests on
  Belyi's theorem for polynomials (`ABC/abc_app_belyi.ml`); these are files
  that H10 uses as well. Of the twenty consequences only the lemmas of
  `Extras/abc_app_restored.ml`.
- Szpiro's conjecture from abc: the theorem `ABC_RATIONAL_REDUCTION` in the
  form `ABC_APP_GCD` (`Extras/abc_app_restored.ml`). For the curves it takes
  47 files of `Elliptic/` that H10 uses as well; Tate's algorithm, the
  minimal models and the conductor are in `Extras/`.
- The Lindelof hypothesis, the Mertens function and Cramer's theorem from RH,
  through files of von Koch's theorem: the lemma `VK_XI_ZERO_HALF`
  (`Extras/von_koch_zeta.ml`), which cites `RH_MAIN_RIEMANN_HYPOTHESIS`, and
  the function theory of `Extras/von_koch_disc.ml`. The Mertens function and
  Cramer's theorem take also lemmas of `Extras/von_koch_contour.ml` in a
  general form (Perron's formula for the Dirichlet series of a sequence,
  `VK_RIGHT_EDGE_SERIES`; the explicit formula with the zeros kept,
  `VK_EXPLICIT_ZEROS`), and Cramer's theorem takes `VON_KOCH_THETA`. Nothing
  of ERH.
- The Riemann-von Mangoldt formula from RH, through files of von Koch's
  theorem and of the Lindelof hypothesis: the lemma `VK_XI_ZERO_HALF`, the
  residue theorem `VK_LD_RESIDUES` (`Extras/von_koch_contour.ml`), the local
  formula for the logarithmic derivative (`Extras/von_koch_zeta.ml`) and the
  logarithm `LH_LOG` (`Extras/lindelof_hypothesis.ml`); the second statement
  cites `RH_MAIN_RIEMANN_HYPOTHESIS` through its lemma `RVM_ZETA_LINE_SUM`.
  `Extras/gamma_argument.ml` stands on HOL Light's library alone. Nothing of
  ERH.
- The zeros of Dirichlet L-functions from the GRH forms:
  `GRH_LFUNCTION_ZERO_HALF` (`Extras/grh_character_sums.ml`), which cites
  `ERH_GRH_DIRICHLET_L_ZEROS` (`RH/grh_lfun.ml`), and
  `GCS_LFUNCTION_HYPOTHESES` of the same file, which gives the hypotheses of
  the general theorem `RVM_COUNT_GENERAL` (`Extras/zero_counting.ml`) for an
  L-function; from the files of von Koch's theorem the count of the zeros of
  an admissible function up to a height (`VK_LD_ZEROS_FINITE`,
  `VK_LD_ZERO_COUNT`, `Extras/von_koch_contour.ml`), for the finiteness of the
  sets and for the upper bound. The file names neither `VK_XI_ZERO_HALF` nor
  `RH_MAIN_RIEMANN_HYPOTHESIS`; its load contains that of the Riemann-von
  Mangoldt formula, and so the proof of RH.
- The determinant of Redheffer's matrix and the theorem of Franel and Landau
  from RH, through the bound for the Mertens function in the form
  `MERTENS_FUNCTION_BOUND_NUM` (`Extras/mertens_function.ml`), which
  `Extras/redheffer_matrix.ml`, `Extras/farey_sums.ml` and
  `Extras/franel_landau.ml` cite once each, for a bound; the identities cite
  nothing that depends on the hypothesis, and `Extras/sawtooth_integral.ml`
  loads HOL Light's library alone. The constants of Mertens's theorems from
  `RH_MERTENS_PRODUCT` and `RH_MERTENS_RECIP`, each cited once, and from
  Mertens's third theorem (`MERTENS_THIRD`, `MERTENS_THIRD_LOG` and the lemma
  `RMT_LOG_SERIES`, `Extras/mertens_third.ml`), which stands on HOL Light's
  library alone. Nothing of ERH.
- Mertens's third theorem and the theorems of Landau and of Gronwall from HOL
  Light's library alone: `Extras/mertens_third.ml` loads no file of this
  repository, and `Extras/landau_gronwall.ml` loads that file and no other,
  for `MERTENS_THIRD_ALONG` and three lemmas (`MERTENS_INV_LOG_ALONG`,
  `MERTENS_PRODUCT_EXP`, `MERTENS_FINITE_PRIMES_LE`). Nothing of RH, of ERH or
  of the foundation: no hypothesis is used. `Extras/mertens_theorems.ml` takes
  two lemmas from `Extras/mertens_third.ml` (`RMT_LOG_SERIES`,
  `RMT_LOG_SQRT`).
- The series of Riesz and of Hardy and Littlewood and the squarefree numbers
  from RH, through the bound for the Mertens function:
  `MERTENS_FUNCTION_BOUND_NUM` (`Extras/mertens_function.ml`), which
  `Extras/riesz_criterion.ml` and `Extras/squarefree_count.ml` cite, the
  second also `MERTENS_FUNCTION_BOUND`, and the first the sum of the mu(n) / n
  (`MOBIUS_SERIES_AT_1_REAL`, `Extras/mobius_series.ml`).
  `Extras/kfree_numbers.ml` loads HOL Light's library alone, and
  `Extras/riesz_series.ml` loads that file and HOL Light's library alone: the
  two identities for the series and the three statements on the squarefree
  numbers without the hypothesis stand on none of the proofs. Nothing of ERH.
- The zeros of zeta in short intervals and the n-th zero from the Riemann-von
  Mangoldt formula: `RIEMANN_VON_MANGOLDT_LINE` and the lemmas
  `RVM_ZEROS_FINITE`, `RVM_MAIN_TERM_STEP` and `RVM_ABSORB`
  (`Extras/zero_counting.ml`), and for the finiteness of the sets
  `VK_XI_ZERO_HALF`. Nothing of ERH.
- Littlewood's bounds from RH and from the GRH forms: for zeta the lemma
  `VK_XI_ZERO_HALF`, and for the L-functions `GRH_LFUNCTION_ZERO_HALF` in
  `GCS_LFUNCTION_HYPOTHESES` (`Extras/grh_character_sums.ml`), each as the
  hypothesis on the zeros of the two general theorems of
  `Extras/littlewood_line_one.ml`; the theorem for a kernel
  `VON_KOCH_GENERAL_KERNEL` (`Extras/von_koch_cesaro.ml`), Perron's formula
  `VK_PERRON` (`Extras/von_koch_contour.ml`) and the logarithm `LH_LOG`
  (`Extras/lindelof_hypothesis.ml`). `Extras/littlewood_summation.ml` loads
  HOL Light's library alone. The sums of a character from the GRH forms,
  through `GRH_LFUNCTION_HALFPLANE_BOUND` (`Extras/lindelof_lfunctions.ml`)
  and the general theorem `MF_PARTIAL_SUMS_HALFPLANE`
  (`Extras/mertens_function.ml`).
- The powerful values of polynomials and the prime factors of 2^n - 1 from
  abc: the theorem `ABC_RATIONAL_REDUCTION`, the first through
  `ABC_APP_LANGEVIN` (`Extras/abc_app_restored_belyi.ml`), as Roth's theorem,
  the second in the form `ABC_APP_COPRIME` (`ABC/abc_app_lib.ml`), with
  `DIVISOR_BOUND` of HOL Light's `Sieve/waring_major.ml`. Their loads have 521
  of the 527 files of the load of `ABC/abc_conjecture.ml`: not that top file
  and five files below it. The 521 are the files of the load of
  `ABC/abc_rational_deduction.ml`, the file of that theorem.
- The zeros of Dirichlet L-functions in short intervals from the Riemann-von
  Mangoldt formula for Dirichlet L-functions: `GRH_LFUNCTION_ZERO_COUNT_LINE`
  and the lemmas `LZC_ZEROS_FINITE` and `LZC_MAIN_TERM`
  (`Extras/lfunction_zero_counting.ml`), with two lemmas of real analysis from
  `Extras/zero_ordinates.ml` (`ZETA_ZERO_MAIN_TERM_STEP`,
  `ZETA_ZERO_GAP_LOG_BOUNDS`) and two from `Extras/zero_counting.ml`
  (`RVM_MAIN_TERM_STEP`, `RVM_ABSORB`). The conjecture of Schinzel and
  Tijdeman for at least three simple roots from the theorem for the
  polynomials without multiple root, `ABC_APP_POWERFUL_VALUES`, and so from
  abc through `ABC_APP_LANGEVIN`; the step is algebra of polynomials with
  rational coefficients (`ABC/abc_app_belyi_lib.ml`,
  `ABC/abc_polar_linear_reduction.ml`).
- Littlewood's bounds near the critical line, the Mertens function with his
  bound, the zeros counted with his remainder and their gaps from RH: the
  lemma `VK_XI_ZERO_HALF` as the hypothesis on the zeros of the general lemmas
  of `Extras/littlewood_critical_line.ml` and, through `RVM_ZETA_HYPOTHESES`
  (`Extras/zero_counting.ml`), of the general theorem
  `RVM_COUNT_LITTLEWOOD_GENERAL`; the statement for the zeros on the line
  cites `RVM_ZETA_LINE_SUM`. Under them the residue theorem `VK_LD_RESIDUES`
  and the bound of the left side `VK_LD_LEFT_DECAY` of the files of von Koch's
  theorem, which serve as they stand, and the local formula `VK_LOCAL`;
  `LH_LD_BOUND`, `LH_LOG` and `LH_MONOTONE` (`Extras/lindelof_hypothesis.ml`);
  lemmas of `Extras/littlewood_line_one.ml` and of
  `Extras/littlewood_cesaro.ml`; for the Mertens function the general theorem
  `MF_PARTIAL_SUMS_HALFPLANE` (`Extras/mertens_function.ml`) and
  `LVF_SUM_MERTENS` (`Extras/liouville_function.ml`); for the count the lemmas
  of `Extras/zero_counting.ml`, `RVM_COUNT_SIDES`, `RVM_LEFT_SEGMENT` and
  `RVM_COUNT_GENERAL` among them; for the gaps
  `RIEMANN_VON_MANGOLDT_LITTLEWOOD_LINE` and four lemmas of
  `Extras/zero_ordinates.ml`. Nothing of ERH.
- The theorems of the items on the order of zeta in the critical strip, the
  primes in short intervals, the numbers of Maslanka, Cramer's mean value
  theorem and the divisor problem of Piltz from RH: the first through the four
  bounds for zeta in Re s >= 1/2 (`LINDELOF_HYPOTHESIS`,
  `LINDELOF_HYPOTHESIS_HALFPLANE`, `LITTLEWOOD_ZETA_CRITICAL_LINE`,
  `LITTLEWOOD_ZETA_HALFPLANE`) and the functional equation
  (`RVM_ZETA_HYPOTHESES`, `Extras/zero_counting.ml`; `GARG_LGAMMA_STIRLING`,
  `Extras/gamma_argument.ml`); the second through `VON_KOCH_PI`; the third
  through `RZ_MOBIUS_DECAY` (`Extras/riesz_criterion.ml`); the fourth through
  the lemma `VK_XI_ZERO_HALF`, cited in three lemmas of
  `Extras/zero_pair_sums.ml` (`CM_ZEROS_ORDINATES` among them), with
  `VK_EXPLICIT_ZEROS`, `VK_LD_ZERO_RING` and `VK_LD_RING_SUM` of the files of
  von Koch's theorem, which serve as they stand; the fifth through
  `ZH_XI_OVER_S_BOUND` (`Extras/zeta_halfplane.ml`) and the general theorem
  `MF_PARTIAL_SUMS_HALFPLANE` (`Extras/mertens_function.ml`). Dirichlet's
  theorem on the divisors, the identity for the numbers of Maslanka, the
  degrees of the Kummer fields of prime power index and
  `Extras/hasse_orders.ml` stand on HOL Light's library and on files of
  `Extras/` that read the library alone. The counts with the error term under
  Hasse's densities from ERH, through `SPLIT_PRIMES_COUNT` in
  `KUMMER_SPLIT_COUNT_FIELD`. The eight further consequences of abc through
  `ABC_APP_COPRIME` (`ABC/abc_app_lib.ml`) and `ABC_APP_HALL_ABC`
  (`Extras/abc_app_hall.ml`).
- The theorems of the items on Landau's formula, the explicit formula with a
  sharp cut, Selberg's theorem and the zeros of xi from RH: the first two
  through the lemma `VK_XI_ZERO_HALF`, cited in `Extras/landau_formula.ml`,
  `Extras/zeta_logderiv_reflection.ml` and `Extras/explicit_formula.ml`, with
  `LH_LD_BOUND` (`Extras/lindelof_hypothesis.ml`), the residue theorem
  `VK_LD_RESIDUES` of the files of von Koch's theorem and
  `CM_ZERO_SUM_ORDINATES` (`Extras/zero_pair_sums.ml`); the third through
  `EXPLICIT_FORMULA_CUT` and through `VK_XI_ZERO_HALF` in
  `Extras/zero_pairs_low_high.ml`, with lemmas of the two files of Cramer's
  mean value theorem, four of which have other statements than in the state
  before (`CM_MEAN_SQUARE`, `CM_RING_WEIGHT`, `CM_SEGMENT_SQUARE`,
  `CM_MOVING_AVERAGE`; no check file prints them); the fourth through
  `RH_XI_ZEROS` (`Extras/riemann_hypothesis_forms.ml`), cited in
  `Extras/xi_local_formula.ml` and `Extras/xi_hadamard_product.ml`.
  Littlewood's theorems for Dirichlet L-functions from the GRH forms, through
  `GRH_LFUNCTION_ZERO_HALF` in `GCS_LFUNCTION_HYPOTHESES`
  (`Extras/grh_character_sums.ml`) and in the lemmas of
  `Extras/lfunction_zero_counting.ml`, and through the general lemmas of the
  files of Littlewood's theorems for zeta. The squarefree values of
  polynomials from abc through `ABC_APP_LANGEVIN`, cited in
  `ABC_APP_SQUAREFREE_PAIR_BOUND`. The theorem of Mason and Stothers, Perron's
  formula with a sharp cut, the values of the digamma function and the two
  files of the sieve by the squares of the primes stand on HOL Light's library
  alone, and the bound for the digamma function on that library and
  `Extras/gamma_argument.ml`.
- The theorems of the items on Cramer's mean value theorem with its constant
  and Schmidt's theorem, on the gaps between primes, on the values of xi and
  zeta and on Nicolas's inequality from RH: the first two through
  `EXPLICIT_FORMULA_CUT`, `VON_KOCH_PSI` and the sum over the pairs of the
  zeros `CM_ZERO_PAIRS`, with the lemmas of `Extras/zero_log_mean.ml`; the
  gaps through `SELBERG_PRIME_FREE_MEASURE` alone; the sum of the 1/rho
  through `XI_PARTIAL_FRACTIONS`, and the statement on the zeros up to the
  height 6 through it and through `RH_XI_ZEROS`; Nicolas's inequality through
  `EXPLICIT_FORMULA_CUT`, `VON_KOCH_THETA`, `RH_MERTENS_SECOND` and
  `ZIS_PARTIAL_SUMS_BOUND`. The value of zeta'(0) and the values of xi'/xi at
  0 and at 1 stand on HOL Light's library alone (`Extras/zeta_at_zero.ml`, on
  `Extras/digamma_values.ml` and `Extras/von_koch_disc.ml`). Two lemmas of the
  state before are in that file now: `XI_LOGDERIV_AT_1`, which was a lemma of
  `Extras/zeta_zeros_inverse_squares.ml` under another name, and
  `XI_DERIV_REFLECT`, which was in `Extras/xi_partial_fractions.ml`; no check
  file prints them. The primes that are not Wall-Sun-Sun primes and the
  non-Wieferich primes in arithmetic progressions from abc through the general
  steps of Silverman's count (`ABC_APP_SILVERMAN_EXACT_PART`, in which
  `ABC_APP_COPRIME` is cited now, and `ABC_APP_SILVERMAN_COUNT`) and through
  `ABC_APP_POWERFUL_LUCAS_RADICAL`, in which `ABC_APP_HALL_ABC` is cited now;
  the squarefree numbers in short intervals from abc through
  `ABC_APP_LANGEVIN`, cited in `ABC_APP_SQUARE_FACTORS_CONSECUTIVE`.
- Primes in arithmetic progressions, the least non-residue and Miller's test
  from the GRH forms and from RH: `ERH_GRH_DIRICHLET_L_ZEROS`
  (`RH/grh_lfun.ml`), cited once, for the characters that are not principal;
  for the principal character von Koch's theorem, with
  `RH_MAIN_RIEMANN_HYPOTHESIS` under it. From the files of von Koch's theorem
  they take the general theorems `VON_KOCH_GENERAL`
  (`Extras/von_koch_contour.ml`) and `VON_KOCH_GENERAL_CESARO`
  (`Extras/von_koch_cesaro.ml`): lemmas for an entire function with a growth
  bound, with the hypothesis that its zeros in Re s > 0 lie on the line.
  Miller's test takes the theorem on the least non-residue.
- The least primitive root from the GRH forms and from RH, as the least prime
  in a progression: through `GCS_CESARO_CHARACTERS`
  (`Extras/grh_character_sums.ml`), the sums with the weight 1 - n/x against a
  finite set of characters, which puts together `GRH_CESARO_CHARACTER` for the
  characters that are not principal and `GCS_CESARO_PRINCIPAL` for the
  principal one. The linear sieve is that of HOL Light's library
  (`Sieve/linear.ml`, `Sieve/jurkat.ml`, `Sieve/dde.ml`).
- The prime ideal theorem from ERH: `ERH_GRH_DEDEKIND_ZETA_ZEROS`
  (`RH/grh_strong_erh.ml`), cited once, and the functional equation of
  Tate's thesis with the growth of its entire factor, which
  `RH/erh_tate_polar.ml` states for it (`ERH_TATE_POLAR_TRIVIAL_DATA_GROWTH`).
  From the files of von Koch's theorem it takes the sharp general theorems
  `VON_KOCH_GENERAL_SHARP` (`Extras/von_koch_contour.ml`) and
  `VON_KOCH_GENERAL_CESARO_SHARP` (`Extras/von_koch_cesaro.ml`), lemmas with
  the hypothesis on the zeros, and no statement on the zeta function.
- The theorem of Frobenius and the prime ideals in short intervals from ERH,
  through the prime ideal theorem. The first takes `PRIME_IDEAL_THEOREM` for
  the fixed fields of the cyclic subgroups. The second takes the function of
  that proof for the Dedekind zeta function (`PIT_HYPOTHESES`) and
  `VON_KOCH_GENERAL_SMOOTH` (`Extras/von_koch_smooth.ml`), a lemma with the
  hypothesis on the zeros, which stands on `VON_KOCH_GENERAL_KERNEL`
  (`Extras/von_koch_cesaro.ml`). Both take lemmas on the prime ideals that are
  ramified in a Galois extension from `Extras/ramified_primes.ml`.
- Artin's conjecture from ERH, through the prime ideal theorem:
  `SPLIT_PRIMES_COUNT` (`Extras/least_prime_ideal.ml`), cited once, in
  `KUMMER_SPLIT_COUNT_FIELD`, the count for a general Kummer field, of which
  `KUMMER_SPLIT_COUNT` is the case of squarefree k; and `VON_KOCH_PI` for
  the density. The Kummer fields
  with their degrees (`Extras/kummer_fields.ml`,
  `Extras/kummer_discriminant.ml`, `Extras/kummer_degree.ml`), the part of
  Hooley's sieve that needs no number field (`Extras/hooley_sieve.ml`) and the
  arithmetic of the density (`Extras/artin_density.ml`) stand on HOL Light's
  library alone: these five files load no file of the proofs.
- The L-functions to the right of the critical line and the least prime
  with a given quadratic character from the GRH forms, as the primes in
  arithmetic progressions: the first through the general lemmas of
  `Extras/zeta_halfplane.ml`, `Extras/lindelof_hypothesis.ml`,
  `Extras/mertens_function.ml` and `Extras/mobius_series.ml`, the second
  through the theorem on the least non-residue of a character and the sums
  with the weight 1 - n/x. Mertens's theorems take `VON_KOCH_THETA`, the
  bound for the Liouville function `MERTENS_FUNCTION_BOUND`. The statement
  on the 4-full numbers stands on the proof of Beal's conjecture, through
  one lemma (`BEAL_CYCLIC_FIBER_ON_PRIM_SUM`), and takes a lemma and a
  tactic of the proof of Catalan's conjecture.

The proofs of abc and of Beal's conjecture do not rest on the Riemann
hypothesis, and that of Beal's conjecture does not rest on abc: the load of
`ABC/abc_conjecture.ml` has no file of `RH/`, that of
`Beal/beal_conjecture.ml` none of `RH/` or `ABC/`.

## 3. Sizes and times

The lines, the top-level phrases, the seconds and the memory of the loads
are made by each build of the repository and are not repeated here:
`README.md` has the table of the loads; `doc/timing_sessions.tsv` has each
load, and each stage of the load of the RH family; `doc/timing.tsv` has the
seconds of every file in each load; `doc/LAYOUT.md` has the files and lines
of the directories and of the groups of files.

What explains the structure are the files of each load: the top file and
all that it loads, by the loading lines, from this repository and from the
library of HOL Light (its core, which is loaded before, is not counted).

    load                                           files   here  HOL Light
    RH      RH/riemann_hypothesis.ml                 956    828        128
    ERH     RH/extended_riemann_hypothesis.ml      1,345  1,177        168
    GRH     the six files RH/grh_*.ml, after ERH     +14    +11         +3
    abc     ABC/abc_conjecture.ml                    655    527        128
    H10     H10/hilbert_tenth_over_q.ml            1,160    894        266
    Beal    Beal/beal_conjecture.ml                1,229  1,049        180
    FLT     Extras/beal_fermat_direct.ml           1,079    901        178
    Catalan Extras/catalan_conjecture.ml           1,135    903        232
    Conseq  Extras/abc_consequences.ml               673    543        130
    Mazur   Extras/mazur_conjecture.ml             1,161    895        266
    Koch    Extras/von_koch.ml                       964    832        132
    Forms   Extras/riemann_hypothesis_forms.ml       957    829        128
    Belyi   Extras/abc_consequences_belyi.ml         669    537        132
    Szpiro  Extras/abc_app_szpiro.ml                 779    588        191
    LH      Extras/lindelof_hypothesis.ml            962    833        129
    Mertens Extras/mobius_series.ml                  963    834        129
    Gaps    Extras/prime_gaps.ml                     966    834        132
    Progr   Extras/least_prime_in_progression.ml   1,385  1,206        179
    Nonres  Extras/least_nonresidue.ml             1,378  1,204        174
    Miller  Extras/miller_test.ml                  1,382  1,206        176
    Ideals  Extras/least_prime_ideal.ml            1,379  1,206        173
    Lfun    Extras/mobius_character_sums.ml        1,381  1,209        172
    Quad    Extras/quadratic_field_primes.ml       1,390  1,208        182
    4-full  Extras/consecutive_fourfull.ml         1,136    904        232
    MertThm Extras/mertens_theorems.ml               966    834        132
    Liouv   Extras/liouville_function.ml             963    834        129
    Kummer  Extras/kummer_discriminant.ml             94      2         92
    Artin   Extras/artin_conjecture.ml             1,403  1,214        189
    Short   Extras/prime_ideals_short.ml           1,382  1,209        173
    Frob    Extras/frobenius_erh.ml                1,385  1,208        177
    Proot   Extras/least_primitive_root.ml         1,385  1,205        180
    Zeros   Extras/zero_counting.ml                  964    835        129
    KumDeg  Extras/kummer_degree.ml                   88      2         86
    Redh    Extras/redheffer_matrix.ml               963    834        129
    MertC   Extras/mertens_constant.ml               967    835        132
    Farey   Extras/franel_landau.ml                  966    836        130
    Lzeros  Extras/lfunction_zero_counting.ml      1,380  1,208        172
    Mert3   Extras/mertens_third.ml                   49      1         48
    Gronw   Extras/landau_gronwall.ml                 55      2         53
    Riesz   Extras/riesz_criterion.ml                967    838        129
    Sqfree  Extras/squarefree_count.ml               965    836        129
    Ordin   Extras/zero_ordinates.ml                 965    836        129
    Littl   Extras/littlewood_lfunctions.ml        1,382  1,210        172
    ChSums  Extras/character_sums.ml               1,380  1,208        172
    PowVal  Extras/abc_app_powerful_values.ml        661    529        132
    Mers    Extras/abc_app_mersenne.ml               673    524        149
    LOrdin  Extras/lfunction_zero_ordinates.ml     1,382  1,210        172
    LCrit   Extras/littlewood_critical_line.ml       969    840        129
    MertLw  Extras/mertens_littlewood.ml             972    843        129
    ZerosLw Extras/zero_counting_littlewood.ml       972    843        129
    ZGaps   Extras/zero_gaps.ml                      974    845        129
    ZStrip  Extras/zeta_strip_order.ml               972    843        129
    PShort  Extras/primes_short_intervals.ml         968    836        132
    BaezD   Extras/baez_duarte.ml                    968    839        129
    CramMV  Extras/cramer_mean_value.ml              969    840        129
    KumPow  Extras/kummer_prime_power.ml              89      3         86
    Hasse   Extras/hasse_density.ml                1,404  1,215        189
    Piltz   Extras/piltz_divisor_problem.ml          986    837        149
    DirDiv  Extras/dirichlet_divisor_problem.ml       53      2         51
    Landau  Extras/landau_formula.ml                 980    851        129
    ExplF   Extras/explicit_formula.ml               979    850        129
    Mason   Extras/mason_stothers.ml                  32      1         31
    LCritL  Extras/littlewood_critical_lfunctions.ml  1,386  1,214        172
    LZGaps  Extras/lfunction_zero_gaps.ml          1,391  1,219        172
    SelMS   Extras/selberg_mean_square.ml            982    853        129
    Selberg Extras/primes_almost_all_intervals.ml    990    858        132
    LiCrit  Extras/li_criterion.ml                   974    845        129
    Hadam   Extras/xi_hadamard_product.ml            974    845        129
    ZInvSq  Extras/zeta_zeros_inverse_squares.ml     974    845        129
    SqfVal  Extras/abc_app_squarefree_values.ml      689    532        157
    GapSq   Extras/prime_gaps_squares.ml             991    859        132
    Zeta0   Extras/zeta_at_zero.ml                    44      3         41
    CramLim Extras/cramer_mean_limit.ml              988    859        129
    Schmidt Extras/schmidt_oscillation.ml            989    860        129
    Nicolas Extras/nicolas_criterion.ml              998    861        137
    SqfGap  Extras/abc_app_squarefree_gaps.ml        690    533        157

The load of ERH contains 939 of the 956 files of the load of RH and adds
406; the load of H10 contains that of abc. The line FLT is Fermat's Last
Theorem without the searches: its top file and 1,078 of the 1,229 files of
the load of Beal. The line Catalan is Catalan's conjecture: the load of
FLT, its top file, one more file of `Beal/` and 54 files of HOL Light, 51
of them of its `Baker/`. The line Conseq is the consequences of the abc
conjecture: the load of abc, one more file of `ABC/`, 15 files of
`Extras/` and 2 files of HOL Light. The line Mazur is the statement on
Mazur's conjecture: the
load of H10 and its top file. The line Koch is von Koch's theorem: the
load of RH, 4 files of `Extras/` and 4 files of HOL Light, all of its
`Sieve/`. The line Forms is the two classical forms of the Riemann
hypothesis: the load of RH and its top file. The line Belyi is Roth's
theorem and Mordell's conjecture for hyperelliptic curves: the load of
abc, 5 more files of `ABC/`, 5 files of `Extras/` and 4 files of HOL
Light; it has none of the thirteen files of the twenty consequences. The
line Szpiro is Szpiro's conjecture: the load of abc, 52 files of the
repository that the load of H10 has as well (47 of them of `Elliptic/`),
9 files of `Extras/` and 63 files of HOL Light. The line LH is the
Lindelof hypothesis: the load of RH, 5 files of `Extras/`, 3 of them of
the load of Koch, and 1 file of HOL Light, of its `Sieve/`. The line
Mertens is the Mertens function: the load
of RH, 6 files of `Extras/`, 3 of them of the load of Koch, and 1 file
of HOL Light, of its `Sieve/`. The line Gaps is Cramer's theorem: the
load of Koch and 2 files of `Extras/`. The lines Progr, Nonres and
Miller are the primes in arithmetic progressions, the least quadratic
non-residue and Miller's test. Each has the load of RH and the load of
`RH/grh_lfun.ml`, which contains the load of ERH and `RH/grh_main.ml`,
and beyond them: Progr 8 files of `Extras/` and 8 files of HOL Light,
Nonres 6 and 3, Miller 8 and 5. The lines Ideals, Lfun and Quad are the
prime ideal theorem, the L-functions to the right of the critical line
and the least prime with a given quadratic character. Ideals has the
loads of RH and of ERH and beyond them 12 files of the repository, 4 of
them of `RH/` and 8 of `Extras/`, and 5 files of HOL Light; Lfun and
Quad have the load of RH and the load of `RH/grh_lfun.ml` and beyond
them 11 files of `Extras/` and 1 file of HOL Light, and 10 and 11. The
line 4-full is the statement on consecutive 4-full numbers: the load of
Catalan and its top file. The lines MertThm and Liouv are the second top
files of the check files of von Koch's theorem and of the Mertens
function: the load of Koch, its top file and the file of Mert3; and the
load of RH, 6 files of `Extras/`, 3 of them of the load of Koch, and 1
file of HOL Light. The line Kummer is the Kummer fields: 2 files of
`Extras/` and 92
files of HOL Light, and no file of the foundation or of a proof. The
lines Artin and Short are Artin's conjecture and the prime ideals in
short intervals: each has the load of Ideals, and beyond it Artin 8
files of `Extras/`, the 3 of Kummer and KumDeg among them, and 16 files
of HOL Light, Short 3 files of `Extras/`. The line Frob is the second
top file of the check file of the prime ideal theorem, the theorem of
Frobenius: the load of Ideals, 2 files of `Extras/` and 4 files of HOL
Light. The lines Proot and Zeros are the least primitive root of a
prime and the Riemann-von Mangoldt formula. Proot has the load of RH
and the load of `RH/grh_lfun.ml` and beyond them 7 files of `Extras/`
and 9 files of HOL Light, all of its `Sieve/`; Zeros has the load of LH
and 2 files of `Extras/`. The line KumDeg is the second top file of
the check file of the Kummer fields, their degrees: 2 files of `Extras/`,
one of them of Kummer, and 86 files of HOL Light, and no file of the
foundation or of a proof. The lines Redh and MertC are the third top
files of the check files of the Mertens function and of von Koch's
theorem, the determinant of Redheffer's matrix and the constants of
Mertens's theorems: the load of RH, 6 files of `Extras/`, 5 of them of
the load of Mertens, and 1 file of HOL Light; and the load of MertThm
and its top file. The line Farey is the theorem of Franel and Landau
on the Farey fractions: the load of RH, 8 files of `Extras/`, 5 of them
of the load of Mertens, and 2 files of HOL Light, both of its `Sieve/`.
The line Lzeros is the count of the zeros of Dirichlet L-functions: the
load of Zeros and the load of `RH/grh_lfun.ml`, and beyond them 3 files
of `Extras/`.
The lines Mert3 and Gronw are the two top files of the check file of
the theorems of Landau and of Gronwall, Mertens's third theorem and
these theorems: Mert3 is its top file and 48 files of HOL Light, and
Gronw the load of Mert3, its top file and 5 files of HOL Light, all of
its `Sieve/`; neither has a file of the foundation or of a proof. The
loads of MertThm and of MertC contain the load of Mert3.
The lines Riesz and Sqfree are the series of Riesz and of Hardy and
Littlewood and the squarefree numbers: Riesz has the loads of Mertens and
of Liouv and 3 files of `Extras/`, Sqfree the load of Mertens and 2 files
of `Extras/`; among them is `Extras/kfree_numbers.ml`, which reads HOL
Light's library alone, and in Riesz also `Extras/riesz_series.ml`, which
reads that file and HOL Light's library alone. The line Ordin is the
second top file of the check file of the Riemann-von Mangoldt formula,
the zeros of zeta in short intervals and the n-th zero: the load of Zeros
and its top file. The lines Littl and ChSums are the two top files of the
check file of Littlewood's bounds, the bounds for Dirichlet L-functions
and the sums of a character. Each has the load of RH and the load of
`RH/grh_lfun.ml`, and beyond them Littl 12 files of `Extras/` and 1 file
of HOL Light, ChSums 10 and 1. The lines PowVal and Mers are the first two top
files of the check file of the powerful values of polynomials and of the
prime factors of 2^n - 1. Neither contains the load of abc: each has 521
of its 527 files of the repository, without its top file, and its 128
files of HOL Light, and beyond them PowVal 5 files of `ABC/`, 3 files of
`Extras/` and 4 files of HOL Light, Mers 1 file of `ABC/`, 2 files of
`Extras/` and 21 files of HOL Light, all of its `Sieve/`.
The line LOrdin is the second top file of the check file of the zeros of
Dirichlet L-functions, their zeros in short intervals: the loads of
Lzeros and of Ordin and its top file.
The lines LCrit and MertLw are the first two top files of the check file of
Littlewood's bounds near the critical line and of the Mertens function:
LCrit has the load of LH and 7 files of `Extras/`, MertLw the loads of
LCrit and of Liouv and its top file. The lines ZerosLw and ZGaps are the
two top files of the check file of the zeros counted with Littlewood's
remainder and of their gaps: ZerosLw has the loads of Zeros and of LCrit
and its top file, ZGaps the loads of ZerosLw and of Ordin and its top
file. None of the four reads a file of HOL Light beyond the load of LH.
The lines ZStrip, PShort and BaezD are further top files of the check
files of Littlewood's bounds near the critical line, of Cramer's theorem
and of the series of Riesz: the order of zeta in the critical strip with
its moments, the primes in short intervals, and the numbers of Maslanka.
ZStrip has the loads of LCrit and of Zeros and its top file, PShort the
load of Gaps and 2 files of `Extras/`, BaezD the load of Riesz and its
top file. The line CramMV is Cramer's mean value theorem: the load of
Zeros and 5 files of `Extras/`. The line KumPow is the third top file of
the check file of the Kummer fields, the fields of prime power index: the
load of KumDeg and its top file, and no file of the foundation or of a
proof. The line Hasse is Hasse's densities: the loads of Ideals and of
KumPow, 6 files of `Extras/` and 11 files of HOL Light; it has the files
of the load of Artin but for `Extras/artin_conjecture.ml` and
`Extras/artin_density.ml`, and 3 files of `Extras/` more. The lines
Piltz and DirDiv are the two top files of
the check file of the divisor problems of Piltz and of Dirichlet: Piltz
has the load of RH, 9 files of `Extras/` and 21 files of HOL Light, all of
its `Sieve/`; DirDiv is 2 files of `Extras/` and 51 files of HOL Light,
and no file of the foundation or of a proof.
The lines Landau and ExplF are Landau's formula and the explicit formula
with a sharp cut: Landau has the loads of ZStrip and of Ordin and 7 files
of `Extras/`, ExplF the load of ZStrip and 7 files of `Extras/`. Among
them are `Extras/perron_sharp_kernel.ml`, in ExplF, which reads HOL
Light's library alone, and `Extras/digamma_bound.ml`, which reads that
library and `Extras/gamma_argument.ml` alone. The line Mason is the
theorem of Mason and Stothers: its top file and 31 files of HOL Light,
and no file of the foundation or of a proof. The lines LCritL and LZGaps
are the two top files of the check file of Littlewood's bounds and counts
for Dirichlet L-functions: LCritL has the loads of Littl and of LCrit and
its top file, LZGaps the loads of LOrdin and of ZGaps and its top file.
The lines SelMS and Selberg are the two top files of the check file of
Selberg's theorem: SelMS has the loads of ExplF and of CramMV and 2 files
of `Extras/`, Selberg the loads of SelMS and of PShort and its top file.
The lines LiCrit, Hadam and ZInvSq are the first three top files of the
check file of the zeros of xi: each has the loads of Forms and of Zeros
and 9 files of `Extras/`, among them `Extras/zeta_at_zero.ml` and
`Extras/digamma_values.ml`, which read HOL Light's library alone. None of
these nine lines of the Riemann hypothesis and of its generalized form
reads a file of HOL Light beyond the loads that it contains. The line
SqfVal is the third top file of the check file of the powerful values of
polynomials, the squarefree values: the load of PowVal, 3 files of
`Extras/` and 25 files of HOL Light, 22 of them of its `Sieve/`; two of
the three files, `Extras/prime_square_sieve.ml` and
`Extras/squarefree_values_sieve.ml`, read HOL Light's library alone.
The line GapSq is the third top file of the check file of Selberg's
theorem, the gaps between primes: the load of Selberg and its top file.
The line Zeta0 is the fourth top file of the check file of the zeros of
xi, the values of zeta' at 0 and of xi'/xi at 0 and at 1: 3 files of
`Extras/` and 41 files of HOL Light, and no file of the foundation or of
a proof. The lines CramLim and Schmidt are the second and the third top
file of the check file of Cramer's mean value theorem: CramLim has the
loads of ExplF, of CramMV and of Ordin and 7 files of `Extras/`, Schmidt
the load of CramLim and its top file. The line Nicolas is Nicolas's
inequality: the loads of MertC, of ExplF and of ZInvSq, its top file and
5 files of HOL Light's `Sieve/`. The line SqfGap is the fourth top file
of the check file of the powerful values of polynomials, the squarefree
numbers in short intervals: the load of SqfVal and its top file.
Of the 284 files of the foundation the
RH family loads 265, and so do Progr, Nonres, Miller, Ideals, Lfun, Quad,
Artin, Short, Frob, Proot, Lzeros, Littl, ChSums, LOrdin, Hasse, LCritL and
LZGaps; Koch, Forms, LH, Mertens, Gaps, MertThm, Liouv, Zeros, Redh, MertC,
Farey, Riesz, Sqfree, Ordin, LCrit, MertLw, ZerosLw, ZGaps, ZStrip, PShort,
BaezD, CramMV, Piltz, Landau, ExplF, SelMS, Selberg, LiCrit, Hadam, ZInvSq,
GapSq, CramLim, Schmidt and Nicolas the 263 of the load of RH, abc, H10,
Conseq, Mazur, Belyi, Szpiro, PowVal, Mers, SqfVal and SqfGap 270, Beal,
FLT, Catalan and 4-full 244, and Kummer, KumDeg, Mert3, Gronw, KumPow,
DirDiv, Mason and Zeta0 none. The optional file
`H10/undecidability.ml` adds 7 files to the load of H10.

## 4. The documents

    doc/ROUTE_H10.md      Hilbert's tenth problem over Q, with the criterion
                          for congruent numbers: compared with the literature
    doc/ROUTE_BEAL.md     Beal's conjecture: the paper, the Lean proof, and
                          the finite computations
    doc/ROUTE_TENSOR.md   "the foundation document": arithmetic tensor
                          geometry, and what each proof takes from it
    doc/ROUTE_RH.md       "the RH document": the Riemann hypothesis
    doc/ROUTE_ERH.md      "the ERH document": ERH for every number field, the
                          classical theory under it, and the forms of GRH
    doc/ROUTE_ABC.md      "the abc document": abc, and what the proof of
                          H10 takes from it

The documents refer to one another by these names and files. Each has: what
is proved, the proof in one page, the proof part by part, what it rests on
and does not use, what is not proved, and its sources. The repository has
more than these on itself, made at each build: `README.md` (the theorems as
they are printed, and how to load them) and `doc/LAYOUT.md` (the
directories).

## 5. How the documents were made and checked

The five documents of proofs that were ported from the Lean library (all but
doc/ROUTE_H10.md) were written from the working tree from which this
repository was cut and from the sources, and were then brought to the
repository: its paths and its names, and nothing that the cut took out.
They are checked by scripts against the repository: every theorem, constant
and file that a document names is bound or exists in the repository or in
HOL Light under that name, and where a document says in which file, in that
file; every pattern of file names matches files, and a number of files
given with it is their number; every displayed statement is compared with
the text of the repository; every count of files is counted again from the
files of the repository and their loading lines. Of the sources, every
name and file of the Lean library that a document cites was looked up in
it. Not checked, and the same in each of them: nothing of the Lean library
was compiled or run (it was read as text); and that a proof follows the
Lean proof was checked for the theorems that a document names, while below
them it is the rule under which the files were written, one file for one
Lean module. doc/ROUTE_H10.md was written at the proof, from the
literature, and has the same checks of names, files and statements.

The repository is the working tree cut down to what the theorems that
`check.ml` prints need: a definition or theorem on which none of them
depends is not in it (`doc/LAYOUT.md`, section 5, has the rule and its
exceptions). So a file here may hold less than the Lean module whose name
it has, and what a document says of a file is said of the file of this
repository.
