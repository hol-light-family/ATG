# H10: the route of the proof, compared with the literature

This file follows the proof of the theorems of `H10/hilbert_tenth_over_q.ml`
from the final statements down to its inputs and says, step by step, where it
follows the published proofs and where it leaves them. The files are listed
in section 9, and each says in its header what it holds; here theorems are
named where a reader may want to find a step. Papers are cited by the keys of
section 8, in their own numbering; for [TYZ] the numbers are those of the
published version (its Theorem 1.4 is Theorem 1.2 of the arXiv version;
sections 2, 3 and the appendix have the same numbers in both).

This proof is of another kind than the other large proofs of the repository.
Those of the Riemann hypothesis and its extensions, of abc and of Beal's
conjecture were ported from formal proofs in Lean. This one is not a port of
a formal proof: it was formalized from the papers. Its architecture is that
of Bhargava and Burungale, whose proof is in their words "inspired by
OpenAI's approach to Hilbert's tenth problem over Q" (section 3 says what
comes from which source). It takes its height bound from the abc conjecture,
a theorem of this repository, and so rests through abc on the foundation of
the other proofs, arithmetic tensor geometry (`doc/ROUTE_TENSOR.md`), which
the published proofs for Q do not need (section 3, point 4).

## 1. What is proved

`H10/hilbert_tenth_over_q.ml` proves, with no hypothesis:

    H10Q_INTEGERS_DIOPHANTINE
     |- diophantine rational_field {a:1->real | integer(a one)}

    H10Q_INTEGERS_POLYNOMIAL
     |- ?ph. !b. integer b <=>
                 ?x. (!j. rational(x j)) /\ x 0 = b /\
                     zval_real x ph = &0

and `Congruent/comparison.ml` proves the theorem on congruent numbers from
which the rational points of the construction come:

    TYZ7_GENUS_CRITERION
     |- !D. squarefree D /\ (D == 7) (mod 8) /\
            ODD(tyz7_genus_sum genus_class_number D)
            ==> congruent_number(&D)

`H10/hilbert_tenth_over_q.ml` has also the statement that the points of the
construction are a Diophantine model of the ring Z over Q
(`H10Q_INTEGERS_MODEL`, `H10Q_INTEGERS_MODEL_RING`; compare [BB1],
Proposition 5.1), and the statements that the two relations of the
construction are what they should be (`H10Q_SQUARING_RELATION`,
`H10Q_INTEGERS_RELATION`). All these theorems depend on the three axioms of
HOL Light only.

The first is the first sentence of [BB1], Theorem A: Z is a Diophantine
subset of Q; the definition behind it is not that of display (1.3) there
(section 3, point 6). The second gives one polynomial with integer
coefficients; no bound for its degree is stated ([BB1], Corollary 1.2(2), has
total degree at most four). In the third, `genus_class_number d` is the
number of squares in the class group of Q(sqrt(-d)), `tyz7_genus_sum g D` is
the sum of the g(d0) g(d1) ... g(dr) over the factorizations
D = d0 d1 ... dr with d0 = 7 (mod 8) and an unordered set of
d1, ..., dr = 1 (mod 8), all greater than 1, and `congruent_number` means:
the area of a right triangle with rational sides. It is the consequence
"first sum odd ==> congruent number" of [TYZ], Theorem 1.4 (see 5.2); in the
table of these criteria in [Smith] (Theorem 2.1 with Table 2) it is row 7(a).

That Hilbert's tenth problem over Q is undecidable follows from the first
theorem by the classical argument: a Diophantine definition of Z in Q carries
the undecidability of the problem over Z, the theorem of Davis, Putnam,
Robinson and Matiyasevich, over to Q. This step is not part of the load of
`H10/hilbert_tenth_over_q.ml`. `H10/undecidability.ml`, which loads that
file, formalizes it, also with no hypothesis:

    H10Q_NOT_DELTA1
     |- ~delta1 {zcode f | ?x. (!j. rational(x j)) /\
                               zval_real x f = &0}

The set of the codes of the polynomials with integer coefficients that have a
rational zero is not `delta1`, that is, it and its complement are not both
Sigma-1 definable in the standard model of arithmetic; that this is
undecidability rests on the classical characterization of the recursively
enumerable sets, which is not formalized. That file has two more forms of
the theorem (`H10Q_NOT_SIGMA1`, `H10Q_REDUCTION`). It is an optional part of
this repository: `make.ml`, `check.ml` and `H10/check.ml` do not load it;
`H10/check_undecidability.ml` loads it and prints its three theorems.

## 2. The proof in one page

    H10Q_INTEGERS_DIOPHANTINE
     |  H10/hilbert_tenth_over_q.ml, from the relations of H10/dioph.ml:
     |  the model n -> [2n]B on y^2 = x^3 - d^2 x over Q(sqrt 2);
     |  squaring of indices by local tests at primes (h10_sq); the
     |  integer behind a point by a congruence at the prime 3
     |  (h10_int)                                          [section 3]
     +-- H10_HEIGHT_BOUND         from the abc conjecture (H10/squaring.ml)
     +-- GREEN_TAO_CLASS_17_MOD_56   Green-Tao for the primes 17 (mod 56)
     +-- CONGRUENT_TWIST_POINTS
          |  H10/twist7points.ml: 2-descent, Redei's theorem, the
          |  construction of [BB1] with one more prime     [section 4]
         TYZ7_GENUS_CRITERION                              [section 5]
          |  Congruent/comparison.ml, by HEEGNER_TRACE_INFINITE_ORDER of
          |  Congruent/criterion.ml: induction on the divisors (5.3)
          +-- HEEGNER_POINTS_Y0: Heegner points of level 64 on
          |     y^2 = x^3 - x; Frobenius automorphisms from the
          |     congruence of Kronecker and Hasse (5.4, 5.5)
          +-- HEEGNER_COMPARISON_Y0                          (5.6)
               |  2-isogeny to level 32; relation at 3     (5.11)
               +-- HEEGNER_TRACE_FORM: theta lift            (5.7)
               +-- TUNNELL_TRACE_RELATION: principal part    (5.8)
               +-- X032_TRACE_TORSION: Schneider-Lang        (5.9)
               +-- TUNNELL_GENUS_PARITY: 2x^2 + y^2 + 8z^2  (5.10)

`H10Q_INTEGERS_POLYNOMIAL` follows from `H10Q_INTEGERS_DIOPHANTINE` by
`DIOPHANTINE_RATIONAL_ZTERM` (`H10/zterm.ml`). On top of
`H10/hilbert_tenth_over_q.ml`, and not part of its load,
`H10/undecidability.ml` proves `H10Q_NOT_DELTA1`, `H10Q_NOT_SIGMA1` and
`H10Q_REDUCTION` by a reduction, from Hilbert's tenth problem over Z
(`H10Z_NONSOLVABLE_NOT_SIGMA1`, `Elliptic/h10zundec.ml`).

The theorems of `H10/` cite the three inputs where they use them:
`H10_HEIGHT_BOUND` (`H10/squaring.ml`, from the abc conjecture) for soundness,
`CONGRUENT_TWIST_POINTS` (`H10/twist7points.ml`) and
`GREEN_TAO_CLASS_17_MOD_56` (`Sieve/gt_residue_class.ml`) for completeness. No
theorem has an input as an antecedent; three lemmas on heights
(`H10_CONTACT_HEIGHT`, `H10_COND_HEIGHT`, `H10_TEST_HEIGHT`) are stated for
every constant C with `h10_height_bound C`, and the theorems above them
choose C by `H10_HEIGHT_BOUND`.

Sections 3 and 4 follow [BB1] and [BB2] with the changes listed there. In
section 5 the induction follows [TYZ]; the Galois action on the points and
the comparison of the points with the trace are proved by other means. The
differences in brief, each with its place below:

- The curve of the model is that of [OAI] and [KPV] over Q(sqrt 2), not that
  of [BB1] over Q(sqrt 13); the primes of the local tests change with it
  (section 3, points 1 and 2).
- The local tests are congruences in the residue field, not modulo p^24
  (point 3).
- The height bound comes from the abc conjecture, as in [BB2] for general
  number fields, not from [BB1], Proposition 3.1. So the formal proof rests
  on the proof of abc, which the published proofs for Q do not use (point 4).
- The integers are recovered as in [BB2], Proposition 4.2, not by the
  intervals of [BB1], Theorem A (points 5 and 6).
- The rational points come from the criterion of [TYZ] for D = 7 (mod 8), not
  from the one for D = 5 (mod 8), with one more prime in the construction of
  [BB1] (section 4).
- The criterion is proved with Heegner points of level 64 on y^2 = x^3 - x;
  the induction of [TYZ] is kept (5.3).
- The Galois action on the points comes from the congruence of Kronecker and
  Hasse and the Frobenius density theorem, not from the main theorem of
  complex multiplication with the Artin map (5.4); the modular curves are
  given by explicit theta functions (5.5).
- The comparison of the points with the trace, which [TYZ] take from the
  formulas of Gross-Zagier and of Waldspurger and from the theorem of
  Kolyvagin, is proved through the modularity of a generating series. That is
  the way of the proofs of the theorem of Gross, Kohnen and Zagier by
  Borcherds and by Bruinier and Ono; the means differ at each step: a theta
  lift of Kudla and Millson for the traces of one harmonic function, a
  relation from the functions on Gamma_0(16), the theorem of Schneider and
  Lang, and the arithmetic of Tunnell's ternary form (5.6 to 5.11).

## 3. The Diophantine definition

[BB1] represent n by the point n P0 of Gamma = 2E(F), E: y^2 = x^3 - d^2 x
over F = Q(sqrt 13), d = (1 + sqrt 13)/2. For points n1 P0, n2 P0 and
Delta = n1^2 - n2, a condition C(P1,P2;xi) on a rational xi (Definition 5.3),
which contains an equation (1 - c)(s^4 - c^2)(t^4 - c^2) = z^2 and enforces
local conditions (5.3) at a place of L = F(i) above each prime dividing
M(xi), gives M(xi)^24 | Delta (Lemma 5.4); M(xi) is the product of the primes
p > 25 at which G(xi) = (xi^2 - 1)(xi^2 - 9)(xi^2 - 25) has odd positive
valuation. With a height estimate (Proposition 3.1), C at five parameters
defines squaring (Proposition 5.1). The formal proof has this architecture
and a condition of the same form (`h10_cond`); it differs in six points.

On the sources. [BB1] say that their proof "is inspired by OpenAI's approach
to Hilbert's tenth problem over Q, but does not rely on the 2-converse or
2-adic Fontaine-Mazur results announced and invoked by OpenAI" (abstract; the
approach is [OAI]). [KPV] give a definition that is conditional on three
conjectures, one of them abc, with the curve of [OAI]. [BB2] prove that Z is
Diophantine in every number field: for general fields from the abc conjecture
over number fields, which they take from [OAI2], and for totally real fields,
and for Q through Q(sqrt 2), by a proof without it, with a height bound from
Hilbert modularity (introduction, after Theorem A; end of section 4.2). The
formal proof has the curve of [OAI], the architecture of [BB1], and in
points 3 to 6 the form of the corresponding steps of [BB2]. The arithmetic of
the curve (point 1) comes from a formalization of the reduction of [OAI]
itself (`Elliptic/h10curve.ml`). That reduction, a theorem with the three
deep inputs of [OAI] as hypotheses, is not in this repository, and nothing
here depends on those inputs.

1. The curve. In the literature: Gamma = 2E(F) is infinite cyclic
(Lemma 4.1). Here: F = Q(sqrt 2), d = 75 - 53 sqrt 2, the curve (2.1) of
[OAI], of rank one by [OAI], Proposition 2.1 (`H10Q_RANK_ONE_GENERATOR`); n
is the point `h10_pt n` = [2n]B, where the multiples of B (`h10_base`) are
the points m Q, Q in E(F), for some m > 0 (`H10_BASE`), so that the points
`h10_pt n` are the points 2m Q (`H10_PT_GAMMA`). Why: the library has the
arithmetic of this curve, in the form of [OAI]. Neither m nor B is explicit;
B is fixed by the choice operator. [KPV], section 3, have the same curve in
the form y^2 = x^3 - (3 - sqrt 2)^2 x (75 - 53 sqrt 2 is 3 - sqrt 2 times the
fourth power of 1 - sqrt 2), with 2E(F) = Z P by "a direct computer-assisted
calculation" (Lemma 3.1); that m = 2 is not proved here.

2. The primes. In the literature: p = 17 (mod 312), so that p splits
completely in L and d/d^sigma is not a square modulo p, as d d^sigma = -3
(proof of Lemma 5.2). Here: p = 1 (mod 8) and p = 3 (mod 7), with
L = Q(sqrt 2, i) and d d^sigma = 7 (`SQRT2I_SPLIT_PRIME`,
`H10_LOCAL_MULTIPLIERS`). These are the conditions (6.3) of [OAI], used also
in [KPV], section 3: the reductions of E at the two places above p differ by
the quadratic twist by 7. In the place of the primes p > 25 are the primes
not dividing 14 (`h10_contact`). Why: points 1 and 3.

3. Precision one. In the literature: congruences modulo p^e between ratios of
formal logarithms truncated at degree e = 24, the exponent of Proposition 3.1
((5.2), (5.3)). Here: congruences modulo the prime ideal, for ratios of the
parameter t = x/y (`h10_passes`, `NF_EC_GAUSS_LOCAL_TEST`); they give
p | Delta (`H10_COND_CONTACT`). This is the form of [BB2], Definition 3.5 and
Lemma 3.6, there for cubic twists of y^2 = x^3 + a^2; [BB2] put the
difference so: in [BB1] squaring "is expressed by higher-order congruences
for quadratic twists; here the cubic-twist identity gives congruences in the
residue field" (section 1.3). The formal proof has congruences in the residue
field for the quadratic twists of [BB1]. Why: the bound of point 4 is linear
in the product of the primes, so that divisibility by each prime suffices.
(By [BB2], Lemma 3.2, congruences in the residue field suffice with a bound
of any fixed exponent, through integer translates of the marks; this is not
formalized, and it is not the reason for point 4.)

4. The height bound. In the literature: [BB1], Proposition 3.1, h(x) <= H
M(x)^24, by abelian surfaces with quaternionic multiplication attached to the
points of w^2 = G(x) through a quotient of the Shimura curve of discriminant
six, and a bound for their Faltings height ([vKK, Theorem 7.1(i)] with the
sharpening that follows it). Here: `h10_height_bound C` (`H10/inputs.ml`):
C > 0 and max(|x|,|y|) <= C |D| for coprime integers x, y and every nonzero
integer D divisible by the primes not dividing 14 that occur to an odd power
in the nonzero number (x^2 - y^2)(x^2 - 9 y^2)(x^2 - 25 y^2). It follows from
the abc conjecture (`ABC_ODD_CONTACT_SEXTIC_DIVIDES`): by the radical
bound for the values of a binary form (Langevin, Granville;
`ABC/abc_app_langevin.ml`; it is quoted as Theorem 5.1 in [KPV]) and the step
from the radical to the primes of odd exponent ([KPV], Lemma 5.2; [PV],
Lemma 2.2). In the literature a height bound of this kind is deduced from abc
in [KPV], Lemma 5.2, and in [PV], Lemma 2.2; for the parameters of their
criterion it is [BB2], Lemma 5.1 (which refers to [PV] for the argument) and
Corollary 1.5, where abc itself is taken from [OAI2]. Why: abc is a theorem
of this repository, by a formalization that follows [OAI2] (section 6), and
Proposition 3.1 is not formalized. So the formal proof rests on the proof of
abc. The published proofs for Q do not: [BB1] has Proposition 3.1, and [BB2]
reach Q through Q(sqrt 2) with a height bound from Hilbert modularity
(Proposition 2.1 there).

5. Completeness. In the literature: [BB1], Lemma 5.6: if Delta = 0 the
conditions can be met, by [GT, Theorem 1.2] for the primes 17 (mod 312).
Here: for every list of rationals there is N > 0 such that the test relation
for the list (C at some s and at s + b for every b of the list; `h10_test`)
holds whenever N divides Delta (`H10_TEST_COMPLETE`, from
`CONGRUENT_TWIST_POINTS` and `GREEN_TAO_CLASS_17_MOD_56`, whose primes are
those of point 2), the form of [BB2], Proposition 3.1(1). Why: point 6 uses
it with Delta = -m.

6. The integers. In the literature: [BB1], Theorem A: q is an integer iff
a <= q <= b and an equation in u and G(16q + 8) are solvable for a triple (u,
a, b) of a set T_C0 (Definition 1.1, (1.3)); T_C0 is Diophantine by the DPRM
theorem for a decidable relation on the indices, and the proof uses the
density in R^2 of pairs of coordinates of the points (Lemma 4.2). Here: the
relation `h10_int m1 N3 b n` of [BB2], Proposition 4.2, at the prime 3, inert
in Q(sqrt 2): for some m >= max(m1,|n|) the test relation holds at (O,
`h10_pt m`) with the list [b], and t(U) - b t(V) = t(V)^2 Y with Y integral
at 3, for V = `h10_pt`(3^m N3) and U = [n]V, where N3 > 0 is such that
`h10_pt N3` reduces to O modulo 3 (`H10_N3_EXISTS`). Then b = n or
v_3(b - n) >= m + 1, against a bound for the height of b (`H10_INT_SOUND`,
`H10_INT_COMPLETE`). The relation is given by a Diophantine relation between
b and the tuple of the point (`H10_INT_DIOPHANTINE`: sound if `h10_sq m0`
holds only for squares, complete if it holds for all of them): the powers 3^m
by the DPRM theorem transferred to the model (`DIO_PREMODEL_EXP`),
integrality at 3 by `RAT_PINT_3_DIOPHANTINE`, where [BB2] cite Rumely. Why:
no real approximation is needed, and of the DPRM theorem only the
exponential.

## 4. The rational points

`CONGRUENT_TWIST_POINTS` (`H10/twist7points.ml`): for coprime squarefree j = 7
and k = 1 (mod 8), each a square modulo every prime dividing the other, some
n > 0 is such that y^2 = x^3 - n^2 x and y^2 = x^3 - (n k)^2 x both have a
rational point with y nonzero and x in j times the squares. It is used for
the solvability of the equation in C ([BB1], Lemma 2.2). In this form, with
one n and no word on ranks, the statement is printed as Theorem 2.3 of [BB3],
quoted there from [BB1] (there n is squarefree; the theorem does not say
that).

In the literature: [BB1], Theorem 2.3: infinitely many squarefree
n = 5 (mod 8) such that E_n and E_nk have analytic and algebraic rank one, a
finite Tate-Shafarevich group of odd order, and such a point; only "the
rational-point assertion" is needed. In the proof n is built from two stars
of primes; a 2-descent (Lemma 2.4) leaves one class, with x in j times the
squares; and the sum of display (2.4) is odd, by Redei's formula (2.5) and an
involution. Display (2.4) is the criterion of Tian, Yuan and Zhang for
D = 5 (mod 8), with the sum over d0 = 7, d1 = 3, d_i = 1 (mod 8), taken from
the proof of [TYZ], Theorem 3.5(2), and stated in [Smith], Theorem 2.1 with
Table 2, row 5(b).

Here: the points come from the criterion for D = 7 (mod 8)
(`CONGRUENT_TWIST_POINTS`): n is the number of [BB1] times one more
prime r = 3 (mod 8) that is a quadratic residue modulo every other prime
involved, so that n and n k are 7 (mod 8) (`TYZ7_TWIST_CONSTRUCTION`); the
primes exist by Dirichlet's theorem on primes in arithmetic progressions
(`REALIZE_LEGBITS_MOD8`). The 2-descent is formalized for rational
points (`CONG_POINT_IN_CLASS`), not for Selmer groups: it starts from a point
of infinite order of least canonical height (`CGD_MINIMAL_POINT`). Redei's
theorem, which [BB1] cite, is proved (`REDEI_GENUS_PARITY`).

Why: for n = 5 (mod 8) the prime 2 is ramified in Q(sqrt(-n)), and [TYZ] take
the points from a curve X_U that covers X_0(32) with degree 2; they are
defined over a quadratic extension H'_n of the Hilbert class field,
H'_n(sqrt 2) being the ring class field of conductor 4, and the Galois group
acts on them with translations by points of finite order (section 3.1;
Proposition 3.2(1); Theorem 3.6(1)). For n = 7 (mod 8) the prime 2 splits,
the map is the identity of X_0(32), and H'_n is the Hilbert class field
(Proposition 3.2(3)). With the points of level 64 (5.3) the proof for
D = 7 (mod 8) involves only fields Q(sqrt(-d)) with d = 7 (mod 8).

## 5. The genus criterion for D = 7 (mod 8)

### 5.1 What [TYZ] prove, and how

[TYZ] attach to squarefree n a number L(n), defined by L(E_n, 1) or
L'(E_n, 1) for E_n: n y^2 = x^3 - x, such that the conjecture of Birch and
Swinnerton-Dyer predicts #Sha(E_n) = L(n)^2 ((1.0.1)). Theorem 1.1: for
n = 1, 2, 3 (mod 8), L(n) is an integer with the parity of the sum of the
g(d0) ... g(dl) over the factorizations n = d0 ... dl with d_i = 1 (mod 8)
for i > 0. Theorem 1.4: for n = 5, 6, 7 (mod 8), L(n) is an integer, and for
n = 5, 7 (mod 8), 2^(-rho(n)) L(n) is even only if two sums are even: the sum
of Theorem 1.1, and one over factorizations with d0 = 5, 6, 7 and d1 = 1, 2,
3 (mod 8). The proof for n = 5, 6, 7 (mod 8) (section 3), with points z_n^t
of A: 2 y^2 = x^3 + x, which is (X_0(32), oo), indexed by the class group of
K_n = Q(sqrt(-n)):

- Theorem 3.3 ("Gross-Zagier formula"): for a character chi with values 1,
  -1, P_chi = sum chi(t) z_n^t has infinite order only if chi = chi_(d0,d1)
  with n = d0 d1, d0 = 5, 6, 7 and d1 = 1, 2, 3 (mod 8), and then
  P_chi = eps(d0,d1) 2^h2(n) L(d1) calP(d0) in A(H'_n(i)) (x) Q, where
  calP(d0) is a multiple of a generator of the free part of A(K_d0)^-, eps a
  fourth root of unity and h2(n) the 2-rank of the class group. The two sides
  are proportional because "by the theorems of Gross-Zagier and Kolyvagin"
  E(K_d0)^- has rank one; the factor comes from canonical heights, by the
  explicit Gross-Zagier formula (Theorem A.9, from Theorem A.8 of Yuan, Zhang
  and Zhang).
- With the genus point Z(n), the sum of the z_n^t over the squares of the
  class group, P(n) = Z(n) - sum of eps(d0,d1) L(d1) P(d0) over n = d0 d1,
  d1 > 1, represents calP(n) (Theorem 3.5); part (2) of that theorem gives
  the two sums, by "an induction argument of Tian" ([Tian]).
- Theorem 1.1 is proved in section 2 in the same way for numbers: sums over
  the class group of the values of an automorphic function of the quaternion
  algebra ramified at 2 and infinity, evaluated by the explicit Waldspurger
  formula (Theorems 2.1 and A.4), with Proposition 2.3.

[TYZ] place the criterion so (introduction): "This type of criterion was
first given by Heegner [10] and Birch-Stephens [1] for some n with a single
odd prime factor, and by Monsky [18] for some n with two odd prime factors,
and finally Tian [26] saw how to extend it to some n with an arbitrary number
of prime factors." Of these, [Mon] evaluates modular functions X and Y of
level 8, which parametrize the curve 2Y^2 = X^4 + 1, at elements of imaginary
quadratic fields and determines the action of the Galois group on the points
so obtained (introduction); [Tian] uses "induction on the number of primes
dividing the congruent number m, Kolyvagin's Euler system, and a
generalization of the Gross-Zagier formula" (introduction). Explicit modular
functions and the Galois action on their values are the means of 5.4 and 5.5
below as well. The formal proof leaves [Tian] and [TYZ] in two places: in the
proof of the Galois action (5.4), where its means are those of the older
papers, and in the step that carries the induction over several prime
factors, the comparison of 5.6.

### 5.2 What is proved here

`TYZ7_GENUS_CRITERION`: the first sum only, with the conclusion that D is a
congruent number. The proof gives the point: the trace P(D) of the Heegner
points of level 64 has infinite order, 2 P(D) = (r, s sqrt(-D)) with rational
r, s and s nonzero, and (-D r, D^2 s) lies on y^2 = x^3 - D^2 x
(`IMQ_POINT_CONGRUENT`). No number L(n) occurs. In [TYZ] the conclusion of
Theorem 1.4 is that 2^(-rho(n)) L(n) is odd; with the definition of L(n) and
the results of Gross-Zagier and Kolyvagin quoted in their introduction, n is
then a congruent number. Their proof gives a point as well: by Theorem 3.5(1)
the image of 2P(n) under a 2-isogeny from A to E lies in E(K_n)^-, and [BB1]
(after display (2.4)) take the positive rank of E_D(Q) from the point P(D) in
this way.

### 5.3 The induction

In the literature: [TYZ], Proposition 3.4, gives P(n) modulo 2 A(F_n) by the
genus points Z(d0) of the divisors, F_n being the composite of the genus
field, Q(i) and the fields of the points of the divisors d0 = 5, 6 (mod 8);
for n = 7 (mod 8) the divisors d0 = 7 (mod 8) occur and, through the
characters of type (d0,d1) = (5,3) (mod 8), for which eps = +-i, the divisors
d0 = 5 (mod 8). The proof of Theorem 3.5(2) applies beta' + 1 to this
congruence, beta' acting on the genus field as complex conjugation composed
with the Artin symbol of a prime element at a place above 2;
Z(n)^(beta'+1) = g(n) tau(1/2) for n = 7 (mod 8) (Lemma 3.21), tau(1/2) being
the cusp 0. With the torsion of A over F_n (Lemma 3.18), both sums are even
if P(n) is in A(K_n)^- + A[4].

Here: the induction is a theorem on an abelian group with an element t of
order 2 and an endomorphism c that fixes the elements killed by 2
(`TYZ7_ABSTRACT_INDUCTION`): if X(N,1) = P(N), c Z(N) + Z(N) = g(N) t, and,
up to torsion, 2^(omega(N)-1) Z(N) = the sum of the X(N,d) over the divisors
d = 1 (mod 8) of N and M X(N,d) = 2^omega(d) l P(N/d) for d > 1 (M odd, l of
the parity of the genus sum of d), and if the Z(d) lie in a subgroup whose
elements of 2-power order are killed by 2, then P(N) has infinite order when
the sum of the criterion is odd. `Congruent/criterion.ml` applies it to E:
y^2 = x^3 - x, complex conjugation, the point t of order 2 of
`heegner_points` (the point (1,0) for `heegner_y0`) and a family y N a of
points indexed by the ideal classes a of Q(sqrt(-N)): P(N) is the sum over
all classes, Z(N) over the squares, X(N,d) the sum twisted by the genus
character of d. The differences:

- The points have level 64 and lie on E (5.4); [TYZ] have level 32 on A.
  Complex conjugation maps y N a to t - y N (s^2 a^-1) (`HEEGNER_Y0_CONJ`:
  s^2 is the sixth power of the class of a prime above 2; at level 32 it is
  the fifth power, `HEEGNER_X0_CNJ`, as in [TYZ], Theorem 3.6(3)). So c
  Z(N) + Z(N) = g(N) t for complex conjugation itself.
- The characters of type (5,3) drop out: up to a point of finite order,
  2^(omega(N)-1) Z(N) is the sum of the X(N,d) over the d = 1 (mod 8) alone
  (`HEEGNER_CHARACTER_SUMS`). In its proof the X(N,d) with d = 5 (mod 8) add
  up to a point of finite order, because Z(N) and its translate by the class
  of a prime above 2 differ by a point of finite order (`HEEGNER_Y0_TWO`):
  the 2-isogeny E -> A maps the point of level 64 of a class a to the sum of
  the points of level 32 of a and of a [pp]^-1 (`HEEGNER_Y0_ISOGENY`). So
  only the divisors d = 7 (mod 8) occur.
- The torsion: the Z(d) are fixed by a Frobenius automorphism at a prime
  p = 3 (mod 8) that is a square modulo every prime of N (it exists by
  Dirichlet's theorem on primes in arithmetic progressions), and it fixes no
  point of order 4, whose first coordinate x has x^2 = -1 or (x -+ 1)^2 = 2
  (`HEEGNER_GENUS_POINTS_SUBGROUP`). [TYZ] use a prime p = 3 (mod 8) too, for
  a bound by reduction and a count of points (Lemma 3.18, step 2); the whole
  torsion over the field of the points is not determined here.

Why: the points of the fields Q(sqrt(-d)), d = 5 (mod 8), and the numbers
L(d1), d1 = 3 (mod 8), are not needed. The price: only the first sum.

### 5.4 The points and their Galois action

In the literature: in [TYZ], z_n is the image of the CM point P_n = [h,1] of
the adelic description of the curve, and the Galois group acts through the
Artin map of K_n (section 3.1); complex conjugation is computed with an
element that normalizes U_0(32) (Proposition 3.13). In [Gross] the points are
triples (O, n, [a]), with (O,n,[a])^sigma[b] = (O,n,[a b^-1]) "by the theory
of complex multiplication" ((4.2)), complex conjugation (4.1) and the
involution w_N (5.2).

Here: a point of level 2^k of a class c is a point z of the upper half plane
H with pp^k b = a (Z z + Z) and b = a (Z z + Z/2^k) for an ideal b with pp^k
b in c, pp a prime above 2 (`heegner_tau`). `heegner_y0 N c` is the image
under `x064_psi` of a point of level 64, `heegner_x0 N c` the image under
`x032_point` of a point of level 32. Three steps:

- The congruence of Kronecker and Hasse for the coordinates s, t of 5.5: for
  a prime ideal P of norm p not dividing 2N, a point z of level 64 of the
  class c and a point w of the class c [P]^-1, s(w) = s(z)^p and
  t(w) = t(z)^p modulo the primes above P (`HEEGNER_HASSE_CONGRUENCE`). The
  proof follows that of [Hasse], Satz 11, for the invariant j (the congruence
  modulo the prime ideal itself; Hasse owes the hint to this sharp form, and
  a somewhat different proof, to a letter of Hecke: footnote to Satz 11): a
  trace over the p + 1 neighbours of z weighted by quotients of discriminants
  (`Modular/hasse_trace.ml`), the q-expansion principle
  (`FERMAT_QEXPANSION_PRINCIPLE`), and Satz 10: the quotient of one neighbour
  is a unit above P (`IMQ_ORDER_DISCRIMINANT_QUOTIENT_UNIT`).
- Hence a finite Galois extension l of K = Q(sqrt(-N)) with the coordinates
  of the points and a finite set S of primes such that, for a prime P of
  prime norm outside S, every automorphism f with f x = x^(norm P) modulo a
  prime above P maps the point of a class a to that of a [P]^-1
  (`HEEGNER_FERMAT_FROBENIUS`).
- By the Frobenius density theorem every automorphism of l over K is a power
  of such an f at a prime of degree one
  (`NUMBER_FIELD_FROBENIUS_PRIME_NORM`); so it translates the family by a
  class (`HEEGNER_GALOIS_TRANSLATION`), and the trace P(N) is a point over K
  (`HEEGNER_TRACE_RATIONAL`). `HEEGNER_GALOIS_CHARACTER` also reads the genus
  characters of the class from the action on square roots, by the quadratic
  reciprocity law; the proof of the criterion uses it only for d = 1, where
  it is `HEEGNER_GALOIS_TRANSLATION`.

Complex conjugation is computed with the Fricke involution, as in the
literature (`HEEGNER_Y0_CNJ`; for Heegner divisors compare [BO], Lemma 5.1).
The field l is not identified with the Hilbert class field, and no Artin map
occurs; of class field theory nothing is used (of `ANT/ray_class_group.ml`,
which is loaded, one lemma is used: only finitely many primes contain a given
nonzero ideal). The Frobenius density theorem is proved in the library with the
Dedekind zeta function (`ANT/frobenius_density.ml`). Why: the induction needs
only the Frobenius automorphisms at the primes of degree one outside a finite
set and what the density theorem derives from them; the congruence gives
these from q-expansions.

### 5.5 The modular curves and their models

In the literature: [TYZ] fix an identification of (X_0(32), oo) with A and
quote the uniformization of A and the identification of the cusps with
A[(1+i)^3] (section 3.2, facts (1) to (3)). [Tian], Proposition 2.1, obtains
the equation y^2 = x^3 + 4x of (X_0(32), oo), with the cusp 0 at (2,4), from
the fact that every elliptic curve over Q is parametrized by the modular
curve of the level of its conductor. That X_0(64) is the Fermat quartic, with
eta quotients as coordinates, is recalled in [TY], section 1, in the account
of an observation of Hashimoto (the Fermat curve of degree 2^n and
X_0(2^(2n+2)) have the same genus).

Here: two functions on H, s = theta_2(8z)/theta_3(8z) and
t = theta_4(8z)/theta_3(8z) (`fermat_s`, `fermat_t`,
`FERMAT_THETA_QUOTIENTS`), with s^4 + t^4 = 1 by Jacobi's identity, invariant
under Gamma_0(64) (`FERMAT_THETA_INVARIANT`). The maps are
`x032_point z` = (2 s^2/(1 - t^2), 4 s/(1 - t^2)) to A: y^2 = x^3 + 4x,
invariant under Gamma_0(32), and `x064_psi` to E. What is used are identities
between these functions: the 2-isogeny E -> A maps `x064_psi z` to
`x032_point z` + `x032_point (2 z)` (`X064_PSI_ISOGENY`); the Fricke
involutions act as P -> -P + (2,4) and P -> -P + (1,0) (`X032_POINT_FRICKE`,
`X064_PSI_FRICKE_SYM`); `x032_point z` is the point of A whose Weierstrass
parameter is the Eichler integral of eta(4z)^2 eta(8z)^2
(`X032_UNIFORMIZATION`); a holomorphic function on H that is invariant under
Gamma_0(64) and satisfies `halfplane_growth` has a normal form in s and t
(`FERMAT_FUNCTIONS_NORMAL_FORM`: its product with a power of s t is a
polynomial in s and t), which gives the q-expansion principle
(`FERMAT_QEXPANSION_PRINCIPLE`). The repository does not prove that (s,t)
separates the orbits of Gamma_0(64), nor that `x032_point` is an isomorphism
of X_0(32) onto A, nor anything on models over Q; none of this is used. Why:
the identities follow from those of the theta series, and no parametrization
theorem is quoted; the general one that [Tian] quotes is not needed for this
curve, which has complex multiplication.

### 5.6 The comparison statement

`heegner_comparison y` (`Congruent/inputs.ml`): for squarefree d0 d1 with
d0 = 7 and d1 = 1 (mod 8), d1 > 1, there are an odd M and an integer l of the
parity of `tyz1_genus_sum genus_class_number d1` (the sum of Theorem 1.1 for
d1) such that M X(d0 d1, d1) - 2^omega(d1) l P(d0) has finite order.
`HEEGNER_COMPARISON_Y0` proves it for `heegner_y0`.

In the literature there are two ways to a statement of this kind.

- [TYZ]. For their points it follows from Theorem 3.3 for
  (d0,d1) = (7,1) (mod 8), applied to chi_(d0,d1) and to the trivial
  character of Q(sqrt(-d0)), and from Theorem 1.1 for L(d1); the powers of 2
  combine to 2^omega(d1), as h2(n) + 1 is the number of prime factors of the
  discriminant. (This deduction is made here; [TYZ] use Theorem 3.3 as it
  stands.) So it rests there on the formulas of Gross-Zagier
  (Yuan-Zhang-Zhang) and of Waldspurger and on the theorem of Kolyvagin.
- The theorem of Gross, Kohnen and Zagier in its twisted form. [BO],
  Theorem 7.7: for a newform G of weight 2 and level N and, when the root
  number of G is +1, a negative fundamental discriminant Delta, the
  generating series of the G-components of the twisted Heegner divisors
  y_(Delta,r)(-n,h) is g (x) y_(Delta,r)(f), where g is the newform of
  weight 3/2 that corresponds to G under the Shimura correspondence; so these
  components are the multiples of one class by the coefficients of g. The
  proof ([BO], sections 6 and 7) takes functions with such divisors from
  Borcherds products, derives the modularity of the generating series "using
  Serre duality as in" [Bo] (Corollary 6.7), and finds the component by Hecke
  operators and multiplicity one in weight 3/2. It uses no height pairing and
  no L-function of a modular form: [Bo] "says nothing about inner products,
  but instead proves relations between divisors by explicitly constructing
  automorphic forms with known poles and zeros" (introduction), whereas
  [GKZ], Theorem C, is proved with height pairings; [BO] use the formula of
  Gross and Zagier only after Theorem 7.7, for Theorem 7.8. For N = 32, where
  the Jacobian is A and the newform has root number +1 (its L-function does
  not vanish at 1: [Tun], Theorem 3, for d = 1), and Delta = -d0, Theorem 7.7
  says that in the Jacobian tensored with C, that is, up to points of finite
  order, the classes of the twisted Heegner divisors of the discriminants
  -d0 d are the multiples of one class by the coefficients of a form of
  weight 3/2 attached to the newform of level 32. With these coefficients
  expressed by those of Tunnell's forms, which correspond to that newform
  under Shimura's map ([Tun], Theorem 2), and with their parity (5.10), this
  gives the comparison for the points of level 32. (This application is not
  in [BO], and it is not carried out here.)

Here: neither theorem is quoted. The proof goes the second way, through the
modularity of a generating series, for the one curve A of genus one and with
other means at each step:

- 5.7: the generating series is one of numbers, the twisted traces of the
  values of one harmonic function of weight 0; its modularity comes from a
  theta lift with the kernel of Kudla and Millson, in the place of the
  Borcherds lift of forms of weight 1/2.
- 5.8: one linear relation between three coefficients, from the functions on
  Gamma_0(16), in the place of Serre duality, the Hecke operators of
  weight 3/2 and multiplicity one (one Hecke relation in weight 2, at the
  prime 3, is used in 5.11).
- 5.9: a theorem of transcendence, from the criterion of Schneider and Lang,
  turns the relation between the traces into a relation between the points.
  This is the part that the theorem of Scholl plays in [BO], Theorem 5.5, for
  the coefficients of the form of weight 1/2.
- 5.10: the parity of the coefficients, by the arithmetic of a ternary
  quadratic form.

So the comparison is in substance a case of a theorem of the literature, the
twisted theorem of Gross, Kohnen and Zagier, together with the parity of the
coefficients of Tunnell's form. What differs from [TYZ] is the way; what
differs from [Bo] and [BO] are the means. No L-function of an elliptic curve
or of a modular form and no height of a point occurs in the statement or in
its proof; the periods that occur are those of the lattice of A in its
uniformization. (Dirichlet's theorem on primes in arithmetic progressions,
which is proved with Dirichlet L-functions, enters 5.10 through Legendre's
theorem on three squares; see section 6.) The proof has four parts for the
points of level 32 on A (5.7 to 5.10) and an assembly (5.11).

### 5.7 Part 1: the modularity of the twisted traces

`HEEGNER_TRACE_FORM`: for squarefree d0 = 7 (mod 8) and r^2 = -d0 (mod 128)
there is a weakly holomorphic vector valued modular form of weight 3/2 for
the Weil representation of (Z/64, x^2/128) with the components

    sum_{d >= 1} t(d,h) e(d w/128) + p(h) e(-d0 w/128),

p(h) = i sqrt(d0), -i sqrt(d0), 0 for h = r, -r, other (mod 64). Here t(d,h)
(`heegner_twisted_trace`) is the sum, over the classes under Gamma_0(32) of
the forms (a,b,c) of discriminant -d0 d with 32 | a and b = r h (mod 64),
with the genus character of d0, of the values at the roots of `tyz_zeta_hat`,
minus the same sum for b = -r h. `tyz_zeta_hat` is the completed zeta
function zeta(u) - s2 u - (pi/A) cnj(u) of the lattice of A
(`lattice_zeta_hat`) at the Eichler integral of the newform, a harmonic
function on Gamma_0(32)\H with the pole exp(-2 pi i z) at infinity.

In the literature: that the zeta function of the lattice gives a harmonic
Maass form of weight 0 attached to an elliptic curve "was first observed by
Guerzhoy" ([AGOR], introduction). The function is, up to normalization, that
of [AGOR] ((1.5) to (1.8), Theorem 1.1; the completion is Eisenstein's,
(2.2)), who lift it with another kernel to weight 1/2. That traces of the
values of a modular function are the coefficients of a form of weight 3/2 is
Zagier's theorem on the traces of singular moduli, which [BF] generalize by
the theta correspondence (abstract of [BF]). The lift with the kernel of
Kudla and Millson from weight 0 to weight 3/2, with traces as coefficients,
is [BF], Theorem 4.5 (weakly holomorphic functions) and Theorem 7.8 (harmonic
weak Maass forms); the twisted lift is [AE], Theorem 5.5 and Corollary 5.6,
by reduction to [BF], Theorem 4.5. [BF] compute each coefficient, for each
v = Im w, as an orbital integral (Propositions 4.10 to 4.13). These theorems
are stated for functions whose constant terms vanish at all cusps; for other
functions [BF], Theorem 4.5, and [AE], Theorem 5.5, list further terms.

Here: `heegner_theta_lift` is the integral over Gamma_0(32)\H of
`tyz_zeta_hat` against the kernel `theta_km`, a theta series whose
weight (`km_weight`) carries the twist; its transformation laws are proved by
Poisson summation for periodic weights (`THETA_KM_GEN_INVERSION`,
`THETA_KM_INVERSION`). Then:

- Positive coefficients, by unfolding and a mean value property: the integral
  of a harmonic function against the function of Kudla and Millson of a
  definite form is its value at the root (`KM_MEAN_VALUE`,
  `HEEGNER_LIFT_COEFF_TRACE`); compare [BF], Proposition 4.10.
- Holomorphy: the coefficients do not depend on v
  (`HEEGNER_LIFT_COEFF_CONSTANT`): the derivative in v of the kernel is a
  Laplacian in z (`KM_HEAT`; compare [BF2], Theorems 1.3 and 4.4, after Kudla
  and Millson), the function is harmonic, and the boundary terms of Green's
  identity on a cut domain (`GREEN_GAMMA0_32_CUT`) tend to 0, as the sums of
  the twisted Siegel kernel, whose Laplacian is this derivative, decay at all
  cusps (`KM_COEFF_CUSP_ROUTE`: for d0 > 1 the weight has mean value 0 on the
  isotropic forms, `KM_WEIGHT_MEAN`).
- The coefficients of index n <= 0, as limits for v -> +oo: only the
  isotropic forms against the pole contribute, with the Gauss sum i sqrt(d0)
  at n = -d0 (`HEEGNER_LIFT_COEFF_PRINCIPAL`).

Why: `tyz_zeta_hat` has finite limits at the other cusps, the values of the
completed zeta function at w/4, -w/4, i w/4, -i w/4, (1+i) w/4, (1-i) w/4 and
w/2, w = `tyz_period` (`TYZ_ZETA_HAT_CUSP_VALUES`). Four of them are not
zero: the completed zeta function is odd and periodic, so that it vanishes at
the half periods (1+i) w/4, (1-i) w/4 and w/2, and at a point u of order 4
the duplication formula gives it the value -wp''(u)/(4 wp'(u)), which is -1
at the parameter of the point (2,4). (This evaluation is a remark of this
file; the repository does not evaluate the limits, and the proof does not
need them.) So the forms of the theorems for vanishing constant terms ([BF],
Theorem 7.8; [AE], Corollary 5.6) do not apply, and the further terms of
[AE], Theorem 5.5, would have to be evaluated. (Of these, the terms of the
isotropic lines carry a factor that vanishes unless p^2 divides N for every
prime p of Delta: [AE], Proposition 5.4. So they are zero for d0 prime to 32,
in agreement with the formal theorem, in which no such term occurs.) The
formal proof does not pass through these terms: holomorphy is proved
directly, from the decay of the twisted Siegel kernel at all cusps, and with
the order "independent of v, then the limit" the orbital integrals of the
forms of discriminant >= 0 are not evaluated for finite v.

### 5.8 Part 2: the relation between the traces

In the literature: [BO], Corollary 6.7: the generating series of the twisted
Heegner divisors is a cusp form of weight 3/2 with values in the Jacobian. It
is derived from Corollary 6.6 (for a weakly holomorphic form f of weight 1/2
with coefficients in a number field F, the twisted Heegner divisor
y_(Delta,r)(f) vanishes in the Jacobian tensored with F) "using Serre duality
as in" [Bo]; the component of a newform is then found by multiplicity one in
weight 3/2 (Theorem 7.7). [GKZ], Theorem C, is proved with height pairings.

Here: the form of 5.7 is projected to a scalar function F(z) = (1/2) sum_h
chi4(h) f_h(16 z) (`tunnell_projection`), and (`TUNNELL_PROJECTION_IDENTITY`)

    F = kappa H1 P(x) + sigma H1 + sigma1 eta^3,

where H1 = eta(z) eta(2z) theta(z) is the part of Tunnell's form with the
exponents 1 (mod 8), with the coefficients `tunnell_sum (8n + 1)`/2
(`tunnell_h1`, `TUNNELL_H1_QSERIES`), x is the Hauptmodul of Gamma_0(16), P a
polynomial with integer coefficients, kappa = +-i sqrt(d0), and sigma, sigma1
are complex numbers. For the proof, F/H1 - kappa P(x) is invariant under
Gamma_0(16), bounded at five cusps and has at most a pole of order 1 at the
sixth; such a function is a + b u for one function u
(`Modular/hauptmodul_16.ml`), and H1 u = eta^3. Three coefficients eliminate
sigma and sigma1 (`TUNNELL_TRACE_RELATION`):

    8 chi4(h) t(d1,h) - (3s + 2e) t(1,1) + (s - 2e) t(9,3) = b i sqrt(d0)

with s = `tunnell_sum d1` and integers e, b. Why: one relation between three
coefficients is needed, and for it a statement on the functions of
Gamma_0(16) suffices. No Hecke operators in half-integral weight, no Shimura
correspondence and no duality are used. The integer e belongs to eta^3; it is
removed in 5.11. (In the notation of [Tun], p. 327, and with 8z for z: H1 is
the form g theta_8, and eta^3 is 2 g theta_32 - g theta_8, a theta series
with the character of conductor 4; the forms of that type are the ones set
aside for Shimura's map, [Tun], p. 326.)

### 5.9 Part 3: from the relation to a point of finite order

In the literature: [BO], Theorem 3.2 (Scholl): for a divisor D of degree 0 on
a curve over a number field, the canonical differential of the third kind of
D is defined over that field if a nonzero multiple of D is principal, and is
not defined over the algebraic numbers otherwise; the proof rests on results
of Waldschmidt on periods of differentials of the third kind. With the
q-expansion principle (Theorem 3.3) and a lift of forms of weight 1/2 to
Green functions on X_0(N), [BO], Theorem 5.5: a multiple of a twisted Heegner
divisor is principal iff the coefficients c+(|Delta| n^2/4N, rn/2N), n >= 1,
of the form of weight 1/2 are algebraic.

Here: the curve is A, of genus one, and the theorem is one on elliptic
functions (`WEIERSTRASS_THIRD_KIND_TORSION`): for a lattice with algebraic
g2, g3, points a_i with wp(a_i) algebraic, integers n_i with sum 0 and
G(u) = exp(c u) prod sigma(u - a_i)^(n_i): if c - sum n_i zeta(a_i) is
algebraic and the multiplier of one period l <> 0 is algebraic, then a
nonzero multiple of sum n_i a_i is a period. It is proved from the criterion
of Schneider and Lang (`SCHNEIDER_LANG_EXPLICIT`; see [W2], Theorem 3.4, here
for quotients of entire functions), applied to wp and G at the points u0 + j
l; for one point compare [W1], Theorem 22 and Corollary 23, on the periods of
elliptic integrals of the third kind. (Results of Waldschmidt of this kind
are what the theorem of Scholl rests on: [BO], before Theorem 3.2.)
`X032_TRACE_TORSION` applies it to the parameters a_i of points of H and
their complex conjugates b_i: c - sum is minus the combination of the values
of the completed zeta function, and the multiplier of l = (1 + i) `a32_omega`
is 1, because l and the sum of the n_i (a_i - b_i) are purely imaginary. So
if an integer combination of differences
`tyz_zeta_hat`(z) - `tyz_zeta_hat`(-cnj z), at points z with algebraic image
P(z) in A, is an algebraic number, the same combination of the P(z) - cnj
P(z) has finite order. The relation of 5.8 is of this kind; with y(d,h) the
twisted sum of the points over the classes with b = r h
(`heegner_twisted_point`) and y' = y - cnj y,

    8 y'(d1,h) - (3s + 2e) y'(1,1) + (s - 2e) y'(9,3)

has finite order (`HEEGNER_TWISTED_POINT_TORSION`). Why: on a curve of genus
one the function with a given divisor is explicit. One algebraic number, and
one multiplier that is 1 by symmetry, take the place of all the coefficients
and of the q-expansion principle. The theorem of Scholl is not formalized;
for the curve A, `WEIERSTRASS_THIRD_KIND_TORSION` does the work of its second
half.

### 5.10 Part 4: Tunnell's form and the genus sums

`TUNNELL_GENUS_PARITY`: for squarefree d = 1 (mod 8),
`tunnell_sum d` = 2 * 2^omega(d) * l with an integer l of the parity of
`tyz1_genus_sum genus_class_number d`. `tunnell_sum n` is the sum of (-1)^z
over the solutions of 2x^2 + y^2 + 8z^2 = n.

In the literature: by [Tun], Theorem 3, L(E^d, 1) = a(d)^2 beta d^(-1/2)/4
for odd squarefree d, where a(d), the coefficient of Tunnell's form, is the
number of solutions of 2x^2 + y^2 + 32z^2 = d minus half the number of
solutions of 2x^2 + y^2 + 8z^2 = d, and beta is the real period; the proof
uses a theorem of Waldspurger. As `tunnell_sum d` = 2 a(d) for odd d, the
definition of L(n) in [TYZ] gives L(d) = +-a(d)/2^omega(d): the integer l is
+-L(d), and the theorem is the statement of [TYZ], Theorem 1.1, for
d = 1 (mod 8), which they prove with the Waldspurger formula (5.1). (This
relation of l to L(d) is a remark of this file; it is not a theorem of the
repository, and nothing depends on it.)

Here: neither L(E^d, 1) nor L(d) occurs. The proof is the induction of [TYZ],
section 2.3, on the sets V(n) of the solutions: in the place of the quadratic
periods are the sums T_d(m) of the signs over V(d m) twisted by c_d, the
product over the primes p of d of the class of a vector among the isotropic
vectors modulo p (`cone_class`). It uses:

- 2 T_d(m) = T_d(1) `tunnell_sum m` (`TUNNELL_TWISTED_SUM`), in the place of
  [TYZ], Theorem 2.1: the series of the twisted sums is proportional to that
  of the untwisted ones, the quotient being invariant under Gamma_0(4) and
  bounded at the three cusps (`GAMMA0_4_INVARIANT_CONSTANT`);
- a product formula for the classes over the primes of n
  (`CONE_PRODUCT_FORMULA`): each class is a Hilbert symbol, and the formula
  is Hilbert's reciprocity law;
- the number 4 * 2^omega(n) * g(n) of the solutions (`TUNNELL_VECTOR_COUNT`),
  from Gauss's theorem on three squares (`THREE_SQUARES_CLASS_COUNT`), in the
  place of [TYZ], Proposition 2.3. The proof of Gauss's theorem starts from
  Legendre's theorem on three squares (`LEGENDRE_THREE_SQUARES`), and that
  rests on Dirichlet's theorem on primes in arithmetic progressions.

Why: 5.8 produces the numbers `tunnell_sum d` as coefficients of a modular
form; their parity is then a statement on a ternary quadratic form, and no
L-value of an elliptic curve is needed to state or to prove it.

### 5.11 The assembly

The Hecke operator T_3 annihilates the newform of level 32
(`TYZ_FORM_HECKE_ZERO`, `Congruent/hecke3.ml`, by Sturm's bound), hence
y(9,3) = -y(1,1) (`HEEGNER_TWISTED_POINT_HECKE_3`; for the action of the
Hecke operators on Heegner divisors compare [BO], (7.3), and [GKZ]), and e
drops out of 5.9. Complex conjugation maps y to -y + k (2,4)
(`HEEGNER_TWISTED_POINT_CNJ`, `Congruent/heegnersums32.ml`), and
s = 2 * 2^omega(d1) l by 5.10; so y(d1,h) - 2^omega(d1) l y(1,1) has finite
order (`HEEGNER_TWISTED_POINT_COMPARISON`). By the dictionary between classes
of forms and ideal classes (`Congruent/heegnersums32.ml`) this is the
comparison for the points of level 32, with M = 1
(`HEEGNER_COMPARISON32_X0`); the 2-isogeny carries it to level 64, and that
is `HEEGNER_COMPARISON_Y0` (the lemmas on the isogeny are in
`Congruent/comparison32.ml`). The theorems named here without a file are in
`Congruent/comparison.ml`.

## 6. What the proof rests on, and what it does not use

Other large theorems of the repository:

- The abc conjecture. It is a theorem here (`ABC_RATIONAL_REDUCTION`,
  `ABC/abc_rational_deduction.ml`), and the bound is a theorem of
  `ABC/abc_app_odd_radical.ml`. The formalization in the directory `ABC/`
  follows the Lean proof of OpenAI and its preprint on the abc conjecture of
  11 December 2026 (`doc/ROUTE_ABC.md` compares them); that is [OAI2], the
  source from which [BB2] take abc.
- The Green-Tao theorem in a residue class, `GREEN_TAO_RESIDUE_CLASS`, and
  the instance `GREEN_TAO_CLASS_17_MOD_56` (`Sieve/gt_residue_class.ml`), which
  `H10/complete.ml` cites. It is derived
  there from the theorem of Green and Tao for sets of primes of positive
  relative upper density (`GREEN_TAO_DENSE`) and the prime number theorem for
  arithmetic progressions.
- The DPRM theorem (`Elliptic/mrdp.ml`), in section 3, point 6. The
  undecidability of Hilbert's tenth problem over Z, in the form
  `H10Z_NONSOLVABLE_NOT_SIGMA1` (`Elliptic/h10zundec.ml`: no Sigma-1
  definable set d is such that the code of f lies in d iff f has no integer
  zero), is not used by the theorems of `H10/hilbert_tenth_over_q.ml`:
  `H10Q_NOT_SIGMA1` (`H10/undecidability.ml`) uses it, through the reduction
  of that file.

General theorems used in sections 3 to 5: Dirichlet's theorem on primes in
arithmetic progressions (`100/dirichlet.ml`; through `REALIZE_LEGBITS_MOD8`
in section 4 and in 5.3, through the torsion of the curves y^2 = x^3 - D^2 x
in the 2-descent of section 4 (`Elliptic/cmtorsion.ml`), and through
`LEGENDRE_THREE_SQUARES` in 5.10; in section 3 it is behind
`RAT_PINT_3_DIOPHANTINE`, through the theorem of Hasse and Minkowski), the
Frobenius density theorem (`ANT/frobenius_density.ml`), the criterion of
Schneider and Lang (`Baker/schneider_lang.ml`), Hilbert's reciprocity law
(`Elliptic/hilbert.ml`), Gauss's theorem on three squares, the principal
genus theorem (`Elliptic/genustheory.ml`), and the integrality of singular
moduli (`KLEIN_J_QUADRATIC_INTEGRAL`).

Not used:

- L-functions of elliptic curves and of modular forms, the formulas of
  Gross-Zagier, of Yuan-Zhang-Zhang and of Waldspurger, the theorem of
  Kolyvagin, and heights of Heegner points. Zeta and L-functions of other
  kinds do enter: the Dirichlet L-functions in
  Dirichlet's theorem, the Dedekind zeta function in the Frobenius density
  theorem, the prime number theorem and the prime number theorem for
  arithmetic progressions in the Green-Tao theorem for a residue class, and
  the values of the Riemann zeta function at even integers in the Eisenstein
  series of `Modular/eisenstein.ml`. (`Modular/lfunction_level.ml` is loaded;
  what is kept of it is a criterion for cusp forms in which no L-function
  occurs, `IN_CUSP_FORMS_GROWTH`.) Heights enter outside section 5: the
  heights of rational numbers in the height bound of section 3, point 4; the
  heights of the coordinates of the points of the model
  (`H10_PT_COORD_HEIGHT`, as in [BB1], Lemma 5.5), whose growth comes from
  the canonical height on E(F) (`H10_CANHEIGHT_GROWTH`), and a point of least
  canonical height in the 2-descent of section 4 (`CGD_MINIMAL_POINT`).
- Class field theory. The repository has files on it, for instance
  `FLT/idelic_reciprocity.ml` and `FLT/cft_artin.ml`; none of them is among
  the files that `H10/hilbert_tenth_over_q.ml` loads (for
  `ANT/ray_class_group.ml` see 5.4).
- The theorems of Gross-Kohnen-Zagier and of Scholl as such: the cases that
  are needed are proved directly (5.6 to 5.9). Nor the Shimura
  correspondence, Shimura curves or Faltings heights.

## 7. What is not proved

- Of [TYZ]: only "first sum odd ==> congruent number" for squarefree
  D = 7 (mod 8). Not the numbers L(n) and rho(n), the integrality of L(n),
  Theorem 1.1 as a statement on L-values, the second sum of Theorem 1.4, the
  classes n = 5, 6 (mod 8), nor any statement on ranks, analytic ranks or
  Tate-Shafarevich groups.
- The criterion for D = 5 (mod 8), from which [BB1] derive their points, and
  that derivation: of its construction the repository has what the proof
  for D = 7 (mod 8) uses (section 4). Of [BB1], Theorem 2.3, nothing beyond
  the rational-point assertion for one n.
- The twisted theorem of Gross, Kohnen and Zagier ([BO], Theorem 7.7) as a
  statement on all twisted Heegner divisors, for level 32 or in general: only
  the relation of 5.11 between the points of the discriminants -d0 d1 and
  -d0. Not the theorems of [BF] and [AE] on theta lifts in general: the lift
  of the one function `tyz_zeta_hat` for level 32.
- The relation of `tunnell_sum d` to L(E^d, 1) and to the number L(d) (5.10):
  it is a remark of this file, not a theorem of the repository.
- A main theorem of complex multiplication beyond the congruence of 5.4; the
  field of definition of the Heegner points.
- Of [BB1]: the definition by intervals (Definition 1.1, (1.3), Lemma 4.2),
  Proposition 3.1 and Corollary 1.2 (the recursively enumerable subsets of
  Q^r are Diophantine; degree four; fields elementarily equivalent to Q;
  varieties). The remark on Mazur's conjecture is proved outside this
  proof, from `H10Q_INTEGERS_POLYNOMIAL`: `MAZUR_CONJECTURE_FALSE`
  (`Extras/mazur_conjecture.ml`; README.md has the statement and says what
  is not formalized). Of [BB2] only the steps named in section 3 are used;
  its theorems on number fields are not part of this proof.
- An explicit definition: the base point of the model is fixed by the choice
  operator, the constants of the relations (m0, m1, N3, C, the multiple m of
  point 1) are given by existence statements, and the polynomial of
  `H10Q_INTEGERS_POLYNOMIAL` has no stated degree.
- By `H10/hilbert_tenth_over_q.ml`: the undecidability of Hilbert's tenth
  problem over Q, the classical consequence of its first theorem.
  `H10/undecidability.ml` proves it on top of that file (section 1), in the
  form "not Delta-1", not in terms of machines.

## 8. Sources

- [AE] C. Alfes, S. Ehlen, Twisted traces of CM values of weak Maass forms,
  J. Number Theory 133 (2013), 1827-1845; arXiv:1108.3961.
- [AGOR] C. Alfes, M. Griffin, K. Ono, L. Rolen, Weierstrass mock modular
  forms and elliptic curves, arXiv:1406.0443.
- [BB1] M. Bhargava, A. Burungale, A Diophantine definition of Z in Q,
  arXiv:2611.16130.
- [BB2] M. Bhargava, A. Burungale, Hilbert's tenth problem over number
  fields, arXiv:2612.08971.
- [BB3] M. Bhargava, A. Burungale, Hilbert's tenth problem, Pheidas
  predicates and congruent number elliptic curves, preprint (so cited in
  [BB2]; the copy used is dated 5 December 2026).
- [BF] J. H. Bruinier, J. Funke, Traces of CM values of modular functions, J.
  Reine Angew. Math. 594 (2006), 1-33; arXiv:math/0408406.
- [BF2] J. H. Bruinier, J. Funke, On two geometric theta lifts, Duke Math. J.
  125 (2004), 45-90; arXiv:math/0212286.
- [Bo] R. E. Borcherds, The Gross-Kohnen-Zagier theorem in higher dimensions,
  Duke Math. J. 97 (1999), 219-233; arXiv:alg-geom/9710002.
- [BO] J. H. Bruinier, K. Ono, Heegner divisors, L-functions and harmonic
  weak Maass forms, Ann. of Math. 172 (2010), 2135-2181; arXiv:0710.0283.
- [GKZ] B. Gross, W. Kohnen, D. Zagier, Heegner points and derivatives of
  L-series. II, Math. Ann. 278 (1987), 497-562.
- [Gross] B. Gross, Heegner points on X_0(N), in: Modular forms (Durham,
  1983), Horwood, Chichester, 1984, 87-105.
- [Hasse] H. Hasse, Neue Begruendung der komplexen Multiplikation. Erster
  Teil: Einordnung in die allgemeine Klassenkoerpertheorie, J. Reine Angew.
  Math. 157 (1927), 115-139.
- [KPV] A. Kozachinskiy, H. Pasten, X. Vidaux, Why should Z be Diophantine in
  Q?, arXiv:2611.17124.
- [Mon] P. Monsky, Mock Heegner points and congruent numbers, Math. Z. 204
  (1990), 45-68.
- [OAI] OpenAI, Hilbert's tenth problem over the rational numbers,
  manuscript, 6 October 2026.
- [OAI2] OpenAI, The abc conjecture, manuscript, 11 December 2026 (so cited
  in [BB2]; not read for this file).
- [PV] H. Pasten, X. Vidaux, On Hilbert's tenth problem for number fields,
  arXiv:2611.24748.
- [Smith] A. Smith, The congruent numbers have positive natural density,
  arXiv:1603.08479.
- [Tian] Y. Tian, Congruent numbers and Heegner points, Cambridge J. Math. 2
  (2014), 117-161; arXiv:1210.8231.
- [Tun] J. B. Tunnell, A classical Diophantine problem and modular forms of
  weight 3/2, Invent. Math. 72 (1983), 323-334.
- [TY] F.-T. Tu, Y. Yang, Defining equations of X_0(2^(2n)),
  arXiv:math/0702401.
- [TYZ] Y. Tian, X. Yuan, S.-W. Zhang, Genus periods, genus points and
  congruent number problem, Asian J. Math. 21 (2017), 721-774;
  arXiv:1411.4728.
- [W1] M. Waldschmidt, Elliptic functions and transcendence, chapter 7
  (pp. 143-188) of: Surveys in Number Theory, Springer, 2008 (the book as
  `Baker/weierstrass_third_kind.ml` cites it).
- [W2] M. Waldschmidt, Auxiliary functions in transcendental number theory,
  arXiv:0908.4024.

Cited from the reference lists of these papers, not read for this file: [GT]
B. Green, T. Tao, The primes contain arbitrarily long arithmetic
progressions, Ann. of Math. 167 (2008), 481-547; [vKK] R. von Kanel, A. Kret,
Integral points on coarse Hilbert moduli schemes, arXiv:2307.06944; the works
of Gross-Zagier, Yuan-Zhang-Zhang, Waldspurger and Kolyvagin, references [9],
[33], [31], [16] and [17] of [TYZ], and those of Heegner and of Birch and
Stephens, references [10] and [1] there; Zagier's "Traces of singular
moduli", reference [25] of [BF] and [Zag02] of [AE]; the papers of Langevin
and of Granville on the radical of the values of a binary form, as the header
of `ABC/abc_app_odd_radical.ml` cites them; the papers of Guerzhoy,
references [39] and [40] of [AGOR] (the observation of Hashimoto is reported
in [TY] without a reference); the papers of Kudla and Millson, references
[18] and [19] of [BF], and of Redei, reference [21] of [TYZ]; and the papers
of Scholl and of Waldschmidt behind [BO], Theorem 3.2.

## 9. The files

Every file says in its header what it holds; the header of
`H10/hilbert_tenth_over_q.ml` reads the six final statements. `H10/check.ml`
loads that file and prints the six theorems and, of the files below it,
`H10_HEIGHT_BOUND`, `GREEN_TAO_CLASS_17_MOD_56`, `CONGRUENT_TWIST_POINTS`,
`TYZ7_GENUS_CRITERION` and `ABC_RATIONAL_REDUCTION`, each with the number of
its hypotheses, and the axioms. The other files of `H10/`, each after the
files of the directory that it needs:

    H10/zterm.ml            a Diophantine subset of Q is the projection of
                            the zero set of one polynomial
    H10/inputs.ml           the height bound, as a definition (point 4)
    H10/contact.ml          contact primes and heights of rationals
    H10/lfield.ml           the field L = Q(sqrt 2, i)
    H10/lcurve.ml           the two curves over L
    H10/defs.ml             the model and the relations: definitions only
    H10/model.ml            the model of the integers on the curve (point 1)
    H10/diocalc.ml          a calculus of Diophantine conditions over Q on
                            elements of L
    H10/diopoints.ml        the points of the model and their addition are
                            Diophantine over Q
    H10/diogadget.ml        so are the relations of the gadget
    H10/lprimes.ml          the primes of L and the norm from L to Q
    H10/twiststars.ml       two stars of primes: the construction in the
                            proof of [BB1], Theorem 2.3, and its descent
                            systems (section 4)
    H10/twistgenus.ml       the parts of the computation of its genus sum
                            that the files for D = 7 (mod 8) use
    H10/twistpoints.ml      the number of a setup of two stars
    H10/twist7stars.ml      two stars and one more prime: the descent
                            systems for D = 7 (mod 8)
    H10/twist7moves.ml      the cancellation in the genus sum
    H10/twist7genus.ml      the genus sum is odd
    H10/twist7points.ml     the rational points: CONGRUENT_TWIST_POINTS
    H10/sqdenom.ml          the criterion for square denominators ([BB1],
                            Lemma 2.2)
    H10/gadget.ml           soundness of the condition (point 3)
    H10/localcomp.ml        local completeness of the congruence test
    H10/complete.ml         completeness of the condition and of the test
                            relation (point 5)
    H10/squaring.ml         the height bound; squaring of indices
    H10/integers.ml         the integer behind a point (point 6)
    H10/dioph.ml            the Diophantine relations

`H10/undecidability.ml`, the reduction of the problem over Z to the problem
over Q (section 1), stands on top of `H10/hilbert_tenth_over_q.ml`, which
does not load it; `H10/check_undecidability.ml` loads it and prints
`H10Q_REDUCTION`, `H10Q_NOT_SIGMA1` and `H10Q_NOT_DELTA1`.

The 56 files `Congruent/*.ml` prove the criterion of section 5. The theorems
of the diagram of section 2 and of the parts of section 5 are in these files:

    5.3   TYZ7_ABSTRACT_INDUCTION         Congruent/induction.ml
          HEEGNER_TRACE_INFINITE_ORDER    Congruent/criterion.ml
    5.4   HEEGNER_HASSE_CONGRUENCE        Congruent/hasse_congruence.ml
          HEEGNER_POINTS_Y0               Congruent/heegnergalois.ml
    5.5   X032_UNIFORMIZATION             Congruent/uniformization.ml
    5.7   HEEGNER_TRACE_FORM              Congruent/heegnertraceform.ml
    5.8   TUNNELL_TRACE_RELATION          Congruent/traceidentity.ml
    5.9   X032_TRACE_TORSION              Congruent/tracetorsion.ml
    5.10  TUNNELL_GENUS_PARITY            Congruent/tunnellparity.ml
    5.11  HEEGNER_COMPARISON_Y0,          Congruent/comparison.ml
          TYZ7_GENUS_CRITERION

The theta functions of 5.5 are in `Modular/`, the elliptic curves and
Diophantine sets of sections 3 and 4 in `Elliptic/`, the theorem of Schneider
and Lang in `Baker/`; `doc/LAYOUT.md` lists the directories.
