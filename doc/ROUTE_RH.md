RH: the route of the proof of the Riemann hypothesis, compared with the
preprint and with the Lean proof
=======================================================================

This file follows the proof of the first theorem of
`RH/riemann_hypothesis.ml`, the Riemann hypothesis, from the final
statement down to its inputs and says, step by step, where it follows the
preprint [ERH], where it follows the Lean proof [L] from which it was
ported, and where it goes its own way. What each file holds is said in
its header; here theorems are named where a reader may want to find a
step.

It is one of four documents. The foundation document
(`doc/ROUTE_TENSOR.md`) describes arithmetic tensor geometry, the
calculus on which this proof stands together with the proofs of the
extended Riemann hypothesis, of the abc conjecture and of Beal's
conjecture. The ERH document (`doc/ROUTE_ERH.md`) follows the proof for
the Dedekind zeta function of every number field and the forms of the
generalized Riemann hypothesis that are derived from it; the Riemann
hypothesis is proved there a second time, as the case of the field Q. The
abc document (`doc/ROUTE_ABC.md`) follows the proof of the abc
conjecture. This file, `doc/ROUTE_RH.md`, is the RH document: it
describes of the foundation only what the proof takes from it (section
8). `doc/ROUTES.md` is an overview of these four and of the documents of
two more proofs.

Names in backquotes are names of this repository or of HOL Light
(theorems, constants, types, files; a path with a star stands for the
files of that pattern); names in single quotes are declarations of [L],
each named with the file that declares it. The files of [L] are cited by
their paths below lean/OAI/NumberTheory/ExtendedRiemannHypothesis (so
Primes/Scale.lean); a path that starts elsewhere is given from a
directory that the text names. Papers are cited by the keys of section
11, in their own numbering. Remarks of this file, not statements of a
source, are marked as such.

The proof was ported from [L]. The rule of the port was one HOL Light
file for one Lean module, named by the path of the module, and theorems
named after the Lean declarations that they port. So "the proof follows
[L]" below means: the same lemmas in the same files, in the encodings of
sections 3 and 8. This was checked for the theorems that this file names,
against the declarations of [L] that it names, and for the files by their
names (section 10); below the theorems named it is the rule under which
the files were written. The repository has of each file what the theorems
that `check.ml` prints need: a definition or theorem on which none of
them depends was taken out (`doc/LAYOUT.md`, section 5, has the rule and
its exceptions), so that a file may hold less than its Lean module. Where
the proof leaves [L] it is said, with the reason where one is known. By
the record of the port (section 11) some statements of the port turned
out false or unprovable as they were first written; every case was an
error of the port, and no gap was found in [L] or in [ERH].

## 1. What is proved

`RH/riemann_hypothesis.ml` proves, with no hypothesis:

    RH_MAIN_RIEMANN_HYPOTHESIS
     |- rh_riemann_hypothesis

where `RH/rh_rational.ml` defines

    rh_riemann_hypothesis <=>
        !s. riemann_zeta s = Cx(&0) /\ &0 < Re s /\ Re s < &1
            ==> Re s = &1 / &2

Every zero of the Riemann zeta function in the open strip 0 < Re s < 1
has real part 1/2. The file then derives the form for all zeros:

    RH_MAIN_RIEMANN_ZETA_ZEROS
     |- !s. riemann_zeta s = Cx(&0) /\
            ~(?n. s = --Cx(&2) * (Cx(&n) + Cx(&1)))
            ==> Re s = &1 / &2

Every zero other than -2, -4, ... has real part 1/2. It is one step from
the first theorem: by `RH_NONTRIVIAL_ZERO_IN_STRIP` (`RH/rh_rational.ml`)
a zero that is not one of these lies in the open strip. The load of
`RH/riemann_hypothesis.ml` ends with the three axioms of HOL Light, and
the two theorems have no hypotheses (`RH/check.ml` loads the proofs of
the RH family and prints their theorems, each with the number of its
hypotheses, and the axioms). This file follows the proof of the first,
and that is the theorem meant below where none is named.

The definition behind the statement. The constant `riemann_zeta`
(`Multivariate/zeta.ml`) is `hurwitz_zeta` at the first argument 1, and
`hurwitz_zeta` at a and s is the inverse of s - 1 plus the limit of the
Euler-Maclaurin approximations `hurwitz_zeta_em`: the Riemann zeta
function on the whole plane, a total function. Since the inverse of 0 is
0 in HOL Light, its value at the pole is the constant term of the Laurent
series, Euler's constant (`RIEMANN_ZETA_1`); it is not 0 (`ZETA_NONZERO`
of `100/pnt.ml` covers the closed half-plane Re s >= 1, the point 1
included).

Comparison with the sources.

- [ERH], Theorem 1.1, is the hypothesis for the Dedekind zeta function of
  every number field: every zero in the strip 0 < Re s < 1 lies on the
  line Re s = 1/2. For the field Q the Dedekind zeta function is the
  Riemann zeta function, and `rh_riemann_hypothesis` is that case.
- [L] states the theorem for a number field as 'CriticalLine'
  (Rational.lean): there is an entire function g with g(1) not 0 that
  agrees with (s - 1) zeta_K(s) on Re s > 1 and has its zeros of the
  strip on the line. Its theorem 'riemannHypothesis' (Main.lean) is the
  proposition 'RiemannHypothesis' of the library that [L] uses, derived
  by 'CriticalLine.riemannHypothesis' (Rational.lean); as that proof
  reads, the proposition is about every zero s of the zeta function other
  than s = -2(n + 1) for a natural number n and s = 1. The repository has
  the statement of 'CriticalLine' for Q as a constant,

      rh_critical_line <=>
          ?g:complex->complex.
              g holomorphic_on (:complex) /\
              ~(g(Cx(&1)) = Cx(&0)) /\
              (!s. &1 < Re s ==> g s = (s - Cx(&1)) * riemann_zeta s) /\
              (!s. &0 < Re s /\ Re s < &1 /\ g s = Cx(&0)
                   ==> Re s = &1 / &2)

  (`RH/rh_rational.ml`), with `RH_CRITICAL_LINE_EQ_RIEMANN_HYPOTHESIS`:
  it is equivalent to `rh_riemann_hypothesis`. The comparison of section
  3 proves `rh_critical_line`, as [L] does.
- The form for all zeros. The second theorem of `RH/riemann_hypothesis.ml`,
  `RH_MAIN_RIEMANN_ZETA_ZEROS`, is the form of 'RiemannHypothesis', the
  proposition that Main.lean proves: every zero other than -2, -4, ...;
  the exception of that proposition at s = 1 is not needed, since the
  value there is not 0. `RH/grh_main.ml` has the same statement a
  second time (`ERH_GRH_RIEMANN_HYPOTHESIS`), and once more with the
  zeros excluded written as -2n (`ERH_GRH_RIEMANN_ZETA_ZEROS`). They are
  derived there from the generalized Riemann hypothesis for Dirichlet
  L-functions, not from the theorem of this file; the ERH document
  describes them.
- The second proof. `RH/extended_riemann_hypothesis.ml` proves the same
  statement again, `ERH_MAIN_RIEMANN_HYPOTHESIS`, as the case K = Q of
  its theorem for number fields; it does not load
  `RH/riemann_hypothesis.ml`. [L] has only this way: its proof is one
  argument for every number field. The proof of this file is that
  argument with the field specialized to Q in the port: no Galois group,
  no Frobenius class, the integers for the ring of integers, the primes
  for the places. The modules of [L] were ported in this form, and those
  whose port was not general as it stood got a second version
  `RH/erh_*.ml` for the general proof. Of the 552 files of this proof,
  535 are loaded by `RH/extended_riemann_hypothesis.ml` as well; the 17
  others are the top file and 16 files that have such a second version,
  of the same name with the prefix erh_ (among them
  `RH/rh_primes_theorem.ml`, `RH/rh_activation_theorem.ml`,
  `RH/rh_clock_digit.ml`, and `RH/rh_primes_zeta.ml`, where the proof for
  Q leaves [L]: section 4).

Not proved by these theorems: the quantitative forms of the two bounds
of [ERH] and its other results. See section 9.

## 2. The proof in one page

    RH_MAIN_RIEMANN_ZETA_ZEROS                  RH/riemann_hypothesis.ml
     |  RH_NONTRIVIAL_ZERO_IN_STRIP: a zero other than -2, -4, ... lies
     |  in the open strip (RH/rh_rational.ml)
    RH_MAIN_RIEMANN_HYPOTHESIS                  RH/riemann_hypothesis.ml
     |  RH_CRITICAL_LINE_RIEMANN_HYPOTHESIS: the critical line ==> RH
     |  (RH/rh_rational.ml)
    RH_CRITICAL_LINE_OF_COMPARISON     RH/rh_comparison_critical_line.ml
     |  by contradiction, as the Lean 'critical_line_of_comparison'
     |  (Comparison/CriticalLine.lean)                       [section 3]
     +-- RH_PRIMES_PRIME_TARGET     zero off the line => frequent prime
     |    |  excess (RH/rh_primes_theorem.ml)               [section 4]
     |    +-- RH_PRIMES_THEOREM_VIOLATING_ZERO, RH_PRIMES_ZETA_FN_RESIDUE
     |    +-- RH_PRIMES_GAUSSIAN_EXPLICIT, RH_PRIMES_SELECTS,
     |        RH_PRIMES_ROUND_STATEMENT       ([ERH] Lemma 3.5, sec 3.4)
     +-- RH_HAS_DIGIT_PRIMES        digit primes q > n (Bertrand)
     +-- RH_ARITHMETIC_BOUND        under excess, gain per lane bounded
     |    |  ([ERH] Thm 5.5; RH/rh_activation_theorem.ml)   [section 5]
     |    +-- RH_COLD_PRICE_EXISTS_PF     one geometric tensor functional
     |    |     with the product formula ([ERH] Thm 4.2)     [section 8]
     |    +-- RH_COLD_PRICE_PRODUCT_FORMULA_AT_EXISTS_REDUCTION
     |    |     the functional at the digit prime ([ERH] Lemma 4.3)
     |    +-- RH_ACTIVATION_LOW_SENSORS_LAW, RH_ACTIVATION_HIGH_LAW,
     |    |   RH_ACTIVATION_EXTRACTION_LAW     ([ERH] 12.1 to 12.3)
     |    +-- RH_PRIMES_CHEBOTAREV        (Mertens and Bertrand, for Q)
     +-- RH_GAIN_LOWER_BOUND        admissible families of unbounded gain
          |  ([ERH] Thm 5.6; RH/rh_comparison_unbounded_gain.ml)
          |                                                  [section 6]
          +-- RH_DIGIT_SUM_UNBOUNDED_GAIN_OF_DIGIT_CIRCUITS ([ERH] sec 14)
          +-- RH_HAS_DIGIT_CIRCUITS <- RH_CLOCK_DIGIT ([ERH] 13.2, 20.1)
               +-- RH_RESONANCE_PULSE     low digits, high seeds (17.1)
               |    +-- RH_REFLECTION_MIRROR_MIRROR_BOUND     (Thm 16.1)
               |    +-- RH_RESONANCE_PULSE_SATURATION           (sec 18)
               +-- RH_FAN_SPLITTING       (sec 15; in the pulse theorem
               |                          and in RH_CLOCK_REALIZATION)
               +-- RH_CLOCK_UPGRADE_DIGIT the high digits     (Thm 20.1)

The argument, in a summary of this file (this paragraph and the next,
after the outline that [ERH] gives for Q in its Sections 1.2 and 2; the
words are this file's, not the paper's). The model is Stepanov's method
for counting the points of a curve over a finite field, in Bombieri's
form: an auxiliary function vanishes to a high order at the points that
are counted, and its degree bounds their number. Here primes p are
counted, with the weight d_p log p, d_p = (p - 1)/p^2; the auxiliary
object is a tensor with integer entries; the order of vanishing is
replaced by divisibility, the degree by the size at the infinite place,
and the equality of the numbers of zeros and of poles by a product
formula for tensors. The functionals of that formula are those of
arithmetic tensor geometry: a geometric tensor functional H gives a real
number to a tensor whose indices are placed at points of the plane, and
it has a counterpart J over the field of q elements (here both are cold
prices: section 8).

If the hypothesis fails, the functional equation gives a zero with real
part between 1/2 and 1, and from it, for a fixed prime q and at
arbitrarily large scales X, a union of intervals of logarithmic length
at most log q on which the weighted number of primes exceeds log q by at
least m^(-1 + xi), for a whole band of dilations of the union (section
4). Here m, a power of q of the size X^(1/2 - delta), is the
multiplicity with which the primes will be counted. The tensors of the
comparison are given by integer-valued functions on a finite set of
labels: low signals, of which residues modulo q are copied to prescribed
points, and n outputs (lanes), which are copied exactly. For such a
tensor T, with T+ the tensor with all the copies and B_low an allowance
for the residue copies, the excess per output is

    e(T) = (J(T+) - H(T) - B_low) / n

([ERH], (5.1); here the gain per lane, `rh_gain`). Two bounds for it
contradict each other. If the excess of primes holds, then e(T) is at
most o(1) for every admissible family of tensors ([ERH], Theorem 5.5, the
arithmetic bound): the product formula is applied to tensors built from
powers of the outputs, and the congruence z^p = z modulo p gives each
prime of the union the multiplicity m. And without any hypothesis on
primes there is an admissible family with e(T) at least c A - o(A), A the
number of extra digits to the base q in each output and c > 0 fixed
([ERH], Theorem 5.6, the geometric construction): here the congruence b^m
= b modulo q for a digit b is what allows an m-th power in the place of a
digit. Admissibility ([ERH], Definition 5.3) consists of bounds for the
sizes and of the tag test, a condition on all virtual spectral algebras
(Definition 5.1) that can be verified in the construction without the
value of any functional at a prime p.

There are three texts.

- [ERH] proves the hypothesis for every number field. Its Section 3
  (the excess of primes) is written for a Galois field with a class of
  Frobenius elements; Sections 4 and 5 state the product formula and the
  two bounds; Parts II and III prove the arithmetic bound, Parts IV to
  VI the construction.
- [L] proves 'dedekindZeta_criticalLine' (Main.lean) for every number
  field from four propositions, joined by 'critical_line_of_comparison'
  (Comparison/CriticalLine.lean). It follows [ERH] with the changes
  that the headers of its modules list; its modules cite the statements
  of [ERH] by the labels of the LaTeX source (section 10).
- This repository. The route of [L] for the field Q: 552 files of `RH/`
  (the top file, the 526 files `RH/rh_*.ml` and the 25 files
  `RH/oai_*.ml`; the 12 files `RH/rh_price_*.ml` and the 25 are of the
  calculus, and stand with the proof because no other proof loads them),
  on 263 files of the foundation (sections 8 and 10).

The formal proof follows the Lean proof module by module, and the Lean
follows the preprint with the changes that its module headers list. The
differences in brief, each with its place below:

- The top level is the Lean's: the gain per lane is bounded by a
  constant (5 in the proof) instead of o(1) ([ERH], Theorem 5.5), the
  construction gives arbitrarily large gain instead of
  (Delta log q / 100) A - o(A) (Theorem 5.6), and the scales are
  integral, b, m = b^J, X = m^2 b^100 (sections 3 to 6).
- The excess of primes is proved with a Gaussian explicit formula on a
  rectangle of fixed height and with a deterministic greedy rounding
  instead of a random choice with Hoeffding's inequality (section 4).
- For the field Q the proof leaves [L] in that part. [L] has the analytic
  facts for a Galois field from Hecke L-functions, on its own theory of
  adeles and of class fields. The proof here takes the zeta function of
  the library of HOL Light: one identity for the series of the weighted
  primes, the theorems of Mertens and of Bertrand for the input of
  Chebotarev type, and every prime as a digit prime (section 4). No
  L-function other than zeta occurs.
- The four propositions of the top are theorems here, cited inside the
  proof of `RH_CRITICAL_LINE_OF_COMPARISON`; in [L] they are hypotheses
  of 'critical_line_of_comparison' (Comparison/CriticalLine.lean; section
  3). The classes in which [L] states its laws of pressure are theorems
  (section 5).
- The product formula for tensors, which [ERH] takes from [ACH], Theorem
  A.1, is proved, as in [L]; it has more of the load behind it than
  any other step and is the subject of the foundation document (section
  8).
- Tensor formats are finite sets of one recursive type, Lean
  propositions over types become constants with phantom type arguments,
  and the arithmetic bound holds at particular types only (sections 3
  and 5).

How the parts stand to one another can be read from the files that their
top files load (section 10 has the method): the whole proof, the excess
of primes, the digit primes, the arithmetic bound and the lower bound,
in this order.

    top file                              files   of the   of the
                                                  proof    foundation
    RH/riemann_hypothesis.ml               956     552      263
    RH/rh_primes_theorem.ml                161      31        1
    RH/rh_primes_digit_exists.ml           132       2        1
    RH/rh_activation_theorem.ml            618     242      238
    RH/rh_comparison_unbounded_gain.ml     639     403       98

(The rest of each load are library files, of this repository and of HOL
Light; the one file of the foundation in the second and third rows is
`Tensor/lib_prelude.ml`, which loads the libraries; section 8 has the
rule by which a file is of the foundation.) So the excess of primes rests
on no tensor: it is analytic number theory of the zeta function. The
arithmetic bound has the product formula below it: 230 of its 238 files
of the foundation are those that `Tensor/rh_price_global.ml` loads. The
lower bound loads 30 of the 60 files `rh_price_*.ml` of the load (48 of
`Tensor/`, 12 of `RH/`), none of them a file of the product formula or of
its proof, and none of the files `Tensor/tr_tensor_diagonal_*.ml`, the
largest group of that proof (the foundation document has it); it holds
for any two cold prices. The two bounds share 120 files of the proof, 80
of them of the calculus of pressure (section 5). The same division is in
[L] (section 10).

## 3. The comparison: the critical line from four theorems

### 3.1 In the preprint and in the Lean proof

[ERH], Section 5.4, proves Theorem 1.1 from the two bounds in a few
lines. If a zero of the strip lies off the line, Lemma 3.3 gives regular
data with the excess of primes (3.4), with q as large as needed; H is
fixed by Theorem 4.2 and J by Lemma 4.3; Theorem 5.5 is applied to the
family of Theorem 5.6 for these data and functionals. The excess per
lane of that family tends to infinity with A, and (5.6) says that its
upper limit is at most 0.

In [L] the step is 'critical_line_of_comparison'
(Comparison/CriticalLine.lean): an implication from four propositions to
'CriticalLine' (Rational.lean). The propositions are 'PrimeTarget'
(Primes/Target.lean), 'HasDigitPrimes' (Primes/Digit/Defs.lean),
'ArithmeticBound' (Activation/Statement.lean) and 'GainLowerBound'
(Comparison/Gain.lean); they are proved as 'primeTarget'
(Primes/Theorem.lean), 'hasDigitPrimes' (Primes/Digit/Exists.lean),
'arithmeticBound' (Activation/Theorem.lean) and 'gainLowerBound'
(Comparison/UnboundedGain.lean), and Main.lean applies the implication
to the four theorems. The proof is by contradiction. A failure of
'CriticalLine' gives, by the first proposition, a Galois number field
with an input of Chebotarev type and, for every prime q, parameters of
scales along which the excess of primes holds frequently; the second
gives a digit prime of that field above 1000000; the third gives the two
prices and, for the constant C that the fourth supplies, a bound B for
the gain of every admissible configuration at all large scales with the
excess; the fourth gives at all large scales an admissible configuration
of gain above B. A scale with the excess that is large for both
statements is the contradiction.

### 3.2 Here

`RH_CRITICAL_LINE_OF_COMPARISON`
(`RH/rh_comparison_critical_line.ml`) has the same proof for the field
Q, and it states `rh_critical_line` with no hypothesis: the four
propositions are theorems, cited inside the proof:

    RH_PRIMES_PRIME_TARGET
     |- ~rh_riemann_hypothesis
        ==> !q. prime q
                ==> ?P. rh_primes_scale_params P /\
                        rh_primes_scale_frequently q P
                          (\s. rh_primes_scale_excess q s)

    RH_HAS_DIGIT_PRIMES
     |- !n. ?q. rh_digit_prime q /\ n < q

and `RH_ARITHMETIC_BOUND`, `RH_GAIN_LOWER_BOUND`, displayed in sections 5
and 6. The proof assumes that the hypothesis fails, takes a digit prime
q above 1000000, parameters sa of scales with frequent excess, the prices
H and Jq and, for the constant C of the lower bound, the bound Bd of the
arithmetic bound, asks the lower bound for the gain Bd + 1, and joins the
two statements for all large scales with the frequent excess
(`RH_PRIMES_SCALE_LARGE_AND`, `RH_PRIMES_SCALE_FREQUENTLY_LARGE_AND`) to
one scale at which the gain of one configuration is at least Bd + 1 and
at most Bd.

The notions of these statements are those of [ERH], Section 5, in the
form of [L] (Comparison/Gain.lean); `plane_price` and `plane_price_int`
are the type abbreviations of `Tensor/rh_price_defs.ml` for the types
(real^2)layout->(idx->A)->real option and
(real^2)layout->(idx->int)->real option of the prices:

    rh_gain (kh:A ring) (H:plane_price) (q:num)
            (Jq:plane_price_int) (V:(real^2)view)
            (J:I->bool) (lows:I->rh_low) (n:num) (y:num->idx->int) =
      (rh_price_center (integer_mod_ring q) Jq
         (rh_view_with_final q V J lows n y) -
       rh_price_center kh H V - rh_charge q J lows) / &n

    rh_admissible (q:num) (s:rh_scale) (C:num) (V:(real^2)view)
                  (J:I->bool) (lows:I->rh_low) (n:num) (y:num->idx->int)
                  (kty:K->bool) (bty:B->bool) <=>
      rh_low_ok V n J lows
        ((&(rh_primes_scale_m s)) pow 2 *
         (&(rh_primes_scale_b s)) pow 50)
        ((&(rh_primes_scale_m s)) pow C) /\
      (!j e. j < n /\ e IN rh_view_carrier V
             ==> rh_width_le (y j e)
                   (&(rh_primes_scale_m s) * rh_digit_prime_c q +
                    &C * sqrt(log(&(rh_primes_scale_m s))))) /\
      (!(k:K ring) (A:B ring) alg spec red ph l.
          rh_spectral_algebra k (rh_primes_scale_m s) A alg spec /\
          rh_tag_test q s k A alg (rh_view_carrier V) red ph l /\
          rh_tag_test_good s k spec red ph l V J lows
          ==> !j P. j < n /\ rh_momentum_s P = lib_ereal(&1)
                    ==> rh_spectral_algebra_pass spec
                          (rh_primes_scale_m s)
                          (rh_core_test_eval red ph (y j)) P)

    rh_unbounded_gain (q:num) (sa:num#real) (kh:A ring)
                      (H:plane_price)
                      (Jq:plane_price_int)
                      (kty:K->bool) (bty:B->bool) <=>
      ?C:num. !R:real.
        rh_primes_scale_large q sa
          (\s. ?(V:(real^2)view) (J:idx->bool) (lows:idx->rh_low) (n:num)
                (y:num->idx->int).
                 FINITE (rh_view_carrier V) /\
                 ~(rh_view_carrier V = {}) /\
                 FINITE J /\ ~(n = 0) /\
                 (!i. i IN J ==> rh_low q (rh_view_carrier V) (lows i)) /\
                 rh_admissible q s C V J lows n y kty bty /\
                 R <= rh_gain kh H q Jq V J lows n y)

A configuration is a view V on a finite set of labels (the centered
label tensor T of [ERH], Section 4.1, as a system of the data that are
available at each point of the plane; views are of the foundation), a
finite family of low signals (lows) and outputs y on n lanes, all with
integer values. `rh_view_with_final` is T+: the view with the residues
of the low signals at their destinations and with the outputs, as one
tuple, at the final site `rh_final_site`, the point (1/100, 0).
`rh_price_center` is the value of a price on the tensor of a view that
has the label itself at the origin (`rh_view_center`), and `rh_charge`
is the allowance B_low: so `rh_gain` is e(T) of (5.1). The three
conjuncts of `rh_admissible` are the requirements of [ERH], 5.2 and
5.3: the holdings and budgets of the low signals (`rh_low_ok`, with the
angular budget m^2 b^50 per lane and the bound m^C for the sizes;
compare (5.3)), the log width of the outputs (at most
m log q + C sqrt(log m); compare (5.2)), and the tag test (5.5): in
every virtual spectral algebra (`rh_spectral_algebra`, Definition 5.1
of [ERH] clause by clause: closed spectra, the product rule, the affine
cuts) and for every tag test that satisfies the initial conditions for
V and the low signals (`rh_tag_test_good`, with the gap 3/4 of
Definition 5.3), every output passes tag m at every momentum with
horizontal coordinate 1. `rh_unbounded_gain` says that for some C and
every R there is, at all large scales, an admissible configuration of
gain at least R.

Two developments below these notions are files of this proof, although
their names begin with rh_price_: no other proof loads them (section 8
has the rule). Cells: a cell is the convex hull of a finite set of points
of the plane that contains the origin (`rh_cell`,
`RH/rh_price_geometry_base.ml`), with its support function
(`rh_cell_support`) and its width, which is the angular integral of the
support (`RH_CELL_WIDTH_EQ_ANGULAR`, `RH/rh_price_geometry_width.ml`);
the holding set of a low signal is a cell (`rh_low_cell`). Views:
`RH/rh_price_view_sum.ml`, `RH/rh_price_view_convex.ml` and
`RH/rh_price_view_move.ml` have a bound for sums and the price of a
shared label, the convexity of the cost of a view in the placement of its
sites, and the cost of a view whose sites are mapped to the plane
(`RH_PRICE_COST_EXISTS_TERM`, `RH_PRICE_COST_COPIES`,
`RH_PRICE_CONVEX_ON_COST`, `RH_PRICE_VIEW_MOVE_COST_MAP_LEMMA`).

The scales (`RH/rh_primes_scale.ml`; in [L] the structure 'Scale' of
Primes/Scale.lean). The parameters are a pair P of a number J, at least
100000, and a real c > 0 (`rh_primes_scale_params`). A scale for q and P
is a value of the type `rh_scale` with `rh_primes_scale` q P s: integers
b >= 2, m = b^J and u with m = q^u, and three bands, finite unions of
closed intervals of positive reals: the fundamental band L with its
trimmed core, and the band H of dilations (`rh_primes_regular_l`,
`rh_primes_regular_h`). The prime scale is X = m^2 b^100
(`rh_primes_xval`). `rh_primes_scale_large` q P Q says that Q holds at
all scales with b above some bound, `rh_primes_scale_frequently` q P Q
that it holds at scales with b above every bound; and
`rh_primes_scale_excess` q s is the excess (3.4) at the scale s, through

    rh_primes_band_excess (b:num) (m:num) (q:num) (H:real#real->bool)
                          (core:real#real->bool) (d:num) (w:num->real) <=>
          !s. s IN rh_primes_band_carrier H
              ==> log(&q) / &d + &b / &m <=
                  rh_primes_band_weight core (s / rh_primes_xval b m) w

at the degree d = 1 and the weight `rh_primes_prime_weight`, which is
(p - 1)/p^2 log p at a prime p (`rh_primes_d_log`): for every dilation s
in H the weighted sum over the primes p with s p / X in the core is at
least log q + b/m.

### 3.3 Where this step leaves the Lean proof

- Hypotheses. In [L] the four propositions are hypotheses of the
  step. Here they are theorems and the step has none. The files that
  correspond to the Lean modules of two of the propositions bind no name
  and hold the notes on the encodings (`RH/rh_primes_target.ml`,
  `RH/rh_activation_statement.ml`); `rh_unbounded_gain` and
  `rh_digit_prime` remain constants. The input of Chebotarev type, which
  'PrimeTarget' (Primes/Target.lean) hands to 'ArithmeticBound'
  (Activation/Statement.lean) in [L], is the theorem
  `RH_PRIMES_CHEBOTAREV`, cited where it is used (section 5).
- The field. [L] quantifies over number fields as types. Here the
  field is Q, and where a field is needed as an object it is a model:
  a ring kh on any type that is a number field of degree 1 over its
  prime subfield. `RH_GAIN_LOWER_BOUND` holds for every model;
  `RH_ARITHMETIC_BOUND` is stated for the rationals inside the complex
  numbers (the subfield of `complex_ring` that the empty set generates,
  by `subfield_generated`), the model that the product formula of the
  cold price covers, and `RH_MAIN_MODEL_OF_Q` says that this is a
  model.
- Types. A Lean proposition that quantifies over types is a constant
  with phantom type arguments: `rh_admissible` takes two sets kty and
  bty that it uses only for their types K and B, and quantifies over the
  fields on K and the spectral algebras with carrier type B. Finite
  index types are finite sets: the labels are the carrier of the view (a
  set of the type `idx` of the foundation), the low signals are indexed
  by a finite set of `idx`, the lanes are the numbers below n. Since
  admissibility at one pair of types does not give it at another, the
  two bounds must be taken at the same types: the arithmetic bound is
  proved at one pair, and the proof takes the lower bound, which holds at
  all, at that pair (section 5).
- Scales. A scale is a value of a type with a predicate of validity, and
  "at all large scales" and "frequently" are the two constants above; in
  [L] they are a filter on the structure (Primes/Scale.lean).

Why: a proposition that quantifies over all types is not a constant of
HOL Light, and with the four inputs proved nothing is gained by carrying
them as hypotheses.

## 4. From a zero to a persistent excess of primes

### 4.1 In the preprint

[ERH], Section 3. For a Galois field K with group G, d = |G|, a class C
of G with the weight F_C (the indicator of C divided by its number of
elements) and a set E of positive reals, S_C(X,s;E) is the sum of
d_p log p F_C(Frob_p), d_p = (p - 1)/p^2, over the unramified p with sp/X
in E (Section 3.1). Theorem 3.1: zeta_K has a zero off the line in the
open strip if and only if, along X -> oo and for m ~ X^(1/2 - delta),
there are sets E with |E|_log <= b and intervals I of dilations with inf
over s in I of S_C(X,s;E) >= b/d + m^(-1+xi), xi = delta/1000. Lemma 3.3
gives, when ERH fails, the regular data of Definition 3.2 (a prime q
splitting completely in K with a principal prime above it, m a power of
q, bands of intervals) with (3.4). The proof: Proposition 3.4 passes to
the normal closure through Artin L-functions (Brauer [Br], Heilbronn
[Heil, Sta], Foote and Murty [FM]); the explicit formula (3.8) for a
cyclic reduction ([LO], Section 4, Lemma 4.1); Lemma 3.5 isolates the
dominant zero by a Gaussian of variance proportional to log X; Section
3.4 picks one translate of each short interval at random, with
Hoeffding's inequality ([Hoe], Theorem 2). For K = Q, S is the sum
(2.3), over all primes, and for b = log q the main term is log q.

### 4.2 In the Lean proof

'primeTarget' (Primes/Theorem.lean) is proved for all number fields at
once. A field that violates 'CriticalLine' (Rational.lean) has, by
reflection, a zero to the right of the line; the field embeds into a
Galois field inside the complex numbers; and the header of
Primes/Theorem.lean says: "We bypass the normal closure transfer of
zeros: the cyclic analysis of Frobenius Dirichlet series still applies
on the normal closure, and we transport a pole from the violating field
to these Dirichlet series". The analytic input is 'FrobAnalytic'
(Primes/Frob.lean): for every element of the Galois group the Dirichlet
series of the prime weights with that Frobenius continues to Re s > 1/2
with simple poles. It is proved from the Hecke L-functions of [L]
('frobAnalytic', Primes/FrobHecke.lean). Then come the explicit formula
('explicit', Primes/Gaussian/Proof.lean), the dominant pole ('selects',
Primes/Select/Proof.lean) and the rounding ('round_statement',
Primes/Round/Proof.lean). The input of Chebotarev type is 'chebotarev'
(Primes/ChebotarevProof.lean), from 'FrobAnalytic' (Primes/Frob.lean) by
a Tauberian theorem that the header of that file calls a theorem of
Wiener-Ikehara style, and digit primes are principal primes with
balanced generators ('hasDigitPrimes', Primes/Digit/Exists.lean). The
import cone of Primes/Theorem.lean has 168 modules; 106 of them, with
25,384 of its 34,437 lines, are of the directory Transcendence/Arith
beside ExtendedRiemannHypothesis, where [L] has its places, local
fields, adeles, class field theory and Tate's thesis (the subdirectories
Place, Local, Adele, CFT and Thesis among others).

### 4.3 Here

For K = Q: 35 files `RH/rh_primes_*.ml`, 27 of them in the load of
`RH/rh_primes_theorem.ml`, and four small files beside them
(`RH/rh_rational.ml`, `RH/rh_dedekind_zeta.ml`,
`RH/rh_zeta_riemann_real.ml`, `RH/rh_rectangle.ml`). The statement is
`RH_PRIMES_PRIME_TARGET` (section 3).

1. The zero. A zero with 1/2 < Re rho < 1 exists by reflection
   (`RH_PRIMES_THEOREM_VIOLATING_ZERO`, from
   `RIEMANN_ZETA_FUNCTIONAL_EQUATION` of
   `Multivariate/zeta_functional_equation.ml`). The weighted prime series
   D(z) = sum_p d_p log p p^(1-z) is written through the logarithmic
   derivative of (s - 1) zeta(s) at z and z + 1 and the series of the
   proper prime powers, so its poles in Re z > 1/2 are 1 and the zeros
   of zeta (`RH/rh_primes_zeta.ml`: the continuation
   `rh_primes_zeta_fn` with `RH_PRIMES_ZETA_FN_RESIDUE` and
   `RH_PRIMES_ZETA_RES_EQ_0`). No Artin L-function occurs.
2. The explicit formula. `RH_PRIMES_GAUSSIAN_EXPLICIT`
   (`RH/rh_primes_gaussian_proof.ml`) is a lower bound by a contour
   shift over a fixed finite rectangle, with the residue theorem of
   `RH/rh_rectangle.ml` (`RH_RECTANGLE_RESIDUES`). The Lean
   (Primes/Gaussian/Spec.lean) records the change from (3.8): a rectangle
   of fixed height instead of crossing all the zeros (the variance grows
   like log X, so the horizontal segments are exponentially small), a
   series without the higher prime powers, and only a lower bound; no
   zero-counting estimate, growth condition or separation of the poles
   is needed.
3. The dominant pole. `RH_PRIMES_SELECTS`
   (`RH/rh_primes_select_proof.ml`): Lemma 3.5. Its hypothesis that the
   residues vanish at the real points of (1/2, 1) holds because zeta has
   no real zero there (`RH_RIEMANN_ZETA_REAL_NE_ZERO`,
   `RH/rh_zeta_riemann_real.ml`): the leading term then comes from a
   pair of conjugate zeros and oscillates with the dilation, as in
   [ERH], 2.3.
4. The rounding. `RH_PRIMES_ROUND_STATEMENT`
   (`RH/rh_primes_round_proof.ml`): Section 3.4, with the
   exponential-moment step proved by a deterministic greedy choice of
   one option per cell (`RH/rh_primes_round_choice.ml`) and the
   placement of the cuts derandomized (Lean Primes/Round/Proof.lean), so
   that no probability space is formalized.
5. The scales (`RH/rh_primes_scale.ml`; Lean Primes/Scale.lean).
   Integers b >= 2, m = b^J with J >= 100000 fixed and X = m^2 b^100, so
   that delta = 25/(J + 50) and xi = 1/J instead of xi = delta/1000; b
   plays the part of m^xi, and the excess is log q / d + b/m. Some
   regularity conditions of Definition 3.2 (lower bounds on gaps) are
   dropped, and "along a sequence" is a filter in [L], the constant
   `rh_primes_scale_frequently` here.
6. The Chebotarev input that the arithmetic bound needs for the choice
   of an auxiliary split prime in the high-sensor step ([ERH], Section
   12.2; Lean Primes/Chebotarev.lean) is for Q the theorem
   `RH_PRIMES_CHEBOTAREV` (`RH/rh_primes_chebotarev_proof.ml`), from
   `MERTENS_LIMIT` (`100/pnt.ml`) and `BERTRAND` (`100/bertrand.ml`). In
   the Lean it is an input of 'ArithmeticBound' (Activation/Statement.lean)
   supplied by 'PrimeTarget' (Primes/Target.lean); here it is no
   hypothesis.
7. Digit primes. For Q every prime splits completely with a principal
   prime above it, so that `rh_digit_prime` holds exactly for the primes
   (`RH_DIGIT_PRIME`), and `RH_HAS_DIGIT_PRIMES` is Bertrand's
   postulate. The representatives of Section 3.6 are
   `RH/rh_primes_digit_*.ml`: for Q the generator of the j-th power of
   the prime is q^j and the representative of a residue is its remainder.
   The converse half of Theorem 3.1 is not needed and not formalized.

### 4.4 Where this part leaves the Lean proof

Points 2, 4 and 5 are changes of [L] against [ERH], and the proof follows
[L] in them, as it does in point 3. In points 1, 6 and 7 it goes its own
way, because the field is Q.

- No top field. [L] chooses a Galois field and an element of its
  group; here there is neither, the degree is 1, a place is a prime and
  the Frobenius condition is Fermat's congruence, which holds at every
  prime (`RH_PRIMES_IS_FROB`, `RH/rh_primes_frob_api.ml`). The lemmas
  of the general proof on the violating field, the top field and the sum
  of the residues over the classes are not needed (header of
  `RH/rh_primes_theorem.ml`).
- The analytic input. The continuation of the prime series and its
  residues are proved in one file, `RH/rh_primes_zeta.ml`, from theorems
  of the libraries on the zeta function: its continuation
  (`HOLOMORPHIC_ON_RIEMANN_ZETA`), its nonvanishing on Re s >= 1
  (`ZETA_NONZERO`) and the Dirichlet series of the von Mangoldt function
  (`DSERIES_MANGOLDT_ZETA`, `Sieve/zeta_window.ml`). The explicit formula
  and the selection take the continuation and the residues as they are;
  the statement in the form of 'FrobAnalytic' (Primes/Frob.lean) is not
  needed, and it is not here. [L] has no special case: its proof for Q
  also goes through its Hecke L-functions.
- The input of Chebotarev type. Mertens's theorem and Bertrand's
  postulate in the place of a Tauberian theorem.
- Digit primes. All primes, with explicit data, in the place of the
  construction with principal primes.

Why: the theorems were in the libraries (by the record of the port,
section 11, no library file was written for this proof), and for Q
nothing more is needed. What a general field needs is in the ERH
document.

## 5. The arithmetic bound

### 5.1 In the preprint

[ERH], Theorem 5.5 (arithmetic bound): under the prime excess (3.4),
every admissible family satisfies J(T+) <= H(T) + B_low + o(n), that is
e(T) <= o(1). Here T+ adds to T the low residue copies and the final
copies of the outputs, (5.1) defines the excess per output e(T) and the
allowance B_low, and admissibility (Definition 5.3) asks for the budgets
(5.2), (5.3) and the tag test (5.5) in every virtual spectral algebra
(Definition 5.1). The proof is Parts II and III (outline in 2.6): reads
of finite values (Section 6), pressure and masks for powers of signals
(Section 7), radial probes (Section 8), the local inequality at a prime
from Frobenius (Section 9, Theorem 9.2), the transfer to finite
certificates (Section 10), the activation inequality (Section 11) and
the passage from prime excess to exact copies (Section 12). The weight
d_p = (p - 1)/p^2 comes from Dwork's splitting function ([Dw]; [ERH],
2.6, "Multiplicity at a prime").

How the congruences enter (a summary of this file, after [ERH], 2.6; the
words are this file's, not the paper's). The entries of T and T+ are
zeros and ones; the argument works with powers of the values of the
outputs. For an integer-valued signal z the matrix of the translation by
z on polynomials has the entries binom(l,k) z^k, and in tensor products
of such matrices the terms are grouped by their degrees: each group is a
finite tensor in which the total exponent of z is fixed. A pressure is
the supremum over the groups of the value of H plus a score that is
linear in the degrees, per copy. At a prime p the congruence z^p = z
relates the powers at a momentum P and at pP, and one tag certifies that
the score on the side of characteristic zero may be lowered by d_p log p
per power while the local pressure is still bounded above (Theorem 9.2).
The tag test turns into simultaneous certificates for these local
estimates (Theorem 10.1, Lemma 12.2). With m tags at each prime of the
union the total saving exceeds the size of the powers at the infinite
place, which the product formula allows only if an exponentially small
fraction of the degree goes to z (Theorem 11.2 gives the inequality,
Corollary 11.3 the bound for the pressure). The exact outputs are then
recovered from the powers by interpolation in characteristic zero, and
only after that are the coefficients reduced modulo q (Section 12.3).

### 5.2 Here

The statement (`RH/rh_activation_theorem.ml`):

    RH_ARITHMETIC_BOUND
     |- !q. rh_digit_prime q
            ==> ?(H:(real^2)layout->(idx->complex)->real option)
                 (Jq:plane_price_int).
                  rh_cold_price (subfield_generated complex_ring {}) H /\
                  rh_cold_price (integer_mod_ring q) Jq /\
                  !(sa:num#real) (C:num).
                    ?Bd. rh_primes_scale_large q sa
                           (\s. rh_primes_scale_excess q s
                                ==> !(V:(real^2)view) (J:idx->bool)
                                     (lows:idx->rh_low) (n:num)
                                     (y:num->idx->int).
                                      FINITE (rh_view_carrier V) /\
                                      ~(rh_view_carrier V = {}) /\
                                      FINITE J /\ ~(n = 0) /\
                                      (!i. i IN J
                                           ==> rh_low q (rh_view_carrier V)
                                                 (lows i)) /\
                                      rh_admissible q s C V J lows n y
                                        (:int)
                                        (:(num#((real^2#real)->bool)#
                                           ((idx->int)->bool)->idx->
                                           (idx->num)->int)->bool)
                                      ==> rh_gain
                                           (subfield_generated
                                              complex_ring {})
                                           H q Jq V J lows n y <= Bd)

For every digit prime q there are cold prices H over Q inside C and Jq
over the integers modulo q such that for all scale parameters sa and
every C there is a bound Bd for the gain of every finite configuration
that is admissible at the two types named, at all large scales with the
excess of primes. H is the cold price of `RH_COLD_PRICE_EXISTS_PF`, the
product formula of the foundation (section 8), restricted to Q inside
C, and Jq is its reduction at q, by

    RH_COLD_PRICE_PRODUCT_FORMULA_AT_EXISTS_REDUCTION
     |- !(a:A ring) (H:plane_price)
         (k:B ring) (i:B->A) (f:C ring) (rho:B->C).
            rh_cold_price a H /\ number_field k /\
            ring_homomorphism (k,a) i /\
            rh_cold_price_product_formula_at a H k i /\
            field f /\
            ring_homomorphism (ring_of_integers k,f) rho /\
            IMAGE rho (ring_carrier (ring_of_integers k)) =
            ring_carrier f
            ==> ?J. rh_cold_price f J /\
                    !L TT. (!x. x IN tr_tensor_layout_fmt L
                                ==> TT x IN
                                    ring_carrier (ring_of_integers k))
                           ==> rh_bot_le (J L (\x. rho (TT x)))
                                         (H L (\x. i (TT x)))

(`RH/rh_price_residue.ml`): for a reduction of the integers of a number
field onto a field f there is a cold price J over f that is at most H on
integral tensors. This is [ERH], Lemma 4.3, and the proof is the one of
[ERH]: the value of J on a tensor over the residue field is the limit,
as a tends to 0 from above, of the price of an integral lift with all
its points dilated by a, divided by a; it does not depend on the lift,
by the folding rule, and it has the rules of a cold price
(`RH_PRICE_EXISTS_RESIDUE`, `RH/rh_price_tangent.ml`, for a plane price
over a valued field). The product formula enters only through the
existence of a thermal sample at the place of the reduction (header of
`RH/rh_price_residue.ml`). The two files are loaded by the RH family
alone and are files of this proof.

Here the rows and taps of the powers on a view of labels form a Bose
system (`rh_bose`, `RH/rh_pressure_bose_defs.ml`) with its pressure under
a pricing (`rh_bose_press`); a signal is read through a mask (`rh_mask`:
one head clause and a family of side clauses, each a maximum of affine
facets); and a sensor is a mask of the shape of a tent on one signal
(`rh_activation_sensors` for families of them). The steps, with the
results of [ERH] behind them (by the Lean modules that cite the paper's
results, unless the text says otherwise):

- Pressure: the sector calculus `RH_GRADED_LAW`, the Bose law
  `RH_BOSE_LAW` and the mask law `RH_MASK_LAW`
  (`RH/rh_pressure_sector_proof.ml`, `RH/rh_pressure_bose_proof.ml`,
  `RH/rh_pressure_mask_proof.ml`; Section 7: sectors, the Bose measure
  and pressure of 7.4 and 7.5, and the mask theorem 7.12, the one the
  Lean cites by its label).
- The local inequality at p (Section 9): tag certificates (`rh_bose_tag`;
  compare Definition 9.1), the phase law `RH_LOCAL_DATA_PHASE_LAW`
  (`RH/rh_pressure_tag_proof.ml`), the comparison of pressures
  `RH_LOCAL_DATA_TAG_PRESSURE`
  (`RH/rh_pressure_exchange_tag_pressure.ml`, whose header names
  Theorem 9.2 by its title) and the envelope law
  `RH_LOCAL_DATA_ENVELOPE` for two families of masks
  (`RH/rh_pressure_exchange_envelope.ml`; compare 9.4). The classical
  input is proved: the Dwork splitting function
  exp(pi S X - pi S^p X^p) is integral after scaling at the slope
  (p - 1)/p^2 (`RH_LOCAL_DATA_DWORK_INTEGRAL`,
  `RH/rh_pressure_tag_dwork.ml`), and the Artin-Hasse exponential is
  integral (`RH_ARTIN_HASSE_INTEGRAL`, by the Dwork criterion rather
  than the Euler product, as in Pressure/Tag/ArtinHasse.lean).
- Transfer: `RH_TRANSFER_TRANSFER` (`RH/rh_activation_transfer_main.ml`;
  Theorem 10.1, by compactness of a limiting algebra, Section 10.3).
- The product formula in use: `RH_ACTIVATION_ARCH_PF_VIEW` and
  `RH_ACTIVATION_ARCH_PF_PRESSURE`
  (`RH/rh_activation_arch_product_formula.ml`) apply it to tensors
  presented by views and to the arrays of coefficients of a pressure,
  and the five sensor laws `RH_ACTIVATION_SENSORS_LAW`
  (`RH/rh_activation_sensor_product_formula.ml`) are what the later
  steps take from it.
- Activation: `RH_ACTIVATION_GAIN_LAW`
  (`RH/rh_activation_gain_global.ml`; Theorem 11.2). Its penalty step
  `RH_ACTIVATION_GAIN_PENALTY_BOUND` assumes nonnegative weights and a
  uniform comparison, which its only user supplies; this avoids the Lean
  proof's use of Rademacher's theorem in a dimension that varies (by the
  record of the port, section 11).
- Section 12: the low sensor, high and extraction laws
  `RH_ACTIVATION_LOW_SENSORS_LAW`, `RH_ACTIVATION_HIGH_LAW` and
  `RH_ACTIVATION_EXTRACTION_LAW` (12.1 to 12.3), combined with the
  Chebotarev input in `RH_ACTIVATION_THEOREM_ESTIMATE`, the bound by
  five. The low sensor law is where admissibility is used: its proof
  applies the tag test of `rh_admissible` to the spectral algebras that
  the transfer theorem produces. The extraction law has the Frobenius
  read of [ERH], Lemma 7.14 (`RH_PRICING_MASK_PRICE_FROB`,
  `RH/rh_reflection_frob_read_mask_price.ml`).

Two sections of Part II of [ERH] are not in this list. The files of the
finite reads (Section 6) and of the radial probes (Section 8) are not
among the 618 files that `RH/rh_activation_theorem.ml` loads: here, as in
[L], they serve the lower bound (section 6). The same holds for the
reveal bound of Lemma 6.1, to which [ERH] refers where it defines B_low.
(This is read off the loads; it is no statement about the proof in
[ERH].)

### 5.3 The departures

- The bound. The Lean proves a constant bound (Activation/Theorem.lean:
  "an upper bound of five for the gain per lane";
  Activation/Statement.lean: "We only target a constant upper bound,
  not vanishing gain"), which is all that the comparison needs, since
  the lower bound is unbounded.
- Admissibility (Lean Comparison/Gain.lean, Comparison/LowSignal.lean):
  polynomial bounds instead of quasi-polynomial ones and only where
  needed, a weighted angular budget, holdings in a convex closure, and
  an output height bound m c + C sqrt(log m) in place of (5.2).
- Types. The bound is proved at the field type int (the residue
  fields are the rings `integer_mod_ring` p) and one carrier type of
  spectral algebras, those at which the low sensor law applies
  admissibility; at other phantom types, for instance a field type with
  two elements, admissibility is weaker and the bound is not available
  (header of `RH/rh_activation_theorem.ml`). `RH_GAIN_LOWER_BOUND`
  holds at all types, and `RH_CRITICAL_LINE_OF_COMPARISON` takes it at
  these two. In Lean the quantifier over types sits inside 'Admissible'
  (Comparison/Gain.lean), and the question does not arise.
- Laws. [L] states the laws of this part as classes, which a module
  that uses a law takes as an argument: 'Mask.Law'
  (Pressure/Mask/Law.lean), 'PhaseLaw' (Pressure/Tag/Law.lean),
  'EnvelopeLaw' (Pressure/Exchange/Law.lean) and others. Here each law
  is a theorem, and a file that uses it loads the file of its proof.
  Where a constant collects the clauses of a law (`rh_bose_law_at`),
  the theorem says that they hold at every pricing and scale.
- The field. As in section 3: the Chebotarev input is a theorem, the
  number field is a model of Q, and the theorems below the top are
  polymorphic in the type of the field of the cold price (the laws are
  used at the algebraic numbers, where the product formula holds, and
  the result is restricted to Q inside C).

## 6. The geometric lower bound

### 6.1 In the preprint

[ERH], Theorem 5.6 (geometric construction): for sufficiently large
fixed q there is an admissible family with
e(T) >= (Delta log q / 100) A - o(A), A = floor(sqrt(log m)),
Delta = (1/2) int_2^3 dt/(1 + t^2)^(3/2), without any prime excess. The
proof (Parts IV to VI; outline in 2.7): each output gets A extra base-q
digits, y = w + z_m + ... + z_(N-1) (2.10); the summands of w sit at
points where they supply all m tags, and each digit z_j must get
multiplicity m and still contribute nearly a full digit after the
residues are read (Definition 13.1, full digit circuit; Theorem 13.2,
digit theorem). The factors of a digit are separated by slope ((2.11) to
(2.14)): signals are split by direction (Section 15), two copies are
separated by a reflection realized by a controlled permutation (Section
16, Theorem 16.1, Corollary 16.9), and a filtered power keeps the terms
in which each factor supplies its share (Sections 17 and 18, Theorem
17.1). High digits are expanded in binary (Sections 19 and 20, Theorem
20.1). Section 14 combines the digits (Proposition 14.3), and 20.8
concludes: Theorem 17.1 gives the low digits and high seeds, Theorem
20.1 upgrades the seeds, which proves Theorem 13.2, and
(Delta log q / 100) A - o(A) <= e(T) <= o(1).

### 6.2 Here

Here the chain is the same:

    RH_GAIN_LOWER_BOUND
     |- !kh:A ring.
            number_field kh /\
            extension_degree (subfield_generated kh {},kh) I = 1
            ==> !q. rh_digit_prime q /\ 1000000 <= q
                ==> !sa (H:plane_price)
                       (Jq:plane_price_int).
                      rh_primes_scale_params sa /\
                      rh_cold_price kh H /\
                      rh_cold_price (integer_mod_ring q) Jq
                      ==> rh_unbounded_gain q sa kh H Jq (:K) (:B)

`rh_unbounded_gain` (`RH/rh_comparison_gain.ml`; section 3) says: for
some C and every R, at all large scales there is an admissible
configuration whose gain per lane is at least R. The proof is
`RH_HAS_DIGIT_CIRCUITS` (full digit circuits for any cold prices) and
`RH_DIGIT_SUM_UNBOUNDED_GAIN_OF_DIGIT_CIRCUITS`
(`RH/rh_digit_sum_unbounded_gain.ml`: a common lane count for the
finitely many digits, a ledger started at depth m and an induction on
the precision up to N in which the read costs telescope; Section 14).
`RH_CLOCK_DIGIT` (`RH/rh_clock_digit.ml`) is the digit theorem 13.2,
from the pulse theorem `RH_RESONANCE_PULSE`
(`RH/rh_resonance_pulse.ml`; Theorem 17.1: low full digits and high
seeds, with the price lower bound `RH_RESONANCE_PULSE_SATURATION` of
Section 18 and the mirror bound `RH_REFLECTION_MIRROR_MIRROR_BOUND` of
Theorem 16.1), the fan splitting `RH_FAN_SPLITTING`
(`RH/rh_reflection_fan_theorem.ml`; Section 15, compare Corollary
15.2), and the clock construction of the high digits
(`RH_CLOCK_UPGRADE_DIGIT`, `RH/rh_clock_*.ml`; Theorem 20.1, whose
label in the source is "upgrade").

A full digit circuit (`rh_full_digit`,
`RH/rh_comparison_digit_circuit.ml`) has the conditions of Definition
13.1 as its conjuncts: the bounds for the low signals and for the width
of the tagged signal z; the tag test for z at the momenta of the widened
aperture with horizontal coordinate 1; the comparison of the initial
values of the two prices; the free correction, stated by
`rh_view_knows` for the difference of z and the scaled observable
modulo q^N; and the residue read `rh_saturation`
(`RH/rh_comparison_saturation.ml`). `rh_has_digit_circuits` asks for
such a circuit for every digit, every aperture profile and every large
number of lanes.

The construction stands on the theory of copies of [ERH], Part II. The
files of two of its sections are loaded by this part only:

- Reads (Section 6): the finite read law `RH_FINITE_READ`
  (`RH/rh_read_cost_bounds.ml`; Theorem 6.3), the reveal bound
  `RH_PRICE_COST_REVEAL` (`RH/rh_marginal_local_cost.ml`; Lemma 6.1),
  the marginal bound `RH_MARGINAL_BOUND` (`RH/rh_marginal_bound.ml`;
  Lemma 6.5) and the rules of free knowledge
  (`RH/rh_read_certificates.ml`, `RH/rh_read_free_cost.ml`; by their
  titles the knowledge rules of Theorem 6.6), by which the free
  correction of a full digit circuit is stated (`rh_view_knows`).
- Probes (Section 8): `RH_PROBES_RULEBOOK`
  (`RH/rh_reflection_probes_main.ml`; Theorem 8.2), cited in the proof
  of the price lower bound of the pulse theorem.

The pressure calculus of Section 7 is shared with the arithmetic bound
(80 of its 118 files are loaded here). The mirror bound is proved on the
calculus of rates, the files `rh_tensor_rate_*.ml` of `Tensor/` and of
`RH/` (in [L] the directory TensorRate): spectral points and systems of
rates on finite sets of sites, their laws of comparison, the cost of
copies, the width of three sites and the flat law. [ERH], Section 16.1,
recalls what it uses of spectral spaces from [Geom] (Sections 2.1 to 2.3,
Proposition 3.3, Corollary 3.4 and Theorem 4.3); that these files are the
formal counterpart is a reading of this file; by the foundation document
(its section 6) the Lean modules of that directory cite statements of
[ATG], Sections 3 and 4. Of the 39 files, the 19 of `Tensor/` are loaded
by the proof of abc as well and are files of the foundation (section 8).
The 20 of this proof have the cost of copying readable labels, the
Gaussian mean width (`rh_tensor_rate_w`, `RH/rh_tensor_rate_width.ml`),
placements and wirings, the spatial laws of rate systems (joint
convexity, the complete hull of a price, no fork from crossing) and the
flat law for rates. What the mirror argument cites of the rates is the
width law (`RH_REFLECTION_MIRROR_MAIN_WIDTH_LAW`,
`RH/rh_reflection_mirror_mean_width.ml`) and the hull law
(`RH_TENSOR_RATE_PRICE_HULL`, `RH/rh_tensor_rate_convexity.ml`); the
mirror bound itself comes from a twist statement and a capacity bound
(`RH_REFLECTION_MIRROR_TWIST_STATEMENT`,
`RH_REFLECTION_MIRROR_CAPACITY_CONTROLLED_VECTORS`; header of
`RH/rh_reflection_mirror_main.ml`).

The flat law. [ERH], Lemma 16.2: on an isometrically embedded convex
Euclidean planar region of a spectral space, the width of a finite
nonempty set is half the perimeter of its convex hull. Here it is the
last of the six conjuncts of the width law
(`rh_reflection_mirror_width_law`,
`RH/rh_reflection_mirror_width_law.ml`; Reflection/Mirror/WidthLaw.lean
cites the lemma by its label), with the Gaussian mean width, normalized
so that a segment has its length as width, in the place of half the
perimeter. It is proved in two steps. The flat law for rates is
`RH_TENSOR_RATE_FLAT_LAW_OF_JOINT_CONVEXITY`
(`RH/rh_tensor_rate_flat_law.ml`); its proof shows that on a convex
isometric patch of the plane the widths of the finite sets of a
configuration satisfy the diagonal price laws
(`RH_TENSOR_RATE_RATES_WID_LAWS`), which are monotonicity, submodularity
on intersecting sets, joint convexity, the distance on pairs and the
bound by half the perimeter on triples. And for any function delta on the
finite sets with these laws on a convex set c,

    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_FLAT_DIAGONAL_LAW
     |- !c delta s:real^2->bool.
          oai_linear_algebra_spectral_books_diagonal_price_laws_on c delta /\
          convex c /\ FINITE s /\ ~(s = {}) /\ s SUBSET c
          ==> delta s = oai_linear_algebra_spectral_books_mean_width s

(`RH/oai_linear_algebra_spectral_books_flat_law.ml`). The 25 files
`RH/oai_linear_algebra_spectral_books_*.ml` of this proof prove it:
tangent prices at an interior point of a patch, which are positively
homogeneous and keep the laws; the step of the exact signed decomposition
of planar polygons into triangles, which is the ear identity
`OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_EAR`, by which a
triangle is cut off (the decomposition itself is not needed as a
statement), and the additivity of such a price when a segment or a
triangle is added, from which the price and the mean width agree on every
finite configuration of the plane; and the return from the tangent prices
to the patch. They stand on two files of the foundation, which have the
Gaussian integrals of the plane and the mean width.

### 6.3 The departures

The departures (Lean Comparison/Gain.lean, Comparison/DigitCircuit.lean,
Resonance/Contract.lean):

- Arbitrarily large gain instead of the rate c A; the threshold
  1000000 <= q fixes "sufficiently large q".
- Arbitrary number field and arbitrary pair of cold prices: the
  construction does not use the product formula, and in HOL the lower
  bound holds for every model kh of Q and at all phantom types.
- A full circuit is asked for every sufficiently large lane count, so
  that the finitely many circuits can share one count in the assembly;
  the pulse theorem is "a variant of the pulse theorem of the ERH
  paper" (header of `RH/rh_resonance_contract.ml`).
- The mirror bound is stated in the form that the digit theorem uses:
  for all large numbers n of lanes the increase is at least
  n log q (I - 5/T), where I is the integral of r - s over the momenta
  (s, r) with 0 < s < r. [ERH], Theorem 16.1, has the limit as n grows
  and the loss 1/(2T) (Lean Reflection/Mirror/Spec.lean, whose header
  gives the reason: a coarse estimate of the tail and a further loss in
  going to finitely many lanes).
- `RH_CLOCK_REALIZATION` traces the restriction of a raw signal to its
  carrier; the signal itself is arbitrary off the carrier, a junk value
  that the Lean's types exclude (a reading of this file; by the record of
  the port, section 11, the statement was false without the restriction).
- `RH_PROBES_VECTOR_SIGNAL_IN` (`RH/rh_reflection_probes_api.ml`) has the
  hypothesis that q is not 0: Lean's ZMod 0 is Z, so q must be nonzero
  (by the record of the port, section 11, one of the hypotheses that
  Lean's types carry implicitly).
- The flat law. [L] proves the flat diagonal law for a convex patch of
  any Euclidean space of finite dimension ('flatDiagonalLaw',
  LinearAlgebra/SpectralBooks/FlatLaw.lean). The spectral books of this
  repository are specialized to the plane, since all their users are
  planar, and the flat law is proved by exact decompositions into
  triangles instead of density and determinacy of moments (the foundation
  document, 5.7). [ERH] has the plane only, and its proof of Lemma 16.2
  is planar: a triangulation for the upper bound and a rescaling about an
  interior point for the lower bound. Of the 36 modules of
  lean/OAI/Probability/Perceptron in the import cone of
  Comparison/UnboundedGain.lean, none has a file here.
- As in section 5, statements that are propositions in [L] are
  theorems here: the splitting theorem and the pulse theorem, which
  'digit' (Clock/Digit.lean) takes as hypotheses, are cited inside the
  proofs (`RH_FAN_SPLITTING` in `RH_CLOCK_REALIZATION`,
  `RH_RESONANCE_PULSE` in `RH_CLOCK_DIGIT`). The digit theorem itself
  remains a constant, `rh_has_digit_circuits`, and the assembly theorem
  has it as its hypothesis.

## 7. The other formalization of an RH-type result

This section is about another proof: nothing of it is in this repository.
The names and quotations of [AC] were compared for this file with a clone
of the repository of [AC] of 3 December 2026 (its commit c8c3fcf).

The Alpoge/Claude proof ([AC]: leanprover-community/riemann-hypothesis,
condensed edition) proves in Lean the Riemann hypothesis in the form of
the library Mathlib (all zeros other than -2(n + 1) and 1) and, for
every modulus and Dirichlet character, that the zeros of L(chi, s) in
0 < Re s < 1 lie on the line (src/Statements.lean:
'RiemannZetaZerosOnLine', 'DirichletLZerosOnLine',
'PrimitiveDirichletLZerosOnLine', 'DirichletLNonvanishingRightOfHalf').
Its route ([AC], GUIDE.md, INDEX.md): GRH follows from a one-sided bound
for a weighted prime sum ('grh', src/New/Reduction/OneSidedBound.lean),
the bound from a main inequality between a covolume and an index
('star_inequality', src/New/Reduction/MainInequality.lean), and that
from Theorem A (short forms of small index), Theorem B (enough forms)
and Theorem C (integral forms are long). The objects are algebraic
modular forms on definite unitary groups of growing rank over a CM field
E = K(zeta), K = Q(sqrt(-d)), chains of theta lifts, Siegel-Weil and
Rallis formulas, Galois representations attached to the forms (the seed
'exists_rep_of_cuspidal_type',
src/Lib/GaloisRep/Main/SeedRepresentation.lean), p-adic Hodge theory and
Shimura varieties. Sizes: the directory src of [AC] has 806 Lean files
with 486,911 lines in that clone, and [AC] uses a second library,
Tau Ceti, beside Mathlib; the closure of Main.lean of [L], with the
theorems on Hecke and Artin L-functions that the theorem of this file
does not need, has 1,080 modules with 199,518 lines and imports no
library other than Mathlib.

Where the routes meet (a remark of this file). Both reduce the hypothesis
to an inequality for a weighted sum over primes: here a persistent excess
of S(X,s;E) on unions of intervals ([ERH], Theorem 3.1), there a
one-sided bound for a sum of Lambda(n)(1 - chi_K(n)) over n = 1 mod q
([AC], INDEX.md, "The last step"). Both prove it by comparing sizes at
the infinite places with divisibility at the finite places through a
product formula: here for tensors ([ERH], Theorem 4.2, (2.6)), there "the
product formula for a Gram determinant, with sizes read untwisted and
valuations twisted" ([AC], INDEX.md, on
'TwistedLattice.covolume_add_index_nonneg' of
src/New/Reduction/Lattices/TwistedLattice.lean; heights of families).
Both call their source of multiplicity an analogue of Stepanov's method
([ERH], Section 1.1, on Alpoge's announcement: "a chain of theta lifts in
the proof should be viewed as analogous to multiplicity in Stepanov's
method"). The sources differ: here the Frobenius congruence z^p = z mod p
in tensor powers of signals with base-q digits; there chains of theta
lifts, with Galois representations for the lower bound; "The nature of
the argument is very different from [Alp], even when specialized to Q"
([ERH], Section 1.1). Here the inputs are the analytic theory of the zeta
function (of Dedekind zeta functions in the ERH document) and the tensor
geometry, there automorphic forms, the theta correspondence and Galois
representations; and here ERH for all number fields comes first, with GRH
for Dirichlet L-functions as a consequence.

## 8. What the proof rests on, and what it does not use

### 8.1 The foundation

The proof is built on the tensor and price calculus of the foundation
document. The foundation is the directory `Tensor/`, and which files are
in it is settled by one rule: every file `tr_*.ml` and `lib_*.ml` that
one of the three base proofs loads (the RH family, which is this proof
with those of the ERH document; abc; Beal), and the files `rh_*.ml` and
`oai_*.ml` that at least two of them load. So a file `rh_price_*.ml` or
`oai_*.ml` that only the RH family loads is a file of this proof and
stands in `RH/` (the cells and the three files on views of section 3, the
price at a residue field of section 5, the flat law of section 6), and
the 19 files of rates and the file `Tensor/rh_marginal_witt_packing.ml`
that a second proof loads are of the foundation. By the rule no file of
this proof is loaded by the proof of abc or of Beal's conjecture.

The load brings 263 of the 284 files of the foundation: 186 of the 207
files `Tensor/tr_*.ml`, the 48 files `Tensor/rh_price_*.ml`, the 20 files
just named, the 7 files `Tensor/lib_*.ml` and the 2 files
`Tensor/oai_*.ml` (in [L] the directories Transcendence,
ExtendedRiemannHypothesis/Price and TensorRate, and
LinearAlgebra/SpectralBooks, below lean/OAI/NumberTheory and lean/OAI).
257 of them are loaded by the proof of abc or of Beal's conjecture as
well; the six others are files `Tensor/lib_*.ml` and `Tensor/tr_*.ml`
that only the RH family loads. What the 552 files of the proof cite of
the foundation is 947 definitions and theorems in 79 files (counted by
names: section 10):

- The vocabulary. The type `idx` of codes for finite index sets, with its
  codes for pairs, sums and functions (`ixpair`, `ixsum`;
  `Tensor/tr_basic.ml`); layouts of tensors (`tr_tensor_layout_fmt`,
  `Tensor/tr_tensor_layout.ml`) and the flat width
  (`tr_tensor_flat_width`); prices (`rh_flex_price`, `rh_price`,
  `rh_plane_price`, `rh_cold_price`, `rh_triv_av`;
  `Tensor/rh_price_defs.ml`): a price is its value function on layouts
  and tensors, with values in the reals with a bottom element, and a cold
  price, a plane price for the trivial absolute value that is homogeneous
  in the positions, is the geometric tensor functional of [ERH]; views,
  their costs and the central price (`rh_view_carrier`,
  `Tensor/rh_price_view_defs.ml`; `rh_price_cost`, `rh_price_center`,
  `Tensor/rh_price_view_cost.ml`); the finite places of a number field
  with their weights (`tr_arith_fin_place`, `tr_arith_place_weight`,
  `Tensor/tr_arith_place_defs.ml`); the extended reals (`lib_ereal`,
  `Tensor/lib_ereal.ml`), the logarithm of the absolute value
  (`lib_rlog`, `Tensor/lib_real_log.ml`), nets and ultrafilters
  (`Tensor/lib_nets.ml`).
- Tensor prices on abstract sets of sites: 204 names of
  `Tensor/tr_schanuel_*.ml` (`tr_schanuel_tensor_price_is_price` and the
  laws of such prices, `TR_SCHANUEL_TENSOR_PRICE_STRETCH` among them),
  used by the files of rates and of the mirror bound (section 6).
- Rates: 55 names of 13 of the 19 files of rates of the foundation, the
  definitions (spectral points, rate systems, widths) and the laws on
  which the files of rates of this proof and the mirror argument build;
  among them the triangle width law, `RH_TENSOR_RATE_TRIANGLE_WIDTH_LAW`
  (`Tensor/rh_tensor_rate_triangle.ml`: twice the width of three sites is
  at most the perimeter of their triangle). And 14 names of the Witt
  packing (`Tensor/rh_marginal_witt_packing.ml`), used in the marginal
  bound.
- Gaussian integrals of the plane and the mean width: 36 names of
  `Tensor/oai_linear_algebra_spectral_books_gaussian_absolute.ml` and
  `Tensor/oai_linear_algebra_spectral_books_width.ml`, used by the files
  of the flat law (section 6).
- One deep theorem, cited by one file of the load,
  `RH/rh_activation_theorem.ml`:

      RH_COLD_PRICE_EXISTS_PF
       |- ?H:(real^2)layout->(idx->complex)->real option.
              rh_cold_price algebraic_numbers H /\
              rh_cold_price_product_formula algebraic_numbers H

  (`Tensor/rh_price_global.ml`: one cold price on the algebraic numbers
  with the product formula for every number field inside the complex
  numbers; this is [ERH], Theorem 4.2, in the form of [L]). Its file
  loads 230 of the 263 files, itself counted.

### 8.2 The libraries

The rest of the load are library files, of this repository and of HOL
Light: 141 files, 129 of them loaded by `Tensor/lib_prelude.ml`. 13 are
files of this repository (`doc/LAYOUT.md` has the directories), 128 are
files of HOL Light.

What RH uses of the classical theory of the zeta function (the library
theorems that the files of the proof cite; all in section 4): the
continuation of zeta (`Multivariate/zeta.ml`:
`HOLOMORPHIC_ON_RIEMANN_ZETA`, `HOLOMORPHIC_ON_RIEMANN_ZETA_MINUS_POLE`,
`RIEMANN_ZETA_LIM`), the functional equation
(`RIEMANN_ZETA_FUNCTIONAL_EQUATION`) for the reflection of zeros, the
nonvanishing on Re s >= 1 (`ZETA_NONZERO`, `100/pnt.ml`), the Dirichlet
series of the von Mangoldt function (`DSERIES_MANGOLDT_ZETA`,
`Sieve/zeta_window.ml`), Mertens's theorem (`MERTENS_LIMIT`) and
Bertrand's postulate (`BERTRAND`); the residue theorem on a rectangle
is the port `RH/rh_rectangle.ml` of Rectangle.lean, on Cauchy's
theorem and integral formula of `Multivariate/cauchy.ml`. (The two
lemmas of `RH/rh_rational.ml` on the zeros outside the strip, which
the first theorem does not use, cite `RIEMANN_ZETA_NEG_EVEN` as well.)

Beyond that the proof uses algebra and algebraic number theory
(`Library/ringtheory.ml` above all; absolute values and number fields of
`ANT/dedekind_absolute.ml` and `ANT/numfield.ml`), real and complex
analysis and measure (the directory Multivariate; Rademacher's theorem
`RADEMACHER_UNIV` is cited by one file of the proof,
`RH/rh_reflection_mirror_capacity_vertical.ml`), and of FLT the
Witt polynomials (`FLT/wittvectors.ml`, `FLT/wittring.ml`; in
the marginal bound of section 6) and the rings of `FLT/srings.ml`
(in the clock construction).

### 8.3 Not used

- No L-function other than zeta. `100/dirichlet.ml` and `Sieve/lfun.ml`
  are loaded with the libraries; the theorem depends, of them, on an
  identity for sums over divisors (`VSUM_VSUM_DIVISORS`), an elementary
  inequality and the Dirichlet series of zeta itself (`DSERIES_ZETA`),
  reached through other library files, and no file of the proof cites a
  theorem of them. No Artin L-function, no Hecke L-function, no class
  field theory, no adeles.
- No zero-counting or growth estimate for the explicit formula (section
  4); no probability space.
- The product formula outside the arithmetic bound: the excess of
  primes loads no file of the foundation but the prelude, and the lower
  bound none of the files of the product formula (section 2).
- The completions of fields at absolute values that the prelude loads
  (`FLT/abvcompletion.ml`): the theorem depends on no theorem of them.
  Nor on any of 43 other library files of the load, among them eleven of
  the 15 files of `Algebra/` in the load (the six on algebras, flat
  modules, localization, integral dependence and completion, and five of
  the nine on modules and linear algebra) and `Library/galois.ml`.
- The ERH files. `RH/riemann_hypothesis.ml` loads no file `RH/erh_*.ml`;
  the proof of this file does not depend on the proof for general number
  fields, nor that one on this top file (section 1).
- Modular forms, automorphic forms, Galois representations: no file of
  them is loaded.
- Of [ERH]: Proposition 3.4 and the Artin formalism behind it, the
  explicit formula (3.8) with its zero-counting, Hoeffding's
  inequality, and the comparison theorem of [ACH] as a quoted result.

### 8.4 Loaded and not used

The repository holds of each file what one of its theorems needs
(`doc/LAYOUT.md`, section 5), and the first theorem of
`RH/riemann_hypothesis.ml` is one theorem of many: its load reads more
than its proof uses. By the count of section 10 the theorem depends on
892 of the 956 files of the load. The 14 files of the proof on which it
does not depend bind no name and hold notes on statements
(`RH/rh_primes_target.ml` and `RH/rh_activation_statement.ml` are two).
Inside files that are used, the theorem does not depend on the two lemmas
of `RH/rh_rational.ml` on the zeros outside the strip
(`RH_NONTRIVIAL_ZERO_IN_STRIP`, which is 'nontrivial_zero_in_strip' of
Rational.lean and which the second theorem of `RH/riemann_hypothesis.ml`
cites, and `RH_RATIONAL_ZETA_EQ_0_LEFT`). Of the 263 files of the
foundation in the load, 6 have no definition or theorem on which the
theorem depends, and of the 141 library files, 44 (8.3 names some): the
other proofs of the repository need them, or they load files.

## 9. What is not proved

- Of [ERH]: the converse half of Theorem 3.1; the quantitative forms of
  Theorems 5.5 and 5.6 (o(1) and the rate (Delta log q / 100) A);
  Appendix A (primes in short intervals, Corollary A.1). Outside this
  proof, and not from that appendix, `Extras/prime_gaps.ml` derives
  Cramer's theorem on the gaps between primes from the Riemann hypothesis
  (`CRAMER_PRIME_GAP`; README.md has the statement).
  `Extras/prime_ideal_theorem.ml` and `Extras/least_prime_ideal.ml` have
  the prime ideal theorem with the error term of ERH, uniform in the
  field, and the least prime ideal (`PRIME_IDEAL_THEOREM`,
  `LEAST_PRIME_IDEAL`). Corollary A.1 itself is not proved for a general
  conjugacy class C: `Extras/prime_ideals_short.ml` is on the class of the
  identity only, the primes that split completely, and the other classes
  are not treated. For that class its first formula is proved for all
  the prime ideals of degree one of the base field that split completely
  (`PRIMES_SPLIT_SHORT_SMOOTH`); this is the sum of the corollary as it
  is written if the base field is Q (`SPLIT_PRIMES_SHORT_SMOOTH`), and
  for another base field the formula for the set of the corollary is not
  proved. Its "in particular", the count in an interval, is proved for
  the set of the corollary (`PRIMES_SPLIT_SHORT_INTERVAL`). The error
  terms have log D_L + n_L in the place of H_L, the hypothesis of the
  count has log(3 x / h) in the place of log(x / h), and the weight has
  two derivatives. The head of the file says how each theorem stands to
  the corollary; README.md has the statements.
- By the theorem of this file: the hypothesis for any other field or
  L-function. Theorem 1.1 of [ERH] for every number field and what this
  repository has of Corollary 1.2 are in the ERH document.
- [ACH] and [ATG] as such: their theorems are not stated, only what the
  comparison uses (the foundation document).
- A relation between the intermediate statements and those of [L] or of
  [ERH]. They were translated by hand under the conventions cited; no
  theorem says that a constant of this repository is the notion of [L],
  and the final statement does not depend on it: it contains only the
  zeta function of the library of HOL Light, real and complex numbers.

## 10. Sizes and counts

The lines of the files, the top-level phrases of the load, its seconds
and its memory are made by each build of the repository and are not
stated here: `README.md` has the table of the loads;
`doc/timing_sessions.tsv` has each load, and each stage of the load of
the RH family, of which `RH/riemann_hypothesis.ml` is the first top file
(`doc/LAYOUT.md`, section 3); `doc/timing.tsv` has the seconds of every
file in each load; `doc/LAYOUT.md` has the files and lines of the
directories and of the groups of files of `RH/`.

The files of the load, by group:

    group         files    [L]           what it holds
    pressure        118    118  14,746   sectors, Bose systems, masks,
                                         tags (5)
    activation       87     87  10,033   transfer, sensors, the three
                                         laws (5)
    resonance        66     66   8,730   the pulse theorem (6)
    clock            53     53   7,309   the high digits (6)
    reflection       65     65   7,506   fans, the mirror bound, probes
                                         (6); the Frobenius read (5)
    tensor_rate      20     20   2,847   rates: copies, widths, spatial
                                         laws (6)
    primes           35     35   4,438   section 4; digit primes
    read             13     13   1,752   finite reads (6)
    digit_sum         8      8   1,084   the assembly (6)
    marginal          7      7     803   the marginal bound (6)
    label            11     11   1,327   labels, holdings, reads
    spectral books   25     25   2,240   the flat law (6)
    price            12     12   1,376   cells, views (3); the price at
                                         a residue field (5)
    comparison       15     15   1,281   section 3
    angular           7      7     605   the two measures on the plane
                                         of momenta
    spectral_price    4      4     412   from prices to rates
    six others        6      5     666   the top file; four files of
                                         section 4; power series (5)
    the proof       552    551  67,155
    the foundation  263
    libraries       141
    all             956

The groups are the files `RH/rh_*.ml` of the proof by the second word of
their names (digit_sum, tensor_rate, spectral_price: two words), and its
25 files `RH/oai_*.ml` as the spectral books; the foundation is the one
of section 8. The columns of [L] are the modules whose file, by the rule
of the port, is a file of the row, with their lines; the modules are
those of the import cone of the six modules that Main.lean imports for
'dedekindZeta_criticalLine' (1,016 modules with 190,421 lines; 619 of
them, with 76,703 lines, in ExtendedRiemannHypothesis). The 552 files
bind 6,498 names in capitals (theorems, and a few tactics, conversions
and rules) and define 33 types.

The correspondence with [L] was checked by names. Of the 619 modules, 602
have a file of the name that the rule of the port gives (with the prefix
rh_ or, for a general version, erh_). Of the 17 others, eight are of the
proof for general fields: Primes/Hecke.lean, six modules of the directory
Zeta and LFunction/ClassFieldTheory.lean. The nine others are
HolomorphicIntegral.lean, two modules of the directory SpectralPrice and
six of TensorRate: no theorem of a top file needs anything of them, and
they have no file here. The 27 files `oai_*.ml` of the load (the 25 of
`RH/` and the 2 of `Tensor/`) have the names of modules of the directory
LinearAlgebra/SpectralBooks (below lean/OAI) in that cone. The statements
of [ERH] that this document attaches to theorems of the repository are
those that the Lean module of the same name cites by the label of the
LaTeX source (110 modules of the cone cite 78 labels), except where the
text says "compare", "by its title" or "a reading of this file".

The loads of section 2 are static: the files that a top file names in its
loading lines, and so on, the top file counted (the core of HOL Light,
which is loaded before, is not counted). In [L] the import cone of
Activation/Theorem.lean has 487 modules and no module of the directories
Read, Marginal, TensorRate, Clock or Resonance, nor the modules of the
probes; that of Comparison/UnboundedGain.lean has 557 modules, 30 of the
directory Price and none of the proof of the product formula; that of
Primes/Theorem.lean has 168 modules, none of the directory Tensor.

What this document says of uses is a syntactic notion, counted by a
script in the files of the repository. A file cites a name if the name
stands in its code, comments apart; the counts of 8.1 are the names that
a file of the foundation binds at top level and that a file of the proof
cites. "Depends on" in section 8 is a notion of the kind by which the
repository was cut (`doc/LAYOUT.md`, section 5): a top-level phrase
depends on the latest earlier phrase that binds a name that it mentions,
and on the phrase that defines a constant or type that it mentions; a
theorem depends on what is reached so from the phrase that binds it, and
on a file if a definition or theorem of the file is reached. It can count
too much (a name that a proof mentions and does not need). By this count
the theorem depends on 892 of the 956 files of the load: 538 of the 552
files of the proof, 257 of the 263 of the foundation and 97 of the 141
library files (the ERH document, section 10, has the notion at more
length). The second theorem of `RH/riemann_hypothesis.ml` depends on more
than the first: on itself, on the two lemmas of `RH/rh_rational.ml` on
the zeros outside the strip, and on theorems of the libraries behind
them, on the values of the zeta function at 0 and at the negative
integers (`RIEMANN_ZETA_NEG_EVEN`, `Multivariate/zeta.ml`). The
statements that a named theorem is cited in a named file were checked in
the text of the file, and the quotations in the texts that they are from.

## 11. Sources

The preprints and the Lean library are in the repository
github.com/openai/math; the copy used was downloaded on 15 December
2026.

- [ERH] OpenAI, The extended Riemann hypothesis for Dedekind zeta
  functions, OpenAI Math Release preprint, 11 December 2026 (145
  pages). Read: Sections 1 to 5, Section 13, 20.8, and the statements
  and passages cited.
- [L] OpenAI, the Lean library lean/OAI of that repository, with its
  guide lean/docs/384.md. Read: the files named in this document, for
  the statements, declarations and headers cited; nothing of it was
  compiled or run.
- [Geom] OpenAI, Euclidean geometry in the asymptotic spectrum of
  tensors, OpenAI Math Release preprint, 24 November 2026; cited here
  through [ERH].
- [ACH] OpenAI, Adelic comparison for tensors and Hodge filtrations,
  OpenAI Math Release preprint, edition of 11 December 2026, and [ATG]
  OpenAI, Arithmetic tensor geometry, OpenAI Math Release preprint,
  edition of 11 December 2026: cited here through [ERH]; see the
  foundation document.
- [AC] L. Alpoge with Claude, Lean proof of RH and of GRH for Dirichlet
  L-functions, condensed edition, github.com/leanprover-community/
  riemann-hypothesis (its files README.md, GUIDE.md, INDEX.md and
  src/Statements.lean). The names and quotations of section 7 were
  compared with a clone of that repository of 3 December 2026 (its commit
  c8c3fcf).

The record of the port: what this document says of the port beyond the
files themselves (statements that were corrected, the reasons of some
departures from [L]) goes back to a description of the proofs of RH, ERH
and abc together that was written at the port. It is not in this
repository; every such statement is marked ("by the record of the port").

Cited from the reference list of [ERH], not read for this file: [Alp]
(Alpoge's announcement), [Bom] (E. Bombieri, Counting points on curves
over finite fields, Sem. Bourbaki 1972/73, Exp. 430), [Br] (R. Brauer,
On Artin's L-series with general group characters, 1947), [Dw] (B.
Dwork, On the rationality of zeta functions and L-series, 1967), [FM]
(R. Foote and V. K. Murty, Zeros and poles of Artin L-series, 1989),
[Heil] (H. Heilbronn, On real zeros of Dedekind zeta-functions, 1973),
[Hoe] (W. Hoeffding, Probability inequalities for sums of bounded
random variables, 1963), [LO] (J. C. Lagarias and A. M. Odlyzko,
Effective versions of the Chebotarev density theorem, 1977), [Sta] (H.
M. Stark, Some effective cases of the Brauer-Siegel theorem, 1974),
[Ste] (S. A. Stepanov, On the number of points of a hyperelliptic curve
over a finite prime field, 1969) and [Str] (V. Strassen, The asymptotic
spectrum of tensors, 1988).
