Beal: the route of the proof, compared with the paper and with the Lean
formalization
=======================================================================

This file follows the proof of the theorems of `Beal/beal_conjecture.ml`
from the final statements down to its inputs and says, step by step, where
it follows the paper, where it follows the Lean formalization from which
it was ported, and where it goes its own way. What each file holds is said
in its header; here theorems are named where a reader may want to find a
step. The sources are cited by the keys of section 11: [P] is the paper on
Beal's conjecture, [H] the paper on absolute height inequalities that [P]
uses, [W] the paper with the spectral inequality for one frequency
interval, all three in their own numbering; [L] is the Lean formalization,
cited by the paths of its files below lean/OAI/NumberTheory/Beal (one file
of the directory beside it is cited with that directory). Names in
backquotes are names of this repository or of HOL Light (theorems,
constants, files); names in single quotes are declarations of [L]. The
other proofs of the repository have documents of their own;
`doc/ROUTES.md` is an overview, and the foundation document
(`doc/ROUTE_TENSOR.md`) describes the calculus that this proof shares with
them (section 8).

The proof was ported from [L]. The rule of the port was one HOL Light file
for one Lean file and one theorem for one Lean theorem, so that "the proof
follows [L]" below means: the same lemmas in the same order, in the
encodings of sections 5 and 6. This was checked for the theorems that this
file names, against the declarations of [L] that it names; below them it
is the rule under which the files were written. Where the proof leaves [L]
it is said, with the reason. The repository has of each file what the
theorems that `check.ml` prints need: a definition or theorem on which
none of them depends was taken out (`doc/LAYOUT.md`, section 5, has the
rule and its exceptions), so that a file may hold less than its Lean file.

## 1. What is proved

`Beal/beal_conjecture.ml` proves, with no hypothesis:

    BEAL_CONJECTURE
     |- !a b c x y z.
            0 < a /\ 0 < b /\ 0 < c /\ 3 <= x /\ 3 <= y /\ 3 <= z /\
            a EXP x + b EXP y = c EXP z
            ==> ?p. prime p /\ p divides a /\ p divides b /\ p divides c

and `Beal/pbeal_fermat.ml`, which it loads, proves from it:

    BEAL_FERMAT
     |- !n x y z. 3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
                 ==> ~(x EXP n + y EXP n = z EXP n)

Both are statements on natural numbers. The load of
`Beal/beal_conjecture.ml` ends with the three axioms of HOL Light, and the
two theorems have no hypotheses (`Beal/check.ml` loads the file and prints
them and `BEAL_SPECTRAL_INEQUALITY`, each with the number of its
hypotheses, and the axioms).

The second statement is proved a second time, without the finite
computations of section 7: `BEAL_FERMAT_DIRECT`
(`Extras/beal_fermat_direct.ml`, a load of its own; 3.2).

The first is [P], Theorem 1.1, and is, variable for variable, the theorem
'conjecture' of Main.lean in [L] (there the hypotheses are separate
antecedents). [L] derives two more forms: the statement with the greatest
common divisor of the three bases ('beal_conjecture', GCD.lean; no theorem
here has this form) and Fermat's Last Theorem in the form of its library
('fermatLastTheorem', FermatLastTheorem.lean, through a theorem of that
library on coprime bases). `BEAL_FERMAT` is proved directly, by induction
on z: the common prime is divided out. The proof of Fermat's Last Theorem
by modularity in HOL Light, from which the library files of `FLT/` come,
is not in this repository, and nothing of it is used but those library
files (section 8).

The proof has one analytic statement in the middle, and it is proved here
as a theorem of its own:

    BEAL_SPECTRAL_INEQUALITY
     |- beal_spectral_inequality

where (`Beal/beal_spectral.ml`)

    beal_spectral_inequality <=>
        !k emb s.
            beal_spectral_field k /\
            galois_extension (subfield_generated k {},k) I /\
            real_embeddings k = {} /\
            beal_spectral_place_emb k emb /\
            beal_spectral_input k emb s
            ==> beal_spectral_input_bound k s

For a number field k inside the complex numbers that is Galois over Q and
has no real embedding, an input s consists of a band [lo,hi) of positive
frequencies, a nonzero row x of two integers of k, at every finite place v
a flag (a basis of Z^2 of determinant 1 with a weight w >= 0 and bounds
c >= 0, d <= c) that fits x at v, and a finite list of rows of integers of
k among which are all conjugates of x; the flags are null (w = c = d = 0)
at almost all places and satisfy a strict condition of stability. The
bound is

    beal_spectral_input_bound (k:complex ring) (s:beal_input) <=>
        sum (tr_arith_fin_place k)
            (\v. tr_arith_place_weight k (INR v) *
                 (beal_spectral_flag_psi (beal_spectral_input_flag s v)
                                         (beal_spectral_input_band s) +
                  &2 * beal_band_width (beal_spectral_input_band s) *
                  beal_spectral_input_delta k s v -
                  beal_spectral_flag_w (beal_spectral_input_flag s v) *
                  beal_spectral_input_s k s v)) <=
        beal_band_width (beal_spectral_input_band s) *
        (beal_spectral_input_j k s +
         &2 * beal_band_len (beal_spectral_input_band s) +
         &4 * beal_spectral_theta (beal_spectral_input_band s))

On the left is a sum over the finite places, weighted by the local
degrees: `beal_spectral_flag_psi` is the integral over the band, against
du/u, of min(w, 2c/u - w, d/u); the second term is the valuation of the
row x, times twice the width 1/lo - 1/hi of the band; the third is the
weight times a length of the first row of the flag in a metric at infinity
(`beal_spectral_input_s`). On the right the width of the band multiplies
the sum of three terms: half the mean, over the complex embeddings, of the
logarithm of the determinant of 1 + T*T, T being the matrix of the rows
(`beal_spectral_input_j`); twice the logarithmic length log(hi/lo) of the
band; and four times an explicit function of hi/lo
(`beal_spectral_theta`). To fit x means: x = r (alpha + t beta) for the
two rows alpha, beta of the flag and some r, and t
(`beal_spectral_flag_slope`) has valuation at least c and "first-order
coefficient" of valuation at least d, on the scale on which p has
valuation log p. In [L] and here the second condition is a bound for the
values at t of all approximate derivations (`beal_jbound`, section 5).
Section 6 says where this inequality stands in the literature: it is not
the inequality of [H] that [P] uses.

The statement is the proposition 'SpectralInequality' of Spectral.lean,
proved in [L] as 'inequality' (SpectralBound/Inequality.lean), with the
changes of representation of sections 5 and 6; one of them is visible
above: the embeddings at the finite places are data (the variable emb),
and the inequality is asserted for every choice.

Not proved: the two height bounds of [P] (its Theorems 1.2 and 1.3) and
the inequality of [H] behind them; the other theorems of [P]. See
section 9.

## 2. The proof in one page

    BEAL_CONJECTURE, BEAL_FERMAT
     |  Beal/beal_conjecture.ml, Beal/pbeal_fermat.ml
    BEAL_MAIN_OF_SPECTRAL                       |- pbeal_conjecture
     |  Beal/beal_main.ml, by BEAL_CONJECTURE_OF_SIGNATURE_FAMILIES:
     |  exponents reduced to 4 and odd primes, and sorted  [section 3]
     +-- (3,3,3), (3,3,4), (3,4,4), (4,4,4): classical descents  [3.2]
     +-- BEAL_PAIR_EXCLUDE        i >= 4, or i = 3 and j >= 5
     |     four searches by residue classes; (3,5,5) by a descent
     |     in Z[zeta_5]                                   [7.3, 7.4]
     +-- BEAL_TWOCUBES_EXCLUDE33K (3,3,k), k >= 5              [7.5]
     +-- BEAL_EDWARDS_EXCLUDE345  (3,4,5)                      [7.6]
     +-- BEAL_MORDELL_EXCLUDE34   (3,4,k), k >= 7              [7.7]
          +-- BEAL_KLEIN_FINITE347  (3,4,7) below 2^240        [7.8]
     each with height bounds for sums of powerful numbers  [section 4]:
        BEAL_CYCLIC_RATIONAL_BOUNDS, BEAL_CYCLIC_DEGREE_SIX_OF_GLOBAL,
        BEAL_CYCLIC_DEGREE_TWELVE_OF_GLOBAL, BEAL_TWOCUBES_BOUND_NORM
         |  five covers of the projective line and their local rates
        BEAL_CYCLIC_BRIDGE: the global cyclic inequality   [section 5]
         |  BEAL_CYCLIC_LOCAL_BRIDGE; frames of conjugate rows
        BEAL_SPECTRAL_INEQUALITY                           [section 6]
         +-- BEAL_WP_FROM_INPUTS: a pricing system (product formula)
         |     +-- RH_COLD_PRICE_EXISTS_PF: the calculus shared with
         |         the other proofs of the repository      [section 8]
         +-- BEAL_JETS_JETS, BEAL_JETS_JETS_FLAG_OVERLAP: local jets
         +-- BEAL_NS_RULE: the neutral substitution
         |     +-- BEAL_PE_RESULT, from PNT_THETA_ERROR
         +-- BEAL_CAL_CALIBRATE: the calibration
         +-- BEAL_SB_SOURCE_OF_LAWS, BEAL_SB_BOUND: the synthesis

No theorem of this chain has another theorem of the chain as a hypothesis:
each cites the theorems below it. (In [L] the steps are implications
between propositions, joined in Main.lean.)

There are three routes to the conjecture.

- [P]. Two height bounds: a sum of three pairwise coprime 3-full integers
  of which two are 4-full outside 3 has all terms below 2^57 (the last
  assertion of Theorem 1.2), and a sum of three pairwise coprime 4-full
  Eisenstein integers has all terms of modulus below 2^55 (Theorem 1.3).
  Both come from one inequality, [H], Theorem 3.3, applied on two covers
  of the projective line (Sections 3 to 7). Then (Section 2) one
  enumeration of the pairs of powers below 2^57 settles every signature
  with at most one cube, and the signatures with two cubes are settled by
  the second bound, a descent for three cubes, an argument with the trace
  of a root for prime exponents from 7 on, and two theorems of Bruin [B]
  for the exponents 4 and 5.
- [L]. One inequality of another kind, for one point and one frequency
  interval, with a term that grows with the degree of the cover
  (section 4.4). Its bounds are 2^74 when all three terms are 4-full and
  go up to 2^270 when one term is a cube, so that four searches settle
  only a part of the signatures; (3,5,5), (3,4,5), (3,4,7), (3,4,k) for
  k >= 11 and (3,3,k) are treated one by one, with the field of the fifth
  roots of unity, forms of degree twelve, the Klein quartic, binary cubic
  forms and the Eisenstein integers, each with a finite computation of
  its own.
- This repository. The route of [L]: the same reduction to signatures, the
  same bounds, the same inequality, and the same chain of statements to it
  (the port was made file by file). Its files are 727 of the 728 files
  `Beal/beal_*.ml` (the other is the top file of the second proof of
  Fermat's Last Theorem, 3.2) and the 46 files `Beal/pbeal_*.ml`. The
  second prefix marks files that were first written for a port of the
  route of [P]; they
  are part of this proof like the others (section 8). The route of [P]
  itself is not formalized (section 9).

The differences from [L] in brief, each with its place below:

- The finite computations. None of the checking programs of [L] is ported.
  Every search and every certificate check is a proof by inference,
  organized for HOL Light: trees of residue classes whose lemmas are
  shared between rows, certificates found by ordinary computation and
  checked by inference (section 7). The files of the searches and of the
  signatures with special treatment take most of the time of the load
  (`doc/timing.tsv`).
- The representation. Number fields are subfields of the complex numbers;
  an embedding into an algebraic closure of Q_p is replaced by the
  absolute value that it induces on the algebraic numbers; finite types
  are finite sets; the classes of laws of [L] are theorems (sections 5
  and 6).
- The libraries. Where [L] uses its library (Mathlib), the proof here uses
  the library files of HOL Light and of this repository: Fermat's Last
  Theorem for the exponents 3 and 4, the Eisenstein and Gaussian integers,
  cyclotomic fields, a class number and units, and it proves directly what
  they lack: a reduction of binary quadratic forms, the calculus of
  valuation rings of the reals, measures on the line (as densities),
  truncated Witt vectors for all primes (sections 3, 6 and 7).
- The prime number theorem. [L] proves it with the classical error term;
  the proof here takes the theorem of the library with a weaker error
  term, and the interface is restated. This is the only place where a
  statement between two parts of the proof is not that of [L] (section
  6.4).
- The period ring. The ring A_inf of Fontaine is the ring of the files
  `Beal/pbeal_m4_*.ml`, first built for the route of [P], not the Witt
  vectors of a tilt as in [L] (section 6.4).
- One bound of [L] that nothing uses is not stated (section 4.3).

## 3. From the conjecture to signatures

### 3.1 The reduction

In [P]: the proof of Theorem 1.1 (end of Section 2). A solution without a
common prime has pairwise coprime bases, so the three powers form a
primitive sum of 3-full integers. If at most one exponent is 3, the bound
2^57 and the enumeration of Lemma 2.1 apply; the exponents are not
reduced. If two exponents are 3, the third is replaced by an odd prime
divisor d, or by 4.

In [L]: every exponent is replaced by a divisor that is 4 or an odd prime
('ReducedExponent', ReducedPowers.lean), the three exponents are sorted,
and the conjecture follows from the exclusion ('Exclude') of the sorted
triples of four kinds, the hypotheses of
'conjecture_of_signature_families' (Signatures.lean), and of the three
signatures of 3.2.

Here: `Beal/beal_signatures.ml` follows [L]:

    BEAL_CONJECTURE_OF_SIGNATURE_FAMILIES
     |- (!i j k. beal_reduced_exponent i /\ beal_reduced_exponent j /\
                 beal_reduced_exponent k /\ i <= j /\ j <= k /\
                 (4 <= i \/ 5 <= j)
                 ==> beal_exclude i j k) /\
        (!k. prime k /\ 5 <= k ==> beal_exclude 3 3 k) /\
        beal_exclude 3 4 5 /\
        (!k. prime k /\ 7 <= k ==> beal_exclude 3 4 k)
        ==> pbeal_conjecture

where `pbeal_conjecture` (`Beal/pbeal_defs.ml`) is the statement of
`BEAL_CONJECTURE` as a constant, and (`Beal/beal_primitive_sum.ml`)

    beal_exclude (i:num) (j:num) (k:num) <=>
        !a b c. ~beal_primitive_sum (a EXP i) (b EXP j) (c EXP k)

A primitive sum (`beal_primitive_sum`) is a triple of positive, pairwise
coprime natural numbers one of which is the sum of the other two ([P] has
three nonzero integers with sum zero); `beal_full` k n says that every
prime dividing n divides it at least k times. The two lemmas on integers
that the reduction needs, `PBEAL_REDEXP_DIVISOR` and
`PBEAL_PAIRWISE_COPRIME`, were first proved for the route of [P]
(`Beal/pbeal_main.ml`, one of the 46 files of section 8); the reduced
exponents of that file are those of `beal_reduced_exponent`
(`BEAL_REDUCED_EXPONENT_REDEXP`). The four hypotheses are the four
theorems of the diagram of section 2; `Beal/beal_main.ml` puts them in.

### 3.2 The signatures (3,3,3), (3,3,4), (3,4,4) and (4,4,4)

In [L] and here these are excluded without a height bound.

    signature  [P]          [L]              here
    (3,3,3)    Lemma 2.3    its library      FLT3
    (3,3,4)    [B]          a descent        PBEAL_CUBES_FOURTH
    (3,4,4)    Lemma 2.1    two descents     PBEAL_FOURTH_PLUS_CUBE,
                                             PBEAL_FOURTH_MINUS_CUBE
    (4,4,4)    Lemma 2.1    its library      FLT4

In [P] the signature (3,3,3) is a descent in the Eisenstein integers
(Lemma 2.3), the signatures (3,4,4) and (4,4,4) are among those of the
enumeration below 2^57, and two cubes with a fourth or a fifth power are
quoted from [B] (Theorems 1 and 2 there, as [P] cites them). [L] takes the
exponents 3 and 4 of Fermat's Last Theorem from its library
('exclude333' of SmallSignatures.lean; Pair.lean) and has elementary
descents of its own for the other two: for x^3 + y^3 = z^4 the theorem
'no_334' of Eisenstein/Case334.lean, with Eisenstein/Descent334.lean; for
x^4 + y^4 = z^3 and x^4 - y^4 = z^3 the theorems 'plus' and 'minus' of
QuarticCube/Plus.lean and QuarticCube/Minus.lean (through the Gaussian
integers, the equation u^4 - 3 v^4 = w^2, and cubes in arithmetic
progression).

Here: `BEAL_EXCLUDE333`, `BEAL_EXCLUDE334`, `BEAL_EXCLUDE344`
(`Beal/beal_small_signatures.ml`) and `BEAL_PAIR_FOUR`
(`Beal/beal_pair.ml`). `FLT3` (`Baker/flt3.ml`) and `FLT4`
(`Library/pythagorean.ml`) are theorems of the libraries. The descents of
[L] are in files that were first written for the route of [P]: for (3,3,4)
in the place of the quotation of [B], for (3,4,4) to take the signature
out of the search. They are among the 46 files of section 8:
`Beal/pbeal_descent334.ml` and `Beal/pbeal_cubes_fourth.ml` for (3,3,4),
with the factorization of a sum of two cubes in the Eisenstein integers
(`PBEAL_TWOCUBE_SPLIT`, `Beal/pbeal_twocube.ml`: the root extraction of
[P], Lemma 2.2); `Beal/pbeal_fourth_plus_cube.ml` with
`PBEAL_GAUSSIAN_POWER` and `PBEAL_QUARTIC_DESCENT`, and
`Beal/pbeal_fourth_minus_cube.ml` with `PBEAL_AP_DESCENT` and `FLT3_INT`,
for (3,4,4). The Eisenstein integers are the ring
`imag_quadratic_integers` 3 of the library, a subring of the complex
numbers (`Baker/quadint_defs.ml`; the facts used are collected in
`Beal/pbeal_eisenstein.ml`), and the Gaussian integers are those of
`Baker/lebesgue.ml`; [L] builds the Eisenstein integers as a quadratic
algebra over Z with a Euclidean algorithm (Eisenstein/Basic.lean). Why:
these rings and the two cases of Fermat's Last Theorem were in the
libraries.

Fermat's Last Theorem in the form `BEAL_FERMAT` is a corollary of the
whole proof. Of its cases, the exponents 3 and 4 are the classical
theorems, and a prime exponent from 5 on is settled by the bound 2^74 of
section 4 and the first of the searches of section 7. In [P] the exponent
3 is Lemma 2.3, and 4 and the primes from 5 on are settled by the bound
2^57 and the enumeration (end of Section 2).

`Extras/beal_fermat_direct.ml` proves the same statement a second time, as
`BEAL_FERMAT_DIRECT`, without a search. Of the proof of the conjecture it
uses the bound 2^74 (the first conjunct of `BEAL_CYCLIC_RATIONAL_BOUNDS`)
and nothing else. An exponent is a multiple of 4 or of an odd prime; 4 and
3 are the classical theorems. For a prime p from 5 on and a solution with
coprime x and y the bound gives z^p < 2^74, and by the relations of Barlow
and Abel each of z - x, z - y and x + y is a p-th power or p^(p-1) times a
p-th power. From p = 11 on the bound leaves only z - x = z - y = 1, so
x = y = 1, which is no solution; for p = 5 and p = 7 a short list of
triples of values is left, and none is a solution (this is evaluated).
`Extras/check_fermat.ml` loads the file and prints the theorem; the load
has none of the files of the finite computations of section 7.

The idea of this second proof is D. J. Bernstein's (section 11 has where
he wrote). He proposed to do Fermat's Last Theorem directly rather than
Beal's conjecture first: for sums of three pairwise coprime 4-full numbers
the bound of [P] is M < 2^42 (Section 1, after Theorem 1.2), so that with
the exponent 3 settled z is at most 337 for the exponent 5, and only small
checks remain. He made them by congruences: for the exponent 5 each of the
primes 11, 41, 71 and 101 divides xyz, and the exponents 7, 11 and 13 are
settled modulo 71, 23 and 53. That bound has no formal proof (section 9).
With the bound 2^74 these congruences do not suffice, and the proof here
takes the relations of Barlow and Abel.

## 4. The height bounds

### 4.1 In the paper

[P], Sections 3 to 7, prove Theorems 1.2 and 1.3. A primitive sum
A = B + C is the point -B/C of the projective line; two covers of the
line are fixed ((3.1) there):

    D:  r^2 = -B/C,  U^3 = (1 + r)/(1 - r)        six points above -B/C
    X:  t^4 = -B/C,  U^3 = i (1 + t)/(1 - t)      twelve points

Divisibility of B, C on D, and of A on X, becomes proximity of U to the
vertices of the hexagon U^6 = 1; the row L(U) = (1 - U, zeta - zeta^2 U)
((3.2)) makes the six vertices rational lines, the "flags", and a point of
the fibre is a "mark". The mean height of the fibre is H/6 on D and H/12
on X up to bounded terms (Lemma 3.2), and a mark is not rational
(Lemma 3.1). [H], Theorem 3.3, applied to one mark, with the numbers of
layers read at the frequency z given by the profiles
a_D = 2 on [1,2), 1 on [2,5) and a_X = 2 on [1,4), bounds the sum of the
local gains by the height of the mark plus a constant Phi, with
Phi_D < -.256040 and Phi_X < -.31891 (Section 4.1 and 4.2). The local
gains are bounded below by rates per unit of the order of a prime in a
term (Sections 4.3 to 6): on D the two rates at order four are .12199 and
.05112, with sum above 1/6; on X the rate at order three is .10009, above
1/12. Section 7 combines them: M < 2^57 if two terms are 4-full outside
3, and H < 37.54 < 55 log 2 for 4-full Eisenstein integers.

### 4.2 In the Lean formalization

[L] has no counterpart of Theorems 1.2 and 1.3. Its directory Cyclic
derives, from the spectral inequality of section 1, one inequality for
points on covers ('Global', Cyclic/Global.lean, by 'global_of_spectral' of
Cyclic/Bridge.lean) and from it explicit bounds for primitive sums of
powerful numbers, each made for its use:

- The covers. Two "shapes" (Cyclic/Cover.lean): 'square' with a root w of
  w^2 + 1 and n = 2, 'hex' with a root w of w^2 + w + 1 and n = 3; the row
  of a point z is (1 - z, w - (-w - e) z), e = 0 or 1. For the hex shape
  this is the row L(U) of [P]. A point is a z with z^n = t for a ratio t
  that avoids 0, 1, -1.
- Three "fibre" covers ('Fiber', Cyclic/FiberLocal.lean,
  Cyclic/FiberGlobal.lean): t is a ratio X/Y of two terms of the sum or a
  square root of it, so that z^d = X/Y with d = 3, 4, 6; the frequency
  bands are [1/q,1) with q = 15/8, 21/8, 31/8.
- The cover of degree six (Cyclic/DegreeSixBound.lean): z^3 =
  (y' + x')/(y' - x') with x'^2 = +-x, y'^2 = +-y. This is the cover D of
  [P]. The band is [1/4,1).
- The cover of degree twelve (Cyclic/DegreeTwelveLocal.lean,
  Cyclic/DegreeTwelveBound.lean): z^3 = i (u + v)/(u - v) with u^4 = +-n,
  v^4 = +-q. This is the cover X of [P]. The band is [8/31,1).
- The local estimate that a point may claim at a prime is one of three
  cases, 'inactive', 'active' and 'light' ('Local', Cyclic/Local.lean);
  in the active case the gain is, up to a correction at the prime n, the
  'score' 2 (exp(-sigma/2) sqrt(q) sqrt(d (2c - d)) - c)/(q - 1) of
  bounds c, d for the two layers, sigma being the logarithmic length of
  the flag.

So [L] has the two covers of [P] and three more, one inequality with one
band and two layers on it in the place of the profiles of [P], and no
statement on the orders of single primes.

### 4.3 Here

`Beal/beal_cyclic_*.ml`, 39 files, follow [L]: they are the 32 files of
its directory Cyclic (three of them in one, `Beal/beal_cyclic_bounds.ml`),
its algebra of jets (Jets.lean and four files of the directory Jets),
TwoCubes/Height.lean, and three files without counterpart. The bounds
(they are the interface between the analytic part and the signatures):

    BEAL_CYCLIC_RATIONAL_BOUNDS
     |- (!t u v. beal_primitive_sum t u v /\
                 beal_full 4 t /\ beal_full 4 u /\ beal_full 4 v
                 ==> MAX t (MAX u v) < 2 EXP 74) /\
        (!t u v. beal_primitive_sum t u v /\
                 beal_full 3 t /\ beal_full 5 u /\ beal_full 6 v
                 ==> &40026 / &100000 * log(&t) <=
                     log(&u rpow (&1 / &3) + &v rpow (&1 / &3)) +
                     &3002 / &1000 + log(&u) / &30) /\
        (!t u v. beal_primitive_sum t u v /\
                 beal_full 7 t /\ beal_full 3 u /\ beal_full 3 v /\
                 MAX u v <= 2 * t
                 ==> MAX t (MAX u v) < 2 EXP 112)

    BEAL_CYCLIC_DEGREE_SIX_OF_GLOBAL
     |- !x y z a b (r:real) (s:real).
            beal_primitive_sum x y z /\
            beal_short_weight a r /\ beal_long_weight b s /\
            beal_full a x /\ beal_full b y /\ beal_full 3 z
            ==> r * log(&x) + s * log(&y)
                <= max (beal_log_ht x y z / &3) (&10) + &2333 / &1000

    BEAL_CYCLIC_DEGREE_TWELVE_OF_GLOBAL
     |- (!t n q. beal_primitive_sum t n q /\
                 beal_full 3 t /\ beal_full 4 n /\ beal_full 4 q /\
                 &60 <= beal_log_ht t n q
                 ==> &2001 / &10000 * log(&t) <=
                     &439 / &100 + log(sqrt(&n) + sqrt(&q)) / &3) /\
        (!t n q. beal_primitive_sum t n q /\
                 beal_full 3 t /\ beal_full 4 n /\ beal_full 4 q /\
                 256 * n <= q
                 ==> MAX t (MAX n q) < 2 EXP 191)

    BEAL_TWOCUBES_BOUND_NORM
     |- !n e al s. beal_twocubes_solution n e al s
                       ==> (norm al pow 2) pow n <= &2 pow 177

The first is 'rationalBounds' (Cyclic/Rational.lean), from the fibre
covers of degree 4, 6 and 3 in this order; the second is
'degreeSix_of_global' (Cyclic/DegreeSixBound.lean), with the weights
.22362, .25609, .28297, .29906 (`beal_short_weight`) and .08986, .11453,
.13496, .14718 (`beal_long_weight`) for terms that are 4-, 5-, 7- and
11-full; the third is 'degreeTwelve_of_global'
(Cyclic/DegreeTwelveEstimate.lean); the fourth is 'bound_norm'
(TwoCubes/Height.lean), from the fibre cover of degree four at two
conjugate points: al is the Eisenstein integer of the normalized equation
of a solution of x^3 + y^3 = z^n (section 7.5), and the bound is on the
n-th power of its norm. The local estimates are derived with the rules
for valuations and jets of `Beal/beal_cyclic_jets_valuation.ml`,
`Beal/beal_cyclic_jets_algebra.ml` and `Beal/beal_cyclic_jets_peel.ml`,
and each bound ends in inequalities between explicit real numbers with
margins down to 2.9e-6 (the headers of `Beal/beal_cyclic_fiber_numbers.ml`
and `Beal/beal_cyclic_degree_six_bound.ml` list them).

The differences from [L]:

- 'DegreeTwelve' in [L] has a third bound (2^206 when the two 4-full terms
  are at most twice the cube: the field 'lt' of Cyclic/DegreeTwelve.lean).
  It is not stated here. Why: nothing in [L] or here uses it.
- The numerical inequalities are proved by `BEAL_NUM_TAC`
  (`Beal/beal_numerics.ml`), rational interval arithmetic by inference
  with a precision that grows on demand; [L] has a tactic of the same
  purpose ('beal_num', Numerics.lean and three files of Numerics), which
  is not ported.
- The representation of the next section.

How the bounds are used, in bits (the theorems are in
`Beal/beal_pair.ml`, `Beal/beal_pair_height.ml`,
`Beal/beal_edwards_bridge.ml`, `Beal/beal_mordell_signature34.ml`; for the
column of [P]: Lemmas 2.1 to 2.4 and the proof of Theorem 1.1):

    signature (reduced,  [P]                 [L] and here
    sorted)
    (>=4, >=4, >=4)      2^57, enumeration   2^74; a search
    (3, >=7, >=7)        2^57, enumeration   2^102; a search
    (3, 5, >=7)          2^57, enumeration   2^129 and 2^99, or 2^75
                                             and 2^102; two searches
    (3, 5, 5)            2^57, enumeration   2^191 and 2^165; Z[zeta_5]
    (3, 4, 5)            2^57, enumeration   2^270; forms of degree 12
    (3, 4, 7)            2^57, enumeration   2^191 (used: 2^240); the
                                             Klein quartic
    (3, 4, >=11)         2^57, enumeration   2^191, and 2^167 for the
                                             power; binary cubic forms
    (3, 3, >=7)          2^55, Lemma 2.4     2^177 for a norm; a sieve
    (3, 3, 5)            [B]                 2^177 for a norm; a sieve

(`BEAL_PAIR_ALL_FOUR`, `BEAL_PAIR_TWO_SEVEN`, `BEAL_PAIR_BOUND357` and
`BEAL_PAIR_BOUND375`, `BEAL_PAIR_BOUND355`, `BEAL_EDWARDS_BOUND`,
`BEAL_MORDELL_BOUNDS`, `BEAL_TWOCUBES_BOUND_NORM`. The bound of degree six
enters through `BEAL_PAIR_COMBO`.)

### 4.4 The two inequalities, and what the difference costs

[H] describes the difference itself (Section 1.4): the inequality of [W]
"treats one point on one interval. It requires a strict margin on the
target masses and uses the metric on the graph of the matrix of conjugate
rows", and for the rows of the k conjugates of a point "[e]stimating the
operator norm by sqrt k can cost (1/2) log k in the height. Keeping that
term would make the inequality depend on the field needed to specify the
point". The inequality of [H] (Theorem 2.1; Theorem 3.3 for marks that are
not rational) has no error that depends on the degree, and it lets the
point and the number of layers change from one frequency interval to the
next. The spectral inequality of [L] and of this repository is of the
first kind (section 6.1). Three things follow.

1. The term of the degree. The global cyclic inequality (displayed in
section 5) bounds the sum of the local gains by a bound h for the points
at infinity plus a constant of the shape plus the positive part of

    log(n CARD r / 2) + the budget of the band,

where n is 2 or 3 and r is a finite set that contains the ratios t of the
points and is closed under the conjugations and inversions that the cover
requires (`beal_cyclic_inverse_stable`). The logarithm is that of the
constant of the frame of conjugate rows of section 5. It is log 3 for the
cover of degree six (`BEAL_CYCLIC_DEGREE_SIX_OVERHEAD`), log 12 for the
cover of degree twelve (`BEAL_CYCLIC_DEGREE_TWELVE_COST`; with the budget
of the band it makes 1.903 of the constant 4.39 of that bound), and the
logarithm of the degree times the number of points for a fibre cover
(`beal_cyclic_fiber_expense`). The comparison of [P] has no term of this
kind: the constant that it adds to the height of the mark is Phi,
negative for both covers. (The heights of the two statements are not
normalized alike, so the constants cannot be set side by side.)

2. The rates. Compare the rate with the slope of the height on the other
side. For the cube on the cover of degree twelve the proof here has .2001
against 1/6, a ratio of 1.2006; [P] on X at order three has .10009 against
1/12, a ratio of 1.2011. For two 4-full terms on the cover of degree six
it has .22362 + .08986 against 1/3, a ratio of .940, below 1, so that the
bound of degree six says nothing in this case; [P] on D at order four has
.12199 + .05112 against 1/6, a ratio of 1.039. With one band and two
layers on all of it the cover D does not bound a sum of a cube and two
fourth powers; the profile of [P] on D (two layers on [1,2), one on [2,5))
does. Hence the signatures (3,4,k) are bounded here by a fourth and a k-th
power on the cover of degree six (.22362 + .13496 with a 7-full term,
.25609 + .08986 with a fifth power) or by the cube on the cover of degree
twelve. (This comparison of the two tables of rates is a remark of this
file.)

3. The bounds. A bound in bits is, roughly, the constant of an inequality
divided by the excess of the rate over the slope: T >= 2^74 would give
.54638 L <= (log 2 + L)/2 + 2.020 for L = log T (header of
`Beal/beal_cyclic_rational.ml`), an excess of .046 against a constant of
2.37. The smallest excess is .013 (.25609 + .08986 against 1/3, in the
bound 2^270 for the signature (3,4,5): header of
`Beal/beal_edwards_bridge.ml`). The bounds are 74 to 270 bits, against 57
and 55 in [P].

The cost is in the finite part: one enumeration of 271,433,350 pairs in
[P] against four searches of 1.47e10, 1.24e9, 1.66e9 and 2.22e12 tests
and five special developments (section 7). What the route of [L] gains is
in the analytic part: its inequality has a formal proof, and the
inequality of [H] has none (section 9).

## 5. The global cyclic inequality

`BEAL_CYCLIC_BRIDGE` (`Beal/beal_cyclic_bridge.ml`; the notions of its
statement are in `Beal/beal_cyclic_global.ml`) is the inequality from
which the bounds of section 4 come. Its data: a shape s with a root w;
finitely many points, given by ratios a i / b i of algebraic numbers that
lie in an admissible finite set r; a band [1/q,1); a bound h for the
points at infinity. Its hypothesis: at every prime p, for every absolute
value f above p on the algebraic numbers, the points claim local gains
d i by the local predicate of 4.2 (`beal_cyclic_shape_local`), and the
mean of the gains, with a correction for common factors that is bounded
by a function cap, is at least g p; and h is at least 9 plus the sum of
the cap p log p. Its conclusion:

    beal_cyclic_prime_sum g <=
    h + beal_cyclic_shape_delta s +
    max (&0) (log(&(beal_cyclic_shape_n s) * &(CARD r) / &2) +
              beal_cyclic_budget q)

where `beal_cyclic_prime_sum` g is the sum of the g p log p.

In [P] there is no such step: the inequality of [H] is applied to the
marks directly (4.1). In [L] it is the proposition 'Global' applied to the
predicate 'Local' (Cyclic/Global.lean, Cyclic/Local.lean), proved by
'global_of_spectral' (Cyclic/Bridge.lean) from the spectral inequality and
the local bridge 'localBridge' (Cyclic/LocalEstimate.lean).

Here the proof follows [L], in five steps.

1. The local bridge, `BEAL_CYCLIC_LOCAL_BRIDGE`
   (`Beal/beal_cyclic_local_estimate.ml`): at a prime, a point z with
   z^n = t and a local claim for t have a flag that fits the row of z and
   is credible for the claimed gain (`beal_cyclic_credible`: the gain is
   paid by the integral `beal_spectral_flag_psi` of the flag over the band
   minus its weight times a penalty). A point whose n-th power is close to
   1 or -1 is close to an n-th root of it
   (`Beal/beal_cyclic_local_nearest.ml`), and the rows of these roots are
   first rows of flags (`Beal/beal_cyclic_directions.ml`); at a prime
   where the point claims nothing, the slope of its row is bounded by a
   Wronskian of jets (`Beal/beal_cyclic_local_inactive.ml`).
2. The frame, `BEAL_CYCLIC_BRIDGE_CYCLIC_FRAMED`
   (`Beal/beal_cyclic_bridge_cyclic_frame.ml`): in a Galois number field
   that contains w and the points, the row of a point belongs to a finite
   family of rows, closed under conjugation, whose Gram matrix at every
   complex embedding is L times a fixed matrix of the shape
   (`beal_cyclic_bridge_framed`), with L <= n CARD r / 2.
3. The stable frame bound, `BEAL_CYCLIC_BRIDGE_STABLE_LE`
   (`Beal/beal_cyclic_bridge_frame.ml`): for a framed row and stable flags
   that fit it, the left side of the spectral inequality, with penalties
   of the shape in the place of the lengths of the flags, is at most the
   width of the band times the height of the row plus log L plus the two
   terms of the band. Here the spectral inequality is used: it is applied
   to inputs whose rows are integral multiples of the rows of the frame,
   rescaled so that their Gram matrices tend to the fixed matrix
   (`BEAL_CYCLIC_BRIDGE_EXISTS_BALANCED`, `BEAL_CYCLIC_BRIDGE_TENDSTO_GRAM`);
   `BEAL_SPECTRAL_INEQUALITY` is cited in `BEAL_CYCLIC_BRIDGE_PADDED_LE`.
4. Without stability, `BEAL_CYCLIC_BRIDGE_BOUND`
   (`Beal/beal_cyclic_bridge_stability.ml`): credible flags either have
   small total weight, and then the gains are bounded directly, or are
   stable for the band [1/q,1), and then step 3 applies.
5. The assembly, `BEAL_CYCLIC_BRIDGE_FIELD_BOUND`
   (`Beal/beal_cyclic_bridge_bounds.ml`) and `BEAL_CYCLIC_BRIDGE`: the
   flags of step 1 at all places, the product formula for the corrections
   (`Beal/beal_weighted.ml`), and a Galois number field that contains
   finitely many given algebraic numbers (`BEAL_CYCLIC_BRIDGE_EXISTS_FIELD`)
   and has no real embedding because it contains w
   (`BEAL_CYCLIC_BRIDGE_TOTALLY_COMPLEX`).

The differences from [L] are in the representation; they hold for the
whole port.

- Fields. A number field is a subfield of the complex numbers
  (`beal_spectral_field`), and the algebraic closure of Q ('Qbar' of
  Cyclic/Global.lean) is the field `algebraic_numbers` of the library,
  inside the complex numbers; [L] has abstract fields and homomorphisms
  between them. Finite index types are finite sets.
- Places above p. A homomorphism of the algebraic numbers into an
  algebraic closure of Q_p, as in the hypothesis of 'Global', is replaced
  by the absolute value that it induces: f with `beal_pabs` p f, a
  nonarchimedean absolute value on the algebraic numbers with the value
  1/p at p. The image of x is x itself, measured by f.
- Jets. In [L] a jet is a map from that closure to its completion that is
  additive and a derivation up to errors of the size of the arguments
  ('Jet', Jets.lean), and 'JBound', 'JExact' of Jets.lean bound a number
  and its image under every jet. Here a jet is such a map on the
  algebraic numbers with algebraic values (`beal_jet`), and `beal_jbound`,
  `beal_jexact` quantify over these. That nothing is lost is a theorem: a
  bound for all jets with algebraic values is a bound for every such map
  with values in the completion (`BEAL_JBOUND_CP`,
  `Beal/beal_cyclic_jets_cp.ml`); in this form the analytic part uses the
  hypothesis that a flag fits.
- Statements. In [L] the bounds, the global inequality and the local
  bridge are propositions, and its theorems are implications between
  them. Here they are theorems without such hypotheses, and each proof
  cites the theorems that it uses; only `beal_spectral_inequality` is a
  constant.

Why: the proofs of the bounds of section 4 use only the rules for
valuations and jets, for which the absolute values on the algebraic
numbers suffice, and this field is in the library
(`ANT/algebraic_numbers.ml`), with its completions in
`Beal/pbeal_m4_cp.ml`.

## 6. The spectral inequality

### 6.1 The statement and its place in the literature

The statement is in section 1. It is the Lean proposition
'SpectralInequality' with its data 'Flag', 'Input' and 'Bound'
(Spectral.lean). That file gives no reference for it; the guide of [L]
names [W] among the four papers that the formalization accompanies
(section 11). The statement has the form of the spectral inequality of
[W], Theorem 3.5, for the base field Q; [H], Section 1.4, names that
inequality as the "direct predecessor" of its own calculation (4.4). In
[W]: a number field F of degree f, an extension E of F that is Galois
over Q and totally imaginary, of degree e, an interval I = [a,b] with
B = log(b/a) and R = 1/a - 1/b, an integral row lambda, and at every
finite place v a flag basis with a weight w and bounds c, d
(Definition 3.2); then

    sum over the finite v of n_v (Psi_v + 2 R delta_v - f w S_v)
      <= R (j + 2 B/f + 4 B/e + 2 D + 4 Theta)

with Psi_v the integral over I, against du/u, of min(2w, 2c/u, w + d/u) -
w (Definition 3.4), delta_v the valuation of the row, S_v and j defined by
the matrix Xi = 1 + exp(-4B/e) T*T of the conjugate rows (Definition 3.3),
D the logarithm of the root discriminant of F, and a condition of
stability with a strict margin ((3.2) there). For F = Q (f = 1, D = 0) the
terms of `beal_spectral_input_bound` are these, with the same integrand,
the same S and j, and the same condition of stability
(`beal_spectral_stable`). Three differences were found: the matrix of the
statement here is 1 + T*T, without the factor exp(-4B/e), and its bound
has no term 4B/e; the function `beal_spectral_theta` is smaller than the
least Theta that [W] admits by (1 - gamma)/(2 (b/a - 1)), gamma being
Euler's constant; and an input here may have further rows beside the
conjugates of the row. Neither statement was derived from the other for
this document, and the proofs were not compared.

### 6.2 The proof at the top

In [L]: 'inequality' (SpectralBound/Inequality.lean). For the number
field there is a pricing system ('from_inputs', WindowPrice/Existence.lean,
from the existence of Gauss systems, 'existence' of Gauss/Existence.lean,
and the sensor formula, 'sensorFormula' of Sensor/Main.lean); the neutral
substitution holds for it ('rule', NeutralSubstitution.lean, with the
prime number theorem 'result' of PrimeEstimate/Main.lean) and gives the
comparison records ('source', SpectralBound/WarmComparisons.lean, with the
jet laws 'jets' of JetBounds/LocalJets.lean); the cold price of the
system is calibrated ('calibrate', Calibration/Calibrate.lean); records
and calibration give the bound ('bound', SpectralBound/GlobalEstimate.lean).

Here: `Beal/beal_spectral_bound_inequality.ml` has the same proof,
`BEAL_SPECTRAL_INEQUALITY_OF_LAWS`, from

- `BEAL_WP_FROM_INPUTS` (`Beal/beal_window_price_existence.ml`): every
  number field has a pricing system. A pricing system (`beal_wp_system`,
  `Beal/beal_window_price_system.ml`) gives to every test, a finite
  collection of measurements (taps and windows) on finitely many
  variables, a cold price and, at every finite place v and every
  temperature kappa > 0, a warm price. The cold price is homogeneous; the
  warm price of a pure test is at most its cold price; and the product
  formula bounds the sum over finitely many places, weighted by the local
  degrees, of the differences of the cold and the warm price by a
  difference of two cold prices plus kappa times a fee. The system comes
  from a valid Gauss system over an algebraic closure of the field
  (`BEAL_GAUSS_EXISTENCE`), a zoom of it (`BEAL_GAUSS_EXISTS_ZOOM`) and the
  window protocol of the zoom (`BEAL_GAUSS_ZOOM_SHEET`, with the sensor
  formula `BEAL_WP_SENSOR_FORMULA`).
- `BEAL_JETS_JETS`, `BEAL_JETS_JETS_FLAG_OVERLAP`
  (`Beal/beal_jet_bounds_local_jets.ml`): the six jet laws, five for one
  scaled model (`beal_jb_jet_api`) and one on the overlap of flags
  (`beal_jb_jet_api_flag_overlap`). Every scaled model of a Galois number
  field has them; the calibration, the neutral substitution and the
  synthesis use them.
- `BEAL_NS_RULE` (`Beal/beal_neutral_substitution.ml`): the product
  formula in which the exact taps of a family of signals are replaced, at
  each place, by the taps of the flag.
- `BEAL_SB_SOURCE_OF_LAWS`
  (`Beal/beal_spectral_bound_warm_comparisons.ml`): from these, a
  comparison record for every snapshot that is ready.
- `BEAL_CAL_CALIBRATE` (`Beal/beal_calibration_calibrate.ml`): the entropy
  calibration of the cold price, from `BEAL_CAL_TREE_CALIBRATE` applied to
  `BEAL_WIDTH_OF_SATURATED` with `BEAL_SEGRE_SATURATED`,
  `BEAL_CAL_SWEEP_UPPER`, `BEAL_CAL_MOVES_API`, `BEAL_CAL_POLAR` and
  `BEAL_CAL_TAPER`.
- `BEAL_SB_BOUND` (`Beal/beal_spectral_bound_global_estimate.ml`): records
  and calibration give the bound of the input, with the estimate of
  Mertens type `BEAL_PE_RESULT_CLEAR_RATE` over a range of primes.

One step has a form of its own: the pricing system exists at two types
that the proof builds (an arena field and an index type), the jet laws
are polymorphic in these types, and the theorem is closed by an OCaml
function that reads the two types off `BEAL_WP_FROM_INPUTS`
(`beal_spectral_inequality_rule`). In [L] the types are fields of the
structures and the laws are found as instances.

By the names of these theorems and by the outline in [W], Section 4, they
are the theorems of [W] on which its proof of Theorem 3.5 rests: the
product formula for windows (Theorem 6.6), the local overlap of jets
(Theorem 8.16), the neutral substitution (Theorem 9.2), the entropy
calibration (Theorem 10.11), and the summation of Section 14. Much of the
vocabulary is that of [W] as well: sectors, bodies and backs (its
Section 5.3), taps (Section 5.1), probes and readings (Section 5.4),
windows, packets, markers, sensors. This is an observation on the texts:
the statements of [L] are its own, some of its words (Bose distributions,
Gauss systems, warm prices, snapshots) do not occur in [W], and no
definition and no step below this point was compared with [W].

### 6.3 The parts

The analytic part is 562 files; [L] has 504 files with 72,310 lines for it
(the import cone of 'inequality', SpectralBound/Inequality.lean, inside
its directory of Beal). By groups of files (the names after the prefix
`beal_`), with the number of files of the directory of [L]:

    group                 files  [L]  what it holds
    probe_calculus           74   69  worlds, probes, readings: a model
                                      and its public laws
    jet_bounds               36   34  the jet laws
    calibration              49   44  packets, markers, sweeps;
                                      BEAL_CAL_CALIBRATE
    profile                  31   30  radial profiles, windows;
                                      BEAL_PROFILES_LAWS
    bose                     30   26  the Bose measure of a local model;
                                      BEAL_BOSE_LAWS
    degree                   25   20  BEAL_DEG_PENALTY_THEORY_BOUND,
                                      BEAL_DEG_SEGRE_THEORY_BOUND
    cone                     33   29  sectors, environments, legs,
                                      bodies, prices; the laws of costs
                                      (BEAL_CONE_COSTS_)
    jets                     20   22  prisms: A_inf tensor the integers
                                      of a number field
    sensor                   37   36  BEAL_WP_SENSOR_FORMULA
    gauss                    34   31  BEAL_GAUSS_EXISTENCE
    width                    16   14  BEAL_WIDTH_OF_SATURATED
    lib                      19    -  libraries of the port (6.4)
    segre                    17   15  BEAL_SEGRE_SATURATED
    window_price             23   22  tests, prices, systems
    spectral_bound           17   17  the synthesis (6.2)
    neutral_substitution     19   17  BEAL_NS_RULE
    sector_tap               18   16  exact taps on a sector
    scaled_model              8    8  zoom laboratories at a place
    rate                      6    5  large bases; BEAL_RATES_TAC
    power_price               8    8  rigs of power sensors
    window_protocol           8    8  BEAL_GAUSS_ZOOM_SHEET
    packet                    5    5  packets of leaves with a gate
    spectral                  4    2  the statement and its lemmas
    local_model               2    2  inner laboratories
    mean                      5    4  finitely additive means
    asymptotic                3    2  reals up to o(1) along an
                                      ultrafilter
    others                   15   18  bands, cuts, angles, residue
                                      rings, the prime estimate

The column of [L] counts the files of the directory of that name in the
cone of 'inequality' (SpectralBound/Inequality.lean). The descriptions
are those of the headers of the files, which say what each file proves;
this document does not go below them.

### 6.4 Where the analytic part leaves the Lean formalization

1. Laws. [L] states the laws of costs, of the Bose measures, of profiles,
of jets and three others as classes ('Costs' in Cone/Costs.lean, 'Bose' in
Bose.lean, 'UnivBose' in Bose/Gauss.lean, 'Profiles' in Profile/Rules.lean,
'SegreTheory' and 'PenaltyTheory' in Degree/DegreeBound.lean, 'JetAPI' in
JetBounds/JetLaws.lean): a file that uses a law takes the class as an
argument, and one file proves each class. Here each law is a theorem of a
law file (`Beal/beal_cone.ml`, `Beal/beal_bose_existence.ml`,
`Beal/beal_profile_existence.ml`, `Beal/beal_degree_segre.ml`,
`Beal/beal_degree_penalty.ml`, `Beal/beal_jet_bounds_local_jets.ml`), and a
file that uses it loads that file. Why: a proposition that quantifies
over all types is not a constant of HOL Light.

2. Types. Finite types are finite sets of codes of the type `idx` of the
shared calculus (`Tensor/tr_basic.ml`); structures are tuples with a
predicate of validity, or new types (`beal_flag`, `beal_band`,
`beal_sector`); a structure of [L] with a field that is a type has type
variables, and a definition that quantifies over all such structures takes
the types as arguments that it does not use. Probes and readings are
predicates on worlds and values; asymptotic quantities are families of
reals with the relations `beal_asym_eq` and `beal_asym_le`, where [L] has
a quotient ('Asymptotic', Asymptotic.lean).

3. Measures. A measure on the line is its density with respect to
Lebesgue measure (`Beal/beal_lib_meas.ml`), and equality of measures is
the relation `beal_meas_eq`. [L] uses the measures of its library. Why:
all measures of the proof have densities.

4. Witt vectors. `Beal/beal_lib_witt.ml`: truncated Witt vectors for
every prime, built on the Witt polynomials of `FLT/wittvectors.ml`
and on the full ring `rh_marginal_witt_packing_full` of the shared
calculus; [L] uses the files Witt of its directory ABC. Why: the theory
of the Witt ring in `FLT/wittring.ml` is for odd primes (header of
`Beal/beal_lib_witt_a.ml`), and the proof needs the prime 2.

5. The period ring and the first-order coefficient. In [L] the data of a
"base prism" are a structure ('Fontaine', Jets/FontaineBase.lean) with one
model, the Witt vectors of the tilt of the integers of C_p with the map
theta of Fontaine (Jets/FontaineWitt.lean), and the derivation that is the
jet of the proof comes from a homomorphism into the dual numbers of C_p
(Jets/FontaineDual.lean). Here the data are a prime p and an absolute
value f above it, and the ring is `pbeal_ainf` p f, the ring of
"evaluation sequences" that was first built for the route of [P]: an
element is the sequence of its values under theta after the powers of
Frobenius, in the completion `pbeal_cp` f of the algebraic numbers
(`Beal/pbeal_m4_defs.ml`). The laws of the structure are theorems
(`Beal/beal_lib_fontaine.ml`, `Beal/beal_lib_fontaine_witt.ml`); the
derivation is the first-order coefficient `pbeal_del` of [P], Lemma 4.1,
extended to all algebraic numbers (`beal_font_d`), and the first-order
comparison `BEAL_FONT_CLEAR` is derived from the algebraic lifts of
`Beal/pbeal_m5_alift.ml` in a thickening of A_inf[1/p], without dual
numbers of C_p (`Beal/beal_lib_fontaine_clear.ml`). Why: this ring was
there, for every prime; by the record of the port (section 11) the
foundations of the model of [L] were not.

6. The prime number theorem. [L] states the estimates that the proof uses
with the error term of de la Vallee Poussin ('Result',
PrimeEstimate/ErrorTerm.lean: errors exp(x - c sqrt x) for the sum of log
p over log p <= x, and exp(-c sqrt x) for the sums of log p / p and for
the gap to the next prime) and proves them in seven files with the
zero-free region of the zeta function of its library (1,158 lines;
'result', PrimeEstimate/Main.lean). Here the three estimates have the
error 1/x^A for every A (`BEAL_PE_RESULT`), which is weaker; they follow
from `PNT_THETA_ERROR` (`Sieve/pnt_error.ml`) by the partial summation of
PrimeEstimate/Main.lean, and the seven files are not ported. The proof
uses the estimates in three places, and each needs less than it gets
(header of `Beal/beal_prime_estimate_error_term.ml`): a limit
(`BEAL_PE_RESULT_THETA_LIMIT`), a gap below any given number
(`BEAL_PE_RESULT_PRIME_GAP`), and an error below b^-1000000 at x >=
b^48000 (`BEAL_PE_RESULT_CLEAR_RATE`), for which A = 21 suffices. This is
the one statement between two parts of the proof that is not the statement
of [L]. Why: the theorem was in the library.

7. Two theorems of geometry of numbers. The Minkowski bound in rank two
for boxes at the finite places (`BEAL_NS_BOX_MINKOWSKI`) is proved in [L]
with a library of gauges (NeutralSubstitution/Minkowski.lean); here it is
`PBEAL_X2_BOX_MINKOWSKI` of `Beal/pbeal_x2b.ml`. The count of short
vectors of algebraic integers (`BEAL_WIDTH_EXISTS_SPHERE_BLOCK`) is proved
in [L] with volumes of balls and of convex bodies (Width/Sphere.lean);
here it follows from `PBEAL_X4_BALL` of `Beal/pbeal_x4b.ml`, a lower bound
for the number of vectors of integers of a number field in a ball. Why:
both theorems had been proved before, for the route of [P]; their files
are among the 46 of section 8.

8. The other files of the library of the port (`Beal/beal_lib_*.ml`, 19
files in all) hold general mathematics that the proof needs and the
libraries did not have in that form: houses of algebraic numbers,
Hermitian matrices, norms and discriminants in a free algebra, the order
of the inertia group, nets and ultrafilters, weak compositions, an
embedding at a finite place as a pair of an embedding into the algebraic
numbers and an absolute value.

## 7. The finite computations

### 7.1 What is computed

    computation                 theorem
    pairs, exponents >= 4       BEAL_PAIR_SEARCH_FOUR
    pairs, (3,j,k), j, k >= 7   BEAL_PAIR_SEARCH_SEVEN
    pairs, (3,5,k), k >= 7      BEAL_PAIR_SEARCH_FIVE_SMALL
                                BEAL_PAIR_SEARCH_FIVE_LARGE
    (3,5,5): local conditions   BEAL_PAIR_FIFTH_LOWER
    (3,3,k): a sieve            BEAL_TWOCUBES_VERIFIED
    (3,4,5): a search           BEAL_EDWARDS_SEARCH_IMPOSSIBLE
    (3,4,k), k >= 11:           BEAL_MORDELL_EXCLUSION
      certificates
    (3,4,7): two searches,      BEAL_KLEIN_FINITE347
      certificates, identities

`doc/timing.tsv` has the seconds of their files; the large rectangle,
`BEAL_PAIR_SEARCH_FIVE_LARGE`, takes more time than all the others
together. The four searches are stated for rectangles
(`Beal/beal_pair_rectangles.ml`): `beal_pair_rect` i j k Y Z says that no
row W = z^k < Z has a solution of x^i + y^j = W, of x^i + W = y^j or, for
odd j, of y^j + W = x^i with y^j < Y and y coprime to W. For instance:

    BEAL_PAIR_SEARCH_FIVE_LARGE
     |- !k. beal_reduced_exponent k /\ 7 <= k /\ k <= 103
            ==> beal_pair_rect 3 5 k (2 EXP 129) (2 EXP 99)

In [P] there is one computation for the conjecture, the enumeration of
Lemma 2.1 (23,299 powers with exponent at least 4 below 2^57, 546,773
with the cubes, 271,433,350 pairs, 167 + 258 hits, none primitive), done
by a program in C++ of the supplement of [P]; the checks of Lemma 2.4 are
done by hand. Nothing in the proof of [P] corresponds to the other rows
of the table.

### 7.2 How the Lean formalization computes

In [L] a finite check is a function with Boolean value on natural
numbers, written for evaluation in the kernel, a theorem that its value
is true, proved by evaluation ('decide +kernel' in thirteen files, and
'inline_nat_rfl' for the 936 pieces of Mordell/Certificate.lean), and a
proof that the function is sound. The searches work on sets of candidates
packed in the bits of large numbers (Pair/Sieve.lean; Pair/Wheel.lean for
the large rectangle, with the wheel 7 * 9 * 13 * 19), cut into batches so
that each evaluation is a declaration of its own (Pair/Ranges.lean,
Pair/Verify.lean); polynomial identities are checked by substitution of
powers of a large base ('packed_ring', Tactic/PackedRing.lean) and
numerical inequalities by interval arithmetic ('beal_num', Numerics.lean).
Main.lean says: "The original computations used Python, NumPy and SymPy.
Lean checks the finite computations here."

### 7.3 How the proof here computes; the four searches

None of this is ported: 26 files of [L] with checking programs, their
proofs of soundness and the tactics for them (3,750 lines) have no
counterpart. HOL Light has no evaluation in the kernel; every result
below is derived by inference. Three means are used.

- Trees of residue classes. A search is a set of rows; a row is one value
  of one power (W = z^k) and a set of candidates (the y below a bound).
  The candidates are split into residue classes modulo products of small
  moduli. A class dies whole when, modulo one modulus, no member can give
  a power of the required kind (or shares a prime with the row); the
  classes that survive the last level are run through member by member,
  each member being excluded by one more modulus or by two consecutive
  powers that enclose the number. The lemmas for classes and members are
  theorems in free variables (the base of the class and a predicate on
  the candidates) under hypotheses on residues, so that they are proved
  once and shared by all rows; a row is assembled from them by cuts and
  instantiations, and "no numeral of the size of the candidates is ever
  computed with, and nothing is stored per candidate" (header of
  `Beal/beal_pair_search_tools.ml`). The moduli and the shape of the tree
  are chosen by ordinary OCaml code, which proves nothing.
- Certificates. Where a check needs data (witness vectors, lists of
  forms, roots), the data are found by ordinary computation or read from
  a file, and every use of them is a step of a proof.
- Identities and inequalities. Polynomial identities are proved by the
  ring procedures of HOL Light, numerical inequalities by `BEAL_NUM_TAC`.

The four searches (`Beal/beal_pair_search_*.ml`) cover 210, 24, 1 and 1
pairs of exponents (i,j), 101,030, 27,673, 25,385 and 18,971 rows and
1.47e10, 1.24e9, 1.66e9 and 2.22e12 tests (header of
`Beal/beal_pair_rectangles.ml`; a test is one candidate with one of the
two signs). These are the ranges of 'Run' in Pair/Ranges.lean. The large
rectangle is cut into thirteen files that are independent of one another
(`Beal/beal_pair_search_five_large_01.ml` to the file with 13); each
stores its theorems, and `Beal/beal_pair_search_five_large.ml` joins them.
The method grew out of the sieve written for the enumeration of [P]
(`Beal/pbeal_search_tools.ml`, section 9).

### 7.4 The signature (3,5,5)

In [L]: the bounds y^5 < 2^191 and z^5 < 2^165 give y + z < 6954^3, and
'lower' (Pair/Fifth.lean) gives the opposite: a primitive solution of
x^5 + y^5 = z^3 has |x| + |y| >= 6954^3. The proof is a descent in the
ring of the fifth roots of unity (Pair/FifthDescent.lean, with two
theorems of the library of [L]: the ring is principal, and Dirichlet's
unit theorem for its field) and local conditions at primes 1 (mod 15)
(Pair/FifthSplit.lean) and at 2, 9 and 19 (Pair/Divisibility.lean),
checked by evaluation.

Here: `BEAL_PAIR_FIFTH_LOWER` (`Beal/beal_pair_fifth.ml`), by the same
argument. The ring is `beal_pair_fifth_ring`, generated by exp(2 pi i/5)
in the complex numbers. That it is principal (`BEAL_PAIR_FIFTH_RING_PID`)
follows from the class bound of Hermite of the library
(`NUMBER_FIELD_PID_HERMITE`, `FLT/hermite_class.ml`), which for the degree
4 and the discriminant 125 leaves no prime ideal to examine; the units
(`BEAL_PAIR_FIFTH_RING_UNIT_RANK`) come from the unit theorem of the
library (`NUMBER_FIELD_FUNDAMENTAL_UNITS`, `ANT/unit_theorem.ml`). The
conditions of the descent are stated in this one ring, not for all rings
with a root of the cyclotomic polynomial as in [L]: the universal property
`BEAL_PAIR_FIFTH_UNIVERSAL` gives the cases that are used. The local
conditions are proved by enumeration of residue classes: 8,720 classes for
the ten primes 31, 61, 181, 211, 241, 421, 571, 691, 751, 1201, whose
product must divide x y in one case (`BEAL_PAIR_FIFTH_WHEEL_PASS`), and
the residues modulo 2, 9 and 19 (`Beal/beal_pair_divisibility.ml`).

### 7.5 Two cubes: (3,3,k), k a prime from 5 on

In [P]: the three factors of x^3 + y^3 in the Eisenstein integers form a
primitive sum of 4-full terms, Theorem 1.3 gives k <= 38 (Lemma 2.2), and
for a prime k >= 7 the trace of a k-th root is a divisor of x + y of
absolute value below 804, which congruences exclude (Lemma 2.4); for
k = 5, [B].

In [L] (the directory TwoCubes): the three factors of x^3 + y^3, divided
by a power of sqrt(-3), are al^n, plus or minus its conjugate, and minus
their sum, with N(al) >= 7 ('Solution', TwoCubes/Data.lean, from 'split'
of Eisenstein/TwoCube.lean); the fibre cover of degree four gives
N(al)^n <= 2^177 (4.3), hence n < 64; one of the two coordinates of al
is, up to powers of 3 and of n, an n-th power ('sparse',
TwoCubes/Factor.lean); and for every prime n from 5 to 61 the other
coordinate is sieved below a bound L (425,855 for n = 5) with a table of
prime moduli ('params', TwoCubes/Sieve.lean; TwoCubes/Finite.lean).

Here: `BEAL_TWOCUBES_EXCLUDE33K` (`Beal/beal_twocubes_main.ml`), from
`BEAL_TWOCUBES_EXISTS_SOLUTION`, `BEAL_TWOCUBES_BOUND_NORM`,
`BEAL_TWOCUBES_SPARSE` and `BEAL_TWOCUBES_IMPOSSIBLE`, as in [L]. The
check is `BEAL_TWOCUBES_VERIFIED` (`Beal/beal_twocubes_sieve.ml`): for
every prime n from 5 to 61 no pair of coordinates of the required form
satisfies the congruences that a solution satisfies modulo every integer.
The statement quantifies over all moduli, so that it does not depend on
the table of moduli that the proof uses (in the header of that file: the
64 moduli of [L], primes that are 1 modulo 3n). The proof is a tree of
residue classes over 14,829,626 candidates, with one table of excluded
ratios for each modulus (the equation is homogeneous in the two
coordinates). The factorization in the Eisenstein integers is
`PBEAL_TWOCUBE_SPLIT` (3.2), the root extraction of [P], Lemma 2.2; the
bound of Theorem 1.3 and Lemma 2.4 are not used.

### 7.6 The signature (3,4,5)

In [L] (the directory Edwards; Edwards/Form.lean names its sources: [E]
and [SS]): the equation is written z^5 + y^3 + u^4 = 0; the bounds of
degree six and twelve give a height of at most 2^270
(Edwards/Bridge.lean); a solution is the value of the icosahedral forms
of Klein at a point of the real plane (Edwards/Klein.lean), the point is
put into a frame in which the form of degree twelve is integral, and the
reduction of the frame leads to an "obstruction": a form with integral
coefficients in a finite range that represents the solution at a small
coprime point (Edwards/Spec.lean, Edwards/Descent.lean); a program
enumerates the range and finds no obstruction (Edwards/Search.lean,
evaluated in Edwards/Verify.lean).

Here: `BEAL_EDWARDS_EXCLUDE345` (`Beal/beal_edwards_main.ml`), from
`BEAL_EDWARDS_BOUND`, `BEAL_EDWARDS_DESCENT` and
`BEAL_EDWARDS_SEARCH_IMPOSSIBLE`. The deductive part follows [L]; forms
are 13-tuples, with every operation once for the integers and once for
the reals. The search is restated as five statements with three explicit
lists (`Beal/beal_edwards_search.ml`): the integer solutions of
z^5 + y^3 + x^2 = 0 with z nonzero, |z| <= 768, |y| <= 90000 and x >= 0
are the 152 of a list (`BEAL_EDWARDS_SEARCH_SQUARES`: 138,240,768 pairs,
by a tree of residue classes); the forms that satisfy the conditions of an
obstruction other than the last are the 283 of a second list
(`BEAL_EDWARDS_SEARCH_FORMS_NONZERO`, `BEAL_EDWARDS_SEARCH_FORMS_ZERO`);
those that pass the first tests of the last condition are the 33 of a
third (`BEAL_EDWARDS_SEARCH_CHEAP_TESTS`); and none of the 33 represents
a solution at one of 481 coprime points (`BEAL_EDWARDS_SEARCH_BOX`). The
lists were computed outside HOL Light; the theorems say that they are
complete.

### 7.7 The signatures (3,4,k), k a prime from 7 on

In [L] (the directory Mordell): for a primitive sum of a^3, b^4, c^k the
bounds of 4.3 give all terms at most 2^191 and c^k <= 2^167 for k >= 11
(Mordell/Signature34.lean). For k = 7, and when c = 1, the statement of
7.8 applies. For k = 2m + 1 >= 11 the equation is y^2 = x^3 + z^(2m+1)
with y = b^2 and x <= 2^64 ('Problem', Mordell/Equations.lean); "the
classical binary cubic approach to Mordell's equation"
(Mordell/Descent.lean) gives a reduced binary cubic form of discriminant
z, |z| < 37170 (Mordell/Key.lean), that represents |z|^m at a primitive
vector; the forms are enumerated and each is excluded by a certificate,
in 936 pieces (Mordell/Certificate.lean) evaluated by a checker
(Mordell/Checker.lean). The reduction takes the bound of Hermite in
dimension two from the fundamental domain of the modular group in the
library of [L] (Mordell/Reduction.lean).

Here: `BEAL_MORDELL_EXCLUDE34` (`Beal/beal_mordell_signature34.ml`), from
`BEAL_MORDELL_BOUNDS`, `BEAL_KLEIN_FINITE347` and `BEAL_MORDELL_FINITE`
(`Beal/beal_mordell_descent.ml`). Two differences. The bound of Hermite is
proved directly for binary quadratic forms (`BEAL_MORDELL_HERMITE`,
`Beal/beal_mordell_reduction.ml`): the form has a least value on the
nonzero integer vectors, the vector is completed to a basis, and the
second vector is shifted; no complex numbers and no group action. And the
checker is replaced by a proof (`BEAL_MORDELL_EXCLUSION`,
`Beal/beal_mordell_certificate.ml`): the 367,086 forms of the family are
enumerated by inference with their necessary conditions, which leave
94,609 forms and 128,998 pairs of a form and an exponent, and these are
excluded by congruences modulo 9 or by one of 74,735 chains of witness
vectors (83,975 witnesses) with the lemmas of
`Beal/beal_mordell_sound.ml`. The witnesses are data: the file
`Beal/beal_mordell_certificate_data.txt`, which by the record of the port
was extracted from the text of Mordell/Certificate.lean; all other numbers
of a certificate are computed again. The inequalities of a certificate
have sides of up to 502 bits and are never evaluated exactly: bounds by
powers of two decide most of them, mantissas of 10 or 20 bits the others.

### 7.8 The signature (3,4,7)

    BEAL_KLEIN_FINITE347
     |- !u v z:int.
            u pow 4 + v pow 3 = z pow 7 /\
            ~(u = &0) /\ ~(v = &0) /\ ~(z = &0) /\ coprime(u,v) /\
            abs(u pow 4) <= &2 pow 240 /\ abs(v pow 3) <= &2 pow 240 /\
            abs(z pow 7) <= &2 pow 240
            ==> F

In [L] (the directory Klein, 45 files; 'finite347' of
Klein/Signature347.lean): a solution gives a real vector at which the
Klein quartic x^3 y + y^3 z + z^3 x vanishes and its covariants of
degree 6, 14 and 21, suitably normalized, take the values z, v and u^2
('Lifted', Klein/Theory.lean; Klein/GeometryLift.lean, where the bound
2^240 is used, for the length of the vector); a lattice is reduced, with
valuation subrings of the reals for its local conditions
(Klein/GeometryVal.lean); a sieve of the syzygy between the covariants
leaves 2,491 candidates (Klein/SieveSyzygy.lean); each candidate has a
certificate of one of three kinds, among them a reduction to a search of
boxes (Klein/Certificate.lean, Klein/Verify.lean, Klein/SieveBoxes.lean,
Klein/Box.lean). The polynomial identities are checked by packing
('quartic_pack', Klein/PhysicalPackTactic.lean).

Here: 42 files `Beal/beal_klein_*.ml`; the deductive part follows [L].
The differences:

- The two searches are trees of residue classes: the syzygy over
  848,560,128 triples (`BEAL_KLEIN_SIEVE_SYZYGY_SEARCH`), which must
  reproduce the table of the 2,491 candidates and six exceptions, and the
  boxes over 170,532,621 points (`BEAL_KLEIN_SIEVE_BOX_SEARCH`); [L]
  sieves with bits and tests the survivors exactly.
- The certificates (`BEAL_KLEIN_VERIFY_CERTIFIED`: 2,250 by a good prime,
  169 by an obstruction at a prime, 72 by a box) are checked on small
  numbers: for the last two kinds the tensor of the chart is pulled back
  to the basis of the certificate, and for an obstruction the witness is
  a basis with small entries found at load time, not the one of the
  certificate. [L] evaluates three forms at each of 22,227 tests, with
  numbers of up to 727 bits (the figures of [L] are those of the record
  of the port).
- The identities of the frames are proved by the ring procedure for the
  reals, with the square root of 108 as a variable
  (`Beal/beal_klein_physical_frames.ml`); the three files of [L] for
  packing are not ported.
- A valuation subring of the reals is `valuation_subring` of the library
  (`ANT/valuation_ring.ml`) for a set of reals, without a valuation into
  an ordered group: every statement compares a valuation with 1 and is
  stated by membership in the ring or in its maximal ideal
  (`Beal/beal_klein_geometry_val.ml`).
- The checker of the local scan of the initial lattice
  (Klein/InitialScan.lean, a program on residues) is stated over the
  integers (`Beal/beal_klein_initial_local.ml`).

Eleven values of the proof of the certificates are sequents with
hypotheses (working steps with lower-case names, such as
`beal_kv_stage_det`); they are discharged inside the proof, and the
theorems that `Beal/check.ml` prints have no hypotheses.

## 8. What the proof rests on, and what it does not use

The calculus shared with the other proofs of the repository. The analytic
part is built on the tensor and price calculus of the directory `Tensor/`
(in [L]: the directories Transcendence and ExtendedRiemannHypothesis/Price
beside the directory of Beal; 214 and 47 files of them are in the import
cone of 'conjecture' of Main.lean). The calculus itself, arithmetic tensor
geometry, has a document of its own, the foundation document
(`doc/ROUTE_TENSOR.md`); its section 7.4 has this interface seen from the
other side. The load brings 244 of its 284 files. What the files of Beal
cite of them is small, 529 names in 54 files (counted by names: section
10):

- The vocabulary: the type `idx` of codes for finite index sets
  (`Tensor/tr_basic.ml`); layouts of tensors and the flat width
  (`tr_tensor_flat_width`); prices (`rh_price`, `rh_plane_price`,
  `rh_flex_price`, `rh_cold_price`, `Tensor/rh_price_defs.ml`), their
  limits (`rh_price_model`, `Tensor/rh_price_limit.ml`), views
  (`Tensor/rh_price_view_defs.ml`) and the product formula as a property
  of a cold price (`rh_cold_price_product_formula`,
  `Tensor/rh_price_product_formula.ml`); the finite places of a number
  field with their weights and absolute values (`tr_arith_fin_place`,
  `tr_arith_place_weight`, `tr_arith_fin_place_abv`,
  `Tensor/tr_arith_place_defs.ml`) and the product formula
  (`TR_ARITH_PLACE_PRODUCT_FORMULA`, `TR_ARITH_GAUGE_PRODUCT_FORMULA`).
- One deep theorem:

      RH_COLD_PRICE_EXISTS_PF
       |- ?H:(real^2)layout->(idx->complex)->real option.
              rh_cold_price algebraic_numbers H /\
              rh_cold_price_product_formula algebraic_numbers H

  (`Tensor/rh_price_global.ml`: one cold price on the algebraic numbers
  with the product formula estimate for all number fields and all placed
  integral tensors). It is cited once, in
  `Beal/beal_gauss_support_cold.ml`, which carries it to every field of
  characteristic 0 that is algebraic over Q
  (`BEAL_GAUSS_SUPPORT_COLD_PRICE_EXISTS_PF`), the generality of
  'ColdPrice.exists_pf' (ExtendedRiemannHypothesis/Price/Global.lean); the
  existence of Gauss systems uses it. Of the 233 files of the foundation
  on which `BEAL_CONJECTURE` depends, 218 are behind this theorem. Two
  theorems on translations and convexity of prices
  (`RH_PRICE_TRANSLATION`, `RH_PRICE_CONVEX_ON_REAL`,
  `Tensor/rh_price_joint_convex.ml`) come next.

27 files of Transcendence in the cone of 'conjecture' (Main.lean) have no
file of their name here. Of 16 of them no theorem of a top file needs
anything (most are on gauges and on the geometry of numbers). The eleven
others were not ported (on local fields and the embeddings at a place, on
covers of curves, on formal smoothness). Eight files of the directory of
Beal in [L] import five of the eleven directly (files of jets and of the
model of A_inf, Spectral.lean and two others). They were not ported as
files: what the proof needs of them is stated where it is used, in the
representation of section 5 (so the embeddings at a place, point 8 of 6.4,
and the splitting of an algebra in `Beal/beal_jets_prism_tensor.ml`). Not
all eleven were traced.

The files `Beal/pbeal_*.ml`. The prefix marks files that were first
written for a port of the route of [P]. The repository has 46 of them, all
in the load of `Beal/beal_conjecture.ml`, and the two theorems depend on
definitions or theorems of 36: the definitions (`Beal/pbeal_defs.ml`, with
`pbeal_conjecture`), the file of `BEAL_FERMAT`, the lemmas and descents of
section 3, the absolute values on the algebraic numbers (`pbeal_pabs`,
`Beal/pbeal_local_defs.ml`, with the rules for them in
`Beal/pbeal_m3_coeff_a.ml`), the completion C_p, the ring A_inf and the
first-order coefficient with the algebraic lifts (files with the prefixes
`pbeal_m4_` and `pbeal_m5_`; 6.4, point 5), the two theorems of point 7 of
6.4, and of the sieve of [P] two definitions and fourteen lemmas on
residues (`pbeal_sv_upto`, `pbeal_sv_resb`,
`Beal/pbeal_search_lemmas.ml`), which the searches of 7.3 and 7.6 use.
Loaded with them and not used by the two theorems: the search of [P] below
2^57 for reduced exponents (`PBEAL_SV_TABLE`, `Beal/pbeal_search.ml`, with
the files of its four families and of its tools; section 9), three files
that only load others, and one that holds no theorem here.

Theorems of the libraries: the prime number theorem with an error term
(`PNT_THETA_ERROR`, `Sieve/pnt_error.ml`); `FLT3` and `FLT4`; the ideal
theory of number fields of the directory ANT, with Minkowski's theorem
(`NUMBER_FIELD_IDEAL_MINKOWSKI`), the unit theorem
(`NUMBER_FIELD_FUNDAMENTAL_UNITS`), cyclotomic fields and the field of the
algebraic numbers; Galois theory (`Library/galois.ml`); the class bound of
Hermite (`NUMBER_FIELD_PID_HERMITE`); from the files of `FLT/` the
completion of a field for an absolute value (`abv_completion`), that the
completion of an algebraically closed field for a nonarchimedean absolute
value is algebraically closed (`ABV_COMPLETION_ALGEBRAICALLY_CLOSED`), the
formal smoothness of separable extensions
(`FINITE_SEPARABLE_EXTENSION_FORMALLY_SMOOTH`) and the Witt polynomials;
Bertrand's postulate (`BERTRAND`); and the analysis of the directory
Multivariate.

Not used:

- The proof of Fermat's Last Theorem by modularity, from which the files
  of `FLT/` come: it is not in this repository. The 20 files of `FLT/`
  that are loaded are the libraries just named.
- The other proofs of the repository: no file of `RH/`, `ABC/` or `H10/`
  is loaded, and of `Tensor/` the files with the prefixes tr_, rh_price_,
  lib_ and oai_ and one file on Witt vectors.
- The abc conjecture. [P] notes that a bound for the generalized Fermat
  equation follows from an effective abc and that its proof "is
  independent of this estimate" (Section 1.2); so is this one.
- Of [P]: Theorems 1.2 and 1.3, Lemmas 2.1 and 2.4, and the two theorems
  of [B]; for Lemma 2.3 stands `FLT3` of the library.

## 9. What is not proved

- The route of [P]. Its two height bounds, Theorem 1.2 (last assertion)
  and Theorem 1.3, are not proved, and neither is the inequality of [H]
  behind them: the proof of [H], Theorem 3.3, is not formalized, here or
  in [L] (the guide of [L] says that "the formalization does not cover the
  main results of the other three papers"). So the bounds 2^57 and 2^55
  have no formal proof, and the proof of this repository is not a
  formalization of [P]. Of Section 2 of [P] the repository has the
  descents of section 3 and the enumeration of Lemma 2.1 for reduced
  exponents, as a sieve by residue classes (`PBEAL_SV_TABLE`,
  `Beal/pbeal_search.ml`: no primitive solution with a power below 2^57 on
  the right, for exponents among 3, 4 and the primes from 5 to 53 with at
  most one 3 and at most one 4); the two theorems do not depend on it.
- The other results of [P]: the first two bounds of Theorem 1.2,
  Corollary 7.3, Proposition 7.4, the theorems on repunits and on the
  equation of Nagell and Ljunggren (Theorem 8.1, Corollary 8.2) and on
  Catalan's equation over the rationals (Theorem 9.1, Corollary 9.4).
- The inequality of [W], Theorem 3.5, as [W] states it (a base field F,
  its normalization): only the inequality of section 1.
- Of [L]: the form of the conjecture with the greatest common divisor and
  the form of Fermat's Last Theorem of its library; the bound 2^206 of
  4.3; the prime number theorem with the error term of de la Vallee
  Poussin; the checking programs and their soundness (7.3).
- A relation between the intermediate statements and those of [L]. They
  were translated by hand under the conventions cited; no theorem says
  that a constant of this repository is the notion of [L], and the final
  statements do not depend on it: they contain only natural numbers and
  the constants of HOL Light for powers, primes and divisibility.

## 10. Sizes and counts

The lines of the files, the top-level phrases of the load, its seconds and
its memory are made by each build of the repository and are not stated
here: `README.md` has the table of the loads, `doc/timing_sessions.tsv`
each load, `doc/timing.tsv` the seconds of every file in each load, and
`doc/LAYOUT.md` the files and lines of the directories and of the groups
of files of `Beal/`.

The files of the load, by part (by the loading lines; the core of HOL
Light, which is loaded before, is not counted):

    part                                        files
    the analytic part (section 6)                 562
    bridge, signatures, computations              163
      the four searches (7.3)                      22
      (3,4,7) (7.8)                                42
      (3,4,k) (7.7)                                21
      (3,4,5) (7.6)                                16
      the bridge (sections 4 and 5)                37
      two cubes (7.5)                               6
      the rest                                     19
    top files                                       2
    Beal/beal_*.ml                                727
    Beal/pbeal_*.ml                                46
    Tensor/ (the shared calculus)                 244
    library files                                 212
    the load                                    1,229

The analytic part is what `Beal/beal_spectral_bound_inequality.ml` loads,
the second part what `Beal/beal_main.ml` adds to it; of the 212 library
files, 32 are of this repository and 180 of HOL Light. The files
`Beal/beal_*.ml` bind 11,700 names that begin with BEAL_ (theorems, and
the tactics and conversions of the proof) and define 22 types. The
directory of Beal in [L] has 655 files with 98,128 lines; the import cone
of 'conjecture' (Main.lean) has 923 files with 176,129 lines: 653 of that
directory, 214 of Transcendence, 47 of ExtendedRiemannHypothesis/Price,
and 9 others.

"Depends on" in sections 8 and 9 is a syntactic notion, counted by a
script in the files of the repository: a top-level phrase depends on the
latest earlier phrase that binds a name that it mentions, and on the
phrase that defines a constant or type that it mentions; a theorem depends
on what is reached so from the phrase that binds it, and on a file if a
definition or theorem of the file is reached; the ERH document
(`doc/ROUTE_ERH.md`), section 10, has the notion at more length. By this
count the two theorems depend on 1,129 of the 1,229 files of the load: 701
of its 727 files with the prefix beal_, 36 of the 46 files
`Beal/pbeal_*.ml`,
233 of the 244 files of `Tensor/` and 159 of the 212 library files. The
count can be too large (a name that a proof mentions and does not need),
and it does not see a theorem that is stored and fetched: the thirteen
pieces of the large rectangle are among the 27 files with the prefix beal_
that it does not reach. A file cites a name of another file if the name
stands in its code, comments apart (the count of section 8). The
statements that a named theorem is cited in a named file were checked in
the text of the file.

## 11. Sources

All four are in the repository github.com/openai/math; the copy used was
downloaded on 15 December 2026.

- [P] OpenAI, Beal's conjecture and primes of order three, preprint,
  14 December 2026 (directory preprints, with a computational
  supplement). Read: Sections 1 and 2; of Sections 3 to 7 the statements
  and the passages quoted in section 4.
- [H] OpenAI, Absolute spectral height inequalities on the projective
  line, preprint, 14 December 2026. Read: the abstract, Section 1 and the
  statements of Theorems 2.1 and 3.3.
- [W] OpenAI, The Erdos-Mollin-Walsh conjecture and gaps in powerful
  progressions, preprint, 14 December 2026. Read: Sections 3 and 4,
  single definitions of Sections 5 and 6, and the table of contents.
- [L] OpenAI, the formalization in Lean 4 in the directory
  lean/OAI/NumberTheory/Beal of the repository, with what it imports. Its
  guide (lean/docs/385.md) names four papers that it accompanies, in this
  order: [P], [W], the second of the two preprints named below, and [H].
  It says: "The Lean proof of Beal's conjecture differs from the proof in
  the first paper, and the formalization does not cover the main results
  of the other three papers." Read: the files named in this document, for
  the statements and declarations cited; nothing of it was compiled or
  run.

Cited from these, not read: [B] N. Bruin, On powers as sums of two
cubes, in: Algorithmic Number Theory (Leiden, 2000), Lecture Notes in
Comput. Sci. 1838, Springer, 2000, 169-184 (reference of [P]); [E]
J. Edwards, A complete solution to X^2 + Y^3 + Z^5 = 0 (2004), and [SS]
S. Siksek, M. Stoll, Partial descent on hyperelliptic curves and the
generalized Fermat equation x^3 + y^4 + z^5 = 0, Bull. Lond. Math. Soc.
44 (2012), 151-166, arXiv:1103.1979 (named in Edwards/Form.lean of [L];
the second is also a reference of [P]); OpenAI, Adelic comparison for
tensors and Hodge filtrations, and Simultaneous adelic comparison and
arithmetic tensor geometry, preprints of the same repository (references
of [W] for the calculus of tensors and prices).

For the second proof of Fermat's Last Theorem (3.2): D. J. Bernstein,
messages of 23 and 24 December 2026 in the HOL Light Zulip chat
(hol-light.zulipchat.com, channel Math challenges, topic FLT).

The record of the port: for the statements on what the port changed
against [L], the headers that the files had at the port were used (they
named the Lean declarations one by one and listed the departures; the
present headers describe the files and name no declaration of [L]). They
are not in this repository. Every such statement that this document makes
was checked in [L] or in the repository, or is marked as taken from the
record of the port.
