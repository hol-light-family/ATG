# abc: the route of the proof, compared with the preprint and the Lean proof

This file follows the HOL Light proof of the abc conjecture, the theorems
of `ABC/abc_conjecture.ml`, from the final statements down to its inputs.
It says, step by step, where the formal proof follows OpenAI's preprint
and OpenAI's Lean proof, of which it is a port, and where it leaves them.
What each file holds is said in its header; here theorems are named where
a reader may want to find a step.

The file is one of four documents: the foundation document
(`doc/ROUTE_TENSOR.md`: arithmetic tensor geometry, the calculus of
tensors and prices on which this proof stands, with those of the Riemann
hypothesis family and of Beal's conjecture), the RH document
(`doc/ROUTE_RH.md`), the ERH document (`doc/ROUTE_ERH.md`), and this one,
the abc document (`doc/ROUTE_ABC.md`). Of the foundation this file says
what the proof takes from it (section 7) and leaves the inside to the
foundation document. `doc/ROUTE_H10.md` is the document of a proof of
this repository that uses the theorem of this file (section 9).
`doc/ROUTES.md` is an overview of these documents and of that of Beal's
conjecture.

Names. Names in backquotes are names of this repository or of HOL Light:
theorems, constants and files (the directory `ABC/` holds the files of
this proof, the directory `Tensor/` those of the foundation). Names in
single quotes are declarations of the Lean proof; its files are cited by
their paths below lean/OAI/NumberTheory/ABC (Main.lean, Cost/Main.lean),
files of other directories of the Lean library with a longer path. Papers
are cited by the keys of section 13, in their own numbering. Remarks of
this file, not statements of a source, are marked as such ("a remark of
this file"). Quotations are in the words of their sources; where a source
has a sign outside ASCII, the quotation has it in ASCII (>= for the sign
of inequality, Q for the letter of the rational numbers, a hyphen for a
dash, ^2 for a raised 2), and section signs are left out.

The proof was ported from the Lean, one HOL Light file for one Lean
module and the theorems named after the Lean declarations: the 239
modules of the Lean directory ABC on which its Main.lean depends and the
239 files with the prefix abc_ in the load of `ABC/abc_conjecture.ml`
correspond one to one, the top file to Main.lean and the others by their
names. So "the proof follows the Lean" below means: the same lemmas in
the same order, in the encodings of section 3. For the theorems that this
file names, the Lean declaration was found in the module of the
corresponding name, and the statements displayed here were compared with
the Lean ones; below them it is the rule under which the files were
written. Where the Lean leaves the preprint, it is said in the words of
the Lean modules, which record their differences from the paper. The
repository has of each file what the theorems that `check.ml` prints
need: a definition or theorem on which none of them depends was taken out
(`doc/LAYOUT.md`, section 5, has the rule and its exceptions), so that a
file may hold less than its Lean module.

## 1. What is proved

`ABC/abc_conjecture.ml` proves the abc conjecture in three forms, with no
hypothesis:

    ABC_ABC
     |- !e:real. &0 < e
           ==> FINITE {(a,b,c) | a,b,c |
                       0 < a /\ 0 < b /\ 0 < c /\
                       pairwise (\x y. coprime(x,y)) {a,b,c} /\
                       a + b = c /\
                       &(abc_radical(a * b * c)) rpow (&1 + e) < &c}

    ABC_ABC_VARIANTS_LT_CONSTANT_MUL
     |- !e:real. &0 < e
           ==> ?C:real. !a b c:num.
                 0 < a /\ 0 < b /\ 0 < c /\
                 pairwise (\x y. coprime(x,y)) {a,b,c} /\ a + b = c
                 ==> &c < C * &(abc_radical(a * b * c)) rpow (&1 + e)

    ABC_ABC_VARIANTS_QUALITY
     |- !e:real. &0 < e
           ==> FINITE {(a,b,c) | a,b,c |
                       0 < a /\ 0 < b /\ 0 < c /\
                       pairwise (\x y. coprime(x,y)) {a,b,c} /\
                       a + b = c /\
                       abc_quality a b c > &1 + e}

The load of `ABC/abc_conjecture.ml` ends with the three axioms of HOL
Light, and the three theorems have no hypotheses (`ABC/check.ml` loads
the file and prints the theorems that it proves, each with the number of
its hypotheses, and the axioms).

The definitions behind these statements:

- `abc_radical` n (`ABC/abc_basic.ml`) is the product of the distinct
  primes dividing n, and 1 for n = 0; `rpow`
  (`Multivariate/transcendentals.ml`) is the real power, exp(y log x) for
  x > 0; `pairwise` (`sets.ml`) constrains distinct members only, as
  Lean's Set.Pairwise does.
- The quality is the quotient of two logarithms,

      abc_quality (a:num) (b:num) (c:num) =
        lib_rlog(&c) / lib_rlog(&(abc_radical(a * b * c)))

  with `lib_rlog` (`Tensor/lib_real_log.ml`), log |x| with value 0 at 0.

All three follow from one statement, the conjecture as a proposition
(`ABC/abc_basic.ml`), which `ABC/abc_rational_deduction.ml` proves:

    abc_conjecture <=>
      !e:real. &0 < e
               ==> ?K:real. &0 < K /\
                     !a b c:num. 0 < a /\ 0 < b /\ 0 < c /\ a + b = c /\
                                 coprime(a,b)
                                 ==> &c <= K * &(abc_radical (a * b * c))
                                              rpow (&1 + e)

    ABC_RATIONAL_REDUCTION
     |- abc_conjecture

Comparison with the sources.

- The three theorems are the Lean 'abc', 'abc.variants.lt_constant_mul'
  and 'abc.variants.quality' (Main.lean, statements taken from Formal
  Conjectures), one to one. The guide of [L] names the same three
  statements, with their proofs left open, as the statements to compare
  with (ComparatorChallenges/ClassicalABC.lean). `abc_conjecture` is the
  Lean proposition 'Conjecture' (Basic.lean).
- The classical conjecture as [OAI2] states it (Section 1, before Theorem
  A) is c <= K_eps rad(abc)^(1+eps). [OAI2] reaches it twice: from its
  Theorem A, the explicit bound (1.1), whose proof rests on [VOJ]; and
  directly ("We first prove the classical inequality directly over Q",
  Section 1.1), in Sections 2 to 12 with the deduction that follows
  Proposition 4.1. The Lean 'abc' and the proof here follow the direct
  proof.

The constant C of the second theorem has no value: the proof shows that
it exists (section 3). The effective form of the theorem, [OAI2], Theorem
A, is not proved in this repository (section 8). The other theorems of
[OAI2] are not proved (section 11).

## 2. The proof in one page

    ABC_ABC, ABC_ABC_VARIANTS_LT_CONSTANT_MUL, ABC_ABC_VARIANTS_QUALITY
     |  ABC/abc_conjecture.ml                                       [section 3]
    ABC_RATIONAL_REDUCTION |- abc_conjecture           (ineffective)
     |  ABC/abc_rational_deduction.ml
    ABC_RATIONAL_FORBIDDEN       no long list of exceptional triples at
     |  ([OAI2] Prop 4.1)         widely separated heights
     +-- ABC_VANISHING_TARGET_OF_AUX_BAD      an auxiliary polynomial at
     |    |                      a target ([OAI2] Prop 3.1)    [section 4]
     |    +-- ABC_COUNT_AUX_BOUND, ABC_ZERO_BAD_BOUND   ([OAI2] 3.1, 3.3)
     +-- ABC_RATIONAL_PROBE_LEMMA             integral probes with a
     |                           saving ([OAI2] 4.2, 4.3)
     +-- ABC_RATIONAL_RESIDUAL_OF_STABILITY, ABC_RATIONAL_SPLIT_LEMMA
     |                           certificates ([OAI2] 4.4 to 4.6)
     +-- ABC_RATIONAL_INTEGER_OBSTRUCTION_OF_FINITE_OBSTRUCTION
          |                      the obstruction at K = Q
         ABC_FINITE_OBSTRUCTION               ([OAI2] Thm 2.1) [section 5]
          +-- ABC_ASSEMBLY_ASSEMBLY           certificates give transport
          |    |                 data ([OAI2] Prop 8.3)
          |    +-- ABC_POLAR_SIGNS, ABC_POLAR_POLAR         ([OAI2] sec 5)
          |    +-- ABC_DECODER_DECODER                      ([OAI2] sec 6)
          |    +-- ABC_ASSEMBLY_NETWORKS_EXIST              ([OAI2] sec 8)
          |         +-- ABC_TRANSPORT_EXPANSION_PROVED      ([OAI2] sec 7)
          +-- ABC_COST_NO_TRANSPORT           transport data and a saving
               |                 exclude each other ([OAI2] Prop 8.2)
               +-- ABC_COST_PRICES            a price for a number field
               |    +-- ABC_HEIGHT_PRICE_EXISTS_PRICE         [section 6]
               |         +-- RH_PRICE_HEIGHT_EXISTS_OF_HEIGHT_OBSTRUCTION,
               |             RH_ENVELOPE_THERMALIZE           [section 7]
               +-- ABC_COST_PRICE_JUMP        ([OAI2] secs 10 to 12)

The theorems of this diagram have no theorem of the diagram as a
hypothesis: each cites the theorems below it inside its proof. (In the
Lean the steps are implications between propositions: 'reduction' of
Rational/Reduction.lean derives 'Conjecture' (Basic.lean) from
'FiniteObstruction' (Obstruction.lean), and 'finite_obstruction' of
FiniteObstruction.lean is 'reduction' of Assembly/Reduction.lean applied
to 'no_transport' of Cost/Main.lean.) The effective form of the theorem
is not in the diagram: it is not proved here (section 8).

The preprint. [OAI2], Section 1.6. With H = log c and R = log rad(abc), a
failure of abc for some eps gives lists of triples of any length with
R <= (1 - eta) H, first height and ratios of successive heights as large
as we please; the proof bounds the length of such lists
(Proposition 4.1). For each triple three integral matrices (probes)
realize a saving: the minimum of their log norms at each place, summed
over the places, is at most -eta T H / 4. At large primes p one seeks a
polynomial matrix G over F_p that makes the three products G S agree to
high order at the encoded points, in Witt coordinates weighted by degree
p^j and energy j p^j, and is the identity at a target (Sections 2 and 3).
Factorization into powers and digits passes from vanishing to
divisibility (Section 4); polarization, robust decoding of packets and
rational transport by Hermite interpolation give one input for all labels
(Sections 5 to 8). The finite obstruction, Theorem 2.1, rules this out
with arithmetic tensor geometry (Sections 9 to 12): the adelic comparison
theorem (Theorem 9.1, from [ACH], Theorem A.1) gives a geometric tensor
functional, the placewise choice (Proposition 9.3) bounds a sum of a
minimal probe and its differences, the functional is approximated over
residue fields (Proposition 9.4), and a test of a distinguished position
among four points of the plane gives a gain beyond the bound (Sections 11
and 12). [OAI2] relates the argument to the Mason-Stothers theorem: "Our
argument likewise seeks to retain the excess multiplicities from all
three terms at once" (Section 1.4). Of the proof of a height inequality
for curves that Mochizuki proposed it says there: "Our proof is
independent of that theory".

The Lean. The directory ABC of [L] follows these sections. By the
labels of the paper that its docstrings cite, its groups of modules are
Witt for Section 2, Vanishing, Count and Zero for Section 3, Rational,
Residual and Split for Section 4, Polar for 5, Decoder for 6 (and 7.2),
Transport for 7, Assembly for 8, HeightPrice for Lemma 9.2 and
Proposition 9.3, and Cost for Proposition 9.4 and Sections 10 to 12.
The docstrings cite the paper under the title "Witt jets, the abc
conjecture, and uniform heights on marked curves" and by the labels of
its source, and several modules list their differences from it; they are
quoted below.

This repository. The 239 files with the prefix abc_ that
`ABC/abc_conjecture.ml` loads follow the Lean, file by file. The
differences in brief, each with its place below:

- The formal proof follows the Lean proof module by module, and the Lean
  follows the preprint with the changes that its module headers list: a
  second moment and an exponential tilt in the count of the vanishing
  conditions, a zero estimate by levels of slots, a polarization through
  polynomial presentations of the algebras of distributions, integral
  transport matrices, a toll that is linear in the reciprocal of the
  saving, prices over the residue field that are bounded from above
  only, a sharper copying inequality (sections 4 to 6).
- abc is proved over Q, where [OAI2], Theorem 2.1, asks for a totally
  imaginary field; the price is still built over a field that contains i
  and restricted (section 6). Witt vectors are used at odd primes only
  (section 4).
- The product formula for tensors, which [OAI2] takes from [ACH],
  Theorem A.1, is proved, in the foundation: a height obstruction and a
  thermalization (section 7 and the foundation document).
- Tensor formats are finite sets of one recursive type; number fields are
  rings on any type, or subfields of the complex numbers; Lean structures
  are pairs or records of new types with a predicate of validity; of the
  Lean propositions that quantify over types a few are constants with
  phantom type arguments and the others are stated by their theorems
  (section 3).
- Mathlib results without a HOL counterpart are replaced: Behrend's bound
  by the 3-AP-free sets of the RH phase
  (`RH_TENSOR_RATE_TRIANGLE_BEHREND`; 6.1), Lucas's theorem by three
  lemmas on binomial coefficients modulo p (section 5); e-th roots of
  Witt vectors by Bezout instead of Newton iteration (4.2). By the record
  of the port (section 13) a few more proofs take other routes:
  reductions to monomials instead of tensor-product induction (not traced
  for this file), and a double-commutant ring for commuting actions
  (`ABC_POLAR_DCOMM_RING`, `ABC/abc_polar_dual_action.ml`).
- The steps are theorems that cite each other, not implications between
  propositions.

By the record of the port, no statement of the port of this proof turned
out false, and no gap was found in the Lean or the preprint.

## 3. From the three statements to the finite obstruction

### 3.1 The three forms

Of the three forms [OAI2] has one, the inequality with a constant. In the
Lean (Main.lean) 'abc.variants.lt_constant_mul' is 'Conjecture' of
Basic.lean with the constant raised by one (the inequality is strict)
and with the coprimality of a and b taken from that of the set {a,b,c};
'abc' applies it at eps/2, which bounds the radical and hence c for
every exception; and the set of 'abc.variants.quality' is a subset of
that of 'abc', by the logarithms.

Here: `ABC/abc_conjecture.ml` has the same three proofs, with the lemmas
`ABC_MAIN_COPRIME` (a and c are distinct members of the set, and
coprime(a, a + b) gives coprime(a,b)), `ABC_MAIN_BOUND` (from
c < K R^(1+e/2) and R^(1+e) < c follows c < K (K^(2/e))^(1+e/2), so that
the exceptions lie in a cube of natural numbers) and
`ABC_MAIN_QUALITY_BOUND`.

### 3.2 From a finite list to the conjecture

In [OAI2]: Proposition 4.1 and the deduction that follows it. For fixed
eta an unbounded set of exceptional heights "would supply the list by
successive choices", so the exceptional triples, those with
R <= (1 - eta) H, form a finite set; with eta = eps/(1 + eps) the
finitely many remaining ratios "are absorbed" in the constant.

In the Lean: the proposition 'Forbidden' (Rational/ListBound.lean), its
consequence 'exceptional_bound' and the deduction 'of_forbidden'
(Rational/Deduction.lean), of which that file says: "This is deliberately
ineffective; the finite-list argument does not locate the largest
exceptional height."

Here: `ABC_RATIONAL_REDUCTION` (`ABC/abc_rational_deduction.ml`), by the
same argument, from `ABC_RATIONAL_DEDUCTION_EXCEPTIONAL_BOUND` (the
heights of the triples with R <= (1 - et) H are bounded) and
`ABC_RATIONAL_REORDER` (a coprime pair with sum c is a triple with
a <= b). The finite list is excluded by

    ABC_RATIONAL_FORBIDDEN
     |- !P. abc_rational_param P /\ abc_rational_param_in_scale P
            ==> !t:num->num#num#num.
                  (!i. i < abc_rational_param_length P
                       ==> abc_rational_triple (t i) /\
                           abc_rational_param_bad P (t i))
                 ==> ~abc_rational_param_spaced P
                        (abc_rational_param_length P) t

(`ABC/abc_rational_assembly.ml`; the notions are in
`ABC/abc_rational_base.ml` and `ABC/abc_rational_list_bound.ml`). A
triple t = (a,b,c) has 0 < a <= b, a + b = c and coprime(a,b); its height
H is log c (`abc_rational_triple_h`) and R is log rad(abc)
(`abc_rational_triple_r`). The parameters P = (eps, s, k) satisfy
0 < eps <= 1/100, 40 <= eps log s and s^10 <= k (`abc_rational_param`),
and k is a power of two with exp(s^225) <= k
(`abc_rational_param_in_scale`). A triple is bad if k^3 <= H and
R <= (1 - 100 eps) H (`abc_rational_param_bad`); a list is spaced if each
height is at least the separation ratio times every earlier one
(`abc_rational_param_spaced`); the length is (k + 1)^(3 E) (N + X) with
E = ceil(3/eps), N the length of the list of the obstruction (3.3) and
X = (8 s^6)^(2^s) the bound for the excluded targets
(`abc_rational_param_length`, `abc_rational_param_exclusions`). This is
the length M = (k + 1)^(3E) (N + Z_bad) of Proposition 4.1. For a given
defect eta the parameters exist with 100 eps = eta,
s = ceil(exp(10^9/eta)) and k <= 2 exp(s^225)
(`ABC_RATIONAL_PARAM_CHOOSE`, `ABC/abc_rational_list_aux.ml`).

The constants differ from those of [OAI2] (the paper has
epsilon = eta/1000, and in its count of Section 13.1 s = 2^ceil(10^9/eta)
and k = 2^(s^120)); the bound of that section for the number of
exceptional ranges, Theorem D, is not stated (section 11).

### 3.3 The finite obstruction

In [OAI2]: Theorem 2.1. For fixed s, b_0, T_0, C_*, rho, zeta, every
sufficiently large k and bounds F, A_0 there are N, H_min and Lambda such
that the following cannot exist together: (i) a totally imaginary number
field K, heights H_1 >= H_min with H_(i+1) >= Lambda H_i and integer
vectors z_i of length at most F with entries at most exp(2 H_i / k);
(ii) for every large multiple T of T_0, integral matrices S_(i,l) (the
probes; l one of b_0 alternatives) of rank d with r rows and d columns,
r/d <= A_0 and r polynomially bounded in T, in disjoint row blocks, of
size at most exp(3 T H_i) at the infinite places and with the saving
(2.1): the minimum over l of the log norms, summed over the places with
the local degrees, is at most -zeta T H_i; (iii) at arbitrarily large
primes p and an unramified place of degree one above p, for every
target, a matrix G of polynomials on Witt vectors of length s over F_p,
of degree at most C_* T p^(s-1), with G (S_(i,1) - S_(i,l)) = 0 at z_i
for all i, l and G S_(i*,1) = 1 at the target, as congruences of Witt
jets through weight rho T p^(s-1).

In the Lean: Obstruction.lean. "This formulation fixes all the parameters
of Theorem 'Finite obstruction' except for the internal cutoffs on T and
p. Our constants are deliberately generous: e.g. k >= exp(S^225). We
always use a Witt length s >= 10^6." A 'Scale' (Scale.lean) is one real
S >= 10^10 and a number n >= 1 of channels, with C_* = S^2,
rho = 1/S^3, zeta = 1/S, B = S^200, m_* = ceil(exp(100 n B)),
Lambda = 1 + 62 m_*/zeta and N = ceil(exp(1000 n B)): the choices of
[OAI2], Section 2.2, for N, m_* and Lambda. A 'Seed' (Seed.lean) is the
data (i). The file lists its other differences from the paper: "We allow
any number field K, not necessarily totally imaginary; for Theorem A we
use Q"; arbitrary reductions into F_p are allowed; the row blocks of the
alternatives "need only be disjoint from the first"; "Full rank is not a
hypothesis here"; arbitrarily large values of T suffice.

Here:

    ABC_FINITE_OBSTRUCTION
     |- !sc seed (Kc:complex->bool).
           abc_scale sc /\ abc_seed sc seed /\
           number_field (subfield_generated complex_ring Kc)
           ==> ~abc_seed_gives_probes sc seed
                  (subfield_generated complex_ring Kc)

(`ABC/abc_assembly_assemble.ml`), where (`ABC/abc_obstruction.ml`)

    abc_seed_gives_probes (sc:real#num) (seed:abc_seed) (k:A ring) <=>
      ?growth. !N0. ?Td. N0 <= Td /\
        ?d:(A,num)abc_loose_probe_data.
          abc_probe_data k sc d /\
          (!i. i < abc_scale_big_n sc
               ==> abc_loose_probe_data_h d i =
                   &Td * abc_seed_h seed i) /\
          CARD (abc_loose_probe_data_row d) <= Td EXP growth /\
          CARD (abc_loose_probe_data_col d) <= Td EXP growth /\
          !N1. ?p. N1 <= p /\ prime p /\ ~(p = 2) /\
                   ?red:A->int.
                     ring_homomorphism
                       (ring_of_integers k,integer_mod_ring p) red /\
                     abc_seed_certified sc seed Td d p red

The scale is a pair with the predicate `abc_scale` (`ABC/abc_scale.ml`;
the list length N is `abc_scale_big_n`, the ratio is
`abc_scale_separation`); the seed is a record of a new type with the
predicate `abc_seed` (`ABC/abc_seed.ml`); probe data are records with the
predicate `abc_probe_data` (`ABC/abc_probes.ml`): matrices over the
integers of k indexed by finite sets of rows, columns and alternatives,
bounded by exp(3 h_i) at the infinite places, the rows of the first
alternative disjoint from the others, log CARD rows <= n + log CARD
columns, the heights separated, and at every label a function on the
places of mean at most -zeta h_i that bounds, at each place, the matrices
of some alternative. `abc_seed_certified` asks at every target for a
certificate `abc_has_cert` (`ABC/abc_certificate.ml`), a matrix of Witt
polynomials with the degree and the jet congruences of (iii).

The differences from the Lean:

- The field. The Lean quantifies over number fields on any type. Here the
  obstruction is stated for the number fields inside the complex numbers,
  `subfield_generated complex_ring Kc`, and applied at the model of Q,
  `subfield_generated complex_ring {}`:
  `ABC_RATIONAL_INTEGER_OBSTRUCTION_OF_FINITE_OBSTRUCTION`
  (`ABC/abc_rational_transfer.ml`) is the obstruction for three integer
  matrices at each label with pairwise coprime common divisors whose
  product exceeds the entries of the first matrix by a given factor
  (`abc_rational_good_probe`, `ABC/abc_rational_saving.ml`): at the
  infinite place the first matrix is the small one, at a prime the
  matrix whose divisor is not a unit there
  (`ABC_RATIONAL_SAVING_PLACE`). The price argument below the
  obstruction is stated for fields `k:A ring` on any type
  (`ABC_COST_NO_TRANSPORT`) and used at the type of the complex numbers.
  [OAI2] has a totally imaginary field in Theorem 2.1(i), and its rational
  construction takes Q(sqrt(-1)) (Section 2.2); section 6 says where the
  field with i has gone.
- The primes. The arbitrarily large primes of (iii) are odd, `~(p = 2)`:
  the Witt ring of the library is stated for odd primes (4.1).
- Types. Finite index types are finite sets of the type `idx` of the
  foundation (`Tensor/tr_basic.ml`), labels are the numbers i < N, Z/p is
  `integer_mod_ring p`; the places of a number field, their absolute
  values, and the functions on the places with their mean are those of
  the foundation (`tr_arith_place`, `tr_arith_place_abv`,
  `tr_arith_gauge_light`, `tr_arith_gauge_mean`). Lean's Real.log is
  `lib_rlog` where its argument may vanish, and the ceiling and the floor
  of a real are `abc_nat_ceil` and `abc_nat_floor` (`ABC/abc_basic.ml`).
- Statements. A Lean proposition that quantifies over types cannot be a
  constant of HOL Light. A few of them are constants with phantom type
  arguments (`abc_cost_bonus`, `abc_zero_projection`); most have no
  constant: the theorem states them, polymorphic in the types, and the
  header of the file says so (`ABC_FINITE_OBSTRUCTION`,
  `ABC_COST_NO_TRANSPORT`, `ABC_ASSEMBLY_ASSEMBLY`,
  `ABC_RATIONAL_FORBIDDEN`). In the Lean these are the propositions
  'FiniteObstruction' (Obstruction.lean), 'NoTransport' (Cost/Data.lean),
  'Spec' (Assembly/Spec.lean) and 'Forbidden' (Rational/ListBound.lean).

## 4. Witt vectors, the auxiliary polynomial and the probes

[OAI2], Sections 2 to 4; 84 of the 239 files.

### 4.1 Witt vectors and jets

In [OAI2]: Sections 2.1 and 2.3. W_s is the scheme of p-typical Witt
vectors of length s in characteristic p, with the slots X_0, ...,
X_(s-1), X_0 the base. A scalar polynomial is a polynomial in the slots,
slot j with weight p^j; its jet through weight D at a point z is
g(z + Delta) modulo the monomials of weight above D in the slots of
Delta, with the addition of Witt vectors. A second weight, the energy
j p^j, controls the positive slots: replacing Witt variables by ring
polynomials of ordinary degree at most k multiplies a degree bound by at
most k and preserves every upper bound on energy (Lemma 2.2).

In the Lean: the directory Witt, on the truncated Witt vectors of Mathlib
(Witt/Vec.lean wraps them in a structure 'W'), for every prime.

Here: the 19 files `ABC/abc_witt_*.ml`. The truncated Witt vectors of the
Lean directory Witt are built on the Witt ring of the library
(`FLT/wittvectors.ml` has the Witt polynomials, `FLT/wittring.ml` the
ring of all Witt vectors over a ring), a ring for odd primes only (its
negation is slotwise, which is right for odd p only), so the Witt
statements and their users assume `~(p = 2)`; the proof uses Witt vectors
only at large primes, and the thresholds of a few statements about all
large primes are raised accordingly (by the record of the port). The ring
`abc_witt_w p s r` (`ABC/abc_witt_vec.ml`) has as elements the sequences
that vanish from s on, with the addition and multiplication polynomials
`witt_add_poly` and `witt_mul_poly` of the library; it is a quotient of
the Witt ring `witt_ring` of the library (`ABC_WITT_W_OF_FULL`). The
weights are `abc_witt_wt` and `abc_witt_energy`, the jet congruence is
`abc_witt_jet`, the invariant derivatives are `abc_witt_inv_deriv`
(`ABC/abc_witt_defs.ml`), and the degree bounds are `abc_witt_deg` and
`abc_witt_low` (`ABC/abc_witt_weight.ml`); the homogeneity of the ring
laws, the energy bound under multiplication in characteristic p and the
bounds under substitution are in `ABC/abc_witt_ops.ml`,
`ABC/abc_witt_energy.ml` and `ABC/abc_witt_expand.ml`.

### 4.2 The auxiliary polynomial

In [OAI2]: Section 3. Proposition 3.1: for large s, T_0 >= s^6 and large
primes p, all but at most Z_bad points of a finite list (pairs of Witt
vectors with distinct bases of X_1/X_2) can serve as targets; for a
target and every multiple T of T_0 there is a scalar polynomial of
degree at most D = T p^(s-1), nonzero at the target, such that in each of
the chosen coordinate systems (i) every monomial has X-degree at least
(1/2 - eps) D and (ii) with X = G^e Z' + Delta every coefficient through
weight rho D in Delta is divisible by the base slot of G to order at
least ((e - 1)/2 - 2 eps e) D. The proof counts the linear conditions
(Lemma 3.2), shows that divisibility is stable under translation
(Lemma 3.3), bounds the points of high index by a zero estimate
(Lemma 3.4) and gets nonvanishing at the target (Section 3.4).

In the Lean: the directories Count (Section 3.1), Vanishing (3.2 and
3.4) and Zero (3.3). Their modules record these differences from the
paper:

- Count/Main.lean, in its comparison with Section 3.1: the polynomials
  have exact homogeneous weight D, so that "we only need a second moment
  estimate, not fourth"; and the cutoff for the energy is found by
  averaging with an exponential discount, under which "the tilted
  exponents in different variables are independent geometric random
  variables. This lets us dispense with simplex integrals, using only a
  finite summation-by-parts calculation on a lattice box".
- Zero/Main.lean: the proof of Lemma 3.4 "follows the manuscript's
  strategy (determinant elimination and then extraction of p-th powers)
  but makes some changes: rather than successively shortening the Witt
  length, we retain all slots, but decrease the working level k from s-1
  to zero. We work with tangent derivations D (particular invariant
  derivatives), one for each variable-slot pair, instead of ordinary
  coordinate expansions." Only the case delta = 1 of the lemma is
  treated.
- Vanishing/Target.lean: the property (ii) is pursued for 1 <= e < p
  only, and "We get boundedly many bad bases of ratios instead of
  starting with a finite list and discarding points."

Here the same three groups, 21 files:

- `ABC_COUNT_AUX_BOUND` (`ABC/abc_count_main.ml`; 'auxBound' of
  Count/Main.lean): over a field of odd characteristic p, for finitely
  many coordinate systems, a nonzero polynomial of exact weight
  D = T p^(s-1) whose pullbacks to all the systems have the strong
  vanishing `abc_count_strong`; the size conditions are
  12 + 8 n <= eps log s for n systems and s^6 <= T. It comes from the
  recipe `ABC_COUNT_RECIPE` (`ABC/abc_count_recipe.ml`; Lemma 3.2: fewer
  tests than monomials) by linear algebra; the tilted count is in
  `ABC/abc_count_tilt.ml`, `ABC/abc_count_concentration.ml` and
  `ABC/abc_count_encoding.ml`.
- `ABC_VANISHING_STABILITY_TRANSLATION`
  (`ABC/abc_vanishing_stability.ml`) is Lemma 3.3, with the loss
  e + s - 1 per unit of weight, and `ABC_VANISHING_STABILITY` ('stability'
  of Vanishing/Stability.lean) its case with the loss e s for 0 < e < p,
  the form that is used. In the proof an e-th root of a Witt vector with
  base 1 comes from the exponent p^(s-1) of these vectors and Bezout's
  identity (`ABC_VANISHING_STABILITY_ROOT`); the Lean file imports
  Newton iteration from Mathlib.
- `ABC_ZERO_PROJECTION` and `ABC_ZERO_BAD_BOUND` (`ABC/abc_zero_main.ml`;
  'projection' and 'badBound' of Zero/Main.lean): Lemma 3.4 over a
  perfect field, with delta = 1. For one Witt variable and a nonzero
  polynomial of degree at most A p^(s-1), p large, the points of index at
  least p^(s-1) have at most (8 A)^(2^s) bases.
- `ABC_VANISHING_TARGET_OF_AUX_BAD` (`ABC/abc_vanishing_target.ml`;
  'target_of_aux_bad' of Vanishing/Target.lean): Proposition 3.1 in the
  form that Section 4 needs. Outside a set of at most
  `abc_vanishing_z_bad` bases of ratios, every point is a target for
  every multiple of T_0.

### 4.3 The probes and the certificates

In [OAI2]: Section 4. Each entry of a triple is factored into powers
G_(l,e)^e with exponents e <= E, so that the logarithms of the bases add
up to at most R + eps H; the bases are written in the base
ceil(exp(H/k)), and the base and all the digits form the integer point
z; on a sublist with the same numbers of digits three polynomials in the
same variables recover a, b, c (Section 4.2). The probes are the
ordinary Taylor coefficients through order floor(rho T) of multiples of
a product of powers of the digit polynomials (Section 4.3): integers that
"depend on the list and T alone". Their size at infinity and their
divisibility at the primes give the saving with zeta = eta/4; "The two
terms (log A)/2 cancel exactly, even when A = 1". The certificates come
from the auxiliary polynomial by the coefficient pairing (Lemma 4.2),
three polynomial representatives of one jet (Section 4.5) and the
separation of the ordinary Taylor coordinates (Section 4.6).

In the Lean: the directories Rational, Residual and Split.
Rational/Assembly.lean "Proves Forbidden from the following interfaces":
the target lemma, the probe lemma, the residual lemma, the split lemma
and the integer obstruction; the theorem is 'assemble', and
Rational/Reduction.lean puts the five in ('forbidden').

Here: 44 files, and the same five. `ABC_RATIONAL_FORBIDDEN`
(`ABC/abc_rational_assembly.ml`) cites them as theorems; none is an
antecedent:

- the target lemma of 4.2, inside `ABC_RATIONAL_PARAM_SELECT_TARGETS`
  (`ABC/abc_rational_selection.ml`): a spaced list keeps a sublist of
  labels that are targets at arbitrarily large primes;
- `ABC_RATIONAL_PROBE_LEMMA` (`ABC/abc_rational_probes_main.ml`;
  'probeLemma' of Rational/ProbesMain.lean): every bad triple is encoded
  by a code (the numbers of digits) and a point, and the integral probes
  of the digit form are good: bounded by exp(3 T H), with the divisors of
  the three blocks at disjoint sets of primes outweighing the size of the
  first block (`ABC/abc_rational_probes_arch.ml`,
  `ABC/abc_rational_probes_divisor.ml`);
- `ABC_RATIONAL_RESIDUAL_OF_STABILITY` (`ABC/abc_rational_residual.ml`;
  'residual_of_stability' of Rational/Residual.lean): the residuals in
  the three directions x, y, x + y (Section 4.5), with the formal
  expansion and the extraction of the powers of `ABC/abc_residual_*.ml`;
  the stability lemma is cited in `ABC_RESIDUAL_LOW_PENALIZED_LEMMA`;
- `ABC_RATIONAL_SPLIT_LEMMA` (`ABC/abc_rational_split.ml`; 'splitLemma'
  of Rational/Split.lean): from the residuals to certificates for the
  reductions of the probes modulo p (Sections 4.4 and 4.6), with the
  mixed polynomials and the coefficient pairing of `ABC/abc_split_*.ml`
  (`ABC_SPLIT_HAS_CERT_PAIRING`);
- `ABC_RATIONAL_INTEGER_OBSTRUCTION_OF_FINITE_OBSTRUCTION` (3.3;
  'integerObstruction_of_finiteObstruction' of Rational/Transfer.lean).

The seed of the selected list has Witt length s, the scale S = s with
k^6 channels, the power of two Q = k^3 and the digit parameter k
(`ABC_RATIONAL_ASSEMBLY_SEED`).

## 5. From certificates to transport data

[OAI2], Sections 5 to 8; 90 of the 239 files.

In [OAI2] (Section 1.6, "Transporting the identities"). The certificate
may depend on p, and a construction in characteristic zero must be able
to use it at arbitrarily large primes. Each digit tuple is encoded by n
signed sums of its entries, the channels; the polarization of Section 5
extends the polynomial identities to all directions at the encoded
points while the degree in each of the n variables stays of order 1/n of
the total, with a Koszul complex for the simultaneous degree bound. In
each channel the encoded value is placed in the centre of an upper
unitriangular group over the Witt vectors, up to a translation, the mask;
the span of the functionals that extract Taylor coefficients of low order
at the translated point, on a quotient by a subgroup, is a packet, and a
fixed projection gives coordinates on every packet. Section 6 turns the
identities into a linear map, the decoder: it kills all differences of
probes on the packets and returns, on the first probe of the target, the
tensor product of the packet coordinates and the input of the probe, also
when a small fraction of the packet inputs is arbitrary (Lemma 6.3).
Sections 7 and 8 supply the packets for the different encoded values
from one common input, by "rational Hermite interpolation matrices" that
are fixed before p is chosen: commutators give central translations from
elementary moves, along which the packets have interpolation of low
degree, and boxes of masks are expanded step by step (Lemma 7.1). The
same initial interpolation serves every label, so that its errors vanish
on one subspace of small codimension. The result is the transport data
of Definition 8.1 (Proposition 8.3, Assembly), which Proposition 8.2
shows to be impossible.

In the Lean and here, group by group ('assembly' of
Assembly/Reduction.lean, 'reduction' there; `ABC_ASSEMBLY_ASSEMBLY` and
`ABC_FINITE_OBSTRUCTION` of `ABC/abc_assembly_assemble.ml`):

- Polarization (Polar; `ABC/abc_polar*.ml`, 28 files). `ABC_POLAR_SIGNS`
  (`ABC/abc_polar_signs.ml`; 'signs' of Polar/Signs.lean) is Lemma 5.2,
  sign matrices with the second and fourth moment conditions, by the
  binary BCH construction of the paper's proof: columns indexed by
  elements x of a field of 2^b elements, rows by pairs (u,w), entries the
  sign of the trace of u x + w x^3. `ABC_POLAR_POLAR`
  (`ABC/abc_polar.ml`; 'polar' of Polar.lean) is Lemma 5.1, the
  equivariant polarization, in a form that carries jet congruences: for
  all large primes a linear map from the scalar polynomials of weighted
  degree at most n q p^(s-1)/10000 to those on the n channel variables,
  of degree at most s q p^(s-1) in each channel. It is the transpose
  (`ABC/abc_polar_dual_transfer.ml`) of a retraction of modules, which
  comes from a retraction for linear forms (`ABC_POLAR_LINE_RETRACTION`,
  `ABC/abc_polar_linear.ml`) by the triangular retraction theorem
  (`ABC_POLAR_TRI_RETRACTION_THEOREM`). The Lean on its route
  (Polar/Retraction.lean): "We use the module retraction formulation of
  5.2 of the ABC manuscript and a variant of the simultaneous linear
  forms lemma of 5.5. We simplify 5.3-5.4 by working directly in
  presentations of the distribution algebras through the degrees
  considered, as positively graded polynomial rings over the prime
  field." The statement for linear forms is a "Replacement" for Lemma 5.4
  (Polar/LinearStatement.lean); its proof is in the files
  `ABC/abc_polar_linear_*.ml`, which port the Lean modules of the same
  names: functions on the Boolean cube with a Koszul positivity and
  exactness, a recurrence solved over the rationals and reduced modulo
  the primes that do not divide a denominator, and a folding from the
  squarefree case. One lemma of this group, that a polynomial whose
  values add is a combination of p-power monomials
  (`ABC/abc_polar_dual_primitives.ml`), rests on additive polynomials
  (`ABC/oai_ring_theory_additive_polynomial.ml`), where the Lean takes
  Lucas's theorem from Mathlib: that file has three lemmas on binomial
  coefficients modulo p in its place.
- The decoder (Decoder; `ABC/abc_decoder_*.ml`, 28 files).
  `ABC_DECODER_DECODER` (`ABC/abc_decoder_robust.ml`; 'decoder' of
  Decoder/Main.lean): for an aperture a, a Witt length s and every
  q >= s^3 there is a strong system of packets (bounds for the sizes, and
  interpolation on elementary lines) that decodes robustly every family
  of probes with certificates and a polarization. It combines the normal
  form of Lemma 6.1 and the orbits of the integral unitriangular group
  (`ABC_DECODER_NORMAL_FORM_FACTOR`, `ABC_DECODER_ORBIT_STATEMENT`), the
  realization of packets with the counts of Lemma 6.2 and the
  interpolation on a line of [OAI2], Section 7.2
  (`ABC_DECODER_FRAME_REALIZE`), and the robust decoding of Lemma 6.3. The
  number of slots is bounded by s^3 where the paper has the binomial
  coefficient of s + 2 over 3 (Decoder/Count.lean). The robust decoding
  is asked at the odd primes only, for the Witt ring (header of
  `ABC/abc_decoder_spec.ml`).
- Transport (Transport; `ABC/abc_transport_*.ml`, 24 files).
  `ABC_TRANSPORT_HERMITE_ESTABLISHED`
  (`ABC/abc_transport_hermite_main.ml`; 'established' of
  Transport/HermiteMain.lean) is the move of Lemma 7.3 on a line of
  masks, with height 10 m nu log(2 + m + |t|) as there.
  `ABC_TRANSPORT_EXPANSION_PROVED` (`ABC/abc_transport_expansion_path.ml`;
  'proved' of Transport/ExpansionMain.lean) is the box expansion of
  Lemma 7.1: between the boxes of masks at the scales L and
  L' = (1 + 1/(8 s))^j L there is a transport of size polynomial in q,
  with leakage exp(-L/(62 s)) as in the paper and height q L' exp L,
  where the paper has a constant times exp(L/32) q L'. The transport
  matrices are integral, where the paper has rational ones: the matrix
  of the change of nodes is taken "with a per-node change of input
  basis, to keep it integral" (Transport/HermiteMatrix.lean;
  `ABC/abc_transport_hermite_matrix.ml`).
- Assembly (Assembly; `ABC/abc_assembly_*.ml`, 10 files).
  `ABC_ASSEMBLY_NETWORKS_EXIST` (`ABC/abc_assembly_network_proof.ml`;
  'networksExist' of Assembly/NetworkProof.lean): networks of transports
  in two stages, one initial transport from the starting box to a hub and
  for each label and channel a leg out of the hub. `ABC_ASSEMBLY_ASSEMBLY`
  (Proposition 8.3; in the Lean the proposition 'Spec' of
  Assembly/Spec.lean): probe data with certificates give, at any required
  height, transport data `abc_cost_data` in which every label wins and
  which are decodable at arbitrarily large primes. "The choice of size
  thresholds for packets and transport matrices precedes the choice of
  the probes and hence also of the prime" (Assembly/Assemble.lean).

The transport data are the notion of `ABC/abc_cost_data.ml` (Lean 'Data'
of Cost/Data.lean), a "Variant of the statement" of Definition 8.1 and
Proposition 8.2: the parameters are those of the scale; any number field
is allowed; the transport matrices are integral with bounded entries at
the infinite places; at arbitrarily large primes there are residue data
with a reduction homomorphism to the prime field, without a hypothesis
on ramification; the rank of the probes "is derived, not hypothesized".
The Lean file adds: "It is this variant we use on the route to abc; we
aren't claiming to have derived assembly:impossible in full generality
from it."

## 6. The price obstruction

[OAI2], Sections 9 to 12; 53 of the 239 files.

### 6.1 The statement and the argument

    ABC_COST_NO_TRANSPORT
     |- !sc. abc_scale sc
             ==> ?h0. !(k:A ring) (d:(A,num)abc_cost_data).
                        field k /\ number_field k /\
                        abc_cost_data k sc {i | i < abc_scale_big_n sc} d /\
                        (!i. i < abc_scale_big_n sc
                             ==> abc_loose_probe_data_wins k sc
                                   (abc_cost_data_to_loose_probe_data d)
                                   i) /\
                        abc_cost_data_tall
                          {i | i < abc_scale_big_n sc} d h0
                        ==> ~abc_cost_data_decodable k sc d

(`ABC/abc_cost_main.ml`; 'no_transport' of Cost/Main.lean): transport
data in which every label wins, that is, saves and is separated from the
earlier labels (`abc_loose_probe_data_wins`), and whose heights are large
against the logarithms of their dimensions (`abc_cost_data_tall`) are not
decodable at arbitrarily large primes. This is [OAI2], Proposition 8.2, in
the variant of section 5.

In [OAI2] (Section 1.6, "Detecting a distinguished position"). The
indices of a tensor are placed at points of a Euclidean plane, and the
geometric tensor functional of the adelic comparison theorem is additive
on tensor products, does not increase under linear maps applied at a
point, and gives the identity matrix of size m between two points their
distance times log m. Four points are used: two hold the column and row
indices of the transport matrices, two receive copies of the masks. The
transports are attached to the differences of the probes and the triples
are added one at a time, the choice of the summand being recorded at one
point M only; from the first nonempty sum on, the total increase of the
functional is bounded independently of the number of triples
(Lemma 11.1). With enough triples there is a step after the first at
which the increase is at most 1/m_*, where m_* is the largest tensor
power that the comparison needs. With U, U' the tensors before and after
that step and C the first probe of the target with its transports, X_m
has C inserted at every position among m - 1 copies of U, the position
recorded at M. The placewise choice bounds its value from above by
m times the value of U plus a constant that does not depend on m
(Proposition 11.2). From below, in characteristic p, the decoder tests
one factor: it gives zero where the factor is U and returns the packet
coordinates and the input of the probe where it is C, so that the
position can be copied to the fourth point, which makes a direct sum and
gains a positive multiple of log m; two matrix ranks of the same error
tensor bound the errors (Section 12). With m = m_* the gain exceeds the
constant.

In the Lean (Cost/Main.lean, Cost/FinalAssembly.lean): 'no_transport' is
'noTransport_of' applied to the price input 'prices', the stack bounds
'boundSpec' and the theorem 'price_jump', and 'price_jump' is
'price_jump_of' applied to 'boundSpec', 'markedBound', 'testSpec' (with
'tailSpec') and 'activation'. "A target label satisfying
LooseProbeData.Wins forces a price jump. Indeed, for a smaller increment
we can apply MarkedBound, choose a residue that permits both decoding
and recovery for the matching tensor, and derive a numerical
contradiction from the activation inequality. [...] For classical abc
all labels satisfy the winning conditions, and a pigeonhole estimate
gives a label with a small increment."

Here the same theorems (`ABC/abc_cost_final_assembly.ml`,
`ABC/abc_cost_main.ml`). The sites are A, L, M, T (`abc_cost_scene`,
`ABC/abc_cost_scene.ml`): a stack has the masks at A and T, the
transport column at L, the tag of the summand, the transport row and the
probe column at M, and the probe row at T (`ABC/abc_cost_stack.ml`).

- `ABC_COST_BOUND_SPEC` (`ABC/abc_cost_stack_bound_apply.ml`; Lemma 11.1):
  the price of every nonempty stack U_j and of every distinguished stack
  C_i lies in an interval of length 3 n S^120 below a benchmark P
  (`abc_cost_data_in_range`). The lower bound is midpoint convexity of
  the price in the placement (`ABC/abc_cost_stack_bound_proof.ml`, from
  `RH_PRICE_CONVEX_ON_REAL` of the foundation: [OAI2], Proposition 10.1).
- `ABC_COST_SMALL_STEP` (`ABC/abc_cost_final_numbers.ml`): hence some
  step i >= 1 among the N labels raises the price by at most
  1/(2 m_*).
- `ABC_COST_PRICE_JUMP`: at a winning label i >= 1 the price of U_(i+1)
  exceeds that of U_i by more than 1/m_*. Its proof cites the stack
  bounds, the four theorems that follow, the bonus (below) and the
  numbers `ABC_COST_FINAL_MISMATCH`.
- `ABC_COST_MARKED_BOUND` (`ABC/abc_cost_marked_result.ml`;
  Proposition 11.2): if the step at a winning label is at most 1/m_*, the
  marked tensor with m positions (`abc_cost_marked_tensor`) costs at
  most m times the price of U_i plus a marking cost, for 1 <= m <= m_*.
  This is where the menu bound of 6.2 is used.
- `ABC_COST_TEST_SPEC` (`ABC/abc_cost_restore_result.ml`; the analogue of
  Lemma 12.1): at every label there is a test at the two sites A and T
  whose two errors cost at most the benchmark plus the packet wire minus
  n S^180. The saving is `ABC_COST_TAIL_SPEC`
  (`ABC/abc_cost_tail_result.ml`): the error array of all labels has a
  low horizontal rank, by the common kernel of the transport errors, and
  a low vertical rank, and the two ranks bound its price on a rectangle
  (`ABC_COST_UPPER_PRICE_CHEAP_RECTANGLE`; the estimate of [OAI2],
  Corollary 10.3).
- `ABC_COST_ACTIVATION` (`ABC/abc_cost_focus_result.ml`; Section 12.2):
  the activation inequality compares two evaluations of the cost of the
  ideal output, from below by the price of the matching tensor with the
  partial direct sum bonus (`ABC_COST_FOCUS_LOWER`) and from above by the
  actual output and the corrections of its errors, grouped so that "the
  loss for summation uses 2m terms, not m^2" (Cost/FocusResult.lean).
- `ABC_COST_DATA_SELECT_RESIDUE` (`ABC/abc_cost_final_select.ml`): one
  prime gives at once the decoding, the recovery of the price on the
  matching tensor and the size bound for the midpoint rule.

Copying. The bonus rests on the cost of copying a label that is available
at two sites a, b to a third site c: `ABC_COST_COPY_FILTER_BOUND`
(`ABC/abc_cost_switch.ml`; 'copy_filter_bound' of Cost/Switch.lean)
bounds it by (dist(a,c) + dist(b,c) - dist(a,b))/2 times the logarithm of
the number of labels, the increment of the half perimeter when c joins a
and b, where [OAI2], Lemma 10.2, has (|az| + |zb| - |ab|) log M, "a
weaker estimate with a direct construction by integral maps" than the
copying inequality of [Geom], Proposition 5.2, as [OAI2] says before the
lemma. The proof here adjoins two wires and a shared label indexed by a
set without arithmetic progressions of length three and lets the tensor
power grow; the Lean takes the set from Behrend's bound of Mathlib, the
proof here from `RH_TENSOR_RATE_TRIANGLE_BEHREND`
(`Tensor/rh_tensor_rate_triangle.ml`), a lemma of the foundation: of its
files on tensor rates, which the path of the Riemann hypothesis family
loads too. With the sharper bound the sites are placed more simply than
in the paper, which in its Section 11 "takes horizontal LM length 1/100,
bounds how far L is from AM using a detour-length inequality, and pays
twice this increment (the detour length itself). Here the sharpened
copying argument (see Copy) lets us use length 1" (Cost/Geometry.lean).
The bonus itself is the proposition `abc_cost_bonus`
(`ABC/abc_cost_bonus.ml`), an antecedent of `ABC_COST_ACTIVATION` that
`ABC/abc_cost_final_assembly.ml` discharges with `ABC_COST_SCENE_BONUS`
(from `ABC_COST_BONUS_INSERT`, `ABC/abc_cost_copy.ml`).

### 6.2 The price

In [OAI2]: Section 9.1 and 9.2. Theorem 9.1 (the adelic comparison theorem
for tensors, "parts (1)-(3)" of [ACH], Theorem A.1): for every totally
imaginary number field K there is a geometric tensor functional H over K
and, for every theta > 0, at each place v a probability distribution on
tensor functionals P_v over K_v such that H is invariant under nonzero
scalars, additive on tensor products and nonincreasing under tensor
restrictions, P_v is additive, has the value theta log |a|_v on a scalar
a and does not increase under restrictions of operator norm at most one,
and for every nonzero placed tensor X over K, (9.1),

    P_v(X) <= H(X) + theta log F_v(X),
    sum over v of n_v (E P_v(X) - H(X)) >= 0.

From it: Lemma 9.2 (height estimate; "Compare" [ACH], Lemma A.6): for a
finite set of places and numbers a_v with negative weighted sum, the
powers of X of large exponent m do not decompose at each of these places
into a tensor of norm at most exp(m a_v) and a tensor of value at most
m (H(X) - delta); and Proposition 9.3 (placewise choice), with the loss
(9.4), w log(3/(2^alpha - 1)).

In the Lean: HeightPrice/Spec.lean, "Two properties of one price". 'Menu'
is a "Variant of prices:menu, with the size assumptions in terms of given
entry bounds. Simplified (weaker) dependence of price toll on the saving
fraction; no need to assume the family of decompositions is finite."
'HasPrice': "Price input. Every number field is allowed." The theorem is
'exists_price' (HeightPrice/Close.lean): "Use the ERH construction
producing both PF comparison and archimedean obstruction over subfields
of" the complex numbers "containing i. Descend, then apply our menu
result."

Here:

    ABC_HEIGHT_PRICE_EXISTS_PRICE
     |- !k:A ring. number_field k ==> abc_height_price_has_price k

(`ABC/abc_height_price_close.ml`), where (`ABC/abc_height_price_spec.ml`;
`plane_price` is the type abbreviation of `Tensor/rh_price_defs.ml` for
(real^2)layout->(idx->A)->real option, the type of a price on the plane)

    abc_height_price_has_price (k:A ring) <=>
      ?H:plane_price.
        rh_cold_price k H /\ abc_height_price_menu k H /\
        rh_cold_price_product_formula_at k H k (\x. x)

A cold price (`rh_cold_price`) is the geometric tensor functional of the
papers in the form of the foundation: a function of a layout in the
plane and a tensor, with values in the reals and a bottom element. The
product formula at the identity (`rh_cold_price_product_formula_at`)
takes the place of the comparison (9.1): for a nonzero integral tensor,
every finite set of finite places and every t > 0 there are prices at
these places, samples at the temperature t that the cold price
dominates, such that the sum of their differences from the cold price,
weighted by the local degrees, plus t times the archimedean size of the
tensor is nonnegative. The foundation document says how these notions
stand to those of the papers.

How the proof uses the tensor geometry. `ABC_COST_PRICES` needs, for
every number field, a cold price with the product formula and the menu
bound of the placewise choice.
`ABC_HEIGHT_PRICE_EXISTS_PRICE` embeds the field into C, adjoins i,
takes the cold price of the ERH construction with the archimedean
obstruction (`RH_PRICE_HEIGHT_EXISTS_OF_HEIGHT_OBSTRUCTION`) and its
product formula (`RH_ENVELOPE_THERMALIZE`), and restricts it to the
field. The menu bound (`ABC_HEIGHT_PRICE_MENU`,
`ABC/abc_height_price_menu.ml`) comes from the archimedean obstruction by
expansion to powers; its toll is linear rather than logarithmic in the
reciprocal of the saving fraction (header of that file), where the loss
in [OAI2], (9.4), is w log(3/(2^alpha - 1)), logarithmic in 1/alpha (the
comparison is a remark of this file).

In more detail. The archimedean obstruction `rh_price_height_arch_only`
says of a cold price H that no nonzero integral tensor has all its
powers T^n equal to a tensor of size at most exp(-n) at the infinite
places plus a tensor that is cheaper than T^n by n. From it
`ABC_HEIGHT_PRICE_HEIGHT` (`ABC/abc_height_price_height.ml`; 'height' of
HeightPrice/Height.lean, a "Variant of prices:height for integral
tensors") derives the obstruction at all places: local correctors are
glued into one corrector for the finite places, by the Chinese remainder
theorem, and one for the infinite places, by weak approximation
(`ABC/abc_height_price_glue.ml`, with `TR_ARITH_PLACE_WEAK_APPROX` of the
foundation). The restriction of a price along an embedding of fields
(`rh_price_restrict`) keeps the archimedean obstruction
(`ABC_HEIGHT_PRICE_ARCH_RESTRICT`) and the product formula
(`ABC_HEIGHT_PRICE_PF_RESTRICT`, by `RH_PRICE_DESCENT_FROM_SUBFIELD` of
the foundation).

The field. [OAI2], Theorem 2.1(i), asks for a totally imaginary field,
and the rational construction takes Q(sqrt(-1)) (Section 2.2); Theorem
9.1 is for totally imaginary fields. The Lean (Obstruction.lean) allows
any number field and uses Q for Theorem A, and so does the proof here
(3.3). The field with i has not gone: the price is built over a number
field inside C that contains i (the hypothesis of
`RH_PRICE_HEIGHT_EXISTS_OF_HEIGHT_OBSTRUCTION`) and restricted to the
given field. The price of the algebraic numbers with the product formula
for all number fields at once (`RH_COLD_PRICE_EXISTS_PF`, the entry of
the proofs of the Riemann hypothesis family and of Beal's conjecture into
the foundation) is not used: its file is not loaded.

### 6.3 The comparison with the residue field

In [OAI2]: Proposition 9.4. For a fixed finite list of tensors over K and
p tending to infinity there are functions H_p on tensors over F_p with
H_p of the reduction equal to H up to o(1) on the list, with the rules
of H up to o(1), and equal up to o(1) to one local functional P_v on any
integral lift.

In the Lean: the comparison is one-sided (Cost/UpperDefs.lean). "Because
only upper bounds are required during the decoder calculation, we carry
'Cheap' certificates upstairs over the number field instead of a
numerical price downstairs. This means exact operation rules independent
of all sizes! Comparing lifts costs only at two steps: the rectangle
midpoint between two rank estimates, and recovering the final cold
price." And (Cost/UpperLift.lean): "Here we work before completion, use
globally integral lifts, and replace the o(1) comparison error by width
times log 2."

Here: an upper price over a field is a predicate "cheap at the cost c"
on placed tensors with exact rules for products, restrictions, sums and
wires (`abc_cost_upper_price`); `abc_cost_upper_price_has_mid` is the
approximate midpoint rule, `abc_cost_upper_price_recovers` ties an upper
price over a residue field to a cold price of the number field on one
tensor fixed in advance, and `abc_cost_recovery` says that such upper
prices exist at all large primes (`ABC/abc_cost_upper_defs.ml`).
`ABC_COST_RECOVERY_OF_PRODUCT_FORMULA_AT`
(`ABC/abc_cost_upper_recovery.ml`; 'recovery_of_productFormulaAt' of
Cost/UpperRecovery.lean) derives it from the product formula at the
identity: at a high temperature the product formula selects, at all but
finitely many finite places, a sample whose value on the fixed tensor is
within 1 of the cold price, and a residue tensor is cheap at the cost c
if some integral lift has sample price at most c
(`ABC/abc_cost_upper_lift.ml`). `ABC_COST_PRICES` is
`ABC_HEIGHT_PRICE_EXISTS_PRICE` with this theorem.

## 7. What the proof takes from the foundation

The foundation is the calculus of tensors and prices of the directory
`Tensor/` (in the Lean: the directories Transcendence and
ExtendedRiemannHypothesis/Price beside the directory ABC; 220 and 45 of
their modules are in the import cone of Main.lean). Its files are the
files `tr_*.ml` and `lib_*.ml` that one of the three paths of the Riemann
hypothesis family, of abc and of Beal's conjecture loads, and the files
`rh_*.ml` and `oai_*.ml` that at least two of them load. The load of
`ABC/abc_conjecture.ml` brings 270 of its 284 files: 200 of the 207 files
`Tensor/tr_*.ml`, 65 of the 68 files `Tensor/rh_*.ml` (46 on prices, 19
on tensor rates), the 2 files `Tensor/oai_*.ml` and 3 of the 7 files
`Tensor/lib_*.ml`. The path of the Riemann hypothesis family loads 252 of
the 270 and that of Beal's conjecture 237; 13, all of them files
`Tensor/tr_*.ml`, are loaded by neither of the two, only by this path and
by the path of H10 through it. The three files `ABC/oai_*.ml` are loaded
with this proof alone: they are not of the foundation and count with this
proof (section 12 names them). The three theorems depend on 233 of the
270 files.

What the files of this proof cite of them is small, 413 definitions and
theorems in 49 files (counted by names: section 12):

- The vocabulary: the type `idx` of codes for finite index sets, with its
  pairs, functions and powers (`ixpair`, `ixfun`, `ixpow`;
  `Tensor/tr_basic.ml`); layouts of tensors with their products, powers,
  wires and restrictions (`tr_tensor_layout_fmt`,
  `tr_tensor_layout_prod`, `tr_tensor_layout_pow`, `tr_tensor_wire`;
  `Tensor/tr_tensor_layout.ml`,
  `Tensor/tr_tensor_layout_restrictions.ml`) and the flat width
  (`tr_tensor_flat_width`); prices with a bottom element
  (`rh_cold_price`, `rh_plane_price`, `rh_flex_price`, `rh_bot_le`;
  `Tensor/rh_price_defs.ml`) and their rules for powers, sums, wires and
  restrictions (`Tensor/rh_price_basic.ml`, `Tensor/rh_price_sum.ml`);
  the product formula as a property of a cold price
  (`rh_cold_price_product_formula_at`, `rh_cold_price_sample`;
  `Tensor/rh_price_product_formula.ml`); the places of a number field
  with their absolute values and weights (`tr_arith_place`,
  `tr_arith_place_abv`, `tr_arith_fin_place`, `tr_arith_place_weight`;
  `Tensor/tr_arith_place_defs.ml`) and the functions on the places with
  their mean (`tr_arith_gauge_arch`, `tr_arith_gauge_light`,
  `tr_arith_gauge_mean`; `Tensor/tr_arith_gauge_defs.ml`,
  `Tensor/tr_arith_gauge_basic.ml`); multivariate polynomials with their
  coefficients, Hasse derivatives and norms
  (`Tensor/tr_shared_mv_polynomial_*.ml`), ranks of Kronecker products
  and approximation of matrices (`Tensor/tr_shared_kronecker_rank.ml`,
  `Tensor/tr_matrix_approx_*.ml`), and the logarithm `lib_rlog`.
- Two deep theorems, each cited once, in
  `ABC/abc_height_price_close.ml` (6.2):

      RH_PRICE_HEIGHT_EXISTS_OF_HEIGHT_OBSTRUCTION
       |- !Kc:complex->bool.
            number_field (subfield_generated complex_ring Kc) /\
            ii IN ring_carrier (subfield_generated complex_ring Kc)
            ==> ?H:(real^2)layout->(idx->complex)->real option.
                  rh_cold_price (subfield_generated complex_ring Kc) H /\
                  rh_price_height_arch_only
                    (subfield_generated complex_ring Kc) H /\
                  rh_cold_price_tp_upper
                    (subfield_generated complex_ring Kc) H

      RH_ENVELOPE_THERMALIZE
       |- !(Kc:complex->bool)
           (H:(real^2)layout->(idx->complex)->real option).
            number_field (subfield_generated complex_ring Kc) /\
            rh_cold_price (subfield_generated complex_ring Kc) H /\
            rh_cold_price_height (subfield_generated complex_ring Kc) H /\
            rh_cold_price_tp_upper (subfield_generated complex_ring Kc) H
            ==> rh_cold_price_product_formula_at
                  (subfield_generated complex_ring Kc) H
                  (subfield_generated complex_ring Kc) (\x. x)

  (`Tensor/rh_price_tensor_height.ml`,
  `Tensor/rh_price_envelope_close.ml`). The first: over a number field
  inside C that contains i there is a cold price with the archimedean
  obstruction of 6.2 and with the upper bound by wire networks
  (`rh_cold_price_tp_upper`). The second, the thermalization: a cold
  price with that upper bound and the height property, which the
  archimedean obstruction implies (`RH_PRICE_HEIGHT_ARCH_ONLY_HEIGHT`),
  has the product formula over its own field. In the Lean they are
  'exists_of_heightObstruction'
  (ExtendedRiemannHypothesis/Price/HeightProfile.lean), applied to
  'heightObstruction'
  (ExtendedRiemannHypothesis/Price/TensorHeight.lean), and 'thermalize'
  (ExtendedRiemannHypothesis/Price/Envelope/Close.lean). Of the 233 files
  of the foundation on which the three theorems depend, 176 are behind
  the first and 54 behind the second; 203 are behind one of the two. This
  is the proof of the product formula for tensors up to the
  thermalization: the foundation document describes it.
- Theorems of middle depth: the joint convexity of a price in the
  positions (`RH_PRICE_CONVEX_ON_REAL`,
  `Tensor/rh_price_joint_convex.ml`), the amplification and stability
  lemmas of the height obstruction that the menu bound uses
  (`RH_PRICE_HEIGHT_VAL_HIGH`, `RH_PRICE_HEIGHT_OBSTRUCTION_STABILITY`),
  the descent of the product formula to a subfield
  (`RH_PRICE_DESCENT_FROM_SUBFIELD`) and the rules for the prices of sums
  and wires (`RH_PRICE_VAL_ADD_LE`, `RH_PRICE_VAL_SUM_LE`,
  `RH_PRICE_VAL_WIRE`).

Not taken: the cold price of the algebraic numbers with the product
formula for every number field (`RH_COLD_PRICE_EXISTS_PF`,
`Tensor/rh_price_global.ml`, a file of the foundation that the paths of
the Riemann hypothesis family and of Beal's conjecture load) and its
reduction to residue fields
(`RH_COLD_PRICE_PRODUCT_FORMULA_AT_EXISTS_REDUCTION`,
`RH/rh_price_residue.ml`, a file of the path of the Riemann hypothesis
family alone); these two files are not loaded, and the comparison with
the residue field is the one of 6.3. Of the 19 files on tensor rates that
are loaded the proof uses one theorem of one file,
`Tensor/rh_tensor_rate_triangle.ml`: that of 6.1.

## 8. The effective form

The proof of this file is the direct one, and it is ineffective (3.2).
The effective form of the theorem is in the sources and not in this
repository. This section says what it is.

[OAI2], Theorem A: for real eps > 0 and N = 1 + ceil(1/eps), all coprime
positive integers with a + b = c satisfy (1.1),

    c <= max(tow_6(10^15 N), rad(abc)^(1+eps)),

where tow_0(t) = t and tow_(j+1)(t) = 2^(tow_j(t)); and for rational eps
the least constant K_eps is computable. [OAI2], Section 13.2, proves
Theorem A in two steps: a computable multiplier from the effective
truncated Vojta inequality ([VOJ], Theorem A), and the threshold of (1.1)
from the one-target argument of [VOJ], Appendix A, Theorem A.1, whose two
probes at a prescribed target replace the list of triples; the least
multiplier comes from a finite search ("The least multiplier" there).

The Lean: Effective/Main.lean. "Nonvanishing on the line and the
one-target obstruction give a strict radical bound at each sufficiently
large height. This provides a stopping point for the search for the best
multiplier." Its theorems are 'log_radical_bound', 'effective_abc',
'explicit_abc_bound', 'strict_cutoff', 'optimal_multiplier',
'primrec_maximizers', 'primrec_optimum' and 'computable_optimal_search'.
The closure of that file has no Vojta module: the one-target argument
gives the logarithmic radical bound above an explicit height, hence the
cutoff (not that of (1.1)) and the finite search below it. The file names
its source as "Theorem A of OpenAI, Effective abc and exceptional
hypersurfaces for higher sums"; the copy of the repository has no
preprint of this title. Its import cone has 569 modules. Of these 78 are
not in the cone of Main.lean: 65 of the directory Effective and 4 of
OAI/RingTheory/LogValuation (8,325 lines) and 9 of Transcendence, 8 of
them a tactic. And 16 modules of the cone of Main.lean are not in it, the
zero estimate, the target lemma and the assembly of the finite list among
them: with one target they are not needed.

Here: nothing of it. No file of this repository ports a module of the
Lean directory Effective, and no theorem gives a value for the constant C
of `ABC_ABC_VARIANTS_LT_CONSTANT_MUL` (section 11).

## 9. Hilbert's tenth problem

The proof of Hilbert's tenth problem over Q
(`H10/hilbert_tenth_over_q.ml`; doc/ROUTE_H10.md) uses the theorem of
this file through a height bound. `H10_HEIGHT_BOUND` (`H10/squaring.ml`)
says that some C has the property `h10_height_bound` (`H10/inputs.ml`):
max(|x|,|y|) <= C |D| for coprime integers x, y and every nonzero integer
D that is divisible by the primes not dividing 14 which occur to an odd
power in the nonzero number (x^2 - y^2)(x^2 - 9 y^2)(x^2 - 25 y^2). It is
`ABC_ODD_CONTACT_SEXTIC_DIVIDES` (`ABC/abc_app_odd_radical.ml`), a
theorem without an antecedent: the conjecture enters as the theorem
`ABC_RATIONAL_REDUCTION`, which `ABC/abc_app_lib.ml` cites. Between the
conjecture and the bound are the radical bound for the values of a binary
form without repeated factor (`ABC_APP_LANGEVIN_FORM`,
`ABC/abc_app_langevin.ml`, with Belyi's theorem for polynomials in
`ABC/abc_app_belyi.ml`) and the step from the radical to the primes of
odd exponent; doc/ROUTE_H10.md, section 3, point 4, says where these
stand in the literature of that problem. The load of
`H10/hilbert_tenth_over_q.ml` contains all 655 files of the load of
`ABC/abc_conjecture.ml` and the six files `ABC/abc_app_*.ml`.

These six files are not ports of Lean modules: they derive the classical
consequences of the conjecture that the height bound needs, and their
theorems have no antecedent. No other consequence of the conjecture is
derived in the files of `ABC/`; seventeen classical ones are derived in
`Extras/` (`Extras/abc_consequences.ml`), and with the radical bound of
these files Roth's theorem and Mordell's conjecture for hyperelliptic
curves (`Extras/abc_consequences_belyi.ml`), and Szpiro's conjecture
(`Extras/abc_app_szpiro.ml`; section 11).

## 10. What the proof rests on, and what it does not use

The load. `ABC/abc_conjecture.ml` loads 655 files beyond the core of HOL
Light: 242 files of this proof (239 with the prefix abc_ and the three
files `ABC/oai_*.ml`: section 12), 270 files of the foundation (section
7) and 143 library files, 15 of this repository and 128 of HOL Light
(`doc/LAYOUT.md` has the directories).

Theorems and definitions of the libraries that the files of this proof
cite (894 names in 47 files, 689 of them in the directory Library and 62
in the directory Algebra):

- rings, polynomial rings in any set of variables and their evaluation
  (`Library/ringtheory.ml`), fields (`Library/fieldtheory.ml`), groups
  (`Library/grouptheory.ml`) and modules (`Algebra/modules.ml`);
- matrices over a ring and their determinants (`Library/rmatrix.ml`,
  `Library/ring_det.ml`); Taylor shifts of polynomials
  (`Library/poly_root_count.ml`), binomial coefficients
  (`Library/binomial.ml`);
- the Witt polynomials and the Witt ring (`FLT/wittvectors.ml`,
  `FLT/wittring.ml`; 4.1);
- finite extensions of every degree of a finite field
  (`FINITE_FIELD_EXTENSION_EXISTS`, `Library/finite_fields.ml`), for the
  field with 2^b elements of the sign matrices of section 5;
- number fields and their integers (`number_field`,
  `ring_of_integers`; `ANT/numfield.ml`), the infinite places
  (`ANT/infinite_places.ml`) and the complex embeddings
  (`COMPLEX_EMBEDDINGS_NONEMPTY`, `ANT/complex_embeddings.ml`), from
  which the model of a number field inside the complex numbers is made
  (`ABC_HEIGHT_PRICE_COMPLEX_MODEL_LEMMA`); the places, the product
  formula and the weak approximation come through the foundation;
- the real powers, exponential and logarithm
  (`Multivariate/transcendentals.ml`) and the Euclidean plane.

Not used:

- No L-function enters the argument. The prelude brings the files of the
  zeta function and of Dirichlet L-functions (`Multivariate/zeta.ml`,
  `Multivariate/zeta_functional_equation.ml`, `100/pnt.ml`,
  `100/dirichlet.ml`, `Sieve/lfun.ml`, `Sieve/zeta_window.ml`), and the
  three theorems depend on no theorem of them.
- Nothing of Vojta's conjecture: the effective inequality of [VOJ] on
  which [OAI2] rests its Theorem A is not needed for the direct proof.
- No theorem on modular forms, automorphic forms or Galois
  representations: the seven files of `FLT/` that are loaded are on Witt
  vectors, an algebraic closure of Q, completions of fields and local
  fields, and no file of `Modular/` is loaded.
- The other proofs of the repository: no file of `RH/`, `Beal/` or `H10/`
  is loaded, and of the files `Tensor/rh_*.ml` of the foundation only
  those on prices and tensor rates.
- The cold price of the algebraic numbers, of the foundation, and its
  reduction to residue fields (section 7).

## 11. What is not proved

- The effective form: [OAI2], Theorem A, with the bound (1.1) and the
  computable least constant, and the Lean's bound with its cutoff
  (section 8). So the constant of `ABC_ABC_VARIANTS_LT_CONSTANT_MUL` has
  no value: the proof is ineffective.
- Of [OAI2]: Theorem B (moving binary forms, abc over every fixed number
  field), Theorem C (uniform heights on marked curves) and Theorem D (the
  count of exceptional ranges).
- Of [VOJ], and of the modules of [L] that accompany it: nothing.
- Consequences of the conjecture other than the height bound of section
  9 with what it needs (Belyi's theorem for polynomials, the radical
  bound for the values of a binary form) and those of
  `Extras/abc_consequences.ml`, `Extras/abc_consequences_belyi.ml` and
  `Extras/abc_app_szpiro.ml`, which are outside this proof and, like it,
  give no bounds (README.md has their statements).
- The finite obstruction in the generality of [OAI2], Theorem 2.1, and
  Proposition 8.2 as [OAI2] states it: the variants of 3.3 and of
  section 5, of which the Lean says that it does not claim to have
  derived the proposition "in full generality" from its variant.
- [ACH], Theorem A.1, and [OAI2], Theorem 9.1, as such (probability
  distributions of local functionals at all places): what the proof uses
  of them is the price input of 6.2.
- Of the Lean: the results of its guide beyond the three statements of
  section 1: the explicit and computable forms (8.1), abc over number
  fields and the higher-dimensional forms.
- A relation between the intermediate statements and those of the Lean.
  They were translated by hand; no theorem says that a constant of this
  repository is the notion of the Lean, and the final statements do not
  depend on it: beside natural numbers, real numbers and the constants of
  HOL Light for primes, coprimality, finiteness and real powers they
  contain only `abc_radical` and, in the third theorem, `abc_quality`
  with `lib_rlog`.

## 12. Sizes and counts

The lines of the files, the top-level phrases of the load, its seconds
and its memory are made by each build of the repository and are not
stated here: `README.md` has the table of the loads,
`doc/timing_sessions.tsv` each load, `doc/timing.tsv` the seconds of
every file in each load, and `doc/LAYOUT.md` the files and lines of the
directories and of the groups of files of `ABC/`.

The files of the load, by part (by the loading lines; the core of HOL
Light, which is loaded before, is not counted):

    part                                     files
    this proof: files with the prefix abc_     239
    this proof: the three ABC/oai_*.ml           3
    the foundation (section 7)                 270
    library files                              143
    the load                                   655

The three files `ABC/oai_*.ml` are loaded with this proof alone and are
not of the foundation: Jacobi's formula for the derivative of a
determinant (`ABC/oai_linear_algebra_determinant_jacobi.ml`, loaded for
the zero estimate of 4.2), the group of upper unitriangular matrices
(`ABC/oai_linear_algebra_unitriangular_basic.ml`, for the decoder of
section 5) and additive polynomials
(`ABC/oai_ring_theory_additive_polynomial.ml`, for the polarization of
section 5). They port the three modules of the Lean cone that are outside
its directories ABC, Transcendence and ExtendedRiemannHypothesis (754
lines).

The 239 files by group, with the lines of the modules of the Lean
directory of the same name in the import cone of Main.lean:

    group        files  Lean lines  where
    witt            19       3,152  4.1
    count            8       1,241  4.2
    vanishing        6         873  4.2
    zero             7         936  4.2
    rational        31       2,776  4.3
    residual         6         446  4.3
    split            7         705  4.3
    polar           28       3,264  5
    decoder         28       2,943  5
    transport       24       3,215  5
    assembly        10         982  5
    height_price     7         713  6.2
    cost            46       5,045  6
    others          12         687  1, 3

The Lean modules are as many as the files in every group (the top file is
the port of Main.lean). The 239 files bind 2,855 names that begin with
ABC_ and define 9 types. By the count that is described below, the three
theorems depend on 552 of the 655 files of the load: 230 of the 242 files
of this proof (the 12 others bind no name and hold notes on statements),
233 of the 270 files of the foundation and 89 of the 143 library files.

The directory ABC of [L] has 333 files with 36,242 lines, 65 of them
below Effective. The import cone of Main.lean has 507 modules with
104,499 lines: 239 of that directory (26,978 lines), 220 of Transcendence
(116 of them of its directory Tensor), 45 of
ExtendedRiemannHypothesis/Price and the 3 others. Of the 507, 488 have a
file of their name here, and Main.lean has the top file; the 18 others,
modules of Transcendence on gauges, on the geometry of numbers, on the
approximation of matrices and on a few single subjects, have none: no
theorem of a top file needs anything of them. The load of
`ABC/abc_conjecture.ml` has 487 of the 488 files, and 26 files of `ABC/`
and `Tensor/` that have no module in the cone: the top file, the 19 files
on tensor rates, the prelude and two library files of the foundation, two
files of the spectral books and one on the height obstruction.

"Depends on" in sections 7 and 10 is a syntactic notion, counted by a
script in the files of the repository: a top-level phrase depends on the
latest earlier phrase that binds a name that it mentions, and on the
phrase that defines a constant or type that it mentions; a theorem
depends on what is reached so from the phrase that binds it, and on a
file if a definition or theorem of the file is reached (the ERH document,
section 10, has the notion at more length). It can count too much: a
local name of a proof is taken for an earlier binding of the same name
(so the three theorems seem to depend on one phrase of
`100/dirichlet.ml`, which binds the name lemma). A file cites a name of
another file if the name stands in its code, comments apart; these are
the counts of names in sections 7 and 10. The statements that a named
theorem is cited in a named file were checked in the text of the file.

## 13. Sources

All are in the repository github.com/openai/math; the copy used for this
file was downloaded on 15 December 2026.

- [OAI2] OpenAI, The abc conjecture, OpenAI Math Release preprint, 11
  December 2026 (the key is that of doc/ROUTE_H10.md). Read for this file:
  Sections 1, 2, 4.1 to 4.3, 8.1, 9 and 13; of Sections 3, 5 to 8 and 10
  to 12 the statements of the results that this file cites and the
  passages quoted.
- [VOJ] OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math
  Release preprint, 11 December 2026. Read: the statement of
  Theorem A.1; its Theorem A is cited as [OAI2] cites it.
- [ACH] OpenAI, Adelic comparison for tensors and Hodge filtrations,
  OpenAI Math Release preprint, edition of 11 December 2026. Not read for
  this file: its Theorem A.1 and Lemma A.6 are cited as [OAI2] cites
  them.
- [Geom] OpenAI, Euclidean geometry in the asymptotic spectrum of
  tensors, OpenAI Math Release preprint, 24 November 2026. Not read for
  this file: its Proposition 5.2 is cited as [OAI2] cites it.
- [L] OpenAI, the Lean library lean/OAI of the repository, with its
  guide lean/docs/383.md, which names [OAI2], [VOJ] and a third paper as
  the papers that this part of the library accompanies. Read: the files
  named in this document, for the declarations and the passages cited;
  nothing of it was compiled or run.

Cited from the reference list of [OAI2], not read for this file: the
works of Masser [29] and Oesterle [33] on the conjecture, of Mason [28]
and Stothers [49], of Elkies [13], of Mochizuki [31] and of Scholze and
Stix [41]; Alon, Babai and Itai [1], for the construction of the sign
matrices of section 5; and the announcement by Alpoge [2] of proofs of
abc over number fields, of which [OAI2], Section 1.5, says that its Lean
files "state the results without proofs".

The record of the port: what this document says of the port beyond the
files themselves (proofs that take another route than the Lean's,
thresholds that were raised, that no statement of the port turned out
false) goes back to a description of the proofs of RH, ERH and abc
together that was written at the port. It is not in this repository;
every such statement is marked ("by the record of the port").
