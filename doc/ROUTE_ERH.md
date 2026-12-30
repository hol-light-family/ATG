ERH: the route of the proof of the extended Riemann hypothesis and of the
forms of GRH, compared with the preprint and with the Lean proof
==========================================================================

This file follows the HOL Light proofs of the extended Riemann hypothesis
for the Dedekind zeta functions of all number fields (ERH) and of the forms
of the generalized Riemann hypothesis (GRH) that are derived from it here,
from the final statements down to their inputs. It says, step by step,
where the formal proof follows OpenAI's preprint, where it follows OpenAI's
Lean proof, of which it is a port, and where it leaves them. What each file
holds is said in its header; here theorems are named where a reader may
want to find a step.

It is one of four documents. The RH document (`doc/ROUTE_RH.md`) follows
the proof of the Riemann hypothesis itself (`RH_MAIN_RIEMANN_HYPOTHESIS` of
`RH/riemann_hypothesis.ml`, the case K = Q), in three parts: from a zero to
a persistent excess of primes, the arithmetic bound, and the geometric
lower bound. The foundation document (`doc/ROUTE_TENSOR.md`) describes
arithmetic tensor geometry, the calculus of tensors and prices on which
these proofs stand. The abc document (`doc/ROUTE_ABC.md`) follows the proof
of the abc conjecture. `doc/ROUTES.md` is an overview of the four and of
the documents of two more proofs. This document, `doc/ROUTE_ERH.md`, does
not repeat the others. It says what the proof of ERH changes against that
of RH (section 3), how the first part of the argument is done for a number
field (section 4), what classical number theory that part rests on and
where it is in the repository (section 5), what becomes of the two bounds
(section 6), and how each form of GRH follows (section 7).

Names. Names in backquotes are names of this repository or of HOL Light
(theorems, constants, files); a name that ends in an underscore is a prefix
of names. Names in single quotes are declarations of the Lean proof. [ERH]
is the preprint, cited in its own numbering. [L] is the Lean library; its
files are cited by their paths below
lean/OAI/NumberTheory/ExtendedRiemannHypothesis (so Primes/Theorem.lean)
or, when the path begins with Transcendence, below lean/OAI/NumberTheory
(one file, in 1.3, by its path below lean/). The other keys are those of
the reference list of [ERH]; section 11 has them. A remark that is neither
a statement of a source nor of the repository is marked ("a remark of this
document").

The port. The proof was ported from [L] under the rule of one HOL Light
file for one Lean module, named by the module path. "The proof follows [L]"
below means: the file of that name proves the theorems of the Lean module,
in the encodings that its header records. For the theorems that this
document names this was checked against the Lean declarations that it names
beside them; below them it is the rule of the port. The classical number
theory of section 5 is the exception: it was not ported from [L], and
section 5 says what stands in its place. The repository has of each file
what the theorems that `check.ml` prints need: a definition or theorem on
which none of them depends was taken out (`doc/LAYOUT.md`, section 5, has
the rule and its exceptions), so that a file may hold less than its Lean
module.

The numbers of this file on files and on what a theorem "uses" are counted
in the files of the repository: the loads from the loading lines, the uses
from the names that the phrases of the files mention. Section 10 says what
they are and what the count does and does not see.

## 1. What is proved

### 1.1 The extended Riemann hypothesis

`RH/extended_riemann_hypothesis.ml` proves, with no hypothesis:

    ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE
     |- !k:A ring.
            number_field k
            ==> ?g. g holomorphic_on (:complex) /\
                    ~(g(Cx(&1)) = Cx(&0)) /\
                    (!s. &1 < Re s
                         ==> g s = (s - Cx(&1)) * dedekind_zeta k s) /\
                    (!s. &0 < Re s /\ Re s < &1 /\ g s = Cx(&0)
                         ==> Re s = &1 / &2)

    ERH_MAIN_CRITICAL_LINE
     |- erh_critical_line

    ERH_MAIN_RIEMANN_HYPOTHESIS
     |- rh_riemann_hypothesis

where (`RH/erh_rational.ml`, `RH/rh_rational.ml`)

    erh_critical_line <=>
        !K:complex->bool.
            number_field (subfield_generated complex_ring K)
            ==> ?g:complex->complex.
                    g holomorphic_on (:complex) /\
                    ~(g(Cx(&1)) = Cx(&0)) /\
                    (!s. &1 < Re s
                         ==> g s = (s - Cx(&1)) *
                                   dedekind_zeta
                                     (subfield_generated complex_ring K) s) /\
                    (!s. &0 < Re s /\ Re s < &1 /\ g s = Cx(&0)
                         ==> Re s = &1 / &2)

    rh_riemann_hypothesis <=>
        !s. riemann_zeta s = Cx(&0) /\ &0 < Re s /\ Re s < &1
            ==> Re s = &1 / &2

The first theorem is ERH for a number field `k:A ring` on any type A: the
function (s - 1) zeta_k(s) has an entire continuation g, with g(1) not 0,
whose zeros in the strip 0 < Re s < 1 lie on the line Re s = 1/2. The
second is the same statement for the number fields inside the complex
numbers, the fields `subfield_generated complex_ring K`; the argument
proves this form, and the first follows from it (section 3.2). The third is
the Riemann hypothesis once more, as the case K = Q of the second.
`RH/extended_riemann_hypothesis.ml` does not load
`RH/riemann_hypothesis.ml`, whose first theorem
`RH_MAIN_RIEMANN_HYPOTHESIS` has the same statement: the repository has two
proofs of the Riemann hypothesis, and section 8.4 says in what their
classical inputs differ.

The definitions behind these statements:

- `dedekind_zeta k s` (`ANT/dedekind_zeta.ml`) is the Dirichlet series
  `infsum (from 1)` of the numbers of nonzero ideals of the ring of integers
  of norm m, divided by m^s. Off Re s > 1 it is whatever `infsum` gives, so
  the statement asserts the existence of the continuation g of
  (s - 1) zeta_k(s); the proof constructs it. `number_field k` means
  characteristic 0 and finite degree over the prime field (`ANT/numfield.ml`),
  for a field `k:A ring` on any type A.
- `riemann_zeta s = hurwitz_zeta (Cx(&1)) s` (`Multivariate/zeta.ml`), and
  `hurwitz_zeta a s` is `inv(s - Cx(&1))` plus the limit of the
  Euler-Maclaurin approximations: the Riemann zeta function on the whole
  plane, a total function. Since `inv(Cx(&0)) = Cx(&0)` in HOL its value at
  the pole is the constant term of the Laurent series, Euler's constant
  (`RIEMANN_ZETA_1`), which is not 0 (`ZETA_NONZERO` of `100/pnt.ml` holds
  on all of Re s >= 1).

### 1.2 The forms of GRH

Six files, each of which loads `RH/extended_riemann_hypothesis.ml`, derive
consequences. The first is GRH for Dirichlet L-functions
(`RH/grh_main.ml`):

    ERH_GRH_DIRICHLET_L_CRITICAL_LINE
     |- !q c s. dirichlet_character q c /\ ~(q = 0) /\
                dirichlet_lfunction q c s = Cx(&0) /\ &0 < Re s /\ Re s < &1
                ==> Re s = &1 / &2

- `dirichlet_character q c` (`100/dirichlet.ml`): c is periodic mod q,
  c(n) = 0 exactly when n is not coprime to q, and c is completely
  multiplicative. `dirichlet_lfunction q c` (`Multivariate/zeta.ml`) is
  defined on the whole plane through the Hurwitz zeta function. The
  hypothesis `~(q = 0)` is needed: `dirichlet_lfunction 0 c` is
  identically 0, both sums of its definition being over the empty range
  (header of `RH/grh_main.ml`).

The others, with their statements and proofs in section 7:

    file                         theorems
    RH/grh_main.ml          ERH_GRH_DIRICHLET_L_CRITICAL_LINE,
                                 ERH_GRH_PRIMITIVE_L_CRITICAL_LINE,
                                 ERH_GRH_RIEMANN_HYPOTHESIS,
                                 ERH_GRH_RIEMANN_ZETA_ZEROS,
                                 ERH_GRH_DEDEKIND_ZETA_CRITICAL_LINE_ALL
    RH/grh_lfun.ml          ERH_GRH_DIRICHLET_L_NONZERO,
                                 ERH_GRH_DIRICHLET_SERIES_NONZERO,
                                 ERH_GRH_DIRICHLET_SERIES_CRITICAL_LINE,
                                 ERH_GRH_PRIMITIVE_L_ZEROS,
                                 ERH_GRH_DIRICHLET_L_ZEROS
    RH/grh_strong_erh.ml    ERH_GRH_DEDEKIND_ZETA_ZEROS
    RH/grh_sharp_zero.ml    ERH_GRH_DEDEKIND_ZETA_TRIVIAL_ZEROS
    RH/grh_hecke_rat.ml     ERH_GRH_HECKE_RAT
    RH/grh_abelian.ml       ERH_GRH_HECKE_ABELIAN,
                                 ERH_GRH_ARTIN_ABELIAN

In words: all zeros of the Riemann zeta function other than -2, -4, ...
and all zeros of the L-functions of primitive characters other than the
trivial ones are on the line; every zero of every entire continuation of
(s - 1) zeta_k(s) is on the line or is a nonpositive integer, and which
nonpositive integers are zeros is determined; the strip zeros of the
L-functions of the finite-order Hecke characters of Q, of the Hecke
characters that belong to characters of abelian extensions of number
fields, and of the abelian Artin L-functions are on the line.

### 1.3 Comparison with the sources

- ERH. `ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE` is the Lean
  'dedekindZeta_criticalLine' (Main.lean) up to the encodings, and it is
  [ERH], Theorem 1.1. The Lean theorem is stated for the fields of the
  lowest universe (K : Type); the form of Formal Conjectures,
  'extended_riemann_hypothesis' (FormalConjectures.lean), is for the
  fields of every universe and quantifies over every function that is
  holomorphic off 1 and agrees with the Dirichlet series on Re s > 1. The
  HOL analogue of the second quantifier is
  `ERH_GRH_DEDEKIND_ZETA_CRITICAL_LINE_ALL` (every entire continuation of
  (s - 1) zeta_k(s)); a type variable of HOL Light ranges over all types,
  so there is no analogue of the first.
- RH. `rh_riemann_hypothesis` is the case K = Q of [ERH], Theorem 1.1. The
  Lean 'riemannHypothesis' (Main.lean) is Mathlib's 'RiemannHypothesis',
  for all zeros other than s = -2(n + 1) and s = 1 (the definition is
  quoted in ComparatorChallenges/ExtendedRiemannHypothesis.lean of the
  same repository, below lean/). The HOL has that form too,
  `ERH_GRH_RIEMANN_HYPOTHESIS` (and, with the same statement and derived
  from the theorem for the strip, `RH_MAIN_RIEMANN_ZETA_ZEROS` of
  `RH/riemann_hypothesis.ml`), and `ERH_GRH_RIEMANN_ZETA_ZEROS` (zeros
  other than -2, -4, ...; no exception at s = 1 is needed, since the
  value of `riemann_zeta` there is not 0).
- GRH. `ERH_GRH_DIRICHLET_L_CRITICAL_LINE` covers every character modulo q,
  primitive or not, in the open strip. The Lean
  'generalized_riemann_hypothesis' (FormalConjectures.lean) is stated for
  primitive characters and all zeros other than the trivial ones, like
  `ERH_GRH_PRIMITIVE_L_ZEROS`. [ERH], Corollary 1.2, asserts more: in the
  open strip all zeros of finite-order Hecke L-functions and all zeros and
  poles of Artin L-functions over any number field are on the line. The
  Lean proves that in full ('exists_heckeLFunction' and
  'exists_artinLFunction' of Main.lean); this repository proves it for Q
  and for abelian extensions (`ERH_GRH_HECKE_RAT`, `ERH_GRH_HECKE_ABELIAN`,
  `ERH_GRH_ARTIN_ABELIAN`), and section 9 says what is missing.

### 1.4 Hypotheses and axioms

The load of `RH/riemann_hypothesis.ml`, of
`RH/extended_riemann_hypothesis.ml` and of each of the six files of 1.2
ends with the three axioms of HOL Light, and the theorems of this section
have no hypotheses: `RH/check.ml` loads the eight files one after the other
and prints every theorem that the files themselves prove, each with the
number of its hypotheses, and then the axioms.

## 2. The proof in one page

    ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE  RH/extended_riemann_hypothesis.ml
     +-- ERH_CRITICAL_LINE_TRANSFER   from the fields inside C to all
     |     fields (RH/erh_transfer.ml)                              [3.2]
     +-- ERH_CRITICAL_LINE_OF_COMPARISON  |- erh_critical_line       [3.1]
          |  by contradiction, as the Lean critical_line_of_comparison
          +-- ERH_PRIMES_PRIME_TARGET   a zero off the line => a Galois
          |    |  field with frequent prime excess             [section 4]
          |    +-- ERH_HECKE_EXISTS_CONTINUATION,
          |    |   ERH_HECKE_CONTINUATION_REFLECTS   zeta_k continues, and
          |    |     its strip zeros are symmetric                   [5.3]
          |    +-- ERH_PRIMES_FROB_ANALYTIC   the Frobenius prime series
          |    |    |  continue to Re s > 1/2                        [4.3]
          |    |    +-- ERH_PRIMES_FROB_EXPANSION   expansion in Hecke
          |    |    |    |  characters of a cyclic subextension
          |    |    |    +-- ERH_HECKE_ARTIN_MATCH   class field theory,
          |    |    |          for finite abelian extensions         [5.4]
          |    |    +-- ERH_HECKE_HAS_RESIDUES, ERH_HECKE_RESIDUE    [5.3]
          |    |         +-- ERH_HECKE_L_EXISTS, ERH_HECKE_L_ORDER_ONE,
          |    |             ERH_HECKE_L_NONVANISHING
          |    |              +-- Tate's thesis: files of FLT/
          |    |                  and the files RH/erh_tate_*.ml
          |    +-- ERH_PRIMES_CHEBOTAREV   by a Tauberian theorem    [5.5]
          |    +-- ERH_PRIMES_GAUSSIAN_EXPLICIT, ERH_PRIMES_SELECTS,
          |        RH_PRIMES_ROUND_STATEMENT   as for Q, for a family
          +-- ERH_HAS_DIGIT_PRIMES   principal primes of degree one
          |    +-- ERH_HECKE_PRINCIPAL_PRIMES                        [5.6]
          +-- ERH_ARITHMETIC_BOUND   under excess, the gain per lane
          |    |  is bounded                                   [section 6]
          |    +-- RH_COLD_PRICE_EXISTS_PF   the price with the product
          |    |     formula (the foundation document)
          |    +-- RH_COLD_PRICE_PRODUCT_FORMULA_AT_EXISTS_REDUCTION   its
          |    |     reduction at the digit prime (the RH document)
          |    +-- ERH_ACTIVATION_LOW_SENSORS_LAW, ERH_ACTIVATION_HIGH_LAW,
          |        ERH_ACTIVATION_EXTRACTION_LAW
          +-- ERH_GAIN_LOWER_BOUND   admissible families of unbounded
               |  gain                                         [section 6]
               +-- ERH_DIGIT_SUM_UNBOUNDED_GAIN_OF_DIGIT_CIRCUITS
               +-- ERH_HAS_DIGIT_CIRCUITS <- ERH_CLOCK_DIGIT
                    +-- ERH_RESONANCE_PULSE, ERH_FAN_SPLITTING

    ERH_MAIN_RIEMANN_HYPOTHESIS           RH/extended_riemann_hypothesis.ml
     +-- ERH_MAIN_CRITICAL_LINE at the rationals inside C,
         RH_CRITICAL_LINE_RIEMANN_HYPOTHESIS (RH/rh_rational.ml)

    ERH_GRH_DIRICHLET_L_CRITICAL_LINE                   RH/grh_main.ml
     +-- ERH for Q(zeta_q); ERH_GRH_CYCLO_FACTOR, ERH_GRH_ZERO_TRANSFER
    the other forms of GRH                                     [section 7]

The four inputs of the comparison are theorems, cited inside the proof of
`ERH_CRITICAL_LINE_OF_COMPARISON`; no theorem of the diagram has another as
a hypothesis. In [L] the last step, 'critical_line_of_comparison' of
Comparison/CriticalLine.lean, takes the four as arguments, and
'dedekindZeta_criticalLine' applies it to them. (`RH/erh_primes_target.ml`
and `RH/erh_activation_statement.ml`, the files of the Lean modules of two
of the statements, bind no name: they hold the notes on the encodings.)

Where the classical theory enters. Only the two prime inputs use it:
`ERH_PRIMES_PRIME_TARGET` and `ERH_HAS_DIGIT_PRIMES` depend on the Hecke
L-functions of section 5, and `ERH_ARITHMETIC_BOUND` and
`ERH_GAIN_LOWER_BOUND` do not: the arithmetic bound takes its one fact on
the distribution of primes, the Chebotarev input, as a hypothesis, and the
geometric construction takes a digit prime as given. The files of the two
bounds load none of the twelve files of section 5 (`RH/erh_hecke_*.ml`,
`RH/erh_tate_*.ml`). By the count of section 10 the two bounds depend on
about as many files as their counterparts for Q (573 against 553, and 588
against 550); the two prime inputs depend on 337 files where
`RH_PRIMES_PRIME_TARGET` depends on 77, and on 201 where
`RH_HAS_DIGIT_PRIMES` depends on 25.

The formal proof follows [L], and [L] follows the preprint with
the changes that its module headers list. The differences from the
preprint in brief, each with its place below:

- The top level is that of [L]: the gain per lane is bounded by a
  constant instead of o(1) ([ERH], Theorem 5.5), the construction gives
  arbitrarily large gain instead of a rate (Theorem 5.6), and the scales
  are integral. These are the changes that the RH document describes;
  they are the same for a number field (sections 3 and 6).
- Part I does not pass to the normal closure through Artin L-functions
  ([ERH], Proposition 3.4). The zero of zeta_k is carried to a pole of a
  Frobenius prime series of a Galois field that contains k; the explicit
  formula is a lower bound on a rectangle of fixed height, and the
  rounding is deterministic, as for Q (section 4).
- The digit primes are principal primes of degree one found by the
  orthogonality of the class group characters, not primes that split
  completely in the Hilbert class field (sections 4 and 5.6).
- The classical analytic theory (Hecke L-functions of finite-order
  characters with their continuation, nonvanishing on Re s >= 1, the
  reflection of the zeros of zeta_k, and class field theory in a finite
  form), which [ERH] quotes from the literature and [L] develops itself, is
  built here on the library files of `FLT/` and is not ported from [L]
  (section 5).
- GRH for Dirichlet L-functions comes from the factorization of the zeta
  function of Q(zeta_q). The step from ERH uses neither Artin L-functions
  nor class field theory, where [ERH] derives its Corollary 1.2 by class
  field theory and Brauer induction and [L] derives GRH from its
  theorem on Artin L-functions (section 7).

The differences from [L] in the representation (number fields are
subfields of C or rings on a type, tensor formats are finite sets of one
type, propositions that quantify over types are constants with phantom
type arguments) are those of the RH document and of the foundation
document; section 3 says what they mean for a number field.

## 3. The top, and what changes against RH

### 3.1 The comparison

In [ERH]: Section 5.4. If the zeta function of some number field has a
zero in the open strip off the line, Lemma 3.3 gives regular data
(Definition 3.2: a Galois field K over Q with group G of order d, an
element h of G, a rational prime q that splits completely in K with a
principal prime above it, scales and bands) with the prime excess (3.4)
and q as large as needed. One fixes a geometric tensor functional H
(Theorem 4.2) and a functional J over the residue field at the prime
above q (Lemma 4.3). The arithmetic bound (Theorem 5.5) bounds the excess
per output of every admissible family, and the geometric construction
(Theorem 5.6) gives an admissible family whose excess tends to infinity.
The paper works with a Galois field K over Q from its Section 3 on
(Section 2 outlines the proof for Q): the signals have values in the
integers of K, the test of Definition 5.3 uses a place of K with
arithmetic Frobenius h^-1, and the weight of a Frobenius class is (3.3).

In [L]: 'critical_line_of_comparison' (Comparison/CriticalLine.lean)
derives the proposition 'CriticalLine' (Rational.lean), the statement for
all number fields, from 'PrimeTarget' (Primes/Target.lean),
'HasDigitPrimes' (Primes/Digit/Defs.lean) and the two bounds. There is
one development for all number fields; the Riemann hypothesis is its
case K = Q ('CriticalLine.riemannHypothesis', Rational.lean).

Here there are two developments. The proof of RH has the argument
specialized to K = Q: the integers are Z, the Galois group is trivial, the
places of the field are the primes. Its top is
`RH_CRITICAL_LINE_OF_COMPARISON`, and the RH document follows it. For ERH
the files that depend on the field are written again in the generality of
[L], with the prefix `erh_` (3.4), and the top is

    ERH_CRITICAL_LINE_OF_COMPARISON
     |- erh_critical_line

(`RH/erh_comparison_critical_line.ml`). Its proof follows the Lean
proof step for step. Suppose `erh_critical_line` fails. Then:

    ERH_PRIMES_PRIME_TARGET
     |- ~erh_critical_line
        ==> ?K:complex->bool.
              number_field (subfield_generated complex_ring K) /\
              galois_extension
                (subfield_generated (subfield_generated complex_ring K) {},
                 subfield_generated complex_ring K) I /\
              erh_primes_chebotarev (subfield_generated complex_ring K) /\
              !q. prime q
                  ==> ?h P. h IN group_carrier
                                   (galois_group
                                     (subfield_generated
                                        (subfield_generated complex_ring K) {},
                                      subfield_generated complex_ring K) I) /\
                            rh_primes_scale_params P /\
                            rh_primes_scale_frequently q P
                              (\s. erh_primes_scale_excess
                                   (subfield_generated complex_ring K) q s h)

gives a number field k inside C that is Galois over Q (over its prime
subfield `subfield_generated k {}`) and has the Chebotarev input, such
that for every prime q some h in the Galois group and some scale
parameters have the prime excess at arbitrarily large scales.

    ERH_HAS_DIGIT_PRIMES
     |- !aty:A->bool.
            !(k:A ring) n.
                number_field k
                ==> ?Q:(A)erh_digit_prime_data.
                        erh_digit_prime k Q /\ n < erh_digit_prime_q Q

gives k a digit prime Q whose rational prime q exceeds 1000000.
`ERH_ARITHMETIC_BOUND` (`RH/erh_activation_theorem.ml`) gives cold
prices H over k and Jq over `integer_mod_ring q` such that for all scale
parameters, every h in the Galois group and every C there is a bound Bd
with `erh_gain ... <= Bd` for every finite configuration that is
admissible (`erh_admissible`), at all large scales that have the prime
excess for h. And

    ERH_GAIN_LOWER_BOUND
     |- !(kh:A ring) (Q:(A)erh_digit_prime_data).
            erh_digit_prime kh Q /\ 1000000 <= erh_digit_prime_q Q
            ==> !sa (H:plane_price)
                   (Jq:plane_price_int).
                  rh_primes_scale_params sa /\
                  rh_cold_price kh H /\
                  rh_cold_price (integer_mod_ring (erh_digit_prime_q Q)) Jq
                  ==> erh_unbounded_gain kh Q sa H Jq (:K) (:B)

gives, for the same H and Jq, a constant C and at all large scales
admissible configurations of gain at least Bd + 1. A scale that is large
enough for both and has the excess
(`RH_PRIMES_SCALE_FREQUENTLY_LARGE_AND`) is a contradiction.
(`plane_price` and `plane_price_int` are the type abbreviations of
`Tensor/rh_price_defs.ml` for (real^2)layout->(idx->A)->real option and
(real^2)layout->(idx->int)->real option, the types of the prices.)

The statements are those of [L] ('PrimeTarget', 'HasDigitPrimes',
'ArithmeticBound' of Activation/Statement.lean, 'GainLowerBound' of
Comparison/Gain.lean) in these encodings:

- The field. The prime target and the arithmetic bound are stated for
  the number fields inside C, where [L] quantifies over fields on any
  type; the gain lower bound and the digit primes are stated for
  `kh:A ring` on any type and are used at the type `complex`. The reason
  is the product formula of the foundation: the cold price of
  `RH_COLD_PRICE_EXISTS_PF` lives on the algebraic numbers inside C, and
  `rh_cold_price_product_formula` covers the number fields inside them
  (header of `RH/erh_activation_statement.ml`).
- The digit prime. A digit prime is a record
  `(A)erh_digit_prime_data` with the predicate `erh_digit_prime k Q`
  (`RH/erh_primes_digit_defs.ml`): a rational prime q, a prime ideal p of
  the integers, generators beta j of the powers p^j, ring homomorphisms
  red j of the integers onto Z/q^j with kernel p^j, representatives rep j
  of the residues, and a constant that bounds the logarithms of the
  absolute values of beta j and of the representatives at every complex
  embedding by j (log q)/d plus the constant, and those of beta j from
  below. This is the structure 'DigitPrime' of Primes/Digit/Defs.lean,
  field for field. For Q a digit prime is a prime number
  (`RH_DIGIT_PRIME` of the RH document).
- The Galois element. The excess `erh_primes_scale_excess k q s h` is
  that of the prime weights `erh_primes_prime_weight k g` at g = h^-1
  (`RH/erh_primes_excess.ml`): the weight of a prime p is the sum, over
  the unramified places P above p at which g is the arithmetic Frobenius
  (`erh_primes_is_frob`: g x - x^p lies in P for all integers x), of the
  local degrees [K_P:Q_p]/d, times (p - 1)/p^2 log p. This is the inner
  sum of [ERH], (3.4), with its weight (3.3). For Q the Galois group is
  trivial and the sum has one term.
- Phantom types. `erh_admissible` takes two type arguments, the type of
  the residue fields and the carrier type of the spectral algebras over
  which its tag test quantifies. The arithmetic bound holds at the type
  `complex->bool` for the fields (the residue fields of the integers of
  k are quotient rings, whose elements are cosets) and at one carrier
  type, the types at which its proof applies admissibility; the gain
  lower bound holds at all types and is taken at these two (header of
  `RH/erh_activation_theorem.ml`). For Q the first type is `int`. In
  [L] the quantifier over types sits inside 'Admissible'
  (Comparison/Gain.lean), and the question does not arise.

### 3.2 From the fields inside C to all number fields

    ERH_CRITICAL_LINE_TRANSFER
     |- !k:A ring.
            number_field k
            ==> ?g. erh_is_continuation k g /\
                    (!s. &0 < Re s /\ Re s < &1 /\ g s = Cx(&0)
                         ==> Re s = &1 / &2)

(`RH/erh_transfer.ml`) passes to a number field `k:A ring` on any type:
isomorphic number fields have the same Dedekind zeta function
(`ERH_DEDEKIND_ZETA_RING_ISOMORPHISM`: a ring isomorphism maps the
integers onto the integers and the nonzero ideals onto the nonzero
ideals, with their norms), and every number field is isomorphic to one
inside C, its image under a complex embedding
(`ERH_NUMBER_FIELD_COMPLEX_MODEL`, from `COMPLEX_EMBEDDINGS_NONEMPTY` of
`ANT/complex_embeddings.ml`). `erh_is_continuation k g`
(`RH/erh_dedekind_zeta.ml`) says that g is entire, g(1) is not 0, and
g s = (s - 1) zeta_k(s) for Re s > 1; it is the structure
'IsContinuation' of DedekindZeta.lean. `ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE`
is this theorem with the definition unfolded.

In [ERH] there is no such step: a number field is a number field. In
[L] the main theorem needs none either, since its four inputs are
stated for the fields of the lowest universe, of any carrier type. The
same step occurs in [L] one level up: 'extended_riemann_hypothesis'
(FormalConjectures.lean) passes to the fields of every universe by
realizing K inside C and by the invariance of the zeta function under
isomorphism ('dedekindZeta_eq', the lemma before it).

`ERH_MAIN_RIEMANN_HYPOTHESIS` takes `erh_critical_line` at the empty set
of generators: `subfield_generated complex_ring {}`, the rationals inside
C, is a number field of degree one (`ERH_RATIONAL_Q`), its Dedekind zeta
function is the Riemann zeta function on Re s > 1
(`ERH_DEDEKIND_ZETA_RAT`), and `RH_CRITICAL_LINE_RIEMANN_HYPOTHESIS`
(`RH/rh_rational.ml`, a file of the RH document) concludes. [L] does
the same ('dedekindZeta_rat' and 'CriticalLine.riemannHypothesis',
Rational.lean).

### 3.3 The theorems that take the places of those of the RH document

The RH document follows the proof of `RH_MAIN_RIEMANN_HYPOTHESIS` by the
names in the left column. In the proof of ERH each has a general version
with the prefix `ERH_` in a file of the same name with the prefix `erh_`
(the names differ in two rows):

    in the proof of RH (K = Q)        in the proof of ERH
    RH_CRITICAL_LINE_OF_COMPARISON    ERH_CRITICAL_LINE_OF_COMPARISON
    RH_PRIMES_PRIME_TARGET            ERH_PRIMES_PRIME_TARGET
    RH_PRIMES_THEOREM_VIOLATING_ZERO  ERH_PRIMES_VIOLATING_FIELD
    RH_PRIMES_GAUSSIAN_EXPLICIT       ERH_PRIMES_GAUSSIAN_EXPLICIT
    RH_PRIMES_SELECTS                 ERH_PRIMES_SELECTS
    RH_PRIMES_CHEBOTAREV              ERH_PRIMES_CHEBOTAREV
    RH_HAS_DIGIT_PRIMES               ERH_HAS_DIGIT_PRIMES
    RH_ARITHMETIC_BOUND               ERH_ARITHMETIC_BOUND
    RH_ACTIVATION_LOW_SENSORS_LAW     ERH_ACTIVATION_LOW_SENSORS_LAW
    RH_ACTIVATION_HIGH_LAW            ERH_ACTIVATION_HIGH_LAW
    RH_ACTIVATION_EXTRACTION_LAW      ERH_ACTIVATION_EXTRACTION_LAW
    RH_ACTIVATION_GAIN_LAW            ERH_ACTIVATION_GAIN_LAW
    RH_ACTIVATION_THEOREM_ESTIMATE    ERH_ACTIVATION_THEOREM_ESTIMATE
    RH_GAIN_LOWER_BOUND               ERH_GAIN_LOWER_BOUND
    RH_HAS_DIGIT_CIRCUITS             ERH_HAS_DIGIT_CIRCUITS
    RH_DIGIT_SUM_UNBOUNDED_GAIN_OF_DIGIT_CIRCUITS
                               ERH_DIGIT_SUM_UNBOUNDED_GAIN_OF_DIGIT_CIRCUITS
    RH_CLOCK_DIGIT                    ERH_CLOCK_DIGIT
    RH_CLOCK_UPGRADE_DIGIT            ERH_CLOCK_UPGRADE_DIGIT
    RH_CLOCK_REALIZATION              ERH_CLOCK_REALIZATION
    RH_RESONANCE_PULSE                ERH_RESONANCE_PULSE
    RH_FAN_SPLITTING                  ERH_FAN_SPLITTING

These theorems of the RH document and of the foundation document do not
mention the field, or are stated for every field, and the proof of ERH uses
them as they stand (the theorems of `RH/extended_riemann_hypothesis.ml`
depend on each, by the count of section 10):

- the price: `RH_COLD_PRICE_EXISTS_PF` and
  `RH_COLD_PRICE_PRODUCT_FORMULA_AT_EXISTS_REDUCTION`;
- Part I: the rounding `RH_PRIMES_ROUND_STATEMENT`, and
  `RH_RIEMANN_ZETA_REAL_NE_ZERO`;
- pressure, under both bounds: `RH_GRADED_LAW`, `RH_BOSE_LAW`,
  `RH_MASK_LAW`;
- the arithmetic bound (the local inequality at p, transfer, the penalty
  step): `RH_LOCAL_DATA_PHASE_LAW` with `RH_LOCAL_DATA_DWORK_INTEGRAL` and
  `RH_ARTIN_HASSE_INTEGRAL`, `RH_TRANSFER_TRANSFER`,
  `RH_ACTIVATION_GAIN_PENALTY_BOUND`;
- the construction (reads, probes, the pulse, the mirror):
  `RH_PRICE_COST_REVEAL`, `RH_FINITE_READ`, `RH_PROBES_RULEBOOK`,
  `RH_RESONANCE_PULSE_SATURATION` and `RH_REFLECTION_MIRROR_MIRROR_BOUND`;
- the last step for Q: `RH_CRITICAL_LINE_RIEMANN_HYPOTHESIS`.

### 3.4 The files

A file of the proof of RH that does not depend on the field is used as it
is. A file that is specialized to K = Q has a general version in a file
`RH/erh_*.ml`, beside the file for Q, which the proof of RH keeps using.
The files of the proof of ERH proper are 123: the top file and 122 of the
126 files `RH/erh_*.ml` (the four others are of section 7). Below, "the 123
files of ERH" are these.

By the loading lines (section 10):

- `RH/extended_riemann_hypothesis.ml` loads 1,345 files and
  `RH/riemann_hypothesis.ml` 956; 939 are common. The 17 files that only
  the proof of RH loads are files for Q whose general version takes their
  place in this load, the tops of the parts for Q among them
  (`RH/rh_comparison_critical_line.ml`, `RH/rh_primes_theorem.ml`,
  `RH/rh_activation_theorem.ml` and others). The 406 that only the proof of
  ERH loads are the 123 files of ERH, two files of the foundation on the
  places and primes of a number field (`Tensor/tr_arith_place_below.ml`,
  `Tensor/tr_arith_prime_tauberian.ml`), and 281 library files (section
  5.2).
- By the boundary of the foundation (8.1), the 1,345 files are 265 files of
  the foundation, 535 files of the proof of RH, the 123 files of ERH and
  422 library files; the theorems of `RH/extended_riemann_hypothesis.ml`
  depend on 259, 496, 115 and 285 of them.
- Of the 122 files with the prefix, 101 have a file `RH/rh_*.ml` of the
  same name, of which they are the general versions; 85 of these files for
  Q are in the load too, and the general version cites what does not depend
  on the field (so `RH/erh_primes_select_proof.ml` takes six lemmas of
  `RH/rh_primes_select_proof.ml`: its header lists them). The 21 files
  without a counterpart for Q are the classical layer of section 5 (the
  nine files `RH/erh_hecke_*.ml` and the three files `RH/erh_tate_*.ml`),
  five files of Part I on Frobenius elements and prime series (section 4),
  `RH/erh_primes_digit_balance.ml`, `RH/erh_primes_digit_coord.ml`,
  `RH/erh_zeta_symmetry.ml` and `RH/erh_transfer.ml`.

The 123 files bind 894 names that begin with `ERH_`.

## 4. Part I for a number field: from a zero to an excess of primes

### 4.1 In the preprint

[ERH], Section 3. Let K be Galois over Q with group G of order d. For a
conjugacy class C and a set E of positive reals, S_C(X,s;E) is the sum of
d_p log p F_C(Frob_p), d_p = (p - 1)/p^2, F_C the indicator of C divided
by |C|, over the unramified p with sp/X in E (Section 3.1). Lemma 3.3
(prime excess): if ERH fails, there are a Galois field K, regular data
(Definition 3.2) and, at all large scales, the excess (3.4) for every s
of a band of dilations; in (3.4) the weight of p is the sum of the local
degrees [K_v:Q_p]/d over the places v above p with Frobenius h^-1, which
is F_C(Frob_p) for the class C of h^-1 by (3.3).

The proof has these ingredients (Sections 3.2 to 3.4 and 3.6), most of
them quoted:

- The normal closure. Proposition 3.4 (orders over a fixed top field):
  for a finite Galois extension K/k of number fields, every zero or pole
  of an Artin L-function of K/k in the strip is a zero of zeta_K. Its
  proof quotes the meromorphy of Artin L-functions by Brauer induction
  [Br], the Hecke theory of finite-order characters [Neu, Chapters VI and
  VII], and the Heilbronn character argument [Heil, Sta] with the
  inequality of Foote and Murty [FM]. So a field k that violates the
  hypothesis may be replaced by its normal closure over Q.
- The digit primes: primes that split completely in the normal closure
  over Q of the Hilbert class field of K; there are infinitely many by
  the Chebotarev density theorem [LO, (1.1)], and their primes in K are
  principal by reciprocity [Neu, Chapter VI].
- The reduction to cyclic extensions (Deuring; in the form of [LO],
  Section 4, Lemma 4.1): for g in C and U the group generated by g,
  F_C = (1/d) sum over the characters chi of U of conj(chi(g)) Ind chi,
  so that the Dirichlet series D_C of the class is a combination of the
  logarithmic derivatives of the L-functions L(w, chi, K/K^U) of the
  characters of the cyclic group U, to which the theory of Hecke
  L-functions applies. Its
  residue at 1 is 1/d; its other poles in Re w > 0 are strip zeros of
  zeta_K, with the residues (3.6); at a real strip zero the residues of
  the classes sum to zero and one of them is positive, because the Riemann
  zeta function has no zero in (0,1) ((3.7)).
- The explicit formula (3.8), by a contour shift to Re z = -3/2, with
  "[t]he usual analytic theory of primitive finite-order Hecke
  functions" ([Neu, Chapter VII], [LO, Section 5], [IK, Chapter 5]):
  nonvanishing on Re w = 1, the functional equation, order at most one,
  zero counts in disks.
- Lemma 3.5 (weighted excess): a Gaussian of variance proportional to
  log X isolates one zero, and a class with a positive leading term is
  chosen. Section 3.4 rounds the smooth weight to a fundamental domain
  by a random choice, with Hoeffding's inequality [Hoe].
- Section 3.6: a generator of the j-th power of the principal prime
  whose absolute values at all embeddings are about q^(j/d), by the unit
  theorem [Neu, Chapter I], and representatives of the residues of that
  size, by rounding coordinates in an integral basis.

### 4.2 In the Lean proof

'primeTarget' (Primes/Theorem.lean). Its header: "We bypass the normal
closure transfer of zeros: the cyclic analysis of Frobenius Dirichlet
series still applies on the normal closure, and we transport a pole from
the violating field to these Dirichlet series", by 'frobZeta'
(Primes/FrobZeta.lean) and 'zeta_hasResidues' (Primes/Zeta.lean). The
proof takes a violating field k and a zero rho
with 1/2 < Re rho < 1 ('violating_field', by reflection), the normal
closure K of k inside C ('exists_top_field'), the analytic continuation
of the Frobenius prime series of K ('frobAnalytic', Primes/FrobHecke.lean)
and from it the Chebotarev input ('chebotarev',
Primes/ChebotarevProof.lean), and derives the excess ('excess_of_zero').
The prime weights are indexed by the elements g of the Galois group, not
by classes. The digit primes are a separate input ('hasDigitPrimes',
Primes/Digit/Exists.lean), for which [L] needs a principal prime of
degree one and ramification index one of arbitrarily large norm
('HasPrincipalPrimes', Zeta/PrincipalDefs.lean), and gets it without the
Hilbert class field: "we use character orthogonality and the analytic
theory of Hecke L-functions" (header of Zeta/Principal.lean).

### 4.3 Here

The files `RH/erh_primes_*.ml` (26, eight of them on digit primes)
follow the Lean modules of the directory Primes, with
`RH/erh_primes_theorem.ml` for Primes/Theorem.lean. The steps of
`ERH_PRIMES_PRIME_TARGET`:

1. The zero. If `erh_critical_line` fails, some number field k inside C
   has a continuation with a zero rho, 1/2 < Re rho < 1
   (`ERH_PRIMES_VIOLATING_FIELD`): a continuation exists and its strip
   zeros are symmetric under s -> 1 - s
   (`ERH_HECKE_EXISTS_CONTINUATION`, `ERH_HECKE_CONTINUATION_REFLECTS`;
   section 5.3). In the proof of RH the reflection comes from the
   functional equation of the Riemann zeta function of the library
   (`RH_PRIMES_THEOREM_VIOLATING_ZERO` of the RH document); here it comes
   from the functional equation of Tate's zeta integral.
2. The top field. k lies in a number field l inside C that is Galois
   over Q (`ERH_PRIMES_EXISTS_TOP_FIELD`): the Galois closure, inside
   the field `algebraic_numbers`, of a finite set of generators of k
   (`FINITE_GALOIS_SUBFIELDS_FINITE` of `Library/galois.ml`).
3. The Frobenius prime series. For g in Gal(l/Q) the weight
   `erh_primes_prime_weight l g` of 3.1 defines the series of the
   w(p) p^(1-z) over the primes. `erh_primes_frob_analytic l`
   (`RH/erh_primes_frob.ml`) says that each of these series has a
   residue function r g with `rh_primes_prime_analytic`, a notion of the
   proof of RH (`RH/rh_primes_dirichlet.ml`): the series continues from
   Re z > 1 to Re z > 1/2 with at most simple poles, of residue r g z at
   z (`rh_primes_has_residues`); on Re z = 1 the only pole is at 1, with
   residue 1/d; and 0 <= w(p) <= log p / p.

       ERH_PRIMES_FROB_ANALYTIC
        |- !k:A ring.
               number_field k /\ galois_extension(subfield_generated k {},k) I
               ==> erh_primes_frob_analytic k

   (`RH/erh_primes_frob_hecke.ml`) proves it for every Galois number
   field, from two things. The expansion `ERH_PRIMES_FROB_EXPANSION`
   (`RH/erh_primes_frob_expansion.ml`): let L be the fixed field of the
   cyclic group generated by g, so that Gal(l/L) is that group
   (`ERH_PRIMES_ABELIAN_SUBEXTENSION`); class field theory gives every
   character psi of Gal(l/L) a Hecke character of L whose Euler value at
   a place of degree one is psi of the Frobenius above it
   (`ERH_HECKE_ARTIN_MATCH`, section 5.4); the sum over psi, with the
   coefficients psi(g^-1), of the degree-one prime sums of these
   characters is [l:Q] times the Frobenius mass of g at p, for almost all
   p, by orthogonality (`ERH_HECKE_DUAL_ORTHOGONALITY`) and a count of
   places (`ERH_PRIMES_EVENTUALLY_SUM_ONES`). And the residues of the
   prime series of a Hecke character (`ERH_HECKE_HAS_RESIDUES`,
   `ERH_HECKE_RESIDUE`, section 5.3). The linearity of the notion is in
   `RH/erh_primes_dirichlet_api.ml`.
4. From the zero to a pole. Summing the residue functions of l over the
   g that fix k gives, up to the factor [k:Q], the residue function of
   the series that counts the places of degree one of k
   (`ERH_PRIMES_FROB_ZETA`), and that function is minus the order of
   zeta_k (`ERH_PRIMES_ZETA_HAS_RESIDUES`). Residue functions are unique
   (`ERH_PRIMES_HAS_RESIDUES_UNIQUE`), so the zero rho of zeta_k is a pole
   of the Frobenius series of some g (`ERH_PRIMES_RESIDUE_SUM_ZERO_IFF`).
   Nothing is proved about the zeros of zeta_l.
5. Real poles. At a real x in (1/2,1) the residues r g x sum to zero
   over the group (`ERH_PRIMES_THEOREM_REAL_RESIDUE_SUM`): step 4 for the
   prime subfield of l, whose zeta function is the Riemann zeta
   function, which has no zero there (`RH_RIEMANN_ZETA_REAL_NE_ZERO`).
   This is [ERH], (3.7).
6. The explicit formula, the dominant pole, the rounding.
   `ERH_PRIMES_GAUSSIAN_EXPLICIT` (`RH/erh_primes_gaussian_proof.ml`) is
   the finite-height Gaussian explicit formula of the RH document for a
   finite family of weights: one rectangle and one pole set serve all
   members, and the contour estimate is that of the case of Q
   (`RH_PRIMES_GAUSSIAN_GOOD_BOX_SMOOTHED`). `ERH_PRIMES_SELECTS`
   (`RH/erh_primes_select_proof.ml`) is Lemma 3.5 for a family: among its
   hypotheses are that the residues sum to zero at the real points of
   (1/2,1) and that some member has a pole off the line, and it selects
   one member g and bands. The rounding to regular bands is
   `RH_PRIMES_ROUND_STATEMENT` of the RH document, unchanged. The scales
   are those of the RH document (`RH/rh_primes_scale.ml`).
7. The Chebotarev input.

       erh_primes_chebotarev (k:A ring) <=>
           (!(g:A->A) (B:real#real->bool) c.
               g IN group_carrier(galois_group(subfield_generated k {},k) I) /\
               rh_primes_band B /\
               c < rh_primes_band_log_length B /
                   &(extension_degree (subfield_generated k {},k) I)
               ==> ?e. &0 < e /\
                       !s. &0 < s /\ s < e
                           ==> c <= rh_primes_band_weight B s
                                      (erh_primes_prime_weight k g)) /\
           (?M. !m:real. M <= m
                         ==> ?p. prime p /\
                                 m pow 2 <= log(&p) /\
                                 log(&p) <= &2 * m pow 2 /\
                                 erh_primes_splits k p)

   The first part is a lower bound, at small scales, for the weight of a
   band of primes with Frobenius g; the second gives completely split
   primes p with m^2 <= log p <= 2 m^2. These are the two uses of the
   Chebotarev prime theorem in [ERH], Section 12.2 (display (12.2), and
   the auxiliary prime before (12.4)), where it is quoted from [LO,
   (1.1)]; the definition is the structure 'Chebotarev' of
   Primes/Chebotarev.lean. `ERH_PRIMES_CHEBOTAREV`
   (`RH/erh_primes_chebotarev_proof.ml`) derives it from
   `erh_primes_frob_analytic k` by a Tauberian theorem (section 5.5). For
   Q the RH document has `RH_PRIMES_CHEBOTAREV`, from Mertens's theorem
   and Bertrand's postulate.
8. The digit primes. `ERH_HAS_DIGIT_PRIMES`
   (`RH/erh_primes_digit_exists.ml`): a principal prime ideal P with
   ramification index 1 over Z and N(P) = q a large prime
   (`ERH_HECKE_PRINCIPAL_PRIMES`, section 5.6); reduction maps of the
   integers onto Z/q^j with kernel P^j (`ERH_EXISTS_RED`); generators of
   the P^j that are balanced at infinity
   (`ERH_EXISTS_BALANCED_GENERATOR`, `RH/erh_primes_digit_balance.ml`,
   from the unit theorem `NUMBER_FIELD_FUNDAMENTAL_UNITS` of
   `ANT/unit_theorem.ml`); representatives by rounding coordinates
   (`ERH_APPROX_INT`, `ERH_EXISTS_REP`). This is [ERH], Section 3.6. For
   Q a digit prime is a prime number, and `RH_HAS_DIGIT_PRIMES` is
   Bertrand's postulate.

### 4.4 Where this leaves the preprint and the Lean proof

Against [ERH]:

- Proposition 3.4 is not formalized, here or in the part of [L] that
  proves Theorem 1.1: the violating field is not replaced by its normal
  closure, no Artin L-function of a nonabelian extension occurs, and
  neither Brauer induction nor the Heilbronn characters are used (steps
  2 and 4). What remains of the argument with characters is the
  reduction to cyclic extensions, with class field theory for the
  cyclic extension (step 3).
- Prime weights by Frobenius elements g, not by classes C; by (3.3) the
  weight of g^-1 at an unramified p is F_C(Frob_p) for the class of
  g^-1.
- The explicit formula is a lower bound on one rectangle of fixed height
  and the rounding is deterministic; the RH document says how. So the
  facts on Hecke L-functions that the proof needs are fewer than in
  [ERH]: the continuation to the plane, the order at 1, the nonvanishing
  on Re s >= 1 and, for the zeta function of the field alone, the
  reflection of the strip zeros. For a nontrivial character no
  functional equation is stated or used (the continuation comes from
  one half of Tate's argument, section 5.3), and neither a bound for the
  order of growth nor a count of zeros.
- The digit primes are principal primes of degree one with ramification
  index one, as in [L], where [ERH] takes rational primes that split
  completely and have a principal prime above them. ('HasPrincipalPrimes'
  remarks: "In the Galois case these rational primes split completely".)
  They are found from the class group characters (section 5.6), not from
  the Hilbert class field.
- The Chebotarev prime theorem is not quoted; the two consequences that
  the arithmetic bound needs are proved from the continuation of the
  Frobenius prime series (step 7).
- The converse half of [ERH], Theorem 3.1 (Section 3.5), is not needed
  and not formalized.

Against [L]:

- The fields. 'primeTarget' gives a field of any type (the normal
  closure, a subfield of C); here the prime target is stated for the
  number fields inside C (3.1). The lemmas of steps 3 to 7 are stated for
  abstract fields `k:A ring`.
- The Tauberian theorem under the Chebotarev input has another
  boundary hypothesis and another proof (section 5.5).
- The classical theory under steps 1, 3 and 8 is not that of [L]
  (section 5).

## 5. The classical theory under Part I

Part I for a number field needs facts that it does not need for Q: the
L-functions of the finite-order Hecke characters of a number field with
their continuation and their behaviour on Re s >= 1, the reflection of the
strip zeros of zeta_k, class field theory for finite abelian extensions, a
Tauberian theorem, and principal primes of degree one. [ERH] quotes them
(4.1). [L] develops them itself: of the 1,016 modules that
'dedekindZeta_criticalLine' needs, 118 with 26,573 lines hold this theory
and have no HOL Light file (5.7 lists them). These modules are not ported.
The facts are stated here in the form in which [L] uses them and proved
from the library files of the repository and of HOL Light, above all the
directory `FLT/`. This section says what the facts are (5.1), where the
theory behind them is (5.2), and how each is proved here, in [L] and in
[ERH] (5.3 to 5.6).

### 5.1 The statements that Part I takes

A finite-order Hecke character of k is a function om on the ideles of k
with `finite_order_hecke_character k om` (`FLT/heckechar.ml`): a
group homomorphism from the units of `adele_ring k` to the nonzero
complex numbers that is 1 on `principal_ideles k`, continuous for
`idele_topology k`, and has om^n = 1 for some n > 0. Its Euler value at
a finite place P, `erh_hecke_euler k om P` (`RH/erh_hecke_defs.ml`), is
its value at the uniformizer idele of P if om is unramified at P
(`hecke_unramified_at`), and 0 if not. An L-function of om with the
finite set S of places omitted is specified by (`RH/erh_hecke_l.ml`)

    erh_hecke_is_l (k:A ring) om (S:(A->bool)->bool) (f:complex->complex) <=>
        (!z. ~(z = Cx(&1)) ==> f analytic_on {z}) /\
        erh_hecke_mero_nf f (Cx(&1)) /\
        (!s. &1 < Re s
             ==> ((\P. if P IN S then Cx(&1)
                       else inv(erh_hecke_euler_den k om P s))
                  family_products f s) (tr_arith_fin_place k))

f is analytic off 1, in meromorphic normal form at 1 (`erh_hecke_mero_nf`,
`RH/erh_hecke_mero.ml`: near the point f vanishes, or is an integral power
of (w - 1) times a function that is analytic and not 0 there, so that its
value at a pole is 0), and for Re s > 1 it is the product over the finite
places outside S of the inverses of 1 - (Euler value) N(P)^-s
(`erh_hecke_euler_den`). `erh_hecke_l k om S` is the function with this
specification (it is unique, `ERH_HECKE_IS_L_UNIQUE`), and 0 if there is
none. The facts:

    ERH_HECKE_L_EXISTS
     |- !(k:A ring) om.
            number_field k /\ finite_order_hecke_character k om
            ==> ?f. erh_hecke_is_l k om {} f

    ERH_HECKE_L_ORDER_ONE
     |- !(k:A ring) om S.
            number_field k /\ finite_order_hecke_character k om /\
            FINITE S /\ S SUBSET tr_arith_fin_place k
            ==> erh_hecke_mero_order (erh_hecke_l k om S) (Cx(&1)) =
                if erh_hecke_trivial k om then --(&1) else &0

    ERH_HECKE_L_NONVANISHING
     |- !(k:A ring) om S s.
            number_field k /\ finite_order_hecke_character k om /\
            FINITE S /\ S SUBSET tr_arith_fin_place k /\
            &1 <= Re s /\ ~(s = Cx(&1))
            ==> ~(erh_hecke_l k om S s = Cx(&0))

    ERH_HECKE_HAS_RESIDUES
     |- !(k:A ring) om.
            number_field k /\ finite_order_hecke_character k om
            ==> rh_primes_has_residues
                  (\p. erh_hecke_weight k om p * Cx(rh_primes_d_log p))
                  (\s. Cx(real_of_int(erh_hecke_res k om s)))

    ERH_HECKE_RESIDUE
     |- !(k:A ring) om s.
            number_field k /\ finite_order_hecke_character k om /\ &1 <= Re s
            ==> erh_hecke_res k om s =
                if s = Cx(&1) /\ erh_hecke_trivial k om then &1 else &0

(`RH/erh_hecke_theory.ml`, `RH/erh_hecke_prime.ml`). In words: every
finite-order Hecke character has an L-function; it has a simple pole at 1
if the character is trivial (`erh_hecke_trivial`: 1 on all ideles) and
is analytic and not 0 there if not; it does not vanish on Re s >= 1; and
the series over the primes p of (the sum of the Euler values at the
places of degree one above p) (p - 1)/p^2 log p p^(1-s) continues to
Re s > 1/2 with simple poles whose residues are minus the orders of the
L-function (`erh_hecke_res`), so that on Re s >= 1 the only pole is that
of the trivial character at 1, with residue 1. For the zeta function:

    ERH_HECKE_CONTINUATION_REFLECTS
     |- !(k:A ring) g s.
            number_field k /\ erh_is_continuation k g /\
            &0 < Re s /\ Re s < &1 /\ g s = Cx(&0)
            ==> g(Cx(&1) - s) = Cx(&0)

with `ERH_HECKE_EXISTS_CONTINUATION` (a continuation exists) and
`ERH_HECKE_CONTINUATION_EQ_L` (g s/(s - 1) is the L-function of the
trivial character), all of `RH/erh_hecke_zeta.ml`. For class field
theory and for the digit primes:

    ERH_HECKE_ARTIN_MATCH
     |- !(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex).
            number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
            galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
            group_homomorphism(galois_group(k,l) h,unit_group complex_ring)
                              psi
            ==> ?om. finite_order_hecke_character k om /\
                     (erh_hecke_trivial k om <=>
                      !g. g IN group_carrier(galois_group(k,l) h)
                          ==> psi g = Cx(&1)) /\
                     (!P. P IN tr_arith_fin_place k
                          ==> (hecke_unramified_at k om P <=>
                               artin_unramified_at (k,l) h psi P) /\
                              erh_hecke_euler k om P =
                              artin_local_value (k,l) h psi P) /\
                     (!Q g. hecke_unramified_at k om
                              (tr_arith_fin_place_comap k h Q) /\
                            erh_hecke_is_frob (k,l) h Q g
                            ==> erh_hecke_euler k om
                                  (tr_arith_fin_place_comap k h Q) = psi g)

    ERH_HECKE_PRINCIPAL_PRIMES
     |- !(k:A ring) n.
            number_field k
            ==> ?P. P IN tr_arith_fin_place k /\
                    principal_ideal (ring_of_integers k) P /\
                    tr_arith_fin_place_e k P = 1 /\
                    prime(ideal_norm (ring_of_integers k) P) /\
                    n < ideal_norm (ring_of_integers k) P

(`RH/erh_hecke_cft.ml`, `RH/erh_hecke_dual.ml`). The first: a character
psi of the Galois group of a finite abelian extension l/k has a
finite-order Hecke character of k whose Euler value at an unramified
place is psi of the Frobenius there. The second: a number field has
principal prime ideals of ramification index one and prime norm, of
arbitrarily large norm.

In [L] the first group is the class 'LTheory' with the structure
'LProperties' (Transcendence/Arith/Thesis/L.lean: fields 'isL', 'excise',
'analytic', 'ne', 'order'), and `erh_hecke_is_l`, `erh_hecke_l`,
`erh_hecke_euler_den` are 'IsL', 'L' and 'eulerDen' there;
`ERH_HECKE_HAS_RESIDUES` and `ERH_HECKE_RESIDUE` are 'hecke_hasResidues'
and 'hecke_residue' (Primes/Hecke.lean); the reflection is in
Zeta/Reflection.lean; class field theory is 'classFieldTheory'
(LFunction/ClassFieldTheory.lean); the principal primes are
'hasPrincipalPrimes' (Zeta/Principal.lean). So the statements between
Part I and the classical theory are those of [L], with two
differences. The specification of an L-function asks for analyticity off
1 where 'IsL' asks for a meromorphic normal form everywhere; HOL Light
has no theory of meromorphic functions, and the two notions that the
proof needs, the normal form and the order at a point, are defined in
`RH/erh_hecke_mero.ml`. And class field theory is stated for finite
abelian extensions, not for characters of absolute Galois groups (5.4).

### 5.2 Where the theory is

The 406 files that the load of `RH/extended_riemann_hypothesis.ml` adds to
that of `RH/riemann_hypothesis.ml` are the 125 files of 3.4 and 281 library
files: 209 of `FLT/`, 32 of ANT/, 18 of `Modular/`, 7 of `Algebra/`, 6 of
Library/, 6 of Multivariate/ and three others. `FLT/` holds files of number
theory from the proof of Fermat's Last Theorem in HOL Light, cut down to
what the proofs of this repository use (`doc/LAYOUT.md`). Among them are
developments of adeles and ideles, of Haar measures and Fourier analysis on
them, of Hecke characters and Tate's thesis, and of class field theory;
some of the files name the step of that proof for which they were written,
the theorem of Langlands and Tunnell (so the header of `FLT/heckechar.ml`:
"For Langlands-Tunnell: the characters of the idele class group").

The count of section 10 says which of these files the theorems of
`RH/extended_riemann_hypothesis.ml` use (a file is used if they depend on a
definition or theorem of it). The files of `FLT/` by subject (a
classification of this document, by the titles of their headers):

    subject                               files  used
    adeles and ideles                        17    16
    measure and Haar measure                 19    18
    adelic Fourier analysis                  10    10
    Tate's zeta integrals                     6     6
    Hecke characters                          5     3
    global class field theory                28    27
    local fields                             19    19
    cohomology of groups                      6     6
    Rankin-Selberg files                     13     6
    theta series, Weil representation        23     6
    GL2 over the adeles                      23     6
    classical modular forms                  39     1
    FLT/ (with one more file)               209   124

    ANT/                                     32    23
    Algebra/                                  7     7
    Library/                                  6     4
    Multivariate/                             6     3
    Modular/                                 18     0

So the theory that the proof rests on is in the first eight rows: 105 files
of `FLT/`. From 19 files of the next four rows single lemmas are taken that
are not about the subject of their file: lemmas on measures, integrals,
lattice sums, components of adeles and Schwartz-Bruhat functions (for
instance `S_PART_MEASURE_INTEGRAL_MUL_FAMILY_PRODUCT` of
`FLT/cbd_rs_euler.ml`, the integral over the ideles of a product of
functions of the valuations, and the unordered sums of
`FLT/mf_analysis.ml`). The other 85 files of `FLT/` that the load adds, and
all 18 files of `Modular/`, are loaded and not used: the theorems depend on
no definition or theorem of them. 63 of the 85 hold no theorem here (a line
of their headers says so): they stay for their loading lines and for the
state of the parser. The others, and the files of `Modular/`, hold what the
forms of GRH of section 7 or the proofs of `H10/` and `Beal/` need. All
these files come in through the loading lines of the library files
themselves. The 123 files of ERH name nine files of `FLT/` in their loading
lines (`FLT/artinidele.ml`, `FLT/artinfe.ml`, `FLT/finabelian.ml`,
`FLT/haarconstruct.ml`, `FLT/haarquotient.ml`, `FLT/tatelocal_fourier.ml`
and the three files `FLT/tateglobal_*.ml`). The three files on Tate's
global integral load files of the Rankin-Selberg and theta groups, and
these load the files on GL2 and on modular forms: the closure of the three
under the loading lines has 275 of the 281 library files that the load
adds. No theorem on modular forms or on automorphic forms of GL2 is used by
the proof of ERH.

Of ANT/ the proof of ERH adds to that of RH the decomposition and inertia
groups and Frobenius elements (`ANT/decomposition.ml`,
`ANT/nf_decomposition.ml`), the Dedekind zeta function with its Euler
product (`ANT/dedekind_zeta.ml`), cyclotomic fields, and local fields with
local reciprocity (`ANT/local_reciprocity.ml` and the files beside it); of
`Algebra/` the cohomology of groups (`Algebra/group_cohomology.ml`,
`Algebra/tate_cohomology.ml`, `Algebra/tate_nakayama.ml`). The proof of RH
already loads 48 files of ANT/ (number fields, ideals, the class group, the
unit theorem), and the proof of ERH uses them more.

### 5.3 Hecke L-functions and the reflection of the zeros: Tate's thesis

In [ERH]: quoted. Hecke [Hec] for the continuation of zeta_K with its one
pole; [Neu, Chapter VII], [LO, Section 5] and [IK, Chapter 5] for the
theory of the L-functions of finite-order characters (4.1).

In [L]: the 22 modules of Transcendence/Arith/Thesis develop Tate's
thesis (local Fourier analysis and Haar measures, the global additive
character, adelic Poisson summation, the zeta integrals of pure tensors
and their functional equation, standard test functions and Gamma
factors), with the adeles of Transcendence/Arith/Adele. The value at 1
of the L-function of a nontrivial character is not 0 by Landau
positivity, in the form of a closed cone of functions on a ray
(Transcendence/Arith/Thesis/Positive.lean); the nonvanishing on the line
Re s = 1 is the 3-4-1 argument (Transcendence/Arith/Prime/PrimeIdeal.lean
for the zeta function, carried to all characters in
Transcendence/PeriodRelations/Frobenius/CharacterSums.lean). The
reflection of the strip zeros of zeta_K comes from the functional
equation of the zeta integral (Zeta/Reflection.lean).

Here: the same method on another base. The library has the adeles and
ideles of a number field with their topologies (`FLT/adele_ring.ml`,
`FLT/ideles.ml`), abstract measure spaces and Haar measures
(`FLT/measurespace.ml`, `FLT/haarmeasure.ml`), Schwartz-Bruhat functions
and adelic Poisson summation (`ADELIC_SCHWARTZ_BRUHAT_POISSON_SUMMATION`,
`FLT/adelicpoissonsb.ml`), and Tate's global zeta integral:
`FLT/tateglobal_zeta.ml` has the theta inversion
(`TATE_GLOBAL_THETA_INVERSION`) and the steps of the functional equation of
the zeta integral of a unitary Hecke character that is not 1 on the ideles
of norm 1, and `FLT/tateglobal_euler.ml` those of the Euler product of the
zeta integral of the standard function. The functional equation and the
Euler product of that development are not general enough for this proof,
and they are not in the repository: the first is for nontrivial characters
and needs the transform of both functions of a Fourier pair and a nonzero
theta sum, and the second is for fields without real embeddings (headers of
`RH/erh_tate_euler.ml` and `RH/erh_tate_arch.ml`). The ERH files take the
steps of their proofs (`TATE_ZETA_UPPER_INTEGRABLE`,
`TATE_ZETA_UPPER_HOLOMORPHIC`, `TATE_ZETA_LOWER`, `TATE_ZETA_STANDARD_DUAL`
and others, with the theta inversion under them) and add four files for
what the library lacks:

- `RH/erh_tate_arch.ml`: the archimedean theory at real places. The test
  function of a character is, at a real place where the character is odd,
  x exp(-pi x^2), and the Gaussian elsewhere; the file has the local zeta
  integrals at R and C, the Gamma factor `erh_tate_arch_gamma` (whose
  inverse is entire), and the Fourier transform of the test function.
- `RH/erh_tate_euler.ml`: the Euler product of the zeta integral for
  every number field, real places allowed (`ERH_TATE_EULER_PRODUCT_ARCH`),
  and the entire continuation of the L-function of a nontrivial character
  (`adele` is the type abbreviation of `FLT/adele_ring.ml` for the type of
  an adele of a number field k:A ring):

      ERH_TATE_EULER_L_NONTRIVIAL
       |- !(k:A ring) (om:adele->complex).
              number_field k /\ finite_order_hecke_character k om /\
              ~erh_hecke_trivial k om
              ==> ?f. f holomorphic_on (:complex) /\ erh_hecke_is_l k om {} f

  The zeta integral of the test function is entire
  (`ERH_TATE_EULER_ZETA_ENTIRE`: the first half of the argument for the
  functional equation, which needs one direction of the Fourier pair
  only), it is a constant times the Gamma factor times the Euler product
  for Re s > 1, and the inverse of the Gamma factor is entire.
- `RH/erh_tate_polar.ml`: the trivial character. The zeta integral of
  the standard function has the two polar terms that vanish for
  nontrivial characters; with the Euler product this gives the L-function
  with its simple pole at 1 (`ERH_TATE_POLAR_L_EXISTS`), and with the
  functional equation (`ERH_TATE_POLAR_STANDARD_FE`) and the dual side of
  the standard function it gives the reflection
  (`ERH_TATE_CONTINUATION_REFLECTS`, the statement of
  `ERH_HECKE_CONTINUATION_REFLECTS`). The constant between the zeta
  integral of the standard function and that of its transform is not
  evaluated: "only the implication (a zero of the standard integral is a
  zero of the dual one) is used" (header of the file). [L] avoids the
  same evaluation in another way, by comparing the zeta integral of an
  arbitrary test function with the standard one (header of
  Zeta/Reflection.lean). Three theorems were added to the file for the
  prime ideal theorem of `Extras/`: `ERH_TATE_POLAR_UPPER_BOUNDED`,
  `ERH_TATE_POLAR_ALGEBRA_EXPLICIT` and
  `ERH_TATE_POLAR_TRIVIAL_DATA_GROWTH` state what the argument above has
  inside it, the functional equation with the discriminant in it and the
  growth of its entire factor in vertical strips; two theorems of the
  proof (`ERH_TATE_POLAR_ALGEBRA_ENTIRE`,
  `ERH_TATE_POLAR_TRIVIAL_DATA_ENTIRE`) are now derived from them, with
  their statements unchanged.
- `RH/erh_hecke_land.ml`: L(om,1) is not 0 for a nontrivial character
  (`ERH_HECKE_LAND_ONE_NONZERO`), by Landau positivity on the product of
  the L-functions of the powers of om, with the cone of functions on a
  ray that is closed under limits and negative differences
  (`erh_hecke_land_cone`): the device of [L].

On these stand the files of 5.1: `RH/erh_hecke_theory.ml` (existence,
excision of places, the order at 1), `RH/erh_hecke_prime.ml`
(nonvanishing on Re s = 1 by the 3-4-1 inequality for the degree-one
terms, `ERH_HECKE_PRIME_EDGE`; the prime series, whose correction terms
for the places of higher degree and the higher powers converge on
Re s > 1/2) and `RH/erh_hecke_zeta.ml` (the zeta function as the
L-function of the trivial character, with `DEDEKIND_ZETA_EULER_PRODUCT`
of `ANT/dedekind_zeta.ml`).

The differences. From [ERH]: Tate's method, where the paper cites Hecke;
and less is proved than the paper quotes (4.4). From [L]: the base is
the library, in which adeles are pairs of an infinite and a finite
component, measures are abstract measure spaces and the Tate theory was
written for fields without real places; hence the three files
`RH/erh_tate_*.ml`, which have no Lean module of their own. The
statements of 5.1 and the arguments above them (the Landau cone, the
3-4-1 inequality, the prime series) are those of [L]; the proofs
below them were not compared with the Lean modules.

### 5.4 Class field theory

In [ERH]: quoted from [Neu, Chapter VI]; used for the reduction to cyclic
extensions (4.1), for the principal primes, and in the proof of
Corollary 1.2.

In [L]: 'classFieldTheory' (LFunction/ClassFieldTheory.lean) proves
'Full' of Transcendence/Arith/CFT/Spec.lean, for the subfields K of C
that are number fields: 'Match' relates a continuous character of the
absolute Galois group of K and a finite-order Hecke character of K
whose values agree at the Frobenius elements and uniformizers of almost
all primes; 'Reciprocity' says that every Galois character has a match,
that matches are unique on both sides and compatible with the local
data; 'Existence' says that every Hecke character has a match. Part I
asks for the first half only ('frobExpansion' of
Primes/FrobExpansion.lean assumes 'Reciprocity'). By the headers of the
23 modules of Transcendence/Arith/CFT in the cone, the Lean route is:
a lower bound for the norm index of a cyclic extension by S-units,
Hilbert 90 and local indices (Transcendence/Arith/CFT/Lower.lean); the
upper bound from the Dirichlet density of the Hecke characters, that is,
from the L-functions of 5.3 (Transcendence/Arith/Prime/Chebotarev.lean);
existence through the Kummer case
(Transcendence/Arith/CFT/Existence.lean).

Here: one theorem of the library, `ARTIN_HECKE_CHARACTER_PAIR` of
`FLT/artinidele.ml`, cited once, in the proof of `ERH_HECKE_ARTIN_MATCH`.
It gives, for a character psi of the Galois group of an abelian extension
l/k of number fields, the Hecke character psi o art, art being the Artin
map of the ideles of k onto the Galois group
(`IDELIC_ARTIN_RECIPROCITY_ABELIAN` of `FLT/cft_artin.ml`,
`HCA_ARTIN_MAP_CHARACTERS` of `FLT/heckecharartin.ml`), with its local
values. `RH/erh_hecke_cft.ml` adds the form with an arbitrary arithmetic
Frobenius: the library chooses one prime of l above P, and an element with
the Frobenius congruence at another prime above P differs from the
Frobenius of the chosen prime by a conjugation, which the abelian group
does not see, and by inertia, on which psi is trivial (header of the file).
The library theorem has the largest classical development under the proof
of ERH behind it: it depends on 193 library files (the lemmas on Tate's
integral that the files of 5.3 cite depend on up to 136, and the two sets
overlap). By the headers of its files it is the cohomological route: the
first inequality from the Herbrand quotient of the idele class group
(`NUMBER_FIELD_FIRST_INEQUALITY`, `FLT/first_inequality.ml`), the second
inequality by Kummer theory (`FLT/second_inequality.ml`), local class field
theory with the Tate-Nakayama theorem (`ANT/local_reciprocity.ml`,
`Algebra/tate_nakayama.ml`), the cyclotomic case of reciprocity
(`FLT/cyclotomic_reciprocity.ml`), and the passage from cyclic to abelian
extensions (`FLT/cft_artin.ml`). It depends on Zsigmondy's theorem
(`ZSIGMONDY`, `FLT/zsigmondy.ml`), through `FLT/idelic_compositum.ml`.

The differences. The repository has reciprocity for the finite abelian
extensions and no existence theorem: no theorem of the load says that a
given finite-order Hecke character belongs to a character of an abelian
extension. For Part I this is all that is needed, as in [L]; for Corollary
1.2 it is not (sections 7.6 and 9). The two formal proofs of reciprocity
are independent developments: the second inequality is proved by Kummer
theory in the library and from L-functions in [L] (the comparison is by the
headers; the proofs were not compared).

### 5.5 The Chebotarev input: a Tauberian theorem

In [ERH]: the Chebotarev prime theorem, quoted from [LO, (1.1)] (step 7
of 4.3).

In [L]: 'chebotarev' (Primes/ChebotarevProof.lean), from the
analytic continuation of the Frobenius prime series and a theorem of
Wiener-Ikehara style (the word of its header):
Transcendence/Arith/Prime/Tauberian.lean, "A Tauberian lemma by Fourier
testing", for a Laplace transform that "extends continuously to the
closed right half-plane".

Here: `Tensor/tr_arith_prime_tauberian.ml`, one of the two foundation files
that the proof of ERH adds, has that Lean module's place with another
hypothesis and another proof:

    tr_arith_prime_pit_boundary (m:num->real) <=>
        ?f:complex->complex.
            f analytic_on {s | &1 <= Re s} /\
            !s. &1 < Re s
                ==> ((\p. Cx(m p * log(&p)) * cexp(--s * Cx(log(&p)))) sums
                     (f s + Cx(&1) / (s - Cx(&1)))) {p | prime p}

    TR_ARITH_PRIME_PIT_TAUBERIAN_WEIGHT_THETA_TENDSTO
     |- !(m:num->real) (C:real).
            tr_arith_prime_pit_tauberian_weight m C /\
            tr_arith_prime_pit_boundary m
            ==> ((\x. tr_arith_prime_pit_tauberian_theta m x / x) ---> &1)
                at_posinfinity

For a bounded nonnegative weight m on the primes whose Dirichlet series is
1/(s - 1) plus a function analytic on the closed half-plane Re s >= 1, the
sums of m(p) log p over p <= x are asymptotic to x. The proof applies the
theorem of Newman and Ingham of the library
(`NEWMAN_INGHAM_THEOREM_STRONG`, `100/pnt.ml`) to the Dirichlet series of
the coefficients T(n)/n - 1, with a Chebyshev bound from
`PRIMORIAL_LE_4_EXP` of `100/bertrand.ml`. The header gives the reason:
with f only continuous on the closed half-plane "the proof would be a
Fourier-analytic Wiener-Ikehara argument", for which the Fourier transforms
on R are not at hand; the one user has the analytic continuation, since the
Frobenius prime series continue to Re s > 1/2 (step 3 of 4.3).
`RH/erh_primes_chebotarev_proof.ml` then follows the Lean module: only the
lower bound on short logarithmic intervals is needed, and the completely
split primes come from the weight of the identity.

No density theorem of the library is used: `ANT/frobenius_density.ml`
(the Frobenius density theorem) is loaded with the libraries, and the
proof cites nothing of it.

### 5.6 Principal primes

In [ERH]: the primes that split completely in the normal closure of the
Hilbert class field, by the Chebotarev density theorem and reciprocity
(4.1).

In [L]: 'hasPrincipalPrimes' (Zeta/Principal.lean). Every open
subgroup of the ideles that contains the principal ideles contains the
uniformizers of infinitely many primes of degree one, by the
orthogonality of the Hecke characters that are trivial on the subgroup
and their Dirichlet densities ('orthogonality',
Transcendence/Arith/Prime/Density.lean); the kernel of the map to the
class group is such a subgroup.

Here: `ERH_HECKE_PRINCIPAL_PRIMES` (`RH/erh_hecke_dual.ml`), by the same
idea without densities. A character of the class group
`class_group(ring_of_integers k)` is a Hecke character that is unramified
everywhere, with Euler value at P the value at the class of P
(`ERH_HECKE_CLASS_CHARACTER`, with the map of the ideles onto the class
group, `GROUP_EPIMORPHISM_IDELE_CLASS` of `FLT/unit_ideles.ml`). The
sum over these characters of the boundary statements `ERH_HECKE_BOUNDARY`
(the degree-one prime sum of a character is 1/(s - 1) plus a function
continuous on Re s >= 1 for the trivial character, and such a function
for the others) has the term 1/(s - 1), and by orthogonality
(`ERH_HECKE_DUAL_ORTHOGONALITY`) its coefficient at p is the class number
times the number of principal places of degree one above p. If only
finitely many primes had such a place, 1/(s - 1) would be a finite
Dirichlet polynomial minus a function continuous on Re s >= 1. "Dirichlet
densities are not defined" (header of the file). The finiteness of the
class group is `FINITE_CLASS_GROUP` of `ANT/classgroup_group.ml`.

### 5.7 The Lean modules that are not ported

Of the 1,016 Lean modules in the import cone of the six modules that
'dedekindZeta_criticalLine' cites, 819 have a file here of the name that
the rule of the port gives, and 197 have none. Of these, 36 are modules of
OAI/Probability/Perceptron, which the port does not need because its
spectral books are specialized to the plane (the foundation document, 5.7),
7 are the modules of a tactic (Transcendence/Arith/Scl), and 36 are modules
of which no theorem of a top file needs anything (14 of them in
Transcendence/Arith, on gauges and on the geometry of numbers; the RH
document, section 10, has those of ExtendedRiemannHypothesis). The other
118, with 26,573 lines, are the classical theory of this section, which was
not ported:

    directory (below Transcendence/, or ExtendedRiemannHypothesis/)
                                   modules  lines  what the headers say
    Arith/Thesis                        22  5,280  Tate's thesis; Hecke
                                                   L-functions; Landau
    Arith/Local                         19  4,725  local Galois theory,
                                                   places, Frobenius
    Arith/CFT                           23  3,958  class field theory
    Arith (single modules)              10  2,971  absolute Galois groups,
                                                   S-units, Herbrand
    Arith/Adele                          5  1,773  adeles and ideles
    Arith/Place                          6  1,529  local norms, logarithms
    Arith/Prime                          5  1,366  densities of Hecke
                                                   characters, Chebotarev
    PeriodRelations/Frobenius            4  1,254  character sums at primes
    PadicLogarithms/Log                  6    864  the p-adic logarithm
    MixedTate/Rankin                     2    756  fundamental domains
    Shared                               2    641  cyclotomic characters,
                                                   Gaussian waves
    Arith/Cyclo                          3    405  cyclotomic idele
                                                   characters
    Torsion                              2    275  profinite integers
    Arith/Artin                          1    162  Dedekind zeta and ideals
    Zeta (ExtendedRiemannHypothesis)     6    360  continuation, reflection,
                                                   principal primes
    Primes/Hecke.lean                    1    225  the prime series of 5.1
    LFunction/ClassFieldTheory.lean      1     29  'classFieldTheory'

The last three rows are the Lean modules whose statements the nine files
`RH/erh_hecke_*.ml` prove. What takes the place of the others is the
library of 5.2; no file of the repository corresponds to a single one of
them.

## 6. The two bounds for a number field

The RH document follows the proofs of the arithmetic bound and of the
geometric lower bound for K = Q, with their places in [ERH] (Theorems
5.5 and 5.6; Parts II to VI of the paper) and their departures from the
paper, which are those of [L]. For a number field the chains are the
same, with the general versions of 3.3. This section says only what the
field changes. In [ERH] nothing changes: the paper states and proves
both theorems for regular data over a Galois field K from the start. In
[L] there is one statement for all fields ('ArithmeticBound' and
'arithmeticBound' of Activation/Statement.lean and
Activation/Theorem.lean; 'GainLowerBound' and 'gainLowerBound' of
Comparison/Gain.lean and Comparison/UnboundedGain.lean), and the
general versions here are its ports.

### 6.1 The arithmetic bound

`ERH_ARITHMETIC_BOUND` (`RH/erh_activation_theorem.ml`; its statement is
described in 3.1). The header of [L]: "It gives an upper bound of five for
the gain per lane", which is all that the comparison needs. The files are
the 27 files `RH/erh_activation_*.ml` and, for the definitions of the
comparison, `RH/erh_comparison_*.ml`. What the field changes, by their
headers:

- The prices. H is the cold price of `RH_COLD_PRICE_EXISTS_PF` on the
  algebraic numbers, restricted to k along the inclusion
  (`RH_COLD_PRICE_RESTRICT`); its product formula at k
  (`rh_cold_price_product_formula_at`) is the estimate over the finite
  places of k with their weights `tr_arith_place_weight` and the
  infinite places of k. Jq is its reduction at the digit prime, along
  the residue map of the digit prime
  (`RH_COLD_PRICE_PRODUCT_FORMULA_AT_EXISTS_REDUCTION`). For Q the field
  is `subfield_generated complex_ring {}` and the reduction is that of Z
  modulo q.
- The coefficients. Signals, sensors and arrays have coefficients in the
  integers of k (`ring_of_integers k`, a subring of k on the same type)
  where the files for Q have integers; the archimedean accounts sum
  over the infinite places of k
  (`RH/erh_activation_arch_product_formula.ml`,
  `RH/erh_activation_sensor_product_formula.ml`).
- The Frobenius. The tag test is invoked at a finite place v of k and a
  spectral algebra over the residue field at v, with the reduction
  twisted by the Galois element h whose inverse is the Frobenius at v
  (`ERH_ACTIVATION_LOW_SENSORS_PASS`, `RH/erh_activation_low_test.ml`);
  the outputs that pass the test are the conjugates h o y. This is the
  test of [ERH], Definition 5.3; the paper remarks after it that the use
  of h "is dictated by the congruence" h(x)^p = x modulo the chosen
  place. For Q the group is trivial and the residue fields are the
  rings `integer_mod_ring p`; here they are quotient rings of the
  integers of k, on the type of sets of complex numbers, whence the
  phantom type of 3.1.
- The places of the high sensors. `ERH_ACTIVATION_HIGH_SELECT_PLACES`
  (`RH/erh_activation_high_places.ml`) assigns places and tags above the
  primes of two bands, "with a different tag and a different Frobenius
  rule for each band" (header): the places with Frobenius h^-1 at the
  core band, and all places above completely split primes at the boost
  band. These are the two collections of primes of [ERH], Section 12.2.
  For Q the places are the primes, with weight 1.
- The Chebotarev input. The high law uses the first part of
  `erh_primes_chebotarev` (the weight of a band;
  `RH/erh_activation_high_bridge.ml`), and the final estimate takes
  from the second an auxiliary completely split prime p, for the
  extraction law, with a reduction of the integers of k onto
  `integer_mod_ring p` (`ERH_PRIMES_SPLITS_EXISTS_MAP`). For Q both come
  from `RH_PRIMES_CHEBOTAREV`.

Unchanged, and cited as they stand: the sector, Bose and mask laws, the
local inequality at p with the integrality of the Dwork and Artin-Hasse
series, the transfer theorem and the penalty bound (3.3). By the count of
section 10 `ERH_ARITHMETIC_BOUND` depends on 573 files,
`RH_ARITHMETIC_BOUND` on 553.

### 6.2 The geometric lower bound

`ERH_GAIN_LOWER_BOUND` (`RH/erh_comparison_unbounded_gain.ml`; displayed in
3.1) holds for every number field `kh:A ring` on any type, every digit
prime with q >= 1000000, all scale parameters and every pair of cold prices
over kh and over `integer_mod_ring q`: the construction does not use the
product formula. [L] says of 'GainLowerBound', relative to [ERH], Theorem
5.6: "Arbitrary number field; arbitrary pair of cold plane prices suffice
here", and "We state arbitrarily large gain rather than an explicit growth
rate". The chain is that of the RH document: `ERH_HAS_DIGIT_CIRCUITS` from
the digit theorem `ERH_CLOCK_DIGIT`, which rests on the pulse theorem
`ERH_RESONANCE_PULSE`, the splitting theorem `ERH_FAN_SPLITTING` and the
construction of the high digits `ERH_CLOCK_UPGRADE_DIGIT`; then the
assembly `ERH_DIGIT_SUM_UNBOUNDED_GAIN_OF_DIGIT_CIRCUITS`. The files are
`RH/erh_resonance_*.ml` (16 files), `RH/erh_clock_*.ml` (16 files),
`RH/erh_digit_sum_*.ml` (6 files), `RH/erh_reflection_*.ml` (5 files) and
the eight files `RH/erh_primes_digit_*.ml`. What the field changes, by
their headers:

- The digits. An output is rep m of the first m digits plus beta m
  times the representative of a box of further digits (header of
  `RH/erh_digit_sum_diagonal.ml`), with rep and beta of the digit
  prime: representatives of the residues modulo the powers of the
  principal prime and generators of these powers. The estimates on
  generators, representatives and exact quotients are in
  `RH/erh_primes_digit_basic.ml`; the residue ring of the j-th power is
  Z/q^j, and each new layer is an additive copy of the residue field
  (`RH/erh_primes_digit_residue.ml`).
- The widths. A bound on a signal is a bound on its absolute values at
  all complex embeddings (`erh_width_le`, the "log width" of [ERH],
  Section 3.6), and the passage between such bounds and bounds on
  integer coordinates in a basis costs a constant that depends on the
  field (`RH/erh_primes_digit_coord.ml`). So the binary split of the
  fan holds "for all Q beyond a constant depending on K" (header of
  `RH/erh_reflection_fan_binary.ml`).

Unchanged, and cited as they stand: the saturation bound
`RH_RESONANCE_PULSE_SATURATION`, the mirror bound
`RH_REFLECTION_MIRROR_MIRROR_BOUND`, the rulebook of probes and the
theorems on reads (3.3). By the count of section 10 `ERH_GAIN_LOWER_BOUND`
depends on 588 files, `RH_GAIN_LOWER_BOUND` on 550.

## 7. The forms of GRH

Each of the six top files of 1.2 loads `RH/extended_riemann_hypothesis.ml`
and derives the theorems of 1.2 from `ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE`
(the theorem on the trivial zeros takes from it only that g(1) is not 0:
7.3). None goes back into the argument of sections 3 to 6; each adds
classical facts of the libraries. Together they add 14 files to the load:
themselves, the four files `RH/erh_grh_*.ml`, and four library files.

In the sources. [ERH], Corollary 1.2, and its proof at the end of
Section 20.8: by class field theory a finite-order Hecke character over
k is realized by a character of a finite abelian extension K/k; zeta_K
is the product of the primitive Hecke L-functions of the characters of
Gal(K/k), all holomorphic in the strip, so a strip zero of a factor is a
zero of zeta_K; omitting finitely many Euler factors adds zeros only on
Re s = 0; and for an Artin L-function, Brauer induction [Br] writes it
as a product of such Hecke L-functions over intermediate fields with
integral exponents, so its strip zeros and poles are on the line.
[L]: 'exists_heckeLFunction' and 'exists_artinLFunction' (Main.lean),
from 'heckeCriticalStrip_of_criticalLine' and
'artinCriticalStrip_of_criticalLine' (LFunction/CriticalStrip.lean); by
the header of LFunction/Orders.lean the first uses global class field
theory to pass from a Hecke character to a Galois character and the
abelian factorization over its cyclic field, the second Brauer
induction. The forms of Formal Conjectures (FormalConjectures.lean) are
derived from these: GRH for primitive Dirichlet characters from the
theorem on Artin L-functions, applied to the one-dimensional
representation of Gal(Q(zeta_q)/Q) that belongs to the character
('cyclotomicRep', 'regularOffLine'), and ERH for all continuations from
the uniqueness of analytic continuation.

### 7.1 Dirichlet L-functions (`RH/grh_main.ml`)

`ERH_GRH_DIRICHLET_L_CRITICAL_LINE` (displayed in 1.2). Let K be the
field generated in C by z = exp(2 pi i/q), a number field
(`ERH_GRH_CYCLO_FACTS`). For Re s > 1 (`ERH_GRH_CYCLO_FACTOR`,
`RH/erh_grh_factor.ml`)

    zeta_K(s) = E(s) * the product of dirichlet_lfunction q c s
                       over all Dirichlet characters c mod q,

where E(s) is the product of the Euler factors 1/(1 - N(P)^-s) of K at
the places P above the primes that divide q; E is holomorphic on
Re s > 0 (`ERH_GRH_EULER_LOCAL_HOLOMORPHIC`). The factorization is local:
at a prime p that does not divide q, the product of the 1 - N(P)^-s over
the places above p equals the product of the 1 - c(p) p^-s over the
characters (`ERH_GRH_CYCLO_LOCAL`),
by the decomposition of primes in cyclotomic fields
(`CYCLOTOMIC_FIELD_PRIME_DECOMPOSITION` of `ANT/cyclotomic_split.ml`: p
has residue degree f, the order of p modulo q) and the identity
`ERH_GRH_CHARPROD`: the product of the 1 - c(p) y over the characters is
(1 - y^f)^(phi(q)/f). The Euler product of zeta_K over the places is
that of the L-function of the trivial Hecke character of K (5.1). Then

    ERH_GRH_ZERO_TRANSFER
     |- !g e (L:A->complex->complex) X.
         g holomorphic_on (:complex) /\
         (!s. &0 < Re s /\ Re s < &1 /\ g s = Cx(&0) ==> Re s = &1 / &2) /\
         FINITE X /\ e holomorphic_on {s | &0 < Re s} /\
         (!x. x IN X
              ==> L x holomorphic_on ({s | &0 < Re s} DELETE Cx(&1))) /\
         (!s. &1 < Re s
              ==> g s = e s * (s - Cx(&1)) * cproduct X (\x. L x s))
         ==> !x s. x IN X /\ &0 < Re s /\ Re s < &1 /\ L x s = Cx(&0)
                   ==> Re s = &1 / &2

with g the entire function that `ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE`
gives for K: the identity holds on Re s > 0 off 1 by analytic
continuation, and a strip zero of a factor is a zero of g.

Against the sources. The factorization is that of the proof of [ERH],
Corollary 1.2, for the abelian extension Q(zeta_q)/Q, with the
decomposition law of cyclotomic fields in the place of class field
theory, and with all characters mod q, primitive or not (the factor E
takes the primes that divide q). The step from ERH cites no theorem of
class field theory and no Artin L-function: `ERH_GRH_CYCLO_FACTOR` and
`ERH_GRH_ZERO_TRANSFER` do not depend on `ARTIN_HECKE_CHARACTER_PAIR`.
(ERH itself does, through Part I: 5.4.) [L] takes the opposite way,
through its theorem on Artin L-functions, and so through Brauer
induction and the full correspondence of class field theory.

The same file has four more theorems. `ERH_GRH_PRIMITIVE_L_CRITICAL_LINE`
is the special case of primitive characters (`primitive_character`,
`Sieve/characters.ml`). At q = 1 the character is constantly 1 and its
L-function is `riemann_zeta` (`DIRICHLET_LFUNCTION_TRIVIAL`), which gives

    ERH_GRH_RIEMANN_ZETA_ZEROS
     |- !s. riemann_zeta s = Cx(&0) /\ ~(?n. 1 <= n /\ s = --Cx(&(2 * n)))
            ==> Re s = &1 / &2

and `ERH_GRH_RIEMANN_HYPOTHESIS` (the same with the zeros excluded as
s = -2(n + 1), the form of [L]); that the zeros in question lie in
the strip comes from `RH_NONTRIVIAL_ZERO_IN_STRIP` and
`RH_RATIONAL_ZETA_EQ_0_LEFT` of `RH/rh_rational.ml` (which use the
functional equation of the library) and from `ZETA_NONZERO` of
`100/pnt.ml`. These two theorems are the Riemann hypothesis for all
zeros of the zeta function. Here they are consequences of ERH:
they are derived from `ERH_GRH_DIRICHLET_L_CRITICAL_LINE`, and
`RH/riemann_hypothesis.ml` is not loaded. (That file derives the statement of
`ERH_GRH_RIEMANN_HYPOTHESIS` from its theorem for the strip, under the
name `RH_MAIN_RIEMANN_ZETA_ZEROS`: the RH document, section 1.) And

    ERH_GRH_DEDEKIND_ZETA_CRITICAL_LINE_ALL
     |- !(k:A ring) g.
         number_field k /\ g holomorphic_on (:complex) /\
         (!s. &1 < Re s ==> g s = (s - Cx(&1)) * dedekind_zeta k s)
         ==> ~(g(Cx(&1)) = Cx(&0)) /\
             !s. &0 < Re s /\ Re s < &1 /\ g s = Cx(&0) ==> Re s = &1 / &2

says that the statement of ERH holds for every entire continuation, not
only for the one that the theorem gives: two continuations agree on
Re s > 1, hence everywhere (`ANALYTIC_CONTINUATION`). This is the step of
'extended_riemann_hypothesis' in [L].

### 7.2 Consequences for Dirichlet L-functions (`RH/grh_lfun.ml`)

With the theorems of `Sieve/lfun_continuation.ml` (the nonvanishing for
Re s >= 1, the Dirichlet series for Re s > 0, the zeros of primitive
L-functions for Re s <= 0 from their functional equation, induced
characters):

    ERH_GRH_DIRICHLET_L_NONZERO
     |- !q c s. dirichlet_character q c /\ ~(q = 0) /\ &1 / &2 < Re s /\
                (~(c = chi_0 q) \/ ~(s = Cx(&1)))
                ==> ~(dirichlet_lfunction q c s = Cx(&0))

    ERH_GRH_PRIMITIVE_L_ZEROS
     |- !q c s. primitive_character q c /\ ~(q = 0) /\
                dirichlet_lfunction q c s = Cx(&0)
                ==> Re s = &1 / &2 \/
                    (c(q - 1) = Cx(&1) /\ ?n. s = --Cx(&(2 * n))) \/
                    (c(q - 1) = --Cx(&1) /\ ?n. s = --Cx(&(2 * n + 1)))

    ERH_GRH_DIRICHLET_L_ZEROS
     |- !q c s. dirichlet_character q c /\ ~(q = 0) /\
                dirichlet_lfunction q c s = Cx(&0)
                ==> Re s = &1 / &2 \/ Re s = &0 \/ ?n. s = --Cx(&n)

    ERH_GRH_DIRICHLET_SERIES_CRITICAL_LINE
     |- !q c s. dirichlet_character q c /\ ~(c = chi_0 q) /\
                &0 < Re s /\ Re s < &1 /\
                ((\n. c n / Cx(&n) cpow s) sums Cx(&0)) (from 1)
                ==> Re s = &1 / &2

The first: no zero with Re s > 1/2 (for the principal character
`chi_0 q` the point 1 is excepted, where the function has its pole; by
`ERH_GRH_PRINCIPAL_L_1_NONZERO` the value of `dirichlet_lfunction` there,
the finite part, is not 0 either). The second: every zero of the
L-function of a primitive character off the line is a trivial zero,
-2n for an even and -(2n + 1) for an odd character, the parity being
the value at q - 1; this is the form of 'generalized_riemann_hypothesis'
(FormalConjectures.lean), whose set 'trivialZeros' for q = 1 is that of
`ERH_GRH_RIEMANN_ZETA_ZEROS`. The third, for all characters: the zeros
off the line are nonpositive integers or lie on Re s = 0, where the
Euler factors at the primes dividing q of an imprimitive character
vanish (`DIRICHLET_LFUNCTION_INDUCED`). The fourth is stated with the
convergent series alone, for a nonprincipal character, with no
reference to a continuation; `ERH_GRH_DIRICHLET_SERIES_NONZERO` is the
series form of the first. None of these has a counterpart in [ERH].

### 7.3 All zeros of a Dedekind zeta function

`RH/grh_strong_erh.ml` and `RH/grh_sharp_zero.ml` prove:

    ERH_GRH_DEDEKIND_ZETA_ZEROS
     |- !(k:A ring) g.
            number_field k /\ g holomorphic_on (:complex) /\
            (!s. &1 < Re s ==> g s = (s - Cx(&1)) * dedekind_zeta k s)
            ==> !s. g s = Cx(&0) ==> Re s = &1 / &2 \/ ?n. s = --Cx(&n)

    ERH_GRH_DEDEKIND_ZETA_TRIVIAL_ZEROS
     |- !(k:A ring) g.
            number_field k /\ g holomorphic_on (:complex) /\
            (!s. &1 < Re s ==> g s = (s - Cx(&1)) * dedekind_zeta k s)
            ==> (!n. 1 <= n
                     ==> (g(--Cx(&n)) = Cx(&0) <=>
                          EVEN n \/ ~(complex_infinite_places k = {}))) /\
                (g(Cx(&0)) = Cx(&0) <=> 2 <= CARD(infinite_places k))

Every zero of every entire continuation of (s - 1) zeta_k(s) is on the
line or is a nonpositive integer; -n, n >= 1, is a zero exactly when n
is even or k has a complex place, and 0 is a zero exactly when k has at
least two infinite places. Together the two theorems give all zeros of
all Dedekind zeta functions.

The proofs (headers of the two files and of `RH/erh_grh_tate.ml`,
`RH/erh_grh_sharp.ml`): the strip is ERH; there is no zero on Re s >= 1
(`ERH_HECKE_L_NONVANISHING` for the trivial character, and g(1) is not 0);
on Re s <= 0 the continuation is Q Zt, where Zt is entire (s (s - 1) times
the zeta integral of the standard function, continued) and Zt(1 - s) is a
multiple of Zt(s), and where Q s = 1/(c0 G(s) s) off 0, with G the Gamma
factor `erh_tate_arch_gamma k {}`. A zero of Zt at s would give the zero 1
- s with Re(1 - s) >= 1, so a zero s other than 0 is a zero of Q, that is,
a pole of G (`ERH_GRH_CONTINUATION_LEFT_ZEROS`); the poles of G are known
(`ERH_GRH_GAMMA_ZEROS`: in HOL Light `cgamma` is 0 at its poles). At 0 the
order of 1/G is the number of infinite places, and Q(0) = 0 exactly when
there are at least two (`ERH_GRH_SHARP_Q_AT_0`). The theorem of 5.3 on the
trivial character does not export the formula for Q, nor that Q and Zt are
entire; the files `RH/erh_grh_tate.ml` and `RH/grh_sharp_zero.ml` repeat
its proof with these conjuncts added (`ERH_GRH_TATE_TRIVIAL_DATA`,
`ERH_GRH_SHARP_TRIVIAL_DATA`). The second theorem is a classical fact that
does not rest on the critical line: of the theorem of
`RH/extended_riemann_hypothesis.ml` its proof uses that g(1) is not 0, and
"its statement on the critical line is not used here" (header of
`RH/grh_sharp_zero.ml`).

The statements of [ERH] and of [L] on Dedekind zeta functions
(Theorem 1.1; 'dedekindZeta_criticalLine', 'extended_riemann_hypothesis')
concern the strip; these two theorems have no counterpart there.

### 7.4 Hecke characters of Q (`RH/grh_hecke_rat.ml`)

    ERH_GRH_HECKE_RAT
     |- !(om:real_adele->complex)
         s. finite_order_hecke_character rational_field om /\
            &0 < Re s /\ Re s < &1 /\
            erh_hecke_l rational_field om {} s = Cx(&0)
            ==> Re s = &1 / &2

For every finite-order Hecke character of Q (`rational_field`, the
rationals inside the reals; `real_adele` is the type abbreviation of
`FLT/ratidele.ml` for the type of an adele of a field of real numbers) the
strip zeros of its L-function of 5.1 are on the line. The proof goes
through 7.1: by
`FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR` of
`FLT/dirichletidele.ml` the character is that of a Dirichlet
character c modulo some N on the ideles; the Euler products of the two
L-functions agree outside the finitely many primes that divide N or
where om is ramified, so the two functions differ by finitely many
Euler factors, on C minus 1 by the identity theorem
(`ERH_GRH_HECKE_RAT_DIRICHLET_IDENTITY`); these factors do not vanish in
the strip. No extension field occurs in the statement or in the proof.

### 7.5 Abelian extensions (`RH/grh_abelian.ml`)

    ERH_GRH_HECKE_ABELIAN
     |- !(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) om s.
            number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
            galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
            group_homomorphism(galois_group(k,l) h,unit_group complex_ring)
                              psi /\
            finite_order_hecke_character k om /\
            FINITE {P | P IN tr_arith_fin_place k /\
                        ~(erh_hecke_euler k om P =
                          artin_local_value (k,l) h psi P)} /\
            &0 < Re s /\ Re s < &1 /\ erh_hecke_l k om {} s = Cx(&0)
            ==> Re s = &1 / &2

    ERH_GRH_ARTIN_ABELIAN
     |- !(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex).
            number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
            galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
            group_homomorphism(galois_group(k,l) h,unit_group complex_ring)
                              psi
            ==> ?f. (!z. ~(z = Cx(&1)) ==> f analytic_on {z}) /\
                    ((?g. g IN group_carrier(galois_group(k,l) h) /\
                          ~(psi g = Cx(&1)))
                     ==> f holomorphic_on (:complex)) /\
                    (!s. &1 < Re s
                         ==> f s = artin_abelian_lseries (k,l) h psi s) /\
                    (!s. &0 < Re s /\ Re s < &1 /\ f s = Cx(&0)
                         ==> Re s = &1 / &2)

For a finite abelian extension l/k of number fields and a character psi
of its Galois group: a finite-order Hecke character of k whose Euler
values are the Artin local values of psi (`artin_local_value`,
`FLT/artinabelian.ml`: psi of the Frobenius where psi is unramified,
and 0 elsewhere) at all but finitely many places has its strip zeros on
the line; and the abelian Artin L-series of psi
(`artin_abelian_lseries`, the Dirichlet series of the library) has a
continuation, analytic off 1 and entire if psi is not trivial, whose
strip zeros are on the line.

The proof is that of [ERH], Corollary 1.2, for the given extension.
`ERH_HECKE_ARTIN_MATCH` gives every character chi of the Galois group a
Hecke character OM chi with the Artin local values at every place. At a
place P of k where all characters are unramified, the product of the
1 - N(Q)^-s over the places Q of l above P is the product of the
1 - chi(Frob_P) N(P)^-s over the characters (`ERH_GRH_ABELIAN_LOCAL`,
`RH/erh_grh_abelian_local.ml`: the places above P are conjugate, their
residue degree is the order of the Frobenius, and the identity of 7.1
for the characters of a finite abelian group). Hence, for Re s > 1,
zeta_l(s) is the product of the L-functions of the OM chi times a
factor from the finitely many ramified places that is holomorphic on
Re s > 0 (`ERH_GRH_ABELIAN_FACTOR`), and `ERH_GRH_ZERO_TRANSFER` with ERH
for l puts the strip zeros of every factor on the line. The Artin
L-series is the Euler product with the same factors
(`ARTIN_ABELIAN_LSERIES_SUMMABLE_NONZERO_EULER_PRODUCT` of
`FLT/artinlmul.ml`).

Against the sources. What [ERH] and [L] have and this repository does not
is the first sentence of the proof of Corollary 1.2, the existence theorem
of class field theory: that every finite-order Hecke character of k belongs
to a character of some finite abelian extension. So the hypothesis of
`ERH_GRH_HECKE_ABELIAN` names the extension and the character, and for a
number field other than Q it is not proved here that all finite-order Hecke
L-functions have their strip zeros on the line. Nonabelian Artin
L-functions, and so Brauer induction, do not occur. The statements also
differ in form from 'exists_heckeLFunction' and 'exists_artinLFunction'
(Main.lean), which give continuations for every finite set of omitted Euler
factors and say of them that they are analytic and not zero off the line in
the strip ('RegularOffCriticalLine', LFunction/EulerFactors.lean).

### 7.6 Summary

    theorem                                  zeros of           from ERH and
    ERH_GRH_DIRICHLET_L_CRITICAL_LINE        L(s,c), strip      Q(zeta_q)
    ERH_GRH_RIEMANN_ZETA_ZEROS               zeta, all          functional eq.
    ERH_GRH_PRIMITIVE_L_ZEROS                primitive L, all   functional eq.
    ERH_GRH_DIRICHLET_L_ZEROS                L(s,c), all        induced chars
    ERH_GRH_DEDEKIND_ZETA_CRITICAL_LINE_ALL  zeta_k, strip      identity thm
    ERH_GRH_DEDEKIND_ZETA_ZEROS              zeta_k, all        Tate's integral
    ERH_GRH_DEDEKIND_ZETA_TRIVIAL_ZEROS      zeta_k, trivial    Gamma factor
    ERH_GRH_HECKE_RAT                        Hecke L over Q     ideles of Q
    ERH_GRH_HECKE_ABELIAN                    Hecke L of l/k     reciprocity
    ERH_GRH_ARTIN_ABELIAN                    Artin L of l/k     reciprocity

(The second column says whose zeros the theorem places, and where: in
the strip, or all of them; the third names the classical fact that is
added to ERH. For the first eight rows the field of ERH is a cyclotomic
field or the given field; for the last two it is the upper field l.)

By the count of section 10 the theorems of each file depend, beyond what
the theorems of `RH/extended_riemann_hypothesis.ml` depend on, on
definitions and theorems of 28 files (`RH/grh_main.ml`), 40
(`RH/grh_lfun.ml`), 3 (`RH/grh_strong_erh.ml`), 5 (`RH/grh_sharp_zero.ml`),
31 (`RH/grh_hecke_rat.ml`) and 10 (`RH/grh_abelian.ml`).

## 8. What the proof rests on, and what it does not use

By the count of section 10 the theorem
`ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE` depends on 1,155 files, and
`RH_MAIN_RIEMANN_HYPOTHESIS` on 892. They divide as follows (8.1 says what
the foundation is; the files of the proof of RH are the files of `RH/` that
`RH/riemann_hypothesis.ml` loads, the 123 files of ERH those of 3.4):

    files used by the proof of      ERH      RH
    the foundation                  259     257
    the files of the proof of RH    496     538
    the 123 files of ERH            115       -
    the libraries                   285      97

So what ERH adds to RH is small among the files of the proofs and large
in the libraries.

### 8.1 What it takes from the foundation

The foundation is the tensor and price calculus on which the proofs of this
repository stand; the foundation document describes it. It is the directory
`Tensor/`: the files `tr_*.ml` and `lib_*.ml` that a path loads, and those
files `rh_*.ml` and `oai_*.ml` that at least two of the three paths load
that stand on it directly (the RH family, abc, Beal), most of them the
price layer `Tensor/rh_price_*.ml`: 284 files. The proof of ERH uses it in
two ways.

Through the files of the proof of RH, which it loads (3.4). The load of
`RH/extended_riemann_hypothesis.ml` has the 263 files of the foundation
that the load of `RH/riemann_hypothesis.ml` has, and two more:
`Tensor/tr_arith_place_below.ml` (the finite places above a rational prime;
the proof of Beal's conjecture loads it too) and
`Tensor/tr_arith_prime_tauberian.ml` (the Tauberian theorem of 5.5), which
no other path loads. What the proof of RH takes from the foundation is said
in the RH document and in the foundation document.

Directly. The 123 files of ERH cite 170 definitions and theorems of the
foundation, in 20 files:

- The vocabulary: the type `idx` of codes for finite index sets with its
  codes for pairs, products, sums and functions (`ixpair`, `ixprod`,
  `ixsum`, `ixfun`; `Tensor/tr_basic.ml`); layouts; views and their
  operations (`rh_view_carrier`, `rh_view_sup`, `rh_view_copy`,
  `rh_view_comap`, `Tensor/rh_price_view_defs.ml`) with the price of the
  center of a view (`rh_price_center`, `Tensor/rh_price_view_cost.ml`);
  prices (`rh_price`, `rh_plane_price`, `rh_flex_price`, `rh_cold_price`,
  `Tensor/rh_price_defs.ml`) and the product formula as a property of a
  cold price (`rh_cold_price_product_formula`,
  `rh_cold_price_product_formula_at`, `rh_cold_price_sample`,
  `Tensor/rh_price_product_formula.ml`); the finite places of a number
  field with their residue primes, ramification indices, degrees and
  weights (`tr_arith_fin_place`, `tr_arith_fin_place_res_prime`,
  `tr_arith_fin_place_e`, `tr_arith_fin_place_f`, `tr_arith_place_weight`,
  `tr_arith_p_place`, `tr_arith_fin_place_comap`,
  `Tensor/tr_arith_place_defs.ml`); the extended reals
  (`Tensor/lib_ereal.ml`) and the logarithm `lib_rlog`
  (`Tensor/lib_real_log.ml`).
- One deep theorem:

      RH_COLD_PRICE_EXISTS_PF
       |- ?H:(real^2)layout->(idx->complex)->real option.
              rh_cold_price algebraic_numbers H /\
              rh_cold_price_product_formula algebraic_numbers H

  (`Tensor/rh_price_global.ml`: one cold price on the algebraic numbers
  with the product formula for all number fields inside them). It is cited
  once, in the proof of `ERH_ARITHMETIC_BOUND`, and restricted to the field
  at hand (`RH_COLD_PRICE_RESTRICT`, `Tensor/rh_price_restrict.ml`); it
  depends on 218 files of the foundation (the count of section 10 has two
  files of the proof of RH as well, `RH/rh_pressure_pl_basic.ml` and
  `RH/rh_pressure_pl_pair.ml`, for a variable that has the name of a type
  of those files: nothing of them is used). Its reduction at the digit
  prime, `RH_COLD_PRICE_PRODUCT_FORMULA_AT_EXISTS_REDUCTION`, is in
  `RH/rh_price_residue.ml`, which only the proofs of RH and ERH load: by
  the rule above it is a file of the proof of RH (8.2), and the RH document
  has its statement.
- The Tauberian theorem
  `TR_ARITH_PRIME_PIT_TAUBERIAN_WEIGHT_THETA_TENDSTO` of 5.5 with its
  three definitions, and three lemmas on the places above a rational
  prime (`TR_ARITH_MEM_P_PLACES`, `TR_ARITH_P_PLACES_NONEMPTY`,
  `TR_ARITH_CARD_P_PLACES_LE`; `Tensor/tr_arith_place_below.ml`).

How the four inputs of the comparison use the foundation:
`ERH_ARITHMETIC_BOUND` depends on 234 files of it, and
`ERH_GAIN_LOWER_BOUND` on 91. The two prime inputs use of it only the
places of a number field (`Tensor/tr_arith_place_defs.ml` and three files
beside it), the Tauberian theorem and `Tensor/tr_basic.ml`: 6 files for
`ERH_PRIMES_PRIME_TARGET` and 5 for `ERH_HAS_DIGIT_PRIMES`. No file of
tensors or prices is among them.

### 8.2 What it takes from the files of the proof of RH

The 123 files cite 1,078 definitions and theorems in 217 files of the proof
of RH: the theorems of 3.3 that do not depend on the field, and the parts
of the files for Q that their general versions reuse. The largest
developments behind single citations are the saturation bound
(`RH_RESONANCE_PULSE_SATURATION` depends on 194 files of the proof of RH)
and the envelope law of the local data (`RH_LOCAL_DATA_ENVELOPE`,
`RH/rh_pressure_exchange_envelope.ml`: on 121). Of the four inputs, the
digit primes use no file of the proof of RH (`ERH_HAS_DIGIT_PRIMES` depends
on 15 of the 123 files of ERH and on none of the files of the proof of RH),
and the prime target depends on 24 of them: 20 of the 35 files
`RH/rh_primes_*.ml` (bands and scales, the Gaussian kernel and its contour,
the selection, the rounding), `RH/rh_rectangle.ml`,
`RH/rh_zeta_riemann_real.ml`, `RH/rh_dedekind_zeta.ml` and
`RH/rh_rational.ml`.

### 8.3 What it takes from the libraries

The 123 files cite 1,285 definitions and theorems in 115 library files: 556
in Multivariate/ (complex analysis, topology, integration), 401 in Library/
(rings, groups, fields, Galois theory), 117 in ANT/, 211 in `FLT/`, and a
few others (a name that two files bind is counted with each).
(`Tensor/tr_arith_prime_tauberian.ml`, a file of the foundation by the rule
of 8.1, cites `100/pnt.ml` and `100/bertrand.ml`.) The theorems of
substance among them, by section:

- 3.2: `COMPLEX_EMBEDDINGS_NONEMPTY` (`ANT/complex_embeddings.ml`).
- 4.3: `FINITE_GALOIS_SUBFIELDS_FINITE` and `GALOIS_GROUP_FIXED_FIELD`
  (`Library/galois.ml`), the field `algebraic_numbers`
  (`ANT/algebraic_numbers.ml`), the Frobenius elements of
  `ANT/nf_decomposition.ml` (`NUMBER_FIELD_FROBENIUS_ELEMENT_Q`), the
  finiteness of the ramified primes (`NUMBER_FIELD_FINITE_RAMIFIED_PRIMES`,
  `ANT/ramification.ml`), and the unit theorem
  (`NUMBER_FIELD_FUNDAMENTAL_UNITS`, `ANT/unit_theorem.ml`).
- 5.3: Hecke characters (`FLT/heckechar.ml`); the Haar measures of
  the adeles and ideles (`ADELE_RING_HAAR_EXISTS`,
  `EXISTS_HAAR_MEASURE_IDELE_NUMBER_FIELD`); the lemmas of
  `FLT/tateglobal_zeta.ml`, `FLT/tateglobal_standard.ml` and
  `FLT/tateglobal_euler.ml` on Tate's integral; the Euler product
  `DEDEKIND_ZETA_EULER_PRODUCT`.
- 5.4: `ARTIN_HECKE_CHARACTER_PAIR`.
- 5.5: `NEWMAN_INGHAM_THEOREM_STRONG`, through the Tauberian file.
- 5.6: `FINITE_CLASS_GROUP`, `GROUP_EPIMORPHISM_IDELE_CLASS`.

How the 191 library files that ERH uses and RH does not divide:
`ARTIN_HECKE_CHARACTER_PAIR` depends on 123 of them and the four theorems
on Hecke L-functions of 5.1 (existence, order at 1, nonvanishing,
reflection) on 92; 27 are behind both, and 3 behind neither. Class field
theory is the larger part of the classical theory under the proof, although
the proof uses one theorem of it.

### 8.4 The two proofs of the Riemann hypothesis

`RH_MAIN_RIEMANN_HYPOTHESIS` and `ERH_MAIN_RIEMANN_HYPOTHESIS` have the
same statement and different classical inputs (a remark of this document,
from the count of section 10). The proof for K = Q takes from the libraries
the functional equation of the Riemann zeta function
(`RIEMANN_ZETA_FUNCTIONAL_EQUATION`), its nonvanishing on Re s >= 1
(`ZETA_NONZERO`), Mertens's theorem (`MERTENS_LIMIT`) and Bertrand's
postulate (`BERTRAND`); the RH document says where.
`ERH_MAIN_RIEMANN_HYPOTHESIS` depends on none of the four, and on no
theorem of `Multivariate/zeta_functional_equation.ml`. In their places
stand, for the field Q as for every other: the functional equation of
Tate's integral for the trivial character (the reflection), the 3-4-1
argument for Hecke L-functions (nonvanishing), the Tauberian theorem (the
Chebotarev input), and the class group characters (the digit primes). It
depends on `ARTIN_HECKE_CHARACTER_PAIR` as well, although for Q the Galois
group is trivial: the proof is one proof for all fields. Of the Riemann
zeta function itself the second proof uses the definition, the Dirichlet
series and the holomorphy off 1 (`Multivariate/zeta.ml`), to identify it
with the zeta function of the rationals inside C, and that it has no zero
on the real segment (1/2,1) (`RH_RIEMANN_ZETA_REAL_NE_ZERO`).

### 8.5 Not used

- Of class field theory: only the theorem of 5.4, for finite abelian
  extensions. No existence theorem, no Brauer induction, no nonabelian
  Artin L-function.
- Of Hecke and Tate theory: only finite-order characters; no functional
  equation for a nontrivial character (4.4).
- No theorem on modular forms or on automorphic forms of GL2, although 80
  files of these subjects are loaded (62 of `FLT/` and the 18 of
  `Modular/`; 5.2). `RH/erh_grh_factor.ml` has two lemmas of its own on
  cyclotomic fields (`ERH_GRH_ZETA_ORDER` and `ERH_GRH_CYCLO_FACTS`) so as
  not to load the files on modular forms for them (its header).
- No density theorem of the library (5.5), no explicit formula with a
  count of zeros, no probability space (the RH document).
- The six files of section 7 use more of the classical library: the
  functional equations of the Riemann zeta function and of Dirichlet
  L-functions and the theory of primitive characters
  (`Multivariate/zeta_functional_equation.ml`,
  `Sieve/lfun_continuation.ml`), Dirichlet characters as characters of the
  ideles of Q (`FLT/dirichletidele.ml`), and the Euler products of abelian
  Artin L-series (`FLT/artinlmul.ml`).

## 9. What is not proved

- Of [ERH], Corollary 1.2: the statement for all finite-order Hecke
  characters of a number field other than Q, which needs the existence
  theorem of class field theory (7.5, 8.5), and the statement for
  nonabelian Artin L-functions, which needs Brauer induction. The Lean
  theorems 'exists_heckeLFunction' and 'exists_artinLFunction' (Main.lean)
  are not ported: the 64 Lean modules that they add to the cone of
  'dedekindZeta_criticalLine' (9,097 lines; 49 of them in
  Transcendence/Arith/Artin, 10 in LFunction) have no file here.
- Of [ERH], Part I: Proposition 3.4 (the orders of Artin L-functions
  over a fixed top field, with the inequality of Foote and Murty); the
  converse half of Theorem 3.1 (Section 3.5); the explicit formula (3.8)
  as the paper states it, with all zeros.
- Of [ERH], the two bounds: their quantitative forms, o(1) in Theorem
  5.5 and the rate (Delta log q / 100) A in Theorem 5.6 (the RH
  document).
- Of [ERH]: Appendix A (primes in short intervals, Corollary A.1). Outside
  these proofs, and not from that appendix, `Extras/prime_gaps.ml` derives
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
- Not covered, and not following from ERH: Hecke characters of infinite
  order, automorphic L-functions of GL(n) for n >= 2.
- The classical theory in the generality of the literature. The files of
  section 5 prove what Part I and section 7 use: for a nontrivial
  finite-order Hecke character the continuation and the behaviour on
  Re s >= 1, not its functional equation; for the zeta function of a
  number field the reflection of the strip zeros and the trivial zeros,
  not the functional equation as an identity between completed
  functions; reciprocity for abelian extensions, not the existence
  theorem; two consequences of the Chebotarev density theorem, not the
  theorem.
- The Lean development of this theory: the 118 modules of 5.7 are not
  ported.
- A relation between the intermediate notions and those of [L]. The
  statements were translated by hand; no theorem says that a constant of
  this repository is the notion of [L]. The final statements do not depend
  on it: they contain, beside the logic, constants of the libraries only
  (`dedekind_zeta`, `number_field`, `riemann_zeta`, `dirichlet_lfunction`,
  `dirichlet_character`, `primitive_character`, and the analytic notions of
  `Multivariate/`), with the exception of the three theorems on Hecke and
  Artin L-functions, whose statements contain `erh_hecke_l`,
  `erh_hecke_euler` and constants of `FLT/`
  (`finite_order_hecke_character`, `artin_local_value`,
  `artin_abelian_lseries`).

## 10. Sizes and counts

### 10.1 The loads

The lines of the files, the top-level phrases of the loads, their seconds
and their memory are made by each build of the repository and are not
stated here: `README.md` has the table of the loads;
`doc/timing_sessions.tsv` has each load, and each stage of the load of the
RH family, which loads the eight top files of this document and of the RH
document in the order of the table below (`doc/LAYOUT.md`, section 3);
`doc/timing.tsv` has the seconds of every file in each load;
`doc/LAYOUT.md` has the files and lines of the directories and of the
groups of files of `RH/`.

The files that each top file adds to the load when the eight are loaded one
after the other, as `RH/check.ml` loads them (by the loading lines; the
core of HOL Light, which is loaded before, is not counted):

    top file                             files added
    RH/riemann_hypothesis.ml                     956
    RH/extended_riemann_hypothesis.ml            406
    RH/grh_main.ml                                 3
    RH/grh_lfun.ml                                 4
    RH/grh_strong_erh.ml                           2
    RH/grh_sharp_zero.ml                           2
    RH/grh_hecke_rat.ml                            1
    RH/grh_abelian.ml                              2

A load of `RH/extended_riemann_hypothesis.ml` alone, without
`RH/riemann_hypothesis.ml` before it, has 1,345 files: the 406 of the
second row and 939 of the first.

### 10.2 What the load of ERH adds

By directory ("used" as in 5.2):

    directory               files  used
    FLT/                      209   124
    Modular/                   18     0
    ANT/                       32    23
    Library/                    6     4
    Algebra/                    7     7
    the 123 files of ERH      123   115
    Multivariate/               6     3
    Tensor/                     2     2
    others                      3     1
    all                       406   279

The 123 files of ERH and the ten of section 7, by group:

    files                         files  what they hold
    RH/erh_activation_*.ml           27  the arithmetic bound (6.1)
    RH/erh_resonance_*.ml            16  the pulse (6.2)
    RH/erh_clock_*.ml                16  high digits (6.2)
    RH/erh_hecke_*.ml                 9  Hecke L-functions, class field
                                         theory (5)
    RH/erh_tate_*.ml                  3  Tate's integral (5.3)
    RH/erh_primes_*.ml, others       18  Part I (4)
    RH/grh_*.ml, RH/erh_grh_*.ml     10  GRH (7)
    RH/erh_digit_sum_*.ml             6  the assembly (6.2)
    RH/erh_primes_digit_*.ml          8  digit primes (4.3)
    RH/erh_reflection_*.ml            5  the fan (6.2)
    RH/erh_comparison_*.ml           10  the comparison (3.1)
    five others                       5  transfer, continuation (3.2)

The 133 files of the table bind 984 names that begin with `ERH_` and define
6 types.

### 10.3 The Lean proof

By the import lines of the Lean files (read as text; nothing of [L] was
compiled): the six modules that 'dedekindZeta_criticalLine' cites have an
import cone of 1,016 modules with 190,421 lines: 619 of
ExtendedRiemannHypothesis (76,703 lines), 324 of Transcendence (97,038), 36
of OAI/Probability/Perceptron, 36 of OAI/LinearAlgebra/SpectralBooks and
one other. Main.lean, which has the theorems on Hecke and Artin L-functions
too, has a cone of 1,080 modules with 199,518 lines. Of the 1,016 modules,
819 have a file here of the name that the rule of the port gives (5.7).

### 10.4 What "uses" means

"Uses", "depends on" and "cone" are syntactic notions, counted by a script
in the files of the repository. A top-level phrase is what stands between
two `;;`. It depends on the latest earlier phrase that binds a name that it
mentions, and on the phrase that defines a constant or type that it
mentions; the cone of a theorem is what is reached from the phrase that
binds it, in the load of the eight top files in the order of 10.1. A file
is used if a phrase of the cone that binds or defines a name is in it. The
notion can count too much: a name that a proof mentions and does not need,
or a word that is not a use of the name. It does not see an effect that has
no name: a theorem stored in a reference and fetched, or a phrase that
extends a set of rewrites; so "not used" means that no definition or
theorem of a file is cited, by name or through a constant. The repository
itself was cut by a notion of this kind (`doc/LAYOUT.md`, section 5): a
file that is loaded and not used by the theorems of this document is here
because another theorem of the repository needs it, because a phrase of it
does more than bind names, or because it loads files or sets the state of
the parser. In 8.1 to 8.3 a file "cites" a name of another file if the name
stands in its code, comments apart. Where this document says that a named
theorem cites another, the first phrase names the second in its text.

## 11. Sources

- [ERH] OpenAI, The extended Riemann hypothesis for Dedekind zeta
  functions, OpenAI Math Release preprint, edition of 11 December 2026
  (github.com/openai/math, directory preprints; the copy used for this
  document was downloaded on 15 December 2026). Read for this document:
  Section 1 to the end of 1.1; Section 3; in Section 5 the definitions
  and the statements of Theorems 5.5 and 5.6 with Section 5.4; in
  Section 12.2 the passages on the Chebotarev prime theorem; in Section
  20.8 the proofs of Theorem 1.1 and Corollary 1.2; the first page of
  Appendix A; the reference list. The numbers of its statements and
  displays that this document cites were found from its source text.
- [L] OpenAI, the Lean library lean/OAI of the same repository, with
  its guide to this proof (lean/docs/384.md). Read: the files named in
  this document, for the statements, declarations and headers cited;
  the import lines of all files of the cone of Main.lean (by a script).
  Nothing of it was compiled or run. The guide gives the scope: ERH, the
  Riemann hypothesis, GRH "for primitive Dirichlet characters", and the
  statements on finite-order Hecke characters and on Artin L-functions.
- The headers of the files of the repository, which say what each file
  proves, how its statements are encoded and, for the files of section 5,
  how the proofs go. Where this document describes a proof below the
  theorems that it names, it follows the header of the file.

Cited from the reference list of [ERH], not read for this document:
[Br] R. Brauer, On Artin's L-series with general group characters,
1947; [FM] R. Foote and V. K. Murty, Zeros and poles of Artin L-series,
1989; [Hec] E. Hecke, Ueber die Zetafunktion beliebiger algebraischer
Zahlkoerper, 1917; [Heil] H. Heilbronn, On real zeros of Dedekind
zeta-functions, 1973; [Hoe] W. Hoeffding, Probability inequalities for
sums of bounded random variables, 1963; [IK] H. Iwaniec and
E. Kowalski, Analytic Number Theory, 2004; [LO] J. C. Lagarias and
A. M. Odlyzko, Effective versions of the Chebotarev density theorem,
1977; [Neu] J. Neukirch, Algebraic Number Theory, 1999; [Sta]
H. M. Stark, Some effective cases of the Brauer-Siegel theorem, 1974.
The books that the headers of the library files name for their routes
(Neukirch; Milne, Class Field Theory; Serre, Local Fields; Tate's
thesis) were not consulted either.
