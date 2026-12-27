Arithmetic tensor geometry: the foundation of the proofs of RH, ERH, abc and
Beal's conjecture, compared with the preprints and with the Lean library
============================================================================

This file describes the calculus on which four proofs of this repository
stand: the Riemann hypothesis (`RH/riemann_hypothesis.ml`), the extended
Riemann hypothesis for Dedekind zeta functions with the forms of GRH
(`RH/extended_riemann_hypothesis.ml` and the six top files `RH/grh_*.ml`),
the abc conjecture (`ABC/abc_conjecture.ml`) and Beal's conjecture
(`Beal/beal_conjecture.ml`); the proof that Z is Diophantine in Q
(`H10/hilbert_tenth_over_q.ml`) stands on it through abc. The papers call
the calculus arithmetic tensor geometry: indices of tensors are placed at
points of the plane, a tensor so placed is given a real number, its price,
and the prices at the finite places of a number field are compared with
sizes at infinity by a product formula. Each proof has a document of its
own: the RH document (`doc/ROUTE_RH.md`), the ERH document
(`doc/ROUTE_ERH.md`), the abc document (`doc/ROUTE_ABC.md`),
`doc/ROUTE_BEAL.md` and `doc/ROUTE_H10.md`. Those say of the calculus only
what they take from it. This file, `doc/ROUTE_TENSOR.md`, which they call
the foundation document, says what the calculus is, states its main
theorems, follows their proof from the final statement down to its inputs,
and says, step by step, where the formal development follows the preprints,
where the Lean library from which it was ported, and where it goes its own
way. Section 7 is the interface: what each of the proofs takes.
`doc/ROUTES.md` is an overview of the six documents.

The sources are cited by the keys of section 11, in their own numbering:
[ERH], [OAI2], [ATG], [Geom], [ACH] and [SAC] are preprints; [L] is the Lean
library. Names in backquotes are names of this repository or of HOL Light
(theorems, constants, types, files); names in single quotes are declarations
of [L]. Files of [L] are cited by their paths below lean/OAI/NumberTheory; a
path that begins with Price/ is below ExtendedRiemannHypothesis there, a
path that begins with Tensor/, Schanuel/, Arith/ or Shared/ is below
Transcendence, and LinearAlgebra/SpectralBooks is below lean/OAI. Remarks of
this file, not statements of a source, are marked as such ("a reading of
this file", "a remark of this file").

The foundation is the directory `Tensor/`, with 284 files (section 6). They
are the files of the calculus that more than one proof needs: the files
`tr_*.ml` and `lib_*.ml` that one of the three base load paths loads (the
family of the Riemann hypothesis, that is RH, ERH and the forms of GRH; abc;
Beal), and the files `rh_*.ml` and `oai_*.ml` that at least two of them
load. 232 of the 284 are loaded by all three. A file `rh_*.ml` or `oai_*.ml`
that one of them alone loads is a file of that proof and stands in its
directory (`RH/`, `ABC/`), also where its name and its content are those of
the calculus: the passage to residue fields and the flat law are in files of
the proof of RH, and the RH document describes them; 5.6 and 5.7 say where
they stand in the papers and in [L].

The calculus was ported from [L] for the proof of the Riemann hypothesis;
the later ports (ERH, abc, Beal) reused it. The rule of the port was one HOL
Light file for one Lean module, named by the path of the module, with
theorems named after the Lean declarations that they port, so that "the
proof follows [L]" below means: the lemmas of the Lean module, under the
names of the port, in the encodings of section 4. This was checked for the
theorems that this file names, against the declarations of [L] that it
names; below them it is the rule under which the files were written. The
repository has of each file what the theorems that `check.ml` prints need: a
definition or theorem on which none of them depends was taken out
(`doc/LAYOUT.md`, section 5, has the rule and its exceptions), so that a
file may hold less than its Lean module. The account of the port in sections
3 to 5 goes back to a description of the proofs that was written at the port
(section 11); what was added or changed was checked in the repository and in
the sources.

## 1. What is proved

The calculus has one main theorem. `Tensor/rh_price_global.ml` proves, with no
hypothesis:

    RH_COLD_PRICE_EXISTS_PF
     |- ?H:(real^2)layout->(idx->complex)->real option.
            rh_cold_price algebraic_numbers H /\
            rh_cold_price_product_formula algebraic_numbers H

There is one cold price on the field of the algebraic numbers that has the
product formula for every number field. The notions, in the order in which
the statement needs them (section 4 has the encodings):

- A layout (the type `layout`, `Tensor/tr_tensor_layout.ml`) is a finite set
  of indices, its format, with an equivalence relation on it at every site
  of S: two indices are related at a site when they have the same
  coordinate there. It stands for a tensor format whose legs are placed at
  the sites; here the sites are the points of the plane, real^2. A tensor
  on a layout is a function from the format to a field.
- A price gives to a layout and a tensor on it a value of the type real
  option: NONE stands for minus infinity, the value at the zero tensor.
  The files write `flex_price` for the type (S)layout->(idx->A)->real option
  of a price on layouts with sites of type S, and `plane_price` for that of
  a price on the layouts of the plane, with real^2 for S (type abbreviations
  of `Tensor/rh_price_defs.ml`).
  `rh_flex_price` k v P (`Tensor/rh_price_defs.ml`) says that k is a field, v
  a nonarchimedean absolute value on it, and that P is additive on tensor
  products, satisfies P(c T) = log v(c) + P(T), and does not increase when
  a tensor is replaced by its image under a restriction whose kernel is a
  pure tensor with entries of absolute value at most 1 (a linear map at
  every site that is integral for v). A price with a width W has, in
  addition, the law of direct sums:

    rh_price (k:A ring) (W:(S->bool)->real) (v:A->real)
             (P:flex_price) <=>
        rh_flex_price k v P /\
        (!s. FINITE s /\ ~(s = {}) ==> &0 <= W s) /\
        (!a. W {a} = &0) /\
        (!(J:idx->bool) s L TT.
            FINITE J /\ FINITE s /\ ~(s = {}) /\
            tr_tensor_layout_supp L SUBSET s /\
            (!i x. i IN J /\ x IN tr_tensor_layout_fmt L
                   ==> TT i x IN ring_carrier k) /\
            rh_is_block k s L J TT
            ==> P L (\x. ring_sum k J (\i. TT i x)) =
                rh_soft J (W s) (\i. P L (TT i)))

  The summands TT i have disjoint supports at every site of s
  (`rh_is_block`), and `rh_soft` J w c is w log(sum of the exp(c i / w))
  for w > 0 and the maximum of the c i for w = 0.
- A plane price (`rh_plane_price`) is a price on the plane whose width is
  `tr_tensor_flat_width` (`Tensor/tr_tensor_flat_defs.ml`): the mean width of
  a finite set of points, sqrt(2 pi) times the expectation of the support
  function at a standard Gaussian vector; it is the distance for two points
  and half the perimeter for a triangle (`TR_TENSOR_FLAT_CAP_WIDTH_PAIR`,
  `TR_TENSOR_FLAT_CAP_WIDTH_TRIANGLE`). The value of a price at a label
  shared by a set of sites is the width of the set times the logarithm of
  the size of the alphabet (`RH_PRICE_VAL_SHARED`, `Tensor/rh_price_sum.ml`),
  so that for a plane price a wire with q letters costs its length times
  log q. A cold price is a plane price for the trivial absolute value that
  is homogeneous of degree one in the positions:

    rh_cold_price (k:A ring) (P:plane_price) <=>
        rh_price k tr_tensor_flat_width (rh_triv_av k) P /\
        (!L TT a.
            &0 < a /\
            (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
            ==> P (tr_tensor_layout_map L (\x. a % x)) TT =
                rh_scale_bot a (P L TT))

- The product formula of a cold price H on a field a is a statement for
  every number field inside the complex numbers and every homomorphism i of
  it into a (`Tensor/rh_price_product_formula.ml`):

    rh_cold_price_product_formula (a:A ring)
          (H:plane_price) <=>
        !(Kc:complex->bool) (i:complex->A).
            number_field (subfield_generated complex_ring Kc) /\
            ring_homomorphism (subfield_generated complex_ring Kc,a) i
            ==> rh_cold_price_product_formula_at a H
                  (subfield_generated complex_ring Kc) i

    rh_cold_price_product_formula_at (a:A ring)
          (H:plane_price) (k:B ring) (i:B->A) <=>
        !L TT.
          (!x. x IN tr_tensor_layout_fmt L
               ==> TT x IN ring_carrier (ring_of_integers k)) /\
          (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k))
          ==> !s t. FINITE s /\ s SUBSET tr_arith_fin_place k /\ &0 < t
                    ==> ?(av:(B->bool)->A->real)
                         (price:(B->bool)->plane_price).
                          (!P. P IN s
                               ==> rh_cold_price_sample a H k i t P (av P)
                                     (price P)) /\
                          &0 <= sum s (\P. tr_arith_place_weight k (INR P) *
                                           (rh_flex_price_real (price P) L
                                              (\x. i (TT x)) -
                                            rh_flex_price_real H L
                                              (\x. i (TT x)))) +
                                t * rh_price_arch k (tr_tensor_layout_fmt L)
                                      TT

    rh_cold_price_sample (a:A ring)
          (H:plane_price) (k:B ring) (i:B->A)
          (t:real) (P:B->bool) (av:A->real)
          (price:plane_price) <=>
        rh_plane_price a av price /\
        (!x. x IN ring_carrier k
             ==> av (i x) = tr_arith_fin_place_abv k P x rpow t) /\
        (!L TT. (!x. x IN tr_tensor_layout_fmt L
                     ==> TT x IN ring_carrier a) /\
                (!x. x IN tr_tensor_layout_fmt L ==> av (TT x) <= &1)
                ==> rh_bot_le (price L TT) (H L TT))

  For a nonzero tensor TT with entries in the ring of integers of k, a
  finite set s of finite places of k (nonzero prime ideals,
  `tr_arith_fin_place`) and t > 0 there are thermal samples: at every place
  P of s an absolute value on a that restricts to the t-th power of the
  normalized absolute value of P, and a plane price for it that is at most
  H on the tensors with entries of absolute value at most 1. The sum over s
  of the differences of the sample and H at the tensor, weighted by the
  local degrees divided by the degree of k (`tr_arith_place_weight`), plus
  t times the term at infinity is nonnegative; `rh_price_arch` is the sum
  over the infinite places, with the same weights, of the logarithms of the
  Euclidean norms of the array of coefficients. Written with the savings
  H - price, the inequality says: the total saving at the finite places is
  at most t times the logarithmic size at infinity. For a scalar it is the
  product formula of the field, which the calculus also has in its
  classical form (`Tensor/tr_arith_place_product.ml`):

    TR_ARITH_PLACE_PRODUCT_FORMULA
     |- !(k:A ring) x.
            number_field k /\ x IN ring_carrier k /\ ~(x = ring_0 k)
            ==> sum (tr_arith_place k)
                  (\v. tr_arith_place_weight k v *
                       log(tr_arith_place_abv k v x)) =
                &0

Comparison with the sources.

- [L]. The theorem is 'ColdPrice.exists_pf' of Price/Global.lean, with the
  definitions 'FlexPrice', 'Price', 'PlanePrice' and 'ColdPrice' of
  Price/Defs.lean and 'ColdPrice.Sample', 'ColdPrice.ProductFormulaAt' and
  'ColdPrice.ProductFormula' of Price/ProductFormula.lean, clause for
  clause, in the encodings of section 4. [L] states it for every field of
  characteristic zero that is algebraic over Q. The repository has it for
  the algebraic numbers and for the subfields of the complex numbers that
  sets of algebraic numbers generate
  (`RH_PRICE_LOCAL_PRODUCT_FORMULA_GLOBAL`, in the same file); the files of
  Beal carry it to the generality of [L]
  (`BEAL_GAUSS_SUPPORT_COLD_PRICE_EXISTS_PF`,
  `Beal/beal_gauss_support_cold.ml`).
- [ERH]. A cold price is the geometric tensor functional of [ERH], Section
  4.2, and a plane price for an absolute value above a prime is a tensor
  functional at a finite place there, with the parameter t for lambda. The
  theorem is Theorem 4.2 of [ERH] (adelic comparison over all number
  fields) in the form in which [L] states it. The inequality is the display
  that the proof of Theorem 4.2 marks with a star, with one H for all
  fields. The header of Price/ProductFormula.lean calls the form
  "strengthened": "the thermal samples too are over the algebraic closure,
  and the estimate directly references samples rather than a supremum", the
  samples may "depend on every parameter of the estimate, in particular the
  test tensor", and only integral test tensors and finite sums are used.
  Display (4.4) of [ERH], with the suprema B_v and the sum over all finite
  places, is not stated.
- [ACH], [SAC]. [ERH] deduces Theorem 4.2 from the adelic comparison theorem
  of [ACH] (Theorem A.1 there: a probability distribution on tensor
  functionals at every place of a totally imaginary field). [L] and the
  repository do not: they prove the theorem (section 5), and nothing of them
  states a distribution. [SAC], Theorem 1.3, asserts more than either: one
  probability law at every prime that serves all tensors and all scales. It
  is not formalized, here or in [L] (section 9).

Three more theorems of the foundation are entry points of the proofs that
stand on it (section 7). Two are the two halves of the proof of the product
formula over one field, which the proof of abc uses separately
(`Tensor/rh_price_tensor_height.ml`, `Tensor/rh_price_envelope_close.ml`):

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

Over a number field inside the complex numbers that contains i there is a
cold price with two properties, and a cold price with the height property
and the second of them has the product formula over its own field. The
properties (`Tensor/rh_price_height_arch_only.ml`,
`Tensor/rh_price_height_spec.ml`): `rh_price_height_arch_only` k H says that
no nonzero integral tensor can on all powers be written as an
archimedean-small tensor plus a tensor that is cheaper by one unit per
factor (the n-th power of TT is not, for every n, E + Z with the Euclidean
norm of E at most exp(-n) at every infinite place and the price of Z at
most n (H(TT) - 1)); `rh_cold_price_height` k H says, for a nonzero
integral TT, a finite set s of finite places, numbers a P and d > 0: if for
arbitrarily large n the n-th power of TT is, at every place P of s and in
every entry, within exp(n a P) of a tensor whose price is at most n
(H(TT) - d), then the weighted sum of the a P over s plus the term at
infinity is nonnegative; and

    rh_cold_price_tp_upper (k:complex ring)
          (H:(real^2)layout->(idx->complex)->real option) <=>
        !L TT p.
          (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
          tr_tensor_tp dist L TT p
          ==> rh_bot_le (H L TT) (SOME(p * log(&2)))

bounds H by the synthetic price `tr_tensor_tp` (section 4): the cost, in
bits times distance, at which the tensor powers of TT can be supplied by
short sums of restrictions of wire networks. In [L] the three properties
are 'ArchOnly' (Price/Height/ArchOnly.lean), 'ColdPrice.height' and
'ColdPrice.tpUpper' (Price/Height/Spec.lean), and the two theorems are
'exists_of_heightObstruction' (Price/HeightProfile.lean, applied to
'heightObstruction' of Price/TensorHeight.lean) and 'thermalize'
(Price/Envelope/Close.lean). The third is the theorem on translations and
convexity of plane prices, `RH_PRICE_CONVEX_ON_REAL` with
`RH_PRICE_TRANSLATION` (`Tensor/rh_price_joint_convex.ml`): the value of a
plane price is jointly convex in the positions of the legs and does not
change when all legs are translated; it is [ERH], Lemma 4.4. [ERH], Lemma
4.3, the passage to a residue field
(`RH_COLD_PRICE_PRODUCT_FORMULA_AT_EXISTS_REDUCTION`), is not among them:
the RH family alone loads its two files, which are therefore files of the
proof of RH; the RH document has the statement (5.6).

Two statements inside the proof have a meaning of their own, and their
place in the literature is said in section 5: that a crossing of two wires
cannot be resolved cheaply (`RH_PRICE_HEIGHT_NO_CROSSING`), and the robust
price of products of labels (`RH_PRICE_HEIGHT_TENSOR_ROBUST`).

The theorems of this section stand below the top files: they are not among
the theorems that `check.ml` prints. Each load of the repository ends with
the three axioms of HOL Light. Not proved: the theorems of [ACH], [ATG],
[Geom] and [SAC] as those papers state them; see section 9.

## 2. The proof in one page

    RH_COLD_PRICE_EXISTS_PF                         Tensor/rh_price_global.ml
     |  the case of all algebraic numbers of
    RH_PRICE_LOCAL_PRODUCT_FORMULA_GLOBAL
     |  an ultrafilter limit over the number fields inside C
     |  that contain i (Tensor/rh_price_descent.ml)                    [5.5]
    RH_PRICE_LOCAL_PRODUCT_FORMULA          Tensor/rh_price_envelope_close.ml
     |  one such field: a cold price with the product formula
     +-- RH_ENVELOPE_THERMALIZE      from the height property        [5.4]
     |     +-- RH_ENVELOPE_SETTING_EXISTS_WIRE_TIGHT, RH_ENVELOPE_LE_SHARED
     +-- RH_PRICE_HEIGHT_EXISTS_PRICE   the height input             [5.3]
          +-- RH_PRICE_HEIGHT_ARCH_ONLY_HEIGHT   from infinity to the
          |     finite places (Tensor/rh_price_height_obstruction.ml)
          +-- RH_PRICE_HEIGHT_EXISTS_OF_HEIGHT_OBSTRUCTION   (below)

    RH_PRICE_HEIGHT_EXISTS_OF_HEIGHT_OBSTRUCTION
     |  a cold price with the archimedean obstruction
    RH_PRICE_HEIGHT_HEIGHT_OBSTRUCTION      a profile with the height input
     |  by TR_SCHANUEL_CUBE_OF_ESTIMATES: cube amplification
    TR_SCHANUEL_TENSOR_PRICE_PRICE_PLANE    a planar price over every
     |  number field
    RH_PRICE_HEIGHT_TENSOR_ROBUST           the robust price        [5.2]
     +-- TR_TENSOR_HAS_AMPLIFIERS           the grid protocol
     +-- TR_TENSOR_TROPICAL_ASSEMBLY_STEP_BLOCK   the block obstruction
          +-- TR_TENSOR_WIRE_GEOMETRY_METRIC_RESULTS_ASSEMBLY_STEP
          |     CAT(0), Kirszbraun
          +-- TR_TENSOR_TROPICAL_SQUARE_NON_TREE
               |
              RH_PRICE_HEIGHT_NO_CROSSING                           [5.1]
               +-- TR_TENSOR_DIAGONAL_DIAGONAL_IMPOSSIBLE   the diagonal

Two further theorems of the calculus, the passage to a residue field and
the flat diagonal law, are in files of the proof of RH (section 6); the RH
document describes them (5.6, 5.7):

    RH_COLD_PRICE_PRODUCT_FORMULA_AT_EXISTS_REDUCTION  RH/rh_price_residue.ml
     +-- RH_PRICE_EXISTS_RESIDUE   the tangent price at total collapse
          (RH/rh_price_tangent.ml)                                 [5.6]

    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_FLAT_DIAGONAL_LAW                 [5.7]

The theorems of the second column, down to `RH_PRICE_HEIGHT_NO_CROSSING`,
are in `Tensor/rh_price_tensor_height.ml`, but for the two at the ends of the
grid protocol and of the wire geometry (`TR_TENSOR_HAS_AMPLIFIERS`,
`TR_TENSOR_WIRE_GEOMETRY_METRIC_RESULTS_ASSEMBLY_STEP`). From
`RH_PRICE_HEIGHT_NO_CROSSING` upward no theorem of the chain has another
theorem of the chain as a hypothesis: each cites the theorems below it, and
the headers say "no proposition names" the statement in between. In [L] the
steps are implications between propositions ('Price.LocalProductFormula' in
Price/ProductFormula.lean, 'Price.HeightInput' in Price/Height/Spec.lean,
'RobustPrice' in Tensor/Robust/Spec.lean, 'NoCrossing' in
Tensor/Diagonal/PatchCrossing.lean and others), joined in
Price/TensorHeight.lean, Price/Height/Close.lean and Price/Global.lean.
`Tensor/rh_price_tensor_height.ml` therefore holds more than its Lean module:
the theorems of the tropical, robust, price and cube files whose proofs
need a theorem above them in the load order are proved there, each behind
the theorem that it cites (its header lists them). Below
`RH_PRICE_HEIGHT_NO_CROSSING` the steps of the diagonal are implications
between statement constants, as in [L] (5.1).

The formal proof follows the Lean proof module by module. Its relation to
the preprints is different from that of the proofs that stand on it: [L]
does not take the product formula from the literature. Its modules name the
statement of [ERH] by its label (Price/ProductFormula.lean,
Price/Descent.lean, Price/Global.lean), and none of the 241 modules in the
import cone of Price/Global.lean names [ACH] or its theorem; 5.8 says which
papers they do name. The differences in brief, each with its place below:

- The product formula for tensors, which [ERH] takes from [ACH], Theorem
  A.1, is proved: a height obstruction on the Lean's own tensor lower
  bounds, a thermalization and an ultrafilter limit (section 5).
- The statement is the strengthened form of [L]: samples in the place of
  suprema, finite sets of places, integral tensors (section 1).
- Tensor formats are finite sets of one recursive type, layouts, views and
  wire networks are types of valid structures, prices are functions with a
  predicate of validity, number fields are subfields of the complex
  numbers, and Lean propositions over types become constants with phantom
  type arguments (section 4).
- The spectral books, in which [L] proves the flat diagonal law for convex
  subsets of a Euclidean space, are specialized to the plane, with an exact
  decomposition into triangles in the place of density and moments (5.7).
  By the rule of section 6 all but two of these files belong to the proof
  of RH.
- Of the arithmetic of [L] (the directory Arith) the places, the gauges and
  one transference theorem are ported; its geometry of numbers beyond that,
  and its adeles, local fields and class field theory, are not (sections 6
  and 9).

## 3. The objects of the papers

[Geom] places the indices of tensors at points of a real Hilbert space and
assigns prices. A spectral point in the sense of Strassen ([Geom], Section
2.1; [Str] in [ERH]) is a nonnegative function of tensors that is monotone
under restrictions (linear maps applied separately at each point),
multiplicative on tensor products, additive on direct sums, with F(0) = 0
and F(1) = 1; a positive multiple of its logarithm is a price. [Geom],
Theorem 1.1: there is a compatible assignment in which a wire between two
points costs their distance and a q-valued label shared by a finite set S
costs W(S) log2 q, W the mean width of the convex hull (half the perimeter
for a triangle). Theorem 5.3 there shows that the shared-label value is
forced on a Euclidean flat, and Theorem 1.2 (existence of spectral flats of
every dimension) is proved by contradiction: a largest flat dimension
excludes a larger cube, exact networks are compressed with tagged
permutations, and a diagonal argument on the external wires gives the
contradiction (Sections 7 to 16 and Figure 2 there). The wire prices have
nonpositive curvature in the sense of Alexandrov ([Geom], Theorem 4.3; in
[ATG], Theorem 3.4, every complete geodesic spectral space is CAT(0)).

[ATG] adds errors. Its Theorem 1.1 (planar spectral functionals and the
two-error bound) shows that approximating a product Y of shared indices by
a tensor with a small Euclidean error and an error divisible by 2^q does
not lower the weighted wire length below w(Y) per copy (Corollary 1.2
there); Part IV applies it to field traces (Theorems 16.4 and 16.7 there).
The name of the calculus is that of this paper; its introduction speaks of
"the theory of arithmetic tensor geometry", and it calls a compatible
system of spectral functionals on the plane that is homogeneous of degree
one under dilations a geometric tensor functional (Section 1.2 there).
[ACH], Theorem A.1, is the adelic comparison theorem: over a totally
imaginary field K there are a geometric tensor functional H and, for each
lambda > 0, at each place v a probability distribution on tensor
functionals P_v with P_v(T) <= H(T) + lambda log F_v(T) and sum_v n_v (E
P_v(T) - H(T)) >= 0 for every nonzero T, F_v(T) being the size of the
coefficients at v (Theorem A.1(3) there).

[ERH], Section 4, is what the proof of ERH uses. A placed tensor has its
legs at points of the plane; a tensor restriction applies a linear map at
each point (Section 4.1). A geometric tensor functional H is additive on
tensor products, jointly convex in the positions, has the movement bound
(4.1) and a direct-sum rule with the width W(S), is homogeneous under
dilations and is not increased by local maps; a tensor functional at a
finite place v satisfies P(cT) = P(T) + lambda log |c|_v and is not
increased by local maps integral at v (Section 4.2). Theorem 4.2 (adelic
comparison over all number fields) gives one H over the algebraic numbers
such that, for every number field F, lambda > 0 and integral T over F, the
total saving sum_v n_v (H(T) - B_v(T)) at the finite places is at most
lambda sum_{v|oo} n_v log F_v(T) (4.4); for a scalar this is the product
formula (display (2.6) in 2.5). Lemma 4.3 gives a functional J over the
residue field with J(T mod v) <= H(T). [ERH] deduces Theorem 4.2 from
[ACH], Theorem A.1, by restriction to subfields and compactness (proof of
Theorem 4.2). [OAI2], Section 9, has the same objects: its Theorem 9.1 is
the adelic comparison theorem of [ACH] over one field, and it derives a
height inequality with a choice at each place (Proposition 9.3) and a
comparison with residue fields (Proposition 9.4); the abc document says how
the formal proof of abc replaces them.

[SAC], three days later than these, states the rules in the form nearest to
the formal one (a remark of this file): a tensor functional for a valuation
is a function of placed tensors with three rules, additivity on products
with the value -val(c) at a scalar c, monotonicity under integral maps at a
point, and the direct-sum rule with the width W(S) (Definition 1.2 there);
it is geometric when the valuation is trivial and the functional is
homogeneous of degree one under dilations. These are the clauses of
`rh_price` and of `rh_cold_price` in section 1, with an absolute value in
the place of the valuation. [SAC] also describes the three statements side
by side ("One law for all tensors", after its Theorem 1.3): [ACH]
"constructed comparison laws over each totally imaginary number field",
Section 4.3 of [ERH] "gives a common geometric functional" over the
algebraic numbers "and a height inequality using local suprema", and [SAC]
passes "the laws themselves" to the algebraic numbers.

## 4. The formal objects

The Lean layer is the directory Transcendence/Tensor (116 modules in the
import cone of ExtendedRiemannHypothesis/Main.lean, with 37,354 lines), the
price modules ExtendedRiemannHypothesis/Price (60 modules), parts of
Transcendence/Schanuel (the tensor prices, 40 modules), of
Transcendence/Arith (places, gauges, transference) and of
Transcendence/Shared, and 36 modules of LinearAlgebra/SpectralBooks. The
files are named after the modules: `tr_*.ml` for Transcendence,
`rh_price_*.ml` for the prices and `oai_linear_algebra_spectral_books_*.ml`;
the 207 files `Tensor/tr_*.ml`, the 48 files `Tensor/rh_price_*.ml` and the
two files `Tensor/oai_*.ml` are files of the foundation (section 6). The
encodings, from the headers of the files:

- Formats. A Lean tensor is an array X -> K on a finite type X. HOL cannot
  quantify over types inside terms, so every format is a finite set of the
  one recursive type `idx` of `Tensor/tr_basic.ml`,

      idx = Ixn num | Ixc complex | Ixl (idx list)

  with codes for pairs, dependent functions on finite index sets, sums and
  options (`ixpair`, `ixfun`, `ixsum`, `ixpi`, `ixprod`, `ixpow`, `ixnums`,
  ...). Codes of different families may coincide; a format uses one family.
- Layouts, views and wire networks are new HOL types `layout`
  (`Tensor/tr_tensor_layout.ml`), `view` (`Tensor/rh_price_view_defs.ml`) and
  `wires` (`Tensor/tr_tensor_price.ml`), each with the type of the sites as
  its argument, whose elements are exactly the valid structures, so no
  theorem carries a validity hypothesis. In [L] they are the structures
  'Layout' (Tensor/Layout.lean), 'View' (Price/View/Defs.lean) and 'Wires'
  (Tensor/Price.lean). A layout has a format (`tr_tensor_layout_fmt`) and
  at every site an equivalence relation on it (`tr_tensor_layout_rel`),
  such that elements related at all sites are equal and any choice of one
  element for each site is related at each site to one element: the format
  is, up to a bijection, the product of its quotients at the sites of its
  finite support (`tr_tensor_layout_supp`), the legs. Products, powers,
  images under a map of sites, wires and shared labels are operations on
  layouts (`tr_tensor_layout_prod`, `tr_tensor_layout_pow`,
  `tr_tensor_layout_map`, `tr_tensor_layout_wire`,
  `tr_tensor_layout_shared`). A view is the same kind of structure on a
  carrier that may be infinite; the files of RH, ERH and Beal use views,
  those of abc do not (section 7).
- Tensors are functions idx -> A of which only the values on the format
  matter; coefficients are a ring k:A ring of `Library/ringtheory.ml` (Z/q
  is `integer_mod_ring` q). A pure tensor is a product of factors that
  depend on one site each (`tr_tensor_layout_pure`), and one tensor is a
  restriction of another when a pure kernel carries the second to the first
  (`tr_tensor_layout_res`); `tr_tensor_tmul` and `tr_tensor_tpow` are the
  tensor product and the tensor power, `tr_tensor_wire` and
  `tr_tensor_shared` the tensors of a wire and of a shared label (1 where
  all indices agree, 0 elsewhere).
- Prices. A price is its value function, of the type
  (real^2)layout->(idx->A)->real option, with a validity predicate whose
  conjuncts are the laws (`rh_flex_price`, `rh_price`, `rh_plane_price`,
  `rh_cold_price`; `Tensor/rh_price_defs.ml`); real option stands for Lean's
  WithBot R. A cold price ('ColdPrice' of Price/Defs.lean), a plane price
  for the trivial absolute value homogeneous in the position, is the
  geometric tensor functional of [ERH]; a plane price for a p-adic absolute
  value is a tensor functional at a finite place. The laws constrain a
  price only on tensors with values in the carrier (with junk values some
  could not hold); `rh_log_bot` is log |x|, HOL's log being unspecified at
  negative arguments, and the logarithm of [L], which is 0 at 0, is
  `lib_rlog` (`Tensor/lib_real_log.ml`).
- The synthetic price. `Tensor/tr_tensor_price.ml` has, for a distance d on
  the sites, the cost of a wire network (`tr_tensor_wires_cost`: the sum
  over its edges of the distance of the end points times the number of bits
  of the alphabet), exact supply (a tensor is a restriction of the tensor
  of a network of cost at most p), short supply (a sum of at most 2^r exact
  supplies) and

      tr_tensor_tp (d:S#S->real) (L:(S)layout) (TT:idx->complex) p <=>
          !e. &0 < e
              ==> ?N. !n. N <= n
                          ==> tr_tensor_short_supply d
                                (tr_tensor_layout_pow L n)
                                (tr_tensor_tpow complex_ring TT n)
                                ((p + e) * &n) (e * &n)

  ('TP' of Tensor/Price.lean): the powers of TT can be supplied at the cost
  p per copy, up to e, by sums of 2^(e n) networks. It is an upper bound
  for every cold price with `rh_cold_price_tp_upper`, and the lower bounds
  of section 5 are stated with it.
- Number fields. The arithmetic files `Tensor/tr_arith_*.ml` are stated for an
  abstract number field k:A ring with `number_field` k (`ANT/numfield.ml`).
  A finite place is a nonzero prime ideal of the ring of integers
  (`tr_arith_fin_place`), with the normalized absolute value
  `tr_arith_fin_place_abv` (the value 1/p at p); an infinite place is an
  element of `infinite_places` k, used as a function; a place is an element
  of a sum type, and `tr_arith_place_weight` is the local degree divided by
  the degree (`Tensor/tr_arith_place_defs.ml`). The gauge system of [L] is the
  mean over the places (`tr_arith_gauge_mean`,
  `Tensor/tr_arith_gauge_defs.ml`). In the theorems on prices a number field
  is a subfield of the complex numbers, `subfield_generated` `complex_ring`
  K, where [L] has a field on any type with an embedding, or a subfield of
  the complex numbers in the sense of its library; the algebraic closure of
  Q is `algebraic_numbers` (`ANT/algebraic_numbers.ml`).
- Lean propositions that quantify over types become constants with phantom
  type arguments. The triangle width law of the tensor rates, for instance,
  is `rh_tensor_rate_triangle_width_law`
  (`Tensor/rh_tensor_rate_copy_law.ml`), which takes two sets aty:A->bool
  and sty:S->bool that it does not use and quantifies over the fields on A
  and the rate systems on S; the theorem `RH_TENSOR_RATE_TRIANGLE_WIDTH_LAW`
  (`Tensor/rh_tensor_rate_triangle.ml`) proves it for both.

A few statements of the port are not, word for word, those of [L]: where a
proof showed the first translation wrong, the statement was corrected. In
the files of the foundation these were hypotheses that Lean's types carry
implicitly (for `TR_TENSOR_DIAGONAL_MAP_OPEN_LIFT_RENAME`,
`TR_TENSOR_TROPICAL_SIM_RELOCATE` and
`TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_UNBASE`), HOL parsing (a set
comprehension that captured parameters in `tr_schanuel_tensor_price_obj`;
the type real^2 option read as real^(2 option) in
`TR_SCHANUEL_CUBE_OF_ESTIMATES`), and the encodings: Lean's
'Recut.Stage.fast' (Tensor/Diagonal/PhaseBOutput.lean) is false once its
coordinate types become sets, and has no counterpart; its content is in
`TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_CLEAN_SOUP`. All were errors of the
translation: the port found no gap in [L] or in the preprints. (This
paragraph is from the record of the port, section 11, and was not checked
again.)

## 5. The product formula for tensors in the formal proof

The formal proof does not take [ERH], Theorem 4.2, from [ACH]. [L] proves it
(Price/Global.lean: 'ColdPrice.exists_pf' from 'Price.localProductFormula',
from the height input 'exists_price' of Price/Height/Close.lean), and the
repository follows it, in the five steps 5.1 to 5.5. Two further parts of
the calculus, the passage to residue fields (5.6) and the flat law (5.7),
are in files of the proof of RH: the RH document describes them, and 5.6 and
5.7 say where they stand in the papers and in [L]. 5.8 says how the steps
stand to the literature.

### 5.1 No crossing

A proof by contradiction in Tensor/Diagonal (75 Lean modules with 24,100
lines; the 75 files `Tensor/tr_tensor_diagonal_*.ml`, the largest part of
the port). If a crossing of wires on a square could be resolved cheaply,
wire networks could be compressed (patches, compression, phases A and B), a
small "soup" would approximate every fast "host" on the same input, and the
host diagonal, a host universal enough to simulate any soup and add one,
contradicts this at one large scale
(`TR_TENSOR_DIAGONAL_DIAGONAL_IMPOSSIBLE`,
`Tensor/tr_tensor_diagonal_final.ml`; 'diagonal_impossible' in
Tensor/Diagonal/Final.lean, 'HostDiagonal' in Tensor/Diagonal/Host.lean).
The result is

    RH_PRICE_HEIGHT_NO_CROSSING
     |- ~tr_tensor_diagonal_crossing_rule

(`Tensor/rh_price_tensor_height.ml`). The crossing rule
(`Tensor/tr_tensor_diagonal_patch_crossing.ml`; 'CrossingRule' in
Tensor/Diagonal/PatchCrossing.lean) is stated with integers alone. Four
labels x1, ..., x4 of w bits sit at the corners of a square; the tensor of
the two crossing wires is 1 when x1 = x3 and x2 = x4 and 0 otherwise. A term
is a power of two times a contraction of four integer tables, one at each
corner, along the four sides, with u bits on two opposite sides, v bits on
the other two and u + v <= w. The rule says that for all A and all positive
D there is C such that, for all large w, the crossing is a sum of at most
2^(w/D) terms with entries below 2^(Cw), up to an integer multiple of 2^(Aw)
and an error of at most 2^(-Aw): the two diagonal wires would be bought with
wires along the sides that carry no more bits in all, at a modular and an
absolute error. The steps between the rule and the contradiction are
implications between statement constants, as in [L]: the rule gives a patch
rule (`TR_TENSOR_DIAGONAL_CROSSING_IMPLIES_PATCH_ASSEMBLY_STEP`), that a
compression (`TR_TENSOR_DIAGONAL_PATCH_IMPLIES_COMPRESSION_ASSEMBLY_STEP`),
and that the two phases
(`TR_TENSOR_DIAGONAL_COMPRESSION_IMPLIES_PHASE_A_ASSEMBLY_STEP`,
`TR_TENSOR_DIAGONAL_RECUT_ASSEMBLY_STEP`); the host is
`TR_TENSOR_DIAGONAL_HOST_ASSEMBLY_STEP`. `RH_PRICE_HEIGHT_NO_CROSSING` joins
them, as the private theorem 'noCrossing' of Price/TensorHeight.lean does.
The 75 files define most of the types of the foundation (soups, hosts,
patches, decks, looms and their parts). This file does not go below the
headers of these files.

### 5.2 The block obstruction and robust pricing

Hence some modular price on the square is not a tree metric
(`TR_TENSOR_TROPICAL_SQUARE_NON_TREE`), which gives the block obstruction
(`TR_TENSOR_TROPICAL_ASSEMBLY_STEP_BLOCK`; the steps are in
`Tensor/tr_tensor_tropical_*.ml`; 'assemblyStepBlock' in
Tensor/Tropical/Crossing.lean), and a triangular grid protocol prices the
targets built from wire and triangle labels robustly, with both error
exponents (`RH_PRICE_HEIGHT_TENSOR_ROBUST`, below; the protocol is in
`Tensor/tr_tensor_robust_*.ml`; 'RobustPrice.assemblyStep' in
Tensor/Robust/Final.lean). The wire metrics are CAT(0) with a Kirszbraun
extension (`Tensor/tr_tensor_wire_geometry_*.ml`), and the shifted crossing
identity of the fermionic spectral books forces the parallelogram law
(`Tensor/tr_shared_spectral_books_*.ml`); compare [ATG], Theorem 3.4, whose
proof uses the shifted crossing estimate and Khoruzhii's fermionic
construction, as [ATG] says after the theorem.

In more detail, from the headers of the files. If the wire distances of
every price of the modular comparison satisfied the four-point condition on
the square, a comparison of baskets of wires would resolve the crossing
(`Tensor/tr_tensor_tropical_crossing.ml`). A family of wire metrics with a
member that is not a tree metric contains every planar metric
(`TR_TENSOR_WIRE_GEOMETRY_METRIC_RESULTS_ASSEMBLY_STEP`). With prices that
realize the plane the block obstruction follows (from
`TR_TENSOR_TROPICAL_OBSTRUCTION` of `Tensor/tr_tensor_tropical_block.ml`): the
tensor of a wire network in the plane cannot be approximated in blocks,
modulo a power of two and up to a small error, at a discount per copy. The
grid protocol ends in `TR_TENSOR_HAS_AMPLIFIERS`, and with the block
obstruction it gives

    RH_PRICE_HEIGHT_TENSOR_ROBUST
     |- !(L:(real^2)layout) Y w u v g h.
          tr_tensor_is_target L Y w /\ &0 < g /\ &0 <= h /\
          &u * h < &v * g
          ==> ?N. !n. N <= n
                      ==> ~(?Z D.
                              tr_tensor_tp dist (tr_tensor_layout_pow L n) Z
                                ((w - g) * &n) /\
                              tr_tensor_tp dist (tr_tensor_layout_pow L n) D
                                ((w + h) * &n) /\
                              (!x. x IN ixpow (tr_tensor_layout_fmt L) n
                                   ==> ?c:int. Z x = Cx(real_of_int c) /
                                                     Cx(&2) pow (u * n)) /\
                              (!x. x IN ixpow (tr_tensor_layout_fmt L) n
                                   ==> ?c:int. D x = Cx(&2) pow (v * n) *
                                                     Cx(real_of_int c)) /\
                              sum (ixpow (tr_tensor_layout_fmt L) n)
                                  (\x. norm(tr_tensor_tpow complex_ring Y n x -
                                            Z x - D x))
                              <= inv(&2 pow n))

A target (`tr_tensor_is_target`, `Tensor/tr_tensor_robust_spec.ml`; 'IsTarget'
in Tensor/Robust/Spec.lean) is a product of wire and triple labels in the
plane with its nominal price w, the sum of the widths times the bits. For
large n its n-th power is not Z + D up to an error of 2^(-n) in the sum of
the absolute values, when Z can be supplied at the cost (w - g) n and has
the denominators 2^(u n), D can be supplied at the cost (w + h) n and is
divisible by 2^(v n), and u h < v g. The theorem is proved in
`Tensor/rh_price_tensor_height.ml`, from `TR_TENSOR_ROBUST_ROBUST_PRICE`. It
has the form of the two-error bound of [ATG] (Theorem 1.1 and Corollary 1.2
there: Y = Z + G + L with Z in 2^(-b) Z, G in 2^q Z and L small, and no
saving per copy), for products of labels on pairs and triples in the plane
and with the price of the divisible part bounded as well (a reading of this
file; the statements were not derived from one another).

### 5.3 The height obstruction

On four sites at the corners of a rectangle with sides 3 and 4 the robust
price shows that some price over Q has a wire metric that is not a tree
metric (`Tensor/tr_schanuel_tensor_price_square.ml`), hence there is a price
on the plane whose wire distance is the Euclidean distance, over every
number field (`TR_SCHANUEL_TENSOR_PRICE_PRICE_PLANE`). With the price laws
(the theorems of the files `Tensor/tr_schanuel_tensor_price_*.ml`: each law
is cited by the theorem that proves it, and no constant states their
conjunction), cube amplification (`Tensor/tr_schanuel_cube_*.ml`,
`TR_SCHANUEL_CUBE_OF_ESTIMATES`) gives

    RH_PRICE_HEIGHT_HEIGHT_OBSTRUCTION
     |- !Kc:complex->bool.
           number_field (subfield_generated complex_ring Kc) /\
           ii IN ring_carrier (subfield_generated complex_ring Kc)
           ==> ?rho:(real^2)layout->(idx->complex)->real.
                 tr_tensor_flat_profile rho /\
                 tr_tensor_flat_profile_tight rho /\
                 tr_period_relations_score_conic rho /\
                 tr_schanuel_thermal_price_height
                   (subfield_generated complex_ring Kc) rho

('heightObstruction' in Price/TensorHeight.lean, for the proposition
'HeightObstruction' of Schanuel/TensorHeight/Obstruction.lean). A profile
(`Tensor/tr_tensor_flat_profile.ml`) is a price in exponential units that need
not pay the full price of wires; it is tight when it does pay the distance
for a pair, and conic when its logarithm is jointly convex and homogeneous
in the positions. Its height input (`tr_schanuel_thermal_price_height`,
`Tensor/tr_schanuel_thermal_price_height.ml`) says that the powers of a
nonzero integral tensor are not, for all large n, within errors that are
small at every complex embedding and dyadically small, at rates whose sum
is negative, of tensors that are cheaper by a fixed amount per copy. Hence,
over every number field inside C containing i, a cold price with the upper
bound of the synthetic supply (`rh_cold_price_tp_upper`) and the
archimedean obstruction (`RH_PRICE_HEIGHT_EXISTS_OF_HEIGHT_OBSTRUCTION`,
section 1): the price is built from the logarithm of the profile
(`Tensor/rh_price_height_profile.ml`). The obstruction extends to the finite
places, which is the height input of the next step
(`RH_PRICE_HEIGHT_ARCH_ONLY_HEIGHT`, `Tensor/rh_price_height_obstruction.ml`;
`RH_PRICE_HEIGHT_EXISTS_PRICE`, `Tensor/rh_price_height_close.ml`): if the
height inequality failed at a high power, the perturbations at the places
would be glued by scalar combinations and amplified, first at the finite
places and then at infinity, against the archimedean obstruction; the
scalars come from a Minkowski bound over the number field
(`TR_ARITH_GAUGE_EXISTS_SMALL_SCALAR`, `Tensor/tr_arith_gauge_minkowski.ml`)
and from an integral element that is close to 1 at some finite places and
small at the others (`TR_ARITH_FIN_PLACE_INTEGRAL_CUTOFF`,
`Tensor/tr_arith_place_approx.ml`).

### 5.4 Thermalization

A cold price with the height property and the upper bound by the synthetic
supply has the product formula over its own field, a number field inside C
(`RH_ENVELOPE_THERMALIZE`, section 1), and with 5.3 a number field inside C
that contains i has a cold price with the product formula
(`RH_PRICE_LOCAL_PRODUCT_FORMULA`, `Tensor/rh_price_envelope_close.ml`): by
admissible flexible prices, a multiplicative minorant extracted as a common
eigenvector of an orbit cone, and relays from the planar geometry (the
modules of Price/Envelope; `Tensor/rh_price_envelope_*.ml`,
`Tensor/tr_schanuel_thermal_price_*.ml`). In the words of the headers: for the
absolute value of a place of s raised to the power t, the flexible prices
that are at most H plus the logarithm of the largest entry and satisfy the
sum inequality at the flat width form a compact set
(`Tensor/rh_price_envelope_admissible.ml`); a test tensor has a score on the
product of these sets over s, the left side of the product formula, and the
height property makes it nonnegative at some point
(`Tensor/rh_price_envelope_score.ml`); a point can be chosen that also attains
the cold prices of all wires (`RH_ENVELOPE_SETTING_EXISTS_WIRE_TIGHT`,
`Tensor/rh_price_envelope_wire.ml`), and a wire-tight admissible price has the
full law of direct sums (`RH_ENVELOPE_LE_SHARED`,
`Tensor/rh_price_envelope_relay.ml`), so that it is a plane price and the
point is a family of samples.

### 5.5 Descent

An ultrafilter limit over the finite extensions of Q inside C that contain i
gives one cold price on the algebraic numbers with the product formula for
every number field inside it (`RH_PRICE_LOCAL_PRODUCT_FORMULA_GLOBAL` and
`RH_COLD_PRICE_EXISTS_PF`, `Tensor/rh_price_global.ml`; the steps are in
`Tensor/rh_price_descent.ml` and `Tensor/rh_price_limit.ml`). The product
formula over a number field can be tested on tensors over a subfield,
keeping samples above the places of the subfield
(`RH_PRICE_DESCENT_FROM_SUBFIELD`; 'ProductFormulaAt.from_subfield' in
Price/Descent.lean), and along an ultrafilter every family of cold prices
over the fields of a model has a limit, a cold price; a model is a family of
maps into the fields of the stages that satisfy the ring laws eventually
(`RH_PRICE_MODEL_COLD_LIMIT`). The ultrafilter is that of
`Tensor/lib_nets.ml` (`LIB_ULTRAFILTER_EXISTS`). This is [ERH], Theorem 4.2,
in the strengthened form of section 1; the compactness argument of [ERH]
(proof of Theorem 4.2) becomes the ultrafilter limit, and its restriction to
a subfield is the descent.

### 5.6 Residue fields (files of the proof of RH)

The passage from the product formula to a price over a residue field, [ERH],
Lemma 4.3, is in two files, `RH/rh_price_residue.ml` and
`RH/rh_price_tangent.ml`, which the RH family alone loads: by the rule of
section 6 they are files of the proof of RH and not of the foundation. The
theorem is `RH_COLD_PRICE_PRODUCT_FORMULA_AT_EXISTS_REDUCTION`
(`RH/rh_price_residue.ml`), 'ProductFormulaAt.exists_reduction' of
Price/Residue.lean: for a reduction rho of the integers onto a field f it
gives a cold price J over f with J(rho T) <= H(T) for integral T. The RH
document has the statement and its proof. Of the product formula the proof
uses only the existence of a sample at the kernel of rho
(`RH_COLD_PRICE_PRODUCT_FORMULA_AT_SAMPLE_NONEMPTY`,
`Tensor/rh_price_sampling.ml`, a file of the foundation):
`RH/rh_price_residue.ml` loads 29 files of the foundation, and none of the
files that prove the product formula (5.1 to 5.5).

### 5.7 The flat law (files of the proof of RH)

[ATG], Theorem 4.2, and [Geom], Theorem 5.3: on a Euclidean flat the price
of a shared label is the mean width. [L] proves it in
LinearAlgebra/SpectralBooks (the README of [Geom] points to
LinearAlgebra/SpectralBooks/SpectralFlatLaw.lean) for convex subsets of a
Euclidean space, by density of triangle supports and determinacy of moments
(LinearAlgebra/SpectralBooks/TriangleDensity.lean: "the triangle-density
argument"). The port is specialized to the plane, where all its users are:
there the law is the flat diagonal law,
`OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_FLAT_DIAGONAL_LAW`
(`RH/oai_linear_algebra_spectral_books_flat_law.ml`), and it is a part of
the proof of RH. The 25 files `RH/oai_linear_algebra_spectral_books_*.ml`
are loaded by the RH family alone and are files of the proof of RH; they
prove the law. Two files of the spectral books are files of the foundation,
those of the mean width and of the Gaussian integral behind it (section 6).
The RH document has the statement and its use (the law is cited by one file
of the proof of RH, `RH/rh_tensor_rate_flat_law.ml`, for the flat law for
rates and, through it, for the width law), and its proof, by exact
decompositions into triangles in the place of density and moments. So the
modules of [L] on density and moments, and the Gaussian and spherical
modules of OAI.Probability.Perceptron that [L] uses there, have no file here
(section 9). The product formula does not use the law: its width is the mean
width by definition (`tr_tensor_flat_width`), and of the files of the
spectral books `Tensor/rh_price_global.ml` loads the two of the foundation.

### 5.8 The steps and the literature

Like the literature (a reading of this file): 5.3 and 5.4 amplify a local
saving by tensor powers until it contradicts a height bound, and resemble
[ACH], Section A (the height estimate, Lemma A.6; amplification on a
square, Lemma A.7; an envelope of local functionals, Lemma A.10; the bridge
inequality, Proposition A.12); the diagonal of 5.1 resembles that of
[Geom], Section 16, and the modular comparison with its two errors is that
of [ATG], whose Part III "adapts the construction and parts of the
exposition" of [Geom], Sections 2 to 16, with "control of denominators and
absolute errors throughout the substitutions" (Section 1.3 there). The
modules of [L] for these steps do not name [ACH]. Two of their headers name
papers on the tensor geometry. Tensor/WireGeometry/Defs.lean says that the
wire geometry of 5.2 follows "the spectral geometry argument (shifted
crossing and its consequences)" of [Geom], with "classes of finite distance
matrices instead of spaces and ultralimits", and that a "non-tree wire
metric yields the Euclidean plane". Tensor/Robust/Spec.lean calls the
robust price "a qualitative (asymptotic) version of the
modular-approximation bound for shared labels" of a paper that it calls the
robust Euclidean paper, "for the labels we need (wires and triples)"; no
preprint of the copy used has such a title, and [ATG], Theorem 8.1, is a
theorem of that name. The proofs were not compared in detail. Two
differences in what is constructed can be read off the statements. The
papers construct Euclidean flats of every dimension, by induction on the
dimension ([Geom], Theorem 1.2; [ATG], Theorem 5.8); the formal proof
constructs the plane only, from the failure of the crossing rule on one
square. And the papers obtain the adelic comparison as a probability
distribution at every place ([ACH], Theorem A.1); the formal proof obtains
samples for one tensor at a time.

## 6. How the development is organized

The foundation is the directory `Tensor/`. What is in it is fixed by a rule
on the loads: a file of the calculus belongs to the foundation if

- its name begins with `tr_` or `lib_` and one of the three base load paths
  loads it, or
- its name begins with `rh_` or `oai_` and at least two of the three load
  it.

The base load paths are the family of the Riemann hypothesis
(`RH/riemann_hypothesis.ml`, `RH/extended_riemann_hypothesis.ml` and the six
top files `RH/grh_*.ml`; "the RH family" below), abc
(`ABC/abc_conjecture.ml`) and Beal (`Beal/beal_conjecture.ml`).
`H10/hilbert_tenth_over_q.ml` loads of these files what
`ABC/abc_conjecture.ml` loads, and does not count. The files `tr_*.ml` are
the ports of the modules of [L] below Transcendence, and the files
`lib_*.ml` are the libraries that the port added: they are the calculus
whichever proof loads them. A file `rh_*.ml` or `oai_*.ml` (by their names
the ports of the modules below ExtendedRiemannHypothesis and of the other
modules of [L]) that one path alone loads is a file of that proof and stands
in `RH/` or `ABC/`. The rule gives the 284 files of `Tensor/`:

    files               in Tensor/   in RH/   in ABC/
    tr_*.ml                    207        -         -
    lib_*.ml                     7        -         -
    rh_price_*.ml               48       12         -
    other rh_*.ml               20      514         -
    oai_*.ml                     2       25         3

The 20 other files with the prefix `rh_` are the 19 files
`Tensor/rh_tensor_rate_*.ml`, which the RH family and abc load (the 20 files
`RH/rh_tensor_rate_*.ml` are loaded by the RH family alone), and
`Tensor/rh_marginal_witt_packing.ml`, which the RH family and Beal load. The
two files with the prefix `oai_` are
`Tensor/oai_linear_algebra_spectral_books_width.ml` and
`Tensor/oai_linear_algebra_spectral_books_gaussian_absolute.ml`. 232 of the
284 files are loaded by all three paths, 31 by two, and 21 by one: 19 files
`tr_` (13 of abc, five of the RH family, one of Beal) and two files `lib_`
(of the RH family). The RH family loads 265 of the 284 (the load of
`RH/riemann_hypothesis.ml` 263, that of `RH/extended_riemann_hypothesis.ml`
two more), abc 270 and Beal 244. No file of the foundation loads a file of
`RH/`, `ABC/`, `Beal/` or `H10/`. Two parts of the calculus that the rule
gives to the proof of RH are named in 5.6 and 5.7 and described in the RH
document.

The files by group (the beginning of the name after `Tensor/`). The columns
R, A and B count the files that the RH family, abc and Beal load:

    group                              files    R    A    B
    tr_basic                               1    1    1    1
    tr_tensor_layout                       3    3    3    3
    tr_tensor_price                        5    5    5    5
    tr_tensor_flat                         5    5    5    5
    tr_tensor_dual, _sensor                2    2    2    2
    tr_tensor_diagonal                    75   75   75   75
    tr_tensor_tropical                     7    7    7    7
    tr_tensor_wire_geometry                6    6    6    6
    tr_shared_spectral_books               7    7    7    7
    tr_tensor_robust                      11   11   11   11
    tr_schanuel_tensor_price               9    9    9    9
    tr_schanuel_cube                       7    7    7    7
    tr_schanuel_cat                        3    3    1    1
    tr_schanuel_tensor_height             15   15   15   15
    tr_schanuel_thermal_price              5    5    5    5
    tr_period                              2    2    2    2
    rh_price_height                        7    7    7    7
    rh_price_envelope                      9    9    9    9
    rh_price_joint                         5    5    5    5
    rh_price_view                          8    8    8    8
    rh_price (others)                     19   19   17   19
    tr_arith_place                         9    8    7    9
    tr_arith (others)                      6    6    5    5
    tr_shared (others)                    18   10   16   11
    tr_matrix_approx                       5    1    5    2
    tr_ (others)                           6    0    6    0
    oai_linear_algebra_spectral_books      2    2    2    2
    lib_                                   7    7    3    5
    rh_tensor_rate                        19   19   19    0
    rh_marginal_witt_packing               1    1    0    1
    all                                  284  265  270  244

278 of the 284 files have a Lean module of their name (these modules have
76,225 lines); the seven without one are the libraries. `doc/LAYOUT.md` has
the lines of the groups of files, and `doc/timing.tsv` the seconds of every
file. What the groups hold, by the headers of the files:

- Tensors and layouts (`tr_basic`, `tr_tensor_layout`): the type `idx` with
  its codes, the field of the algebraic numbers; layouts, restrictions,
  pure tensors, products, wires and shared labels; local maps and the
  decomposition of a layout into its legs.
- Wires, supply and width (`tr_tensor_price`, `tr_tensor_flat`,
  `tr_tensor_dual`): sizes in bits, wire networks, the
  synthetic price `tr_tensor_tp` and its rules, with the sharing of a
  variable on the vertices of a polygon at half the perimeter; the flat
  width and its geometry, labels and targets in the plane, profiles, the
  diagonal mask and the relays between shared labels and wires; a short
  integral separator from lattice transference and the compression of spans
  of symmetric tensors; the weak flat prices of the sensor files.
- The diagonal (`tr_tensor_diagonal`): 5.1. The files are those of the Lean
  directory; by their names: scales and bounds; disks, panels and routing;
  maps; patches; grammars and cuts; separators; soups; hosts; the two
  phases; the final step.
- Modular prices, wire metrics, robust prices (`tr_tensor_tropical`,
  `tr_tensor_wire_geometry`, `tr_shared_spectral_books`,
  `tr_tensor_robust`): 5.2. Prices on a commutative monoid with joins and
  their extension (by Zorn's lemma), trajectories, simulations and the
  comparison of baskets; comparison geometry of families of finite wire
  metrics; fermionic states, the Wick expansion and the crossing identity;
  labels, grids, routes, tables and amplifiers.
- Price laws, cube amplification, thermal prices
  (`tr_schanuel_tensor_price`, `tr_schanuel_cube`, `tr_schanuel_cat`,
  `tr_schanuel_tensor_height`, `tr_schanuel_thermal_price`, `tr_period`):
  5.3 and the tools of 5.4. They are modules of the directory of the Lean
  proof of Schanuel's conjecture (Transcendence/Schanuel), the ones that
  the price needs: tensors up to isomorphism and their prices, masks and
  the change of field; CAT(0) spaces and their ultralimits; the cube
  devices; the height obstruction of a planar price (estimates at the
  complex embeddings and at the prime 2, bounds for the spans of tensor
  powers, price defects and their exclusion, the passage from finite sets
  of sites to the plane); thermal prices, the compact selection lemma and
  the common eigenvector lemma; scores and sectors of a plane price.
- Prices (`rh_price`): the definitions of section 1 and their calculus
  (basic rules, sums, restriction along a homomorphism, limits, scaling,
  joint convexity), views and the cost of a view, and the steps 5.3 to 5.5.
  These are the 48 files `Tensor/rh_price_*.ml`. The twelve files
  `RH/rh_price_*.ml` are loaded by the RH family alone and are files of the
  proof of RH: the two of 5.6, three on the cost of a view (its convexity,
  its movement, its sums) and the seven files `RH/rh_price_geometry_*.ml`
  (cells of the plane and their widths).
- Places and gauges (`tr_arith`): the places of a number field with their
  weights, the product formula, weak approximation and the Chinese remainder
  theorem; the gauge system and a Minkowski bound over a number field; a
  transference principle with polynomial loss
  (`Tensor/tr_arith_geometry_transference.ml`). These are the 15 files
  `Tensor/tr_arith_*.ml`. Two of them are loaded by
  `RH/extended_riemann_hypothesis.ml` and not by `RH/riemann_hypothesis.ml`:
  `Tensor/tr_arith_place_below.ml`, which Beal loads as well, and the
  Tauberian theorem of the ERH document
  (`Tensor/tr_arith_prime_tauberian.ml`).
- Shared files (`tr_shared`, `tr_matrix_approx`, the other `tr_` files):
  norms, coefficients and Hasse derivatives of multivariate polynomials,
  Batcher's sorting network, the formula of Cauchy and Binet, affine Zariski
  closures, the first absolute moment of the Gaussian, interpolation on
  grids. 18 of these 29 files are loaded by abc and not by the RH family:
  they are shared modules of the abc port (matrix rank through minors,
  Kronecker products, matrix approximation, unitriangular matrices, sums of
  multivariate polynomials). Three more files of that port have the prefix
  `oai_` and are loaded by abc alone; by the rule they are files of the
  proof of abc (`ABC/oai_*.ml`).
- The width (`oai_linear_algebra_spectral_books`): the mean width of a
  finite set of points of the plane
  (`oai_linear_algebra_spectral_books_mean_width`) and the Gaussian
  integral of the plane behind it. They are the two files of the spectral
  books that every path loads; the other files of the flat law are files of
  the proof of RH (5.7).
- Libraries of the port (`lib_`): the prelude that loads the library files
  (`Tensor/lib_prelude.ml`), the logarithm as a total function
  (`Tensor/lib_real_log.ml`), filters as nets and ultrafilters
  (`Tensor/lib_nets.ml`), the extended real line (`Tensor/lib_ereal.ml`),
  positive linear functionals in the place of measures and the extension
  theorem of M. Riesz (`Tensor/lib_positive_functional.ml`,
  `Tensor/lib_riesz_extension.ml`), trigonometric polynomials on the plane
  (`Tensor/lib_fourier_plane.ml`).
- Tensor rates (`rh_tensor_rate`): spectral points on a set of sites as
  monotone semiring maps, rate systems and their width, the comparison of
  powers, and the triangle width law, twice the width of three sites is at
  most the perimeter, by a restriction of three wires to a shared label
  along a set without arithmetic progressions of length three
  (`RH_TENSOR_RATE_TRIANGLE_WIDTH_LAW`,
  `Tensor/rh_tensor_rate_triangle.ml`). They are the theory of [ATG], Part I
  (Sections 3 and 4: spectral points and distances, copying an index within
  a Euclidean region): the Lean modules cite its Corollary 4.1 and Lemma
  4.3, the upper bound for a label on three points
  (ExtendedRiemannHypothesis/TensorRate/CopyLaw.lean,
  ExtendedRiemannHypothesis/TensorRate/Triangle.lean). In substance they
  belong to the proof of RH: they are of the foundation because abc loads
  these 19 files, for two lemmas of the last (7.3).
- `Tensor/rh_marginal_witt_packing.ml`: polynomials in packed Witt coordinates
  over a ring, with the ring `rh_marginal_witt_packing_full` on which Beal
  builds its truncated Witt vectors (doc/ROUTE_BEAL.md, 6.4).

## 7. The interface

What each proof takes from the foundation is said here by the theorems and
definitions that its files cite. It was found by machine, in the working
tree from which the repository was cut, from the names that each top-level
phrase of a load mentions; where a theorem is said to be cited in a file,
the text of the file of the repository was checked. The files of the
foundation that a proof loads are those that its top file reaches by the
loading lines (section 6).

The five proofs take the same kind of thing: a vocabulary, used everywhere
and with little behind it (the type `idx` and its codes, layouts, views,
prices, places), and a small number of theorems with most of the foundation
behind them. The second kind is, for all five, one or two theorems of
section 1:

    proof   enters through
    RH      RH_COLD_PRICE_EXISTS_PF
    ERH     the same
    abc     RH_PRICE_HEIGHT_EXISTS_OF_HEIGHT_OBSTRUCTION
            RH_ENVELOPE_THERMALIZE
    Beal    RH_COLD_PRICE_EXISTS_PF
    H10     nothing directly; all through abc

How much of the foundation stands behind these theorems is seen from what
the files of the chain of section 2 load, of the 284 files of `Tensor/` and
themselves counted:

- `Tensor/rh_price_tensor_height.ml`, which has the chain from
  `RH_PRICE_HEIGHT_NO_CROSSING` to
  `RH_PRICE_HEIGHT_EXISTS_OF_HEIGHT_OBSTRUCTION`, loads 182 files;
- `Tensor/rh_price_height_close.ml` (`RH_PRICE_HEIGHT_EXISTS_PRICE`) 194;
- `Tensor/rh_price_envelope_close.ml` (`RH_ENVELOPE_THERMALIZE` and
  `RH_PRICE_LOCAL_PRODUCT_FORMULA`) 225;
- `Tensor/rh_price_global.ml` (`RH_COLD_PRICE_EXISTS_PF`) 230.

### 7.1 The Riemann hypothesis

The load of `RH/riemann_hypothesis.ml` has 263 of the 284 files of the
foundation. What the files of the proof take:

- The vocabulary: the types `idx`, `layout` and `view` and the extended
  reals `lib_ereal`; the codes of `Tensor/tr_basic.ml`; views and their
  operations (`rh_view_carrier`, `rh_view_center`, `rh_view_comap`,
  `rh_view_le`, `rh_view_sup`, of the files `Tensor/rh_price_view_*.ml`,
  with the cost of a view, `rh_price_cost`, and its center,
  `rh_price_center`); cold prices (`rh_cold_price`); the tensors up to
  isomorphism and the prices of the files
  `Tensor/tr_schanuel_tensor_price_*.ml`
  (`tr_schanuel_tensor_price_is_price`, `tr_schanuel_tensor_price_raw_obj`);
  the libraries of the port.
- The product formula. `RH_COLD_PRICE_EXISTS_PF` is cited once, in
  `RH/rh_activation_theorem.ml`, in the proof of the arithmetic bound: it
  gives H on the algebraic numbers, `RH_COLD_PRICE_RESTRICT`
  (`Tensor/rh_price_restrict.ml`) restricts it to Q inside the complex
  numbers, and the theorem of 5.6, which is in a file of the proof itself,
  gives the price over the residue field at the digit prime. The RH document
  says how the bound uses them.
- Tensor rates. Of the 19 files `Tensor/rh_tensor_rate_*.ml` the proof
  cites, among others, `RH_TENSOR_RATE_TRIANGLE_WIDTH_LAW`,
  `RH_TENSOR_RATE_RATES_BIG` and `RH_TENSOR_RATE_IS_RATES_LIFT`. Their users
  are the 20 files `RH/rh_tensor_rate_*.ml` and files
  `RH/rh_spectral_price_*.ml` and `RH/rh_reflection_mirror_*.ml`. By the
  rule of section 6 these 19 files are of the foundation because abc loads
  them; in substance they are a part of the proof of RH.
- Price laws and geometry. Theorems of
  `Tensor/tr_schanuel_tensor_price_labels.ml` and
  `Tensor/tr_schanuel_tensor_price_extension.ml` (prices of labels and
  edges, summation, compactness, ultralimits, stretching),
  `TR_SCHANUEL_CUBE_GEODESIC_REALIZE` and the CAT(0) files
  `Tensor/tr_schanuel_cat_*.ml`, used by the files of the tensor rates and
  by files `RH/rh_reflection_mirror_*.ml` and `RH/rh_spectral_price_*.ml`;
  joint convexity and translation of plane prices
  (`RH_PRICE_CONVEX_ON_REAL`, `RH_PRICE_VAL_TRANSLATION`,
  `Tensor/rh_price_joint_convex.ml`), used by the files of the proof on the
  tangent price (5.6) and on the convexity of the cost of a view; and the
  mean width (the two files of the spectral books), used by the files of the
  flat law (5.7) and by files `RH/rh_angular_*.ml`,
  `RH/rh_reflection_mirror_*.ml` and `RH/rh_tensor_rate_*.ml`.

### 7.2 ERH and GRH

The load of `RH/extended_riemann_hypothesis.ml` has 265 files of the
foundation: those of RH and `Tensor/tr_arith_place_below.ml` and
`Tensor/tr_arith_prime_tauberian.ml`. The proof reuses most files of RH, so
that its interface is that of 7.1 with what the files `RH/erh_*.ml` add:

- The product formula enters as for RH: `RH_COLD_PRICE_EXISTS_PF` is cited
  in `RH/erh_activation_theorem.ml`, with `RH_COLD_PRICE_RESTRICT` and the
  theorem of 5.6. The field is now a Galois number field inside the complex
  numbers, and the definitions of the product formula are used as well
  (`rh_cold_price_product_formula_at`, `rh_cold_price_sample`).
- The places of a number field: `tr_arith_fin_place`,
  `tr_arith_fin_place_res_prime`, `tr_arith_p_place`,
  `tr_arith_fin_place_f`, `tr_arith_place_weight` and theorems on them
  (`TR_ARITH_MEM_P_PLACES`, `TR_ARITH_PLACE_SUM_WEIGHT_COMAP`,
  `TR_ARITH_PLACE_SUM_WEIGHT_BASE`), of the files
  `Tensor/tr_arith_place_*.ml`.
- `Tensor/tr_arith_prime_tauberian.ml`, for the Chebotarev input (the ERH
  document).
- Views as in 7.1.

The six top files `RH/grh_*.ml` and the four files `RH/erh_grh_*.ml` that
they load add no file of the foundation to the load. What they cite of it is
all on places above a prime (`tr_arith_fin_place_above`,
`tr_arith_fin_place_comap`, `TR_ARITH_FIN_PLACE_ABOVE_NONEMPTY`,
`TR_ARITH_FIN_PLACE_ABOVE_FINITE`, `TR_ARITH_FIN_PLACE_P_PLACE_EQ` and
others); the prices reach them only through ERH.

### 7.3 abc

The load of `ABC/abc_conjecture.ml` has 270 files of the foundation. In [L],
abc (ABC/Main.lean, 507 modules, 104,499 lines) contains the 116 tensor
modules, 38 Schanuel tensor-price modules and 45 of the 60 price modules of
the ERH closure. Its price input is the construction of 5.3 and 5.4
(`ABC_HEIGHT_PRICE_EXISTS_PRICE`).

- The price. `ABC/abc_height_price_close.ml` proves that every number field
  has the price input of the proof (`ABC_HEIGHT_PRICE_EXISTS_PRICE`, for the
  proposition `abc_height_price_has_price`). It embeds the field into the
  complex numbers, adjoins i, and cites
  `RH_PRICE_HEIGHT_EXISTS_OF_HEIGHT_OBSTRUCTION` (a cold price with the
  archimedean obstruction and the upper bound by the synthetic supply),
  `RH_PRICE_HEIGHT_ARCH_ONLY_HEIGHT` and `RH_ENVELOPE_THERMALIZE` (its
  product formula over that field), then restricts the price
  (`RH_COLD_PRICE_RESTRICT`) and descends to the given field
  (`RH_PRICE_DESCENT_FROM_SUBFIELD`). In [L] the theorem is 'exists_price'
  of ABC/HeightPrice/Close.lean, whose header says to "Use the ERH
  construction producing both PF comparison and archimedean obstruction"
  over subfields of the complex numbers that contain i, and to "Descend,
  then apply our menu result". So abc takes the product formula over one
  field at a time, 5.3 and 5.4, and not the price on the algebraic numbers
  of 5.5: `RH_COLD_PRICE_EXISTS_PF` is not used, and its file
  `Tensor/rh_price_global.ml` is not loaded. The other files
  `ABC/abc_height_price_*.ml` reuse the lemmas of the passage from infinity
  to the finite places (`Tensor/rh_price_height_obstruction.ml`,
  `Tensor/rh_price_height_amp.ml`) for the menu bound of the abc document.
- The calculus of prices: theorems of the files `Tensor/rh_price_*.ml` on
  sums, wires and shared labels (`RH_PRICE_VAL_SUM_LE`, `RH_PRICE_VAL_WIRE`,
  `RH_PRICE_VAL_SHARED`) and joint convexity (`RH_PRICE_CONVEX_ON_REAL`),
  used by files `ABC/abc_cost_*.ml` and `ABC/abc_height_price_*.ml`.
- The vocabulary: `idx` and layouts, `tr_tensor_layout_prod`,
  `tr_tensor_layout_atom`, `tr_tensor_tmul`, `tr_tensor_wire`,
  `tr_tensor_flat_width`, `lib_rlog`; places and gauges.
- The shared modules of the abc port: multivariate polynomials
  (`tr_mv_polynomial_monomial`, `tr_mv_polynomial_rename`), matrix
  approximation (`tr_matrix_approx_low_rank`) and the others of section 6.
- One lemma of the tensor rates, of `Tensor/rh_tensor_rate_triangle.ml`,
  cited in `ABC/abc_cost_switch.ml`. `RH_TENSOR_RATE_TRIANGLE_BEHREND`: for
  m >= 2 there is a set of numbers below n = 2^(m(m+1)) without three terms
  in arithmetic progression, and n times the number of its elements is at
  least 2^(2m^2 - 2m). [L] takes the bound of Behrend from its library at
  this place ('Behrend.roth_lower_bound' in
  ExtendedRiemannHypothesis/TensorRate/Triangle.lean). The 19 files of the
  tensor rates are loaded for it.

### 7.4 Beal

Section 8 of doc/ROUTE_BEAL.md is the interface. Beal started from this
port: the analytic part of its Lean development stands on the tensor and
price calculus of [L], and its files load the layouts, flat prices, places,
gauges and price views of the foundation (for instance
`Tensor/tr_tensor_layout_basic.ml`, `Tensor/tr_tensor_flat_defs.ml`,
`Tensor/tr_arith_place_product.ml`, `Tensor/rh_price_view_defs.ml`). The
load of `Beal/beal_conjecture.ml` has 244 files of the foundation.

- One deep theorem, `RH_COLD_PRICE_EXISTS_PF`, cited once, in
  `Beal/beal_gauss_support_cold.ml`, which carries it to every field of
  characteristic 0 that is algebraic over Q
  (`BEAL_GAUSS_SUPPORT_COLD_PRICE_EXISTS_PF`).
- Two theorems on plane prices, `RH_PRICE_TRANSLATION` and
  `RH_PRICE_CONVEX_ON_REAL` (`Tensor/rh_price_joint_convex.ml`).
- The vocabulary: `idx` and layouts; prices and their calculus (`rh_price`,
  `rh_plane_price`, `rh_flex_price`, `rh_cold_price`, limits along a model,
  `rh_price_model`, the product formula as a property,
  `rh_cold_price_product_formula`); views; the finite places with their
  weights and absolute values and the two product formulas
  (`TR_ARITH_PLACE_PRODUCT_FORMULA`, cited in `Beal/beal_weighted.ml`, and
  `TR_ARITH_GAUGE_PRODUCT_FORMULA`); `lib_rlog` and the ultrafilters of
  `Tensor/lib_nets.ml`; and the ring `rh_marginal_witt_packing_full`.

The load of Beal has none of the files of the tensor rates, and no file of
the calculus outside the foundation (5.6, 5.7).

### 7.5 Hilbert's tenth problem over Q

`H10/hilbert_tenth_over_q.ml` loads `ABC/abc_conjecture.ml` and, above it,
six files `ABC/abc_app_*.ml` with the consequence of abc that it needs: the
height bound `H10_HEIGHT_BOUND` (`H10/squaring.ml`; doc/ROUTE_H10.md,
section 3, point 4), which is derived from the theorem
`ABC_RATIONAL_REDUCTION` of the abc document. The load has the 270 files of
the foundation that the load of abc has. Of the foundation the files of the
directory `H10/` and the files `ABC/abc_app_*.ml` name in their own loading
lines only the prelude `Tensor/lib_prelude.ml`: what they take of it comes
through the proof of abc.

## 8. What the foundation rests on, and what it does not use

The files of the foundation load only library files, of this repository and
of HOL Light, the first of them through `Tensor/lib_prelude.ml`; no file of
the foundation loads a file of `RH/`, `ABC/`, `Beal/` or `H10/`. What the
files use of the libraries, by directory:

- Multivariate: metric spaces, topology and nets, vectors, the complex
  numbers, real analysis, transcendental functions, integration, measure.
  Theorems of note: the product of compact spaces is compact
  (`COMPACT_SPACE_PRODUCT_TOPOLOGY`), for the space of points of 5.4; the
  Gaussian integral (`HAS_REAL_INTEGRAL_GAUSSIAN`,
  `Multivariate/poisson_summation.ml`), for the mean width; the theorem of
  Stone and Weierstrass (`STONE_WEIERSTRASS`), for
  `Tensor/lib_fourier_plane.ml`, which the RH family alone loads.
- Library: rings and fields (`Library/ringtheory.ml`,
  `Library/fieldtheory.ml`), matrices over a ring and determinants, groups,
  sums, products and permutations; Zorn's lemma
  (`ZL_SUBSETS_UNIONS_NONEMPTY`, `Library/wo.ml`).
- ANT: number fields and their rings of integers as Dedekind domains,
  absolute values, finite and infinite places, complex embeddings, the
  algebraic numbers. Theorems of note: the product formula of a number field
  (`NUMBER_FIELD_PRODUCT_FORMULA_PLACES`, `ANT/number_field_places.ml`),
  from which `TR_ARITH_PLACE_PRODUCT_FORMULA` is derived; the fundamental
  identity (`NUMBER_FIELD_FUNDAMENTAL_IDENTITY`); weak approximation and the
  Chinese remainder theorem (`ABSOLUTE_VALUE_WEAK_APPROXIMATION`,
  `CHINESE_REMAINDER_IDEALS`); Minkowski's theorems on ideals and on linear
  forms (`NUMBER_FIELD_IDEAL_MINKOWSKI`, `MINKOWSKI_LINEAR_FORMS`).
- Algebra: modules over a ring, their bases, spans and dimension
  (`Algebra/modules.ml`, `Algebra/vectorspaces.ml`), submodules of free
  modules over a principal ideal domain (`Algebra/pidmodules.ml`), and one
  lemma of logic that stands in `Algebra/matrix_groups.ml`.
- FLT: the Witt polynomials of `FLT/wittvectors.ml` and `FLT/wittring.ml`,
  used by `Tensor/rh_marginal_witt_packing.ml` alone.
- 100: theorems of `100/pnt.ml` and one of `100/bertrand.ml`, used by
  `Tensor/tr_arith_prime_tauberian.ml` (`NEWMAN_INGHAM_THEOREM_STRONG` among
  them), which the load of ERH alone has.

For the product formula alone: `Tensor/rh_price_global.ml` loads 230 of the
284 files of the foundation, 10 library files of this repository and 128 of
HOL Light. The import cone of Price/Global.lean in [L] has 241 modules with
70,780 lines.

Not used:

- No zeta function and no L-function. `Tensor/lib_prelude.ml` loads
  `Multivariate/zeta_functional_equation.ml` and `Sieve/zeta_window.ml` for
  the proofs that stand on the foundation; of the files of the foundation
  only `Tensor/tr_arith_prime_tauberian.ml`, which the load of ERH alone
  has, uses a theorem of a file on zeta or L-functions.
- No adeles, no local fields, no class field theory: those of [L] (in its
  directory Arith) are not ported (section 9), and of the library files the
  foundation uses the ideal theory of number fields.
- No measures and no probability: a measure is replaced by a positive
  linear functional (`Tensor/lib_positive_functional.ml`), the mean width is
  an integral over the plane, and the thermal samples of the product
  formula are single prices, not a distribution.
- Nothing of the proofs above it. In particular the proofs of abc and of
  Beal's conjecture do not rest on the Riemann hypothesis: of the 594 files
  with the prefix `rh_` the load of abc has 65 and the load of Beal 49, all
  of them files of the foundation. Outside the prices these are the 19 files
  of the tensor rates, which abc loads for two lemmas (7.3), and
  `Tensor/rh_marginal_witt_packing.ml`, which Beal loads (doc/ROUTE_BEAL.md,
  section 8).

## 9. What is not proved, and what is not here

- [ACH], [ATG], [Geom] and [SAC] as such: their theorems are not stated,
  only what the comparison uses (section 5). In particular: the adelic
  comparison theorem with its distributions ([ACH], Theorem A.1) and its
  simultaneous form ([SAC], Theorem 1.3); display (4.4) of [ERH], with
  suprema and the sum over all finite places; spectral flats of every
  dimension and the prices on a Hilbert space ([Geom], Theorems 1.1 and 1.2;
  [ATG], Theorem 5.8); the two-error bound in the form of [ATG], Theorem
  1.1, and its applications to field traces (Theorems 16.4 and 16.7 there).
  What the repository has of [Geom], Theorem 1.1, is its case of the plane
  over the algebraic numbers (a remark of this file): a cold price is
  additive on products, monotone under restrictions and has the rule of
  direct sums, and its value at a label shared by a finite set of points is
  the mean width of the set times the logarithm of the size of the alphabet
  (`RH_PRICE_VAL_SHARED`, `RH_PRICE_VAL_WIRE`, `Tensor/rh_price_sum.ml`;
  natural logarithms, where [Geom] has base 2).
- Of [L]: of its arithmetic (the directory Arith) the places, the gauges and
  one transference theorem are here; its gauges on vector spaces, its minima
  and its Mahler compactness are not ported, and the modules of the flat law
  that the plane does not need (5.7) have no file. The Lean's own adeles,
  local fields, class field theory and Tate's thesis (122 modules of the
  subdirectories Adele, Local, CFT, Artin and Thesis of the directory Arith
  in the import cone of ExtendedRiemannHypothesis/Main.lean) are not ported;
  the ERH document says what stands in their place. The generality of
  'ColdPrice.exists_pf' (Price/Global.lean: every field algebraic over Q) is
  reached in the files of Beal, not here.
- The files of the calculus that are not of the foundation: the twelve files
  `RH/rh_price_*.ml` and the 25 files `RH/oai_*.ml` of the flat law belong
  to the proof of RH (section 6, 5.6, 5.7), and the three files
  `ABC/oai_*.ml` to the proof of abc. Ports of other modules of [L] that
  have the prefixes of the calculus are not in this repository, because no
  theorem of a top file needs them: among them those of the modules of [L]
  on algebraic geometry (its directory Transcendence/Geo) and what the
  effective form of abc and Vojta's conjecture of [L] add to the calculus.
  Nothing in this file rests on them.
- The Lean proof of Schanuel's conjecture. Schanuel
  (Transcendence/Schanuel.lean, 5,984 modules, 1.41 million lines) contains
  146 tensor modules, 116 of them those of ERH, and no module of
  ExtendedRiemannHypothesis. The 39 files `Tensor/tr_schanuel_*.ml` are
  ports of modules of its directory, of the 40 that are in the import cone
  of ExtendedRiemannHypothesis/Main.lean; the repository has no result on
  the conjecture.
- A relation between the definitions of the foundation and those of [L].
  They were translated by hand; no theorem says that a constant of the
  repository is the notion of [L]. The final statements of the proofs do not
  depend on it: the statements of `RH_MAIN_RIEMANN_HYPOTHESIS`, of the
  theorems of `RH/extended_riemann_hypothesis.ml`, of
  `ERH_GRH_DIRICHLET_L_CRITICAL_LINE`, of `ABC_ABC`, `BEAL_CONJECTURE` and
  `H10Q_INTEGERS_DIOPHANTINE`, with the definitions under them, contain no
  constant that a file of the foundation defines. Three statements do:
  `ABC_ABC_VARIANTS_QUALITY` (the logarithm `lib_rlog`), and
  `ERH_GRH_HECKE_RAT` and `ERH_GRH_HECKE_ABELIAN` (the finite places
  `tr_arith_fin_place`).

## 10. Sizes

The lines of the files, the top-level phrases of the loads, their seconds
and their memory are made by each build of the repository and are not stated
here: `README.md` has the table of the loads, `doc/timing_sessions.tsv` each
load and each stage of the load of the RH family, `doc/timing.tsv` the
seconds of every file in each load, and `doc/LAYOUT.md` the files and lines
of the directories and of the groups of files of `Tensor/`.

The foundation in the loads: the files of `Tensor/`, of its 284, that a top
file reaches by the loading lines.

    load                                   files of Tensor/
    RH/riemann_hypothesis.ml                            263
    RH/extended_riemann_hypothesis.ml                   265
    ABC/abc_conjecture.ml                               270
    H10/hilbert_tenth_over_q.ml                         270
    Beal/beal_conjecture.ml                             244

The six top files `RH/grh_*.ml` add none to those of ERH. The largest group
is the diagonal (75 files); section 6 has the groups.

The Lean library [L] (the copy of section 11): the import cone of
ExtendedRiemannHypothesis/Main.lean has 1,080 modules with 199,518 lines,
that of ABC/Main.lean 507 with 104,499, that of Beal/Main.lean 923 with
176,129. By part of the calculus: the modules in the three cones, then the
files of the repository with the prefix of the part, and those of them that
are in `Tensor/`:

    part of [L]                           ERH    abc   Beal   files  of them
    Transcendence/Tensor                  116    116    116     114      114
    Transcendence/Schanuel                 40     38     38      39       39
    Transcendence/Arith                   182     25     31      15       15
    Transcendence/Shared                   21     24     18      25       25
    ExtendedRiemannHypothesis/Price        60     45     47      60       48
    ExtendedRiemannHypothesis/TensorRate   45      -      -      39       19
    LinearAlgebra/SpectralBooks            36      -      -      27        2

What this file says of uses (a theorem is cited in a file, files use a
definition) is a syntactic notion: a top-level phrase uses the latest
earlier phrase that binds a name that it mentions, and the phrases that
define the constants and types of its terms. It can count too much (a name
that a proof mentions and does not need) and does not see a theorem that is
stored and fetched. The statements that a named theorem is cited in a named
file were checked in the text of the file. The counts of files are counted
in the repository: the files of a directory or with a prefix, and what a
file loads by the loading lines, itself counted.

## 11. Sources

All are in the repository github.com/openai/math; the copy used was
downloaded on 15 December 2026.

- [ERH] OpenAI, The extended Riemann hypothesis for Dedekind zeta
  functions, preprint, 11 December 2026. Read for this file: Section 4 with
  the proofs of Theorem 4.2 and Lemma 4.3, and the passage of 2.5 with
  display (2.6).
- [OAI2] OpenAI, The abc conjecture, preprint, 11 December 2026 (the key is
  that of doc/ROUTE_H10.md). Read: the titles and statements of Section 9.
- [ATG] OpenAI, Arithmetic tensor geometry, preprint, edition of 11
  December 2026 (the title page is dated 9 December 2026). Read: the
  introduction, the statements of Theorems 3.4, 4.2 and 5.8, of Lemma 4.3
  and of the theorems of Section 16, and the titles of the sections.
- [Geom] OpenAI, Euclidean geometry in the asymptotic spectrum of tensors,
  preprint, 24 November 2026. Read: the introduction, and the titles and
  the statements cited.
- [ACH] OpenAI, Adelic comparison for tensors and Hodge filtrations,
  preprint, edition of 11 December 2026 (the title page is dated 9 December
  2026). Read: Section A1 with the statement of Theorem A.1, and the titles
  of Section A. Its sections are lettered.
- [SAC] OpenAI, Simultaneous adelic comparison and arithmetic tensor
  geometry, preprint, 14 December 2026. Read: Sections 1.1 and 1.2 with
  Definition 1.2 and Theorem 1.3.
- [L] OpenAI, the Lean library lean/OAI of that repository, with its guides
  lean/docs/382.md, 384.md and 385.md. Read: the files named in this
  document, for the statements and declarations cited, and the import lines
  of the modules, for the import cones; nothing of it was compiled or run.

Cited from these, not read: [Str] V. Strassen, The asymptotic spectrum of
tensors, 1988 (reference of [ERH] and [Geom]); Khoruzhii's fermionic
construction (reference [22] of [ATG]); Bryant and Tupper on the mean-width
diversity (reference of [ERH], [ACH] and [SAC]).

The account of the port in sections 3 to 5 and the list of 9 go back to a
description of the proofs of RH, ERH and abc together that was written at
the port and, for what the port changed against [L], to the headers that the
files had then (they named the Lean declarations one by one and listed the
departures; the headers of the files of the foundation now describe the
files without reference to [L]). Neither is in this repository. Every such
statement that this document makes was checked in [L] or in the repository,
or is marked.
