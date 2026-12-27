(* Pruned for this repository: none of the 87 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

let cbd_defs_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_ring.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_field.ml";;
needs "FLT/measurespace.ml";;
needs "FLT/ideles.ml";;
needs "FLT/adelicgl2.ml";;
needs "FLT/automorphic.ml";;
needs "Algebra/linear_groups.ml";;
needs "FLT/adele_ring.ml";;
needs "ANT/regulator.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/cauchy.ml";;
needs "FLT/infinite_adele_mixed.ml";;
needs "FLT/measureintegral.ml";;
needs "Library/rstc.ml";;
needs "Library/grouptheory.ml";;
needs "Library/isum.ml";;
needs "Library/iter.ml";;
needs "Library/ring_groups.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "Algebra/matrix_modules.ml";;
needs "Algebra/vectorspaces.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/finite_fields.ml";;
needs "FLT/haarmeasure.ml";;
needs "Library/galois.ml";;
needs "Algebra/field_modules.ml";;
needs "FLT/fundomain.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/prime_split.ml";;
needs "FLT/adelic_box.ml";;
needs "FLT/adelicfourier.ml";;
needs "FLT/idele_content.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/adelichaar.ml";;
needs "ANT/places.ml";;
needs "Library/ring_det.ml";;
needs "FLT/adelicpoisson.ml";;
needs "FLT/archsplitmatch.ml";;
needs "Algebra/cup_products.ml";;
needs "Algebra/linear_algebra.ml";;
needs "ANT/ring_of_integers.ml";;
needs "FLT/adeles_topology.ml";;
needs "FLT/haarquotient.ml";;
type_invention_error := false;;
needs "Multivariate/homology.ml";;
needs "FLT/adele_galois.ml";;
type_invention_error := false;;
needs "FLT/heckechar.ml";;
type_invention_error := false;;

type_invention_error := false;;
needs "FLT/adele_basechange.ml";;
type_invention_error := false;;

type_invention_error := false;;

type_invention_error := false;;
needs "ANT/valuation_ring.ml";;
needs "FLT/localfield.ml";;
type_invention_error := false;;
needs "FLT/mf_analysis.ml";;
type_invention_error := false;;
needs "Multivariate/infinite_galois.ml";;
needs "FLT/glinfadeleopen.ml";;
type_invention_error := false;;
needs "FLT/exactfundomain.ml";;
type_invention_error := false;;

type_invention_error := false;;
needs "FLT/ltlines.ml";;
type_invention_error := false;;

type_invention_error := false;;
needs "FLT/cbd_hs_defs.ml";;

type_invention_error := false;;
needs "FLT/archorbsplit.ml";;
type_invention_error := false;;
needs "FLT/mf_newform_level.ml";;

type_invention_error := false;;
needs "FLT/ideleclass_haar.ml";;

(* Autoformalization/fourier_transform.ml, which the chain of                *)
(* FLT/cbd_real_defs.ml loads, has no numeral pins and fails when the real   *)
(* numerals are on top (it applies COMPLEX_RING to a product that is then    *)
(* read over the reals). So it is loaded here first, under the complex       *)
(* numerals and with the constant phi hidden; the interface is put back      *)
(* after it.                                                                 *)
let cbd_defs_fourier_interface = !the_interface;;
prioritize_complex();;
hide_constant "phi";;
type_invention_error := false;;
needs "Autoformalization/fourier_transform.ml";;
unhide_constant "phi";;
the_interface := cbd_defs_fourier_interface;;
type_invention_error := false;;
needs "FLT/cbd_real_defs.ml";;

type_invention_error := false;;
needs "FLT/cbd_inert_defs.ml";;

(* Multivariate/family_sums.ml sets the complex numerals itself; the         *)
(* interface is restored after it.                                           *)
let cbd_defs_products_interface = !the_interface;;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
the_interface := cbd_defs_products_interface;;
type_invention_error := cbd_defs_saved_tie;;

let cbd_defs_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

the_interface := cbd_defs_saved_interface;;
