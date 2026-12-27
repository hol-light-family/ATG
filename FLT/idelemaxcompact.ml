(* Pruned for this repository: none of the 4 theorems of this file is kept;  *)
(* the file stays for what it loads.                                         *)

type_invention_error := false;;
needs "100/inclusion_exclusion.ml";;
needs "Library/card.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/metric.ml";;
needs "Library/ring_groups.ml";;
needs "Library/grouptheory.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/integral.ml";;
needs "Library/ringtheory.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/minkowski_theory.ml";;
needs "ANT/valuation_ring.ml";;
needs "Multivariate/transcendentals.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/different.ml";;
needs "Library/floor.ml";;
needs "ANT/relative_split.ml";;
needs "Library/sl2z.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_decomposition.ml";;
needs "Library/galois.ml";;
needs "Library/symmetric_group.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/sunits.ml";;
needs "FLT/automorphic.ml";;
needs "Algebra/linear_groups.ml";;
needs "FLT/adele_ring.ml";;
needs "FLT/adelicgl2.ml";;
needs "FLT/idelefundomain.ml";;
type_invention_error := true;;

let idelemaxcompact_saved_interface = !the_interface;;
prioritize_num();;

the_interface := idelemaxcompact_saved_interface;;
