(* Pruned for this repository: none of the 11 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

type_invention_error := false;;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Multivariate/transcendentals.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Library/card.ml";;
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
needs "ANT/fractional_ideals.ml";;
needs "ANT/different.ml";;
needs "Library/floor.ml";;
needs "ANT/relative_split.ml";;
needs "Library/sl2z.ml";;
needs "Library/iter.ml";;
needs "Library/rstc.ml";;
needs "Library/isum.ml";;
needs "Algebra/vectorspaces.ml";;
needs "Algebra/linear_groups.ml";;
needs "Library/fieldtheory.ml";;
needs "FLT/automorphic.ml";;
needs "Algebra/matrix_modules.ml";;
type_invention_error := true;;

let adelicheckecoset_saved_interface = !the_interface;;
prioritize_num();;

the_interface := adelicheckecoset_saved_interface;;
