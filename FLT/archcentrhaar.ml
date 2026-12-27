(* Pruned for this repository: none of the 40 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

type_invention_error := false;;
needs "Multivariate/measure.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/determinants.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Library/card.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_groups.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/integral.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/classgroup_group.ml";;
needs "FLT/measurespace.ml";;
needs "FLT/measureintegral.ml";;
needs "FLT/measureproduct.ml";;
needs "FLT/haarquotient.ml";;
needs "FLT/haarconstruct.ml";;
needs "Algebra/vectorspaces.ml";;
needs "Algebra/matrix_groups.ml";;
needs "Algebra/matrix_modules.ml";;
prioritize_real();;
needs "Algebra/linear_groups.ml";;
type_invention_error := true;;

let archcentrhaar_saved_interface = !the_interface;;

prioritize_real();;

the_interface := archcentrhaar_saved_interface;;
