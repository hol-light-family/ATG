(* Pruned for this repository: none of the 92 theorems of this file is kept; *)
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
needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_groups.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/integral.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/classgroup_group.ml";;
needs "Library/rstc.ml";;
needs "Algebra/vectorspaces.ml";;
needs "Algebra/linear_groups.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/integrality.ml";;
needs "ANT/fingen_group.ml";;
needs "Multivariate/complex_field.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "FLT/measurespace.ml";;
needs "FLT/measureintegral.ml";;
needs "FLT/measureproduct.ml";;
needs "FLT/haarquotient.ml";;
needs "FLT/haarconstruct.ml";;
prioritize_real();;

needs "FLT/archcentrhaar.ml";;
needs "FLT/archorbreal.ml";;

needs "Library/isum.ml";;
needs "Library/iter.ml";;
needs "Algebra/matrix_modules.ml";;
needs "FLT/haarmeasure.ml";;
needs "FLT/adele_ring.ml";;
needs "FLT/adelicgl2.ml";;
needs "Algebra/field_modules.ml";;
needs "FLT/fundomain.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/cauchy.ml";;
type_invention_error := true;;

let archorbsplit_saved_interface = !the_interface;;

prioritize_real();;

the_interface := archorbsplit_saved_interface;;
