(* Pruned for this repository: none of the 46 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
let weilplaces_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetadatum.ml";;
type_invention_error := false;;
needs "FLT/weildatum.ml";;
type_invention_error := false;;
needs "FLT/infinite_adele_mixed.ml";;
type_invention_error := false;;
needs "FLT/heckechar.ml";;
needs "FLT/adele_galois.ml";;
type_invention_error := false;;
needs "FLT/adelic_height.ml";;
type_invention_error := false;;
needs "FLT/adelicfourier.ml";;
type_invention_error := false;;
needs "FLT/adelicschwartz.ml";;
type_invention_error := false;;
needs "FLT/tatelocal_fourier.ml";;
needs "FLT/haarquotient.ml";;
needs "FLT/haarconstruct.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Library/ring_groups.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "Multivariate/complex_ring.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/minkowski_theory.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_decomposition.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "ANT/valuation_residue.ml";;
needs "FLT/measureconv.ml";;
type_invention_error := false;;

type_invention_error := false;;

type_invention_error := false;;
needs "FLT/haarconstruct.ml";;
type_invention_error := false;;
needs "FLT/weillattice.ml";;
type_invention_error := false;;
needs "FLT/weilfibre.ml";;
type_invention_error := weilplaces_saved_tie;;

let weilplaces_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

the_interface := weilplaces_saved_interface;;
