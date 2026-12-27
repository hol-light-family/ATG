(* ========================================================================= *)
(* The idele norm is nonnegative on all pairs, units or not                  *)
(* (IDELE_NORM_POS_LE).                                                      *)
(*                                                                           *)
(* The types of the adeles and of GL2 of the adeles are abbreviated in this  *)
(* file by rsua_ad and rsua_gl (type abbreviations, removed at the end).     *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 103 theorems of this file is kept.   *)

let cbd_rs_unfold_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetasum.ml";;
type_invention_error := false;;
needs "FLT/idelefundomain.ml";;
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
needs "FLT/cbd_rs_defs.ml";;
type_invention_error := false;;

type_invention_error := false;;

type_invention_error := false;;

type_invention_error := false;;
needs "FLT/cuspunfold.ml";;
type_invention_error := false;;
needs "FLT/ideleclass_haar.ml";;
type_invention_error := true;;

let cbd_rs_unfold_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The idele norm is nonnegative on all pairs, units or not.                 *)
(* ------------------------------------------------------------------------- *)

let IDELE_NORM_POS_LE = prove
 (`!(k:A ring) x. &0 <= idele_norm k x`,
  ASM_SMT_TAC[idele_norm; REAL_LE_MUL; infinite_idele_norm; finite_idele_norm;
    PRODUCT_POS_LE_GEN; NORM_POS_LE; REAL_ZPOW_LE]);;

the_interface := cbd_rs_unfold_saved_interface;;
type_invention_error := cbd_rs_unfold_saved_tie;;
