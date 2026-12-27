(* ========================================================================= *)
(* A valuation bound for integral finite adeles: an integral finite adele of *)
(* a Dedekind domain whose component at a nonzero prime P is nonzero has     *)
(* nonnegative P-adic valuation (FINITE_ADELE_VALUATION_INTEGRAL_NONNEG).    *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 13 theorems of this file is kept.    *)

type_invention_error := false;;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Library/card.ml";;
needs "Library/floor.ml";;
needs "100/inclusion_exclusion.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/regulator.ml";;
needs "FLT/adeles.ml";;
needs "Algebra/linear_groups.ml";;
needs "FLT/adelicgl2.ml";;
needs "FLT/automorphic.ml";;
needs "FLT/adele_ring.ml";;
type_invention_error := true;;

let adeliclevelhecke_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General: an integral finite adele with nonzero P-component has            *)
(* nonnegative P-adic valuation.                                             *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_VALUATION_INTEGRAL_NONNEG = prove
 (`!(r:A ring) P (x:finite_adele).
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        x IN integral_finite_adeles r /\
        ~(x P = ring_0(fraction_ring(adic_completion_ring r P)))
        ==> &0 <= finite_adele_valuation r P x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:finite_adele) IN ring_carrier(finite_adele_ring (r:A ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_FINITE_ADELES_SUBRING; subring_of];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `x:finite_adele`]
     FINITE_ADELE_VALUATION_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC `(x:finite_adele) IN integral_finite_adeles(r:A ring)` THEN
  ASM_SIMP_TAC[integral_finite_adeles; cartesian_product; IN_ELIM_THM]);;

the_interface := adeliclevelhecke_saved_interface;;
