(* ========================================================================= *)
(* Integrals of functions of the idele norm over a fundamental domain of the *)
(* principal ideles of a number field k.                                     *)
(*                                                                           *)
(* For a Haar measure on the ideles and a fundamental domain dom of the      *)
(* principal ideles, the function |t| / (1 + |t|^2) of the idele norm |t| is *)
(* integrable on dom, and for a > 0 the integral of |t|^a over the part      *)
(* |t| <= 1 of dom is vo / a with a constant vo > 0 (RSEB_NORM_INTEGRALS,    *)
(* which restates RSEA_NORM_INTEGRALS of FLT/cbd_rs_eisenstein.ml, as        *)
(* HAS_REAL_INTEGRAL_RPOW_CUTOFF_INV restates RSEA_RPOW_CUTOFF_INTEGRAL).    *)
(* Small lemmas: RSEB_INTEGRAL_EQ_ON, RSEB_ADELE_MAP_0, RSEB_IDELE_NORM_INV. *)
(*                                                                           *)
(* Loading: the needs lines below, in this order (FLT/thetasum.ml            *)
(* first); the file pins the numeral priorities after them and restores the  *)
(* interface at its end.                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 60 theorems of this file are kept.   *)

let cbd_rs_eisbound_saved_tie = !type_invention_error;;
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
needs "FLT/cbd_rs_lattice.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_eisenstein.ml";;
type_invention_error := true;;

let cbd_rs_eisbound_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

let RSEB_INTEGRAL_EQ_ON = prove
 (`!(m:A measure_space) (f:A->real^N) h.
        (!x. x IN measure_carrier m ==> f x = h x)
        ==> measure_integral m f = measure_integral m h`,
  MESON_TAC[MEASURE_INTEGRAL_EQ_ON]);;

(* ------------------------------------------------------------------------- *)
(* An integral over the positive reals against dy / y: of y^a cut off at     *)
(* y <= 1 (value 1 / a for a > 0, by the fundamental theorem of calculus on  *)
(* [0,1] with the derivative taken in the interior only).                    *)
(* ------------------------------------------------------------------------- *)

let HAS_REAL_INTEGRAL_RPOW_CUTOFF_INV = prove
 (`!a. &0 < a
       ==> ((\y. (if y <= &1 then y rpow a else &0) * inv y)
            has_real_integral inv a) {y | &0 < y}`,
  MATCH_ACCEPT_TAC RSEA_RPOW_CUTOFF_INTEGRAL);;

new_type_abbrev("rseb_adele",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;

(* ------------------------------------------------------------------------- *)
(* The two integrals of functions of the idele norm over a fundamental       *)
(* domain of the principal ideles.                                           *)
(* ------------------------------------------------------------------------- *)

let RSEB_NORM_INTEGRALS = prove
 (`!(k:A ring) (mi:rseb_adele measure_space) (dom:rseb_adele->bool).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                           mi dom
        ==> ?vo. &0 < vo /\
                 measure_real_integrable (restrict_measure mi dom)
                   (\t. idele_norm k t * inv(&1 + idele_norm k t pow 2)) /\
                 &0 <= measure_real_integral (restrict_measure mi dom)
                   (\t. idele_norm k t * inv(&1 + idele_norm k t pow 2)) /\
                 (!a. &0 < a
                      ==> measure_real_integrable (restrict_measure mi dom)
                            (\t. if idele_norm k t <= &1
                                 then idele_norm k t rpow a else &0) /\
                          measure_real_integral (restrict_measure mi dom)
                            (\t. if idele_norm k t <= &1
                                 then idele_norm k t rpow a else &0) =
                          vo * inv a)`,
  MATCH_ACCEPT_TAC RSEA_NORM_INTEGRALS);;

(* ------------------------------------------------------------------------- *)
(* The image of 0 in the adeles, the idele norm of an inverse.               *)
(* ------------------------------------------------------------------------- *)

let RSEB_ADELE_MAP_0 = prove
 (`!k:A ring. number_field k
              ==> adele_map k (ring_0 k) = ring_0(adele_ring k)`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
    RING_MONOMORPHISM_ADELE_MAP]);;

let RSEB_IDELE_NORM_INV = prove
 (`!(k:A ring) (u:rseb_adele).
        number_field k /\ ring_unit (adele_ring k) u
        ==> idele_norm k (ring_inv (adele_ring k) u) = inv(idele_norm k u)`,
  MATCH_ACCEPT_TAC ADELIC_FOURIER_INTEGRAL_COMP_MUL_LEFT_AFI_IDELE_NORM_INV);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary facts for the two theorems: the points of a fundamental domain  *)
(* are ideles; the passage from 1 + height to the height; the comparison of  *)
(* the polar term at a point and at its translate by a central idele.        *)
(* ------------------------------------------------------------------------- *)

let RSEB_DOM_UNITS = prove
 (`!(k:A ring) (mi:rseb_adele measure_space) (dom:rseb_adele->bool).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                           mi dom
        ==> dom IN measure_sets mi /\
            measure_carrier(restrict_measure mi dom) = dom /\
            !t. t IN dom ==> ring_unit (adele_ring k) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(dom:rseb_adele->bool) IN measure_sets mi` ASSUME_TAC THENL
   [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE] THEN
  SUBGOAL_THEN `radon_measure (idele_topology (k:A ring)) mi` ASSUME_TAC THENL
   [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
  MP_TAC(ISPECL [`mi:rseb_adele measure_space`; `dom:rseb_adele->bool`]
    MEASURE_SETS_SUBSET_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [radon_measure]) THEN
  ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; SUBSET; IN_ELIM_THM]);;

remove_type_abbrev "rseb_adele";;

the_interface := cbd_rs_eisbound_saved_interface;;
type_invention_error := cbd_rs_eisbound_saved_tie;;
