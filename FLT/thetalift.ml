(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: a general    *)
(* lemma on the projections of the adele ring (no theta notion).             *)
(*                                                                           *)
(* ADELE_RING_FST_SND: FST and SND are ring homomorphisms from the adele     *)
(* ring of k to the infinite adele ring and to the finite adele ring, and    *)
(* the components of 1 and 0 are 1 and 0.                                    *)
(*                                                                           *)
(* Loading: the needs lines below in this order; the file sets its numeral   *)
(* priorities and restores the interface at its end.                         *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 73 theorems of this file is kept.    *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back. thetasum.ml comes       *)
(* first: its chain has 100/fourier.ml, which sets no numeral priorities     *)
(* and loads only early in a chain.                                          *)
(* ------------------------------------------------------------------------- *)

let thetalift_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetasum.ml";;
type_invention_error := false;;
needs "FLT/idelefundomain.ml";;
type_invention_error := false;;
needs "FLT/measureconv.ml";;
type_invention_error := false;;
needs "FLT/first_inequality.ml";;
type_invention_error := false;;
needs "FLT/quadideles.ml";;
type_invention_error := false;;
needs "FLT/thetaaverage.ml";;
type_invention_error := thetalift_saved_tie;;

let thetalift_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The projections of the adele ring.                                        *)
(* ------------------------------------------------------------------------- *)

let ADELE_RING_FST_SND = prove
 (`!(k:A ring).
        ring_homomorphism (adele_ring k,infinite_adele_ring k) FST /\
        ring_homomorphism
          (adele_ring k,finite_adele_ring(ring_of_integers k)) SND /\
        FST(ring_1(adele_ring k)) = ring_1(infinite_adele_ring k) /\
        FST(ring_0(adele_ring k)) = ring_0(infinite_adele_ring k) /\
        SND(ring_1(adele_ring k)) =
        ring_1(finite_adele_ring(ring_of_integers k)) /\
        SND(ring_0(adele_ring k)) =
        ring_0(finite_adele_ring(ring_of_integers k))`,
  REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST; RING_HOMOMORPHISM_SND;
              PROD_RING]);;

the_interface := thetalift_saved_interface;;
