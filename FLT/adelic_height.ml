(* ========================================================================= *)
(* Components of the adeles and ideles of a number field.                    *)
(* A unit of the adele ring adele_ring k has a unit of the infinite adeles   *)
(* as its first component (ADELE_RING_UNIT_FST), so its components at the    *)
(* complex embeddings are nonzero (IDELE_FST_COMPONENT_NONZERO); the second  *)
(* component of an adele is a finite adele (ADELE_RING_CARRIER_SND).         *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 76 theorems of this file are kept.   *)

needs "FLT/ideles.ml";;
needs "FLT/infinite_adele_mixed.ml";;
needs "Library/floor.ml";;
needs "Algebra/linear_groups.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/nf_valuation.ml";;
needs "FLT/adeles.ml";;
needs "FLT/adelicgl2.ml";;
needs "Library/sl2z.ml";;

let ADELE_RING_CARRIER_SND = prove
 (`!(k:A ring)
    (x:adele).
        x IN ring_carrier(adele_ring k)
        ==> SND x IN ring_carrier(finite_adele_ring(ring_of_integers k))`,
  ASM_SMT_TAC[adele_ring; PROD_RING; IN_CROSS]);;

let ADELE_RING_UNIT_FST = prove
 (`!(k:A ring)
    (x:adele).
        ring_unit (adele_ring k) x
        ==> ring_unit (infinite_adele_ring k) (FST x)`,
  ASM_SMT_TAC[adele_ring; RING_UNIT_PROD_RING]);;

let IDELE_FST_COMPONENT_NONZERO = prove
 (`!(k:A ring)
    (x:adele) s.
        ring_unit (adele_ring k) x /\ s IN complex_embeddings k
        ==> ~(FST x s = Cx(&0))`,
  MESON_TAC[ADELE_RING_UNIT_FST; RING_UNIT_INFINITE_ADELE_RING]);;
