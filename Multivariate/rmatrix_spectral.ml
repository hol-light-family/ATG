(* ========================================================================= *)
(* The units of the ring of complex numbers.                                 *)
(*                                                                           *)
(*   COMPLEX_RING_UNIT       z is a unit of complex_ring iff it is not 0     *)
(*                                                                           *)
(* The file loads Library/rmatrix.ml and Multivariate/rmatrix_posdef.ml, the *)
(* matrices over index sets and the positive definite hermitian complex      *)
(* matrices, for the files that need it.                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 96 theorems of this file is kept.    *)

needs "Library/products.ml";;
needs "Library/rmatrix.ml";;

needs "Multivariate/complex_ring.ml";;
needs "Multivariate/rmatrix_posdef.ml";;

prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The units of complex_ring.                                                *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_RING_UNIT = prove
 (`!z. ring_unit complex_ring z <=> ~(z = Cx(&0))`,
  SIMP_TAC[FIELD_UNIT; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV]);;
