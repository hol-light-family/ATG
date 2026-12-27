(* Pruned for this repository: 1 of the 123 theorems of this file is kept.   *)
(* The file stays for it, for what it loads and for the parser state that it *)
(* sets.                                                                     *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecweil.ml";;
needs "FLT/laurentfield.ml";;

(* The caller's interface and flag are saved here and restored at the end of *)
(* the file. In between, real has priority and type_invention_error is on;   *)
(* prioritize_num() comes first, so that a symbol without a real instance    *)
(* (divides, coprime, gcd) takes num whatever the caller's priority.         *)
let ellport_ecdivisor_iface = !the_interface;;
let ellport_ecdivisor_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The coefficient recurrence and the coefficients of w up to t^9.           *)
(* ------------------------------------------------------------------------- *)

let LRW_POLY_MUL_IN_CARRIER = prove
 (`!(k:A ring) (p:(1->num)->A) q.
        p IN ring_carrier(powser_ring k (:1)) /\
        q IN ring_carrier(powser_ring k (:1))
        ==> poly_mul k p q IN ring_carrier(powser_ring k (:1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[POWSER_CLAUSES] THEN
  ASM_SIMP_TAC[RING_MUL]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecdivisor_iface;;
type_invention_error := ellport_ecdivisor_tie;;
