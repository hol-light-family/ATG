(* Pruned for this repository: 1 of the 148 theorems of this file is kept.   *)
(* The file stays for it, for what it loads and for the parser state that it *)
(* sets.                                                                     *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecfrob.ml";;
needs "Elliptic/ecjinv.ml";;

(* The caller's interface and flag are saved here and restored at the end of *)
(* the file. In between, real has priority and type_invention_error is on;   *)
(* prioritize_num() comes first, so that a symbol without a real instance    *)
(* (divides, coprime, gcd) takes num whatever the caller's priority.         *)
let ellport_supersing_iface = !the_interface;;
let ellport_supersing_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let SSA_EC_MAP_INJ = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6 p q.
        ring_monomorphism(k,k') h /\
        ec_curve(k,a1,a2,a3,a4,a6) p /\ ec_curve(k,a1,a2,a3,a4,a6) q /\
        ec_map h p = ec_map h q
        ==> p = q`,
  REPLICATE_TAC 8 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_curve;
              option_DISTINCT; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[ring_monomorphism] THEN MESON_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_supersing_iface;;
type_invention_error := ellport_supersing_tie;;
