(* Pruned for this repository: 1 of the 40 theorems of this file is kept.    *)
(* The file stays for it, for what it loads and for the parser state that it *)
(* sets.                                                                     *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/frobtate.ml";;

(* The caller's interface and flag are saved here and restored at the end of *)
(* the file. In between, real has priority and type_invention_error is on;   *)
(* prioritize_num() comes first, so that a symbol without a real instance    *)
(* (divides, coprime, gcd) takes num whatever the caller's priority.         *)
let ellport_weilisog_iface = !the_interface;;
let ellport_weilisog_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Field homomorphisms commute with changes of variables on points.          *)
(* ------------------------------------------------------------------------- *)

let WVF_COV_POINT_HOM = prove
 (`!f (l:B ring) (h:A->B) a1 a2 a3 a4 a6 u r s t p.
        field f /\ ring_homomorphism(f,l) h /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ec_map h (ec_cov_point f (u,r,s,t) p) =
            ec_cov_point l (h u,h r,h s,h t) (ec_map h p)`,
  REPLICATE_TAC 12 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_cov_point; ec_map;
              ec_curve] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  FIND_ASSUM (fun fth -> FIND_ASSUM (fun hth ->
    CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV fth hth)))
    `ring_homomorphism(f,l) (h:A->B)`) `field(f:A ring)` THEN
  REWRITE_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_weilisog_iface;;
type_invention_error := ellport_weilisog_tie;;
