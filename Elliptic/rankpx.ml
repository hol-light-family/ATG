(* ========================================================================= *)
(* Two lemmas for descents by 2-isogeny: a finite set of classes has a set   *)
(* of representatives, no larger than it, of the classes that are hit        *)
(* (SXR_CHOOSE_REPS), and the descent value ec_isog2_alpha of -P is that of  *)
(* P (SXR_ALPHA_NEG).                                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 84 theorems of this file are kept.   *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/cmtorsion.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_rankpx_iface = !the_interface;;
let ellport_rankpx_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Representatives of the classes that are hit.                              *)
(* ------------------------------------------------------------------------- *)

let SXR_CHOOSE_REPS = prove
 (`!D:A->bool (R:A->B->bool).
        FINITE D
        ==> ?t0. FINITE t0 /\ CARD t0 <= CARD D /\
                 (!t. t IN t0 ==> ?d. d IN D /\ R d t) /\
                 (!d x. d IN D /\ R d x ==> ?t. t IN t0 /\ R d t)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `IMAGE (\d. @x. (R:A->B->bool) d x) {d | d IN D /\ ?x. R d x}` THEN
  SUBGOAL_THEN `FINITE {d | (d:A) IN D /\ ?x. (R:A->B->bool) d x}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[CARD_IMAGE_LE; CARD_SUBSET];
    REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`d:A`; `y:B`] THEN STRIP_TAC THEN
    REWRITE_TAC[EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
    EXISTS_TAC `d:A` THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The descent value of -P is that of P.                                     *)
(* ------------------------------------------------------------------------- *)

let SXR_ALPHA_NEG = prove
 (`!f (a:A) b a1 a2 a3 a4 a6 p.
        ec_isog2_alpha f (a,b) (ec_neg(f,a1,a2,a3,a4,a6) p) =
        ec_isog2_alpha f (a,b) p`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_neg; ec_isog2_alpha]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_rankpx_iface;;
type_invention_error := ellport_rankpx_tie;;
