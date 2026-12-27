(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7) below the height bound: the top      *)
(* theorem of the Klein development.                                         *)
(*                                                                           *)
(* Main result: BEAL_KLEIN_FINITE347 :                                       *)
(*   |- !u v z:int. u pow 4 + v pow 3 = z pow 7 /\ ~(u = &0) /\ ~(v = &0) /\ *)
(*        ~(z = &0) /\ coprime(u,v) /\ abs(u pow 4) <= &2 pow 240 /\         *)
(*        abs(v pow 3) <= &2 pow 240 /\ abs(z pow 7) <= &2 pow 240 ==> F     *)
(* (there is no primitive solution of u^4 + v^3 = z^7 in nonzero integers    *)
(* with |u^4|, |v^3|, |z^7| <= 2^240), from                                  *)
(*   BEAL_KLEIN_ELIMINATION_CONCLUDE     Beal/beal_klein_conclude.ml         *)
(* No result is passed as a hypothesis: BEAL_KLEIN_ELIMINATION_CONCLUDE      *)
(* cites BEAL_KLEIN_INITIAL_CANDIDATEGOAL                                    *)
(* (Beal/beal_klein_initial_global.ml) and BEAL_KLEIN_VERIFY_CERTIFIED       *)
(* (Beal/beal_klein_verify.ml) in its proof; BEAL_KLEIN_BOX_EXCLUDE          *)
(* (Beal/beal_klein_box.ml, used for BEAL_KLEIN_ELIMINATION_CONCLUDE) cites  *)
(* BEAL_KLEIN_SIEVE_BOXGOAL (Beal/beal_klein_sieve.ml);                      *)
(* BEAL_KLEIN_INITIAL_SIFT (Beal/beal_klein_initial_global.ml, used for      *)
(* BEAL_KLEIN_INITIAL_CANDIDATEGOAL) cites BEAL_KLEIN_SIEVE_SIFTGOAL         *)
(* (Beal/beal_klein_sieve.ml); the physical laws and the geometry laws are   *)
(* theorems, cited inside the proofs (they are listed in the heads of        *)
(* Beal/beal_klein_physical.ml and Beal/beal_klein_geometry.ml).             *)
(*                                                                           *)
(* Used in Beal/beal_mordell_signature34.ml, for the exponent 7.             *)
(* Loading this file loads the whole development.                            *)
(* Priority: num (as Beal/beal_klein_height_exclusion.ml).                   *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_height_exclusion.ml";;
needs "Beal/beal_klein_theory.ml";;
needs "Beal/beal_klein_physical.ml";;
needs "Beal/beal_klein_geometry.ml";;
needs "Beal/beal_klein_initial.ml";;
needs "Beal/beal_klein_sieve.ml";;
needs "Beal/beal_klein_conclude.ml";;
needs "Beal/beal_klein_verify.ml";;

prioritize_real();;
prioritize_num();;

let BEAL_KLEIN_FINITE347 = prove
 (`!u v z:int.
        u pow 4 + v pow 3 = z pow 7 /\
        ~(u = &0) /\ ~(v = &0) /\ ~(z = &0) /\ coprime(u,v) /\
        abs(u pow 4) <= &2 pow 240 /\ abs(v pow 3) <= &2 pow 240 /\
        abs(z pow 7) <= &2 pow 240
        ==> F`,
  MP_TAC BEAL_KLEIN_ELIMINATION_CONCLUDE THEN
  ASM_SIMP_TAC[beal_klein_solution]);;
