(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): from a solution to a lattice and a  *)
(* candidate. This file binds no name: the theorem is proved in              *)
(* Beal/beal_klein_initial_global.ml, which this file loads.                 *)
(*                                                                           *)
(* The theorem is BEAL_KLEIN_INITIAL_CANDIDATEGOAL :                         *)
(*   |- !u v z. beal_klein_solution u v z ==> ?L A x a. ..                   *)
(*   (the candidate goal, which no constant names)                           *)
(* of Beal/beal_klein_initial_global.ml, where BEAL_KLEIN_INITIAL_SETUP      *)
(* cites BEAL_KLEIN_INITIAL_LOCAL_GOAL (Beal/beal_klein_initial_local.ml:    *)
(* the local scan, a computation, and its soundness). The proofs there also  *)
(* cite the physical laws, the geometry laws and BEAL_KLEIN_SIEVE_SIFTGOAL.  *)
(*                                                                           *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_theory.ml";;
needs "Beal/beal_klein_initial_global.ml";;
needs "Beal/beal_klein_initial_local.ml";;

prioritize_num();;
prioritize_real();;
