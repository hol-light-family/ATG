(* ========================================================================= *)
(* Box expansion (paper, end of section 7): the statement of box expansion   *)
(* holds, from the box geometry (ABC/abc_transport_box_main.ml) and the      *)
(* Hermite move (ABC/abc_transport_hermite_main.ml).                         *)
(*                                                                           *)
(* Encoding: box expansion is the theorem ABC_TRANSPORT_EXPANSION_PROVED     *)
(* (no constant names the proposition; encoding:                             *)
(* ABC/abc_transport_expansion_spec.ml). It is proved in                     *)
(* ABC/abc_transport_expansion_path.ml: there the box geometry and the       *)
(* Hermite move are theorems cited inside the proofs. This file binds no     *)
(* name: it loads the files of the box expansion for the files that use the  *)
(* theorem.                                                                  *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_transport_box_main.ml";;
needs "ABC/abc_transport_expansion_path.ml";;
needs "ABC/abc_transport_expansion_spec.ml";;
needs "ABC/abc_transport_hermite_main.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
