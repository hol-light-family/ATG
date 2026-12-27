(* ========================================================================= *)
(* The finite obstruction theorem (paper, section 2): combining assembly     *)
(* (sections 5 to 8, ABC/abc_assembly_reduction.ml) with the tensor price    *)
(* argument (sections 9 to 12, ABC_COST_NO_TRANSPORT of                      *)
(* ABC/abc_cost_main.ml).                                                    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The theorem is ABC_FINITE_OBSTRUCTION of ABC/abc_assembly_assemble.ml   *)
(*   (no proposition names its statement; the number fields are the          *)
(*   subfields of C, as the head of ABC/abc_obstruction.ml sets out). There  *)
(*   assembly and the incompatibility of transport and saving are theorems   *)
(*   cited inside the proof. This file binds no name: it loads the files of  *)
(*   the finite obstruction for the files that use the theorem.              *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_obstruction.ml";;
needs "ABC/abc_assembly_reduction.ml";;
needs "ABC/abc_cost_main.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
