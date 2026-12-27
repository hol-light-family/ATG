(* ========================================================================= *)
(* Conclusion of section 8. Assembly is unconditional: the theorem           *)
(* ABC_ASSEMBLY_ASSEMBLY of ABC/abc_assembly_assemble.ml, where the sign     *)
(* matrices, the polarization, the decoder, the box geometry, the box        *)
(* expansion and the networks are cited inside the proofs and are no         *)
(* hypotheses.                                                               *)
(* Incompatibility of transport and saving therefore implies the finite      *)
(* obstruction: ABC_FINITE_OBSTRUCTION.                                      *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - ABC_ASSEMBLY_ASSEMBLY is the assembly specification                     *)
(*   (ABC/abc_assembly_spec.ml) as a polymorphic theorem, for the fields     *)
(*   k:A ring of every type A.                                               *)
(* - The incompatibility of transport and saving is the theorem              *)
(*   ABC_COST_NO_TRANSPORT of ABC/abc_cost_main.ml, cited (as                *)
(*   ABC_ASSEMBLY_ASSEMBLY is) inside the proof of ABC_FINITE_OBSTRUCTION in *)
(*   ABC/abc_assembly_assemble.ml, at the type complex of the number fields  *)
(*   of the finite obstruction (ABC/abc_obstruction.ml).                     *)
(* - This file binds no name: it loads the files of the assembly for         *)
(*   ABC/abc_finite_obstruction.ml.                                          *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_assembly_spec.ml";;
needs "ABC/abc_assembly_assemble.ml";;
needs "ABC/abc_assembly_network_proof.ml";;
needs "ABC/abc_polar.ml";;
needs "ABC/abc_decoder_main.ml";;
needs "ABC/abc_transport_box_main.ml";;
needs "ABC/abc_transport_expansion_main.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
