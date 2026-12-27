(* ========================================================================= *)
(* The price of the stacked tail, the interface for the key saving of        *)
(* section 12.1 (after moving the packet legs, before restoring the other    *)
(* indices). For the sites A, L, M, T of the master scale, the residue upper *)
(* price of the stacked error array is the transport wire LM plus the packet *)
(* wire AT minus the saving n S^180. Proof: ABC/abc_cost_tail_result.ml.     *)
(*                                                                           *)
(*   (No proposition names the specification. What it states is the theorem  *)
(*   ABC_COST_TAIL_SPEC of ABC/abc_cost_tail_result.ml, encoded as follows;  *)
(*   this file binds no name.)                                               *)
(*                                                                           *)
(* Encoding (conventions of ABC/abc_cost_data.ml, ABC/abc_cost_stack.ml,     *)
(* ABC/abc_cost_tail.ml and ABC/abc_cost_upper_defs.ml).                     *)
(* - The specification quantifies over all number fields: the statement is   *)
(*   polymorphic in the type A of the field k:A ring. The hypotheses are     *)
(*   field k, number_field k, a valid scale sc, the data d                   *)
(*   (abc_cost_data k sc on the labels i < N), a residue res of d at p       *)
(*   (abc_cost_data_residue k sc d p res, which includes prime p), and an    *)
(*   upper price over the integers modulo p                                  *)
(*   (abc_cost_upper_price (integer_mod_ring p) cheap).                      *)
(* - The number of the tail indices is the CARD of                           *)
(*   abc_cost_tail_idx n (ixnums N) D B V (labels coded Ixn i, as in the     *)
(*   stack). The layout: ixpow B n at A, abc_cost_data_dn sc d at L,         *)
(*   ixprod (ixnums N) (abc_cost_data_dn sc d) at M, ixpow V n at T.         *)
(* - The tensor (the stacked error array) is abc_cost_tail_tensor over       *)
(*   integer_mod_ring p with the label read from its code by                 *)
(*   abc_cost_data_label: R c j =                                            *)
(*   abc_transport_red p (abc_cost_data_r d (label c) j), and g c j =        *)
(*   abc_cost_data_residue_fplus res (label c) j.                            *)
(* - The logarithms are those of the cardinals of nonempty formats           *)
(*   (abc_cost_data_dn sc d and ixpow B n): log.                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_stack.ml";;
needs "ABC/abc_cost_tail.ml";;
needs "ABC/abc_cost_upper_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
