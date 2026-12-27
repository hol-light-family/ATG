(* ========================================================================= *)
(* Box expansion, interface: we can transport between the boxes at log       *)
(* scales L and L' = (1 + 1/(8 s))^j L, any number j of steps apart on the   *)
(* grid. At fixed settings through L' there is an exponent e giving          *)
(* polynomial size control in q: for all large q and every strong packet     *)
(* system there is a shuttle of length parameter D <= q^e between the two    *)
(* boxes, with height q L' exp L and leakage exp(-L/(64 s)).                 *)
(*                                                                           *)
(* This file binds no name: the statement is the theorem                     *)
(* ABC_TRANSPORT_EXPANSION_PROVED of ABC/abc_transport_expansion_path.ml.    *)
(* Encoding: boxes are the sets abc_transport_box s L of                     *)
(* ABC/abc_transport_box_spec.ml, the shuttle is abc_transport_shuttle of    *)
(* ABC/abc_transport_defs.ml for the group abc_decoder_g s integer_ring;     *)
(* the quantifier for all large q and the strong packet systems are          *)
(* written as in ABC/abc_transport_hermite_spec.ml.                          *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_decoder_packet_strong.ml";;
needs "ABC/abc_transport_box_spec.ml";;
needs "ABC/abc_transport_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
