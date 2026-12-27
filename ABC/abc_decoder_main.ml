(* ========================================================================= *)
(* The decoder theorem: strong packet systems with robust decoding exist for *)
(* all sufficiently large q, combining the orbit construction                *)
(* (ABC/abc_decoder_orbit_proof.ml), packet realization and interpolation    *)
(* (ABC/abc_decoder_packet_realize.ml) and robust decoding                   *)
(* (ABC/abc_decoder_robust.ml). This is the specification used by the        *)
(* assembly of the abc proof.                                                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The decoder theorem is ABC_DECODER_DECODER, which states the decoder    *)
(*   specification itself, for all universe sets of its type variables; the  *)
(*   robust decoding is for odd primes (see ABC/abc_decoder_spec.ml).        *)
(* - ABC_DECODER_DECODER is proved in ABC/abc_decoder_robust.ml. There the   *)
(*   orbit statement (ABC_DECODER_ORBIT_STATEMENT) and the packet            *)
(*   realization (ABC_DECODER_FRAME_REALIZE) are theorems cited inside the   *)
(*   proof. This file binds no name: it loads the files of the decoder for   *)
(*   the files that use the decoder theorem.                                 *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_decoder_spec.ml";;
needs "ABC/abc_decoder_orbit_proof.ml";;
needs "ABC/abc_decoder_packet_realize.ml";;
needs "ABC/abc_decoder_robust.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
