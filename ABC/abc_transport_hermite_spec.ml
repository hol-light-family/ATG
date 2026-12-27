(* ========================================================================= *)
(* Hermite move on a simple-root line (paper, Section 7). The masks are      *)
(* consecutive integer nodes repeated with a uniform multiplicity: at a      *)
(* fixed aperture budget sigma, for all large q and every strong packet      *)
(* system, there are a node count m and a repetition count nu such that the  *)
(* lists g simple_i(a) and g simple_i(t + a), a < m, each repeated nu times, *)
(* are joined by a ride (abc_transport_ride) with height                     *)
(* 10 m nu log(2 + m + |t|) and leakage 10 s^3 sigma / a, for every simple   *)
(* root i, mask g and integer offset t.                                      *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - No constant names this statement: it is the theorem                     *)
(*   ABC_TRANSPORT_HERMITE_ESTABLISHED of ABC/abc_transport_hermite_main.ml, *)
(*   written as follows; this file binds no name. For all large q is         *)
(*   ?N. !q. N <= q ==> ...; for every strong packet system is               *)
(*   !P. abc_decoder_packet_sys_strong s P a q ==> ... (strong packets are   *)
(*   valid, ABC/abc_decoder_packet_strong.ml). sigma is written sg.          *)
(* - The index set of the lists is the set of pairs (a,b) with a < m and     *)
(*   b < nu (the set abc_transport_hermite_slot m nu of                      *)
(*   ABC/abc_transport_hermite_matrix.ml, written out); the node of the      *)
(*   index j is &(FST j). A simple root is i < s, a mask is                  *)
(*   g IN group_carrier(abc_decoder_g s integer_ring).                       *)
(* - The argument of the logarithm is at least 2, so it is plain log.        *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_decoder_packet_strong.ml";;
needs "ABC/abc_transport_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
