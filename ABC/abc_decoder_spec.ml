(* ========================================================================= *)
(* The decoder interface (paper, section 6 and the elementary-line           *)
(* interpolation lemma of section 7): for fixed aperture and Witt length,    *)
(* for large q, there is a strong system of packets (packet size bounds and  *)
(* interpolation on elementary lines) which decodes robustly every family of *)
(* probe matrices with certificates and a polarization, for suitable degree  *)
(* and jet-order parameters. That statement is the theorem                   *)
(* ABC_DECODER_DECODER of ABC/abc_decoder_robust.ml; this file has the       *)
(* robust decoding by a packet (abc_decoder_packet_robust).                  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Packets, strong packets: ABC/abc_decoder_packet.ml and                  *)
(*   ABC/abc_decoder_packet_strong.ml; the decoding: abc_decoder_has_decode  *)
(*   of ABC/abc_decoder_decode.ml; the certificates: abc_has_cert of         *)
(*   ABC/abc_certificate.ml; the polarization: abc_polar_polarization of     *)
(*   ABC/abc_polar_statement.ml (its two index sets are the set of the j < n *)
(*   and sigs); Witt vectors abc_witt_w p s (integer_mod_ring p), into which *)
(*   the integers z i x are cast by ring_of_int of that ring.                *)
(* - As in ABC_POLAR_POLAR, abc_decoder_packet_robust takes universe sets    *)
(*   sigu:X->bool, labu:L->bool, altu:Alt->bool, rowu:R->bool, colu:C->bool  *)
(*   of type variables and quantifies over the finite sets sigs SUBSET sigu  *)
(*   and rows SUBSET rowu and the sets labs, alts, cols inside the other     *)
(*   universes. The polarization is a universally quantified Tr. The sum     *)
(*   over x in sigs of A j x * z i x is isum sigs; the mask values of        *)
(*   abc_decoder_has_decode range over the group                             *)
(*   abc_decoder_g s integer_ring.                                           *)
(* - The decoder interface has no proposition of its own here: its           *)
(*   statement, for all universe sets sigu labu altu rowu colu, is the       *)
(*   theorem ABC_DECODER_DECODER of ABC/abc_decoder_robust.ml (the packet    *)
(*   system may depend on the universes).                                    *)
(* - In that statement the robust decoding is required at the primes p       *)
(*   other than 2 only (the Witt vectors of ABC/abc_witt_vec.ml form a ring  *)
(*   only for odd p); the strong-packet property is required at every        *)
(*   prime. ABC/abc_assembly_assemble.ml, which uses the theorem, needs      *)
(*   large primes only.                                                      *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_certificate.ml";;
needs "ABC/abc_decoder_decode.ml";;
needs "ABC/abc_decoder_packet_strong.ml";;
needs "ABC/abc_polar_statement.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Robust decoding by a packet.                                              *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_packet_robust = new_definition
 `abc_decoder_packet_robust (sigu:X->bool) (labu:L->bool) (altu:Alt->bool)
    (rowu:R->bool) (colu:C->bool) (s:num) (p:num)
    (P:(idx->bool)#(idx->bool)#(idx->idx->int)#
       ((num->num->int)->idx->idx->int)) (a:real) (q:num) <=>
   !n sigs labs alts rows cols (A:num->X->int) (z:L->X->int)
    (S:L->Alt->R->C->int) (first:Alt) (D:real) (degree:real) (radius:real)
    (beta:real) Tr.
     FINITE sigs /\ sigs SUBSET sigu /\ labs SUBSET labu /\
     alts SUBSET altu /\ FINITE rows /\ rows SUBSET rowu /\
     cols SUBSET colu /\
     abc_polar_polarization {j | j < n} sigs A p s D
       (&s * &q * &p pow (s - 1)) Tr /\
     (!target. target IN labs
               ==> abc_has_cert (integer_mod_ring p) p s sigs labs alts rows
                     cols
                     (\i x. ring_of_int (abc_witt_w p s (integer_mod_ring p))
                                        (z i x))
                     S first target degree radius) /\
     &0 <= D /\ degree <= D /\ &0 <= beta /\
     (a + beta * (&4 * &s pow 2)) * &n * &q * &p pow (s - 1) <= radius
     ==> abc_decoder_has_decode (integer_mod_ring p) n rows cols
           (abc_decoder_packet_b P) (abc_decoder_packet_v P) labs alts
           (group_carrier(abc_decoder_g s integer_ring)) beta S first
           (abc_decoder_packet_pi P)
           (\i j mask. abc_decoder_packet_f P
                         (group_mul(abc_decoder_g s integer_ring) mask
                            (abc_decoder_central integer_ring s
                               (isum sigs (\x. A j x * z i x)))))`;;
