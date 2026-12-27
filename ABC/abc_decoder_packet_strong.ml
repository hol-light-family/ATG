(* ========================================================================= *)
(* Quantitative and interpolation predicates for packet families over the    *)
(* integral unitriangular group (paper, sections 6 and 7): bounds on the     *)
(* ambient dimension relative to the packet dimension and on the ambient     *)
(* dimension itself, and interpolation along elementary lines: any column of *)
(* a section at an integer node is the value of a low degree polynomial      *)
(* whose first Taylor coefficients at all integer nodes lie in prescribed,   *)
(* slightly larger, packets.                                                 *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Packets as in ABC/abc_decoder_packet.ml, for the group                  *)
(*   G s Z = abc_decoder_g s integer_ring (ABC/abc_decoder_group_defs.ml);   *)
(*   a packet over it has the type of the argument P of                      *)
(*   abc_decoder_packet_strong below. The first conjunct of                  *)
(*   abc_decoder_packet_strong s p P a q is the validity                     *)
(*   abc_decoder_packet p (group_carrier(G s Z)) P (with prime p), then the  *)
(*   two bounds and the interpolation condition in the order above.          *)
(* - In the interpolation condition: the larger packets are sets Bs g with   *)
(*   submodule (integer_mod_ring p) (free_module (integer_mod_ring p) V)     *)
(*   (Bs g) for g in the group (vectors of rvector, extensional on V); the   *)
(*   range of the section F g is the set of the rmatrix_apply of F g to the  *)
(*   vectors of rvector (integer_mod_ring p) B; the dimension of Bs g is     *)
(*   module_dimension of submodule_generated (the module structure on        *)
(*   Bs g). The real sigma is sg.                                            *)
(* - The interpolating polynomials w v (v in V) are univariate polynomials   *)
(*   over integer_mod_ring p as in ABC/abc_decoder_packet_cartier.ml (their  *)
(*   membership in the polynomial ring is part of the conclusion); the       *)
(*   degree is poly_deg, the value poly_eval, the casts of the integer nodes *)
(*   t, x are ring_of_int (integer_mod_ring p), the Taylor coefficients are  *)
(*   those of poly_taylor_shift, and the vector of the coefficients of the   *)
(*   w v is a RESTRICTION to V. The section at the node t is taken at the    *)
(*   group product of g with the integral elementary move                    *)
(*   abc_decoder_simple integer_ring s i t.                                  *)
(* - abc_decoder_packet_sys_strong s P a q: P p is strong at every prime p.  *)
(* Priority: real (the bounds are real).                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Library/poly_root_count.ml";;
needs "ABC/abc_decoder_packet.ml";;
needs "ABC/abc_decoder_group_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let abc_decoder_packet_strong = new_definition
 `abc_decoder_packet_strong (s:num) (p:num)
    (P:(idx->bool)#(idx->bool)#(idx->idx->int)#
       ((num->num->int)->idx->idx->int)) (a:real) (q:num) <=>
   abc_decoder_packet p (group_carrier(abc_decoder_g s integer_ring)) P /\
   &(CARD(abc_decoder_packet_v P)) <=
     (&8 * &s pow 2 / a) pow (s EXP 3) * &(CARD(abc_decoder_packet_b P)) /\
   CARD(abc_decoder_packet_v P) <=
     (4 * s EXP 2 * q * p EXP s + 1) EXP (s EXP 3) /\
   (!sg. &0 < sg /\ sg <= a / (&2 * &s pow 3) /\ &s pow 3 <= sg * &q
     ==> ?Bs:(num->num->int)->(idx->int)->bool.
           (!g. g IN group_carrier(abc_decoder_g s integer_ring)
                ==> submodule (integer_mod_ring p)
                      (free_module (integer_mod_ring p)
                                   (abc_decoder_packet_v P)) (Bs g)) /\
           (!g x. g IN group_carrier(abc_decoder_g s integer_ring) /\
                  x IN rvector (integer_mod_ring p) (abc_decoder_packet_b P)
                  ==> rmatrix_apply (integer_mod_ring p)
                        (abc_decoder_packet_v P) (abc_decoder_packet_b P)
                        (abc_decoder_packet_f P g) x IN Bs g) /\
           (!g. g IN group_carrier(abc_decoder_g s integer_ring)
                ==> &(module_dimension (integer_mod_ring p)
                        (submodule_generated (integer_mod_ring p)
                           (free_module (integer_mod_ring p)
                                        (abc_decoder_packet_v P))
                           (Bs g))) <=
                    (&1 + &4 * &s pow 3 * sg / a) *
                    &(CARD(abc_decoder_packet_b P))) /\
           (!g i t b.
              g IN group_carrier(abc_decoder_g s integer_ring) /\ i < s /\
              b IN abc_decoder_packet_b P
              ==> ?w:idx->(1->num)->int.
                    (!v. v IN abc_decoder_packet_v P
                         ==> w v IN ring_carrier
                                      (poly_ring (integer_mod_ring p) (:1))) /\
                    (!v. v IN abc_decoder_packet_v P
                         ==> poly_deg (integer_mod_ring p) (w v) <=
                             4 * s EXP 2 * q) /\
                    (!v. v IN abc_decoder_packet_v P
                         ==> poly_eval (integer_mod_ring p) (w v)
                               (ring_of_int (integer_mod_ring p) t) =
                             abc_decoder_packet_f P
                               (group_mul(abc_decoder_g s integer_ring) g
                                  (abc_decoder_simple integer_ring s i t))
                               v b) /\
                    (!x h. &h + &1 <= sg * &q
                           ==> RESTRICTION (abc_decoder_packet_v P)
                                 (\v. poly_taylor_shift (integer_mod_ring p)
                                        (ring_of_int (integer_mod_ring p) x)
                                        (w v) (\u:1. h)) IN
                               Bs (group_mul(abc_decoder_g s integer_ring) g
                                     (abc_decoder_simple integer_ring s i
                                                         x)))))`;;

let abc_decoder_packet_sys_strong = new_definition
 `abc_decoder_packet_sys_strong (s:num)
    (P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
            ((num->num->int)->idx->idx->int)) (a:real) (q:num) <=>
   !p. prime p ==> abc_decoder_packet_strong s p (P p) a q`;;

(* ------------------------------------------------------------------------- *)
(* Strong packets are packets.                                               *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_PACKET_SYS_STRONG_IMP_SYS = prove
 (`!s P a q.
        abc_decoder_packet_sys_strong s P a q
        ==> abc_decoder_packet_sys
              (group_carrier(abc_decoder_g s integer_ring)) P`,
  SIMP_TAC[abc_decoder_packet_sys_strong; abc_decoder_packet_sys;
           abc_decoder_packet_strong]);;
