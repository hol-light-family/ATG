(* ========================================================================= *)
(* Transport interfaces (paper, section 7). abc_transport_leaks bounds the   *)
(* relative rank of the discrepancy of an integer transport matrix R at one  *)
(* prime; abc_transport_good asserts nonzero determinant, a row-sum bound    *)
(* and the leakage bound at all large primes after any simultaneous left     *)
(* translation; a trip (abc_transport_trip) is the existence of a good R     *)
(* between two fixed lists, a ride (abc_transport_ride) a trip in both       *)
(* directions, and a shuttle (abc_transport_shuttle) realizes rides between  *)
(* all expansions (even-fiber repetitions) of two lists to any common        *)
(* length divisible by D.                                                    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Packets and packet systems are those of ABC/abc_decoder_packet.ml: a    *)
(*   packet is a tuple (V,B,pi,F) over idx, a packet system P:num->packet.   *)
(*   The integers modulo p are integer_mod_ring p; the bound on the rank is  *)
(*   tr_matrix_approx_low_rank (Tensor/tr_matrix_approx_defs.ml) over it,    *)
(*   with rows s CROSS V and columns s CROSS B of the discrepancy.           *)
(* - The group is a HOL group grp:G group (in the abc proof it is always     *)
(*   abc_decoder_g s integer_ring); the multiplication is group_mul grp and  *)
(*   the quantifier over the translations g ranges over group_carrier grp.   *)
(*   Lists are x:I->G on an index set s:I->bool (FINITE s is a hypothesis    *)
(*   where needed, and so is the typing x i IN group_carrier grp).           *)
(* - Integer matrices R:I->I->int; the determinant condition is              *)
(*   ~(ring_det integer_ring s R = &0); the row-sum bound is                 *)
(*   abc_transport_row_cost s s R h.                                         *)
(* - At all large primes, for all g, is written out:                         *)
(*   ?N. !p. N <= p /\ prime p ==> !g. g IN group_carrier grp ==> ...        *)
(* - abc_transport_good, abc_transport_ride and abc_transport_shuttle are    *)
(*   predicates (conjunctions of their conditions). The rides of a shuttle   *)
(*   are quantified over all finite sets u:num->bool (rides are invariant    *)
(*   under bijective reindexing, so only CARD u matters); that f maps u to   *)
(*   s with even fibers is abc_transport_even_fibers u s f.                  *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_transport_core.ml";;
needs "ABC/abc_decoder_packet.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Transport estimates at a single prime (relative-rank bound).              *)
(* ------------------------------------------------------------------------- *)

let abc_transport_leaks = new_definition
 `abc_transport_leaks p
    (P:(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int))
    (s:I->bool) (x:I->G) (y:I->G) (R:I->I->int) (l:real) <=>
        tr_matrix_approx_low_rank (integer_mod_ring p)
          (s CROSS abc_decoder_packet_v P) (s CROSS abc_decoder_packet_b P)
          ((l * &(CARD s)) * &(CARD(abc_decoder_packet_b P)))
          (abc_transport_discrepancy (integer_mod_ring p)
             (\i. abc_decoder_packet_f P (x i))
             (\i. abc_decoder_packet_f P (y i))
             (abc_transport_red p R))`;;

(* ------------------------------------------------------------------------- *)
(* Transport estimates between fixed lists.                                  *)
(* ------------------------------------------------------------------------- *)

let abc_transport_good = new_definition
 `abc_transport_good (grp:G group)
    (P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int))
    (s:I->bool) (x:I->G) (y:I->G) (R:I->I->int) (h:real) (l:real) <=>
        ~(ring_det integer_ring s R = &0) /\
        abc_transport_row_cost s s R h /\
        (?N. !p. N <= p /\ prime p
                 ==> !g. g IN group_carrier grp
                         ==> abc_transport_leaks p (P p) s
                               (\i. group_mul grp g (x i))
                               (\i. group_mul grp g (y i)) R l)`;;

let abc_transport_trip = new_definition
 `abc_transport_trip (grp:G group)
    (P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int))
    (s:I->bool) (x:I->G) (y:I->G) (h:real) (l:real) <=>
        ?R. abc_transport_good grp P s x y R h l`;;

let abc_transport_ride = new_definition
 `abc_transport_ride (grp:G group)
    (P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int))
    (s:I->bool) (x:I->G) (y:I->G) (h:real) (l:real) <=>
        abc_transport_trip grp P s x y h l /\
        abc_transport_trip grp P s y x h l`;;

(* ------------------------------------------------------------------------- *)
(* Transport between expanded lists of any length divisible by D.            *)
(* ------------------------------------------------------------------------- *)

let abc_transport_shuttle = new_definition
 `abc_transport_shuttle (grp:G group)
    (P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int))
    (s:I->bool) (x:I->G) (t:K->bool) (y:K->G) (h:real) (l:real) (D:num) <=>
        0 < D /\ CARD s divides D /\ CARD t divides D /\
        (!(u:num->bool) f g.
            FINITE u /\ D divides CARD u /\
            abc_transport_even_fibers u s f /\
            abc_transport_even_fibers u t g
            ==> abc_transport_ride grp P u (x o f) (y o g) h l)`;;
