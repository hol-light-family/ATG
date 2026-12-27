(* ========================================================================= *)
(* Families of packets: the abstract projection and section data used by the *)
(* decoding and transport arguments (paper, sections 6 to 8). A packet at a  *)
(* prime p is a projection pi from an ambient coordinate space V onto packet *)
(* coordinates B with a section F g for every group element g.               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A packet is a tuple (V,B,pi,F) of type                                  *)
(*     (idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int)            *)
(*   with the accessors abc_decoder_packet_v, _b, _pi, _f and the validity   *)
(*   predicate abc_decoder_packet p gs P. The coordinate sets V and B are    *)
(*   finite nonempty subsets of the universal index type idx of              *)
(*   Tensor/tr_basic.ml. The coefficients are in integer_mod_ring p (int     *)
(*   carrier 0..p-1); the matrices are those of Library/rmatrix.ml,          *)
(*   pi IN rmatrix (integer_mod_ring p) B V and                              *)
(*   F g IN rmatrix (integer_mod_ring p) V B (entries in the carrier,        *)
(*   extensional).                                                           *)
(* - The group is a type G with a carrier set gs:G->bool; the sections F g   *)
(*   and the identity pi F g = 1 are required for g IN gs only. The first    *)
(*   conjunct of the predicate is prime p.                                   *)
(* - A packet system (one packet per prime) is a function P:num->packet with *)
(*   abc_decoder_packet_sys gs P: P p is a packet for every prime p.         *)
(* - ABC_DECODER_PACKET_ACCESSORS: the accessors of an explicit tuple.       *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_basic.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Accessors.                                                                *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_packet_v = new_definition
 `abc_decoder_packet_v
    (P:(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int)) = FST P`;;

let abc_decoder_packet_b = new_definition
 `abc_decoder_packet_b
    (P:(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int)) =
    FST(SND P)`;;

let abc_decoder_packet_pi = new_definition
 `abc_decoder_packet_pi
    (P:(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int)) =
    FST(SND(SND P))`;;

let abc_decoder_packet_f = new_definition
 `abc_decoder_packet_f
    (P:(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int)) =
    SND(SND(SND P))`;;

let ABC_DECODER_PACKET_ACCESSORS = prove
 (`!(V:idx->bool) (B:idx->bool) (prj:idx->idx->int) (FF:G->idx->idx->int).
        abc_decoder_packet_v (V,B,prj,FF) = V /\
        abc_decoder_packet_b (V,B,prj,FF) = B /\
        abc_decoder_packet_pi (V,B,prj,FF) = prj /\
        abc_decoder_packet_f (V,B,prj,FF) = FF`,
  REWRITE_TAC[abc_decoder_packet_v; abc_decoder_packet_b;
              abc_decoder_packet_pi; abc_decoder_packet_f]);;

(* ------------------------------------------------------------------------- *)
(* Validity and packet systems.                                              *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_packet = new_definition
 `abc_decoder_packet p (gs:G->bool)
    (P:(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int)) <=>
    prime p /\
    FINITE (abc_decoder_packet_v P) /\ FINITE (abc_decoder_packet_b P) /\
    ~(abc_decoder_packet_v P = {}) /\ ~(abc_decoder_packet_b P = {}) /\
    abc_decoder_packet_pi P IN
      rmatrix (integer_mod_ring p) (abc_decoder_packet_b P)
              (abc_decoder_packet_v P) /\
    (!g. g IN gs
         ==> abc_decoder_packet_f P g IN
               rmatrix (integer_mod_ring p) (abc_decoder_packet_v P)
                       (abc_decoder_packet_b P)) /\
    (!g. g IN gs
         ==> rmatrix_mul (integer_mod_ring p) (abc_decoder_packet_b P)
               (abc_decoder_packet_v P) (abc_decoder_packet_b P)
               (abc_decoder_packet_pi P) (abc_decoder_packet_f P g) =
             rmatrix_1 (integer_mod_ring p) (abc_decoder_packet_b P))`;;

let abc_decoder_packet_sys = new_definition
 `abc_decoder_packet_sys (gs:G->bool)
    (P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int)) <=>
    !p. prime p ==> abc_decoder_packet p gs (P p)`;;
