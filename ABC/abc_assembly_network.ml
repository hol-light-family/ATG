(* ========================================================================= *)
(* Two-stage networks of packet transport matrices (paper, section 8): an    *)
(* initial transport via from the starting box to the hub box, and for each  *)
(* label i and channel j a leg out of the hub, from the hub masks to their   *)
(* central translates by the encoded input y i j, with the cost and leakage  *)
(* bounds given by box expansion and the plan. That networks of polynomial   *)
(* size exist for all large q, for every strong packet system, is the        *)
(* theorem ABC_ASSEMBLY_NETWORKS_EXIST of                                    *)
(* ABC/abc_assembly_network_proof.ml.                                        *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A network is a record of the new type abc_assembly_network,             *)
(*     abc_assembly_network_mk D minus plus via leg,                         *)
(*   with accessors abc_assembly_network_d, _minus, _plus, _via, _leg, and   *)
(*   the validity predicate abc_assembly_network sc seed r q P net (the      *)
(*   conjunction of the conditions). The index set is a FINITE nonempty      *)
(*   set D:num->bool (the networks built in                                  *)
(*   ABC/abc_assembly_network_proof.ml index by the numbers below a length,  *)
(*   and the shuttles of ABC/abc_transport_defs.ml ride on sets of numbers). *)
(* - Masks: a box is the set abc_transport_box s L of masks of the group     *)
(*   abc_decoder_g s integer_ring, so minus and plus are maps                *)
(*   num->(num->num->int). That minus maps D into the starting box, with     *)
(*   even fibers, is abc_transport_even_fibers D (box) minus (it contains    *)
(*   the mapping property); likewise plus, into the hub box.                 *)
(* - Integer matrices via:num->num->int and leg:num->num->num->num->int      *)
(*   (leg i j a matrix on D); the values at labels i < abc_scale_big_n sc,   *)
(*   channels j < abc_scale_n sc and indices in D matter.                    *)
(* - Packet systems over the group are P:num->packet as in                   *)
(*   ABC/abc_decoder_packet.ml; the transports with their cost and leakage   *)
(*   bounds are abc_transport_good over the group                            *)
(*   abc_decoder_g s integer_ring; the central translate of g by y is the    *)
(*   product with abc_decoder_central integer_ring s y.                      *)
(* - The costs are bracketed (q hub) exp start for via and (c + 0) + c with  *)
(*   c = (q far i) exp hub for a leg, the form produced by the shuttles of   *)
(*   ABC_TRANSPORT_EXPANSION_PROVED of ABC/abc_transport_expansion_path.ml.  *)
(* - ABC_ASSEMBLY_NETWORKS_EXIST quantifies over valid scales, seeds and     *)
(*   plans (the hypotheses abc_scale sc, abc_seed sc seed and                *)
(*   abc_assembly_plan sc seed r); that the packet system is strong is       *)
(*   abc_decoder_packet_sys_strong s P a q; the size of a network is CARD    *)
(*   of D; eventually in q is written out.                                   *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_assembly_estimates.ml";;
needs "ABC/abc_transport_expansion_spec.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Two-stage networks.                                                       *)
(* ------------------------------------------------------------------------- *)

let abc_assembly_network_INDUCT,abc_assembly_network_RECURSION = define_type
 "abc_assembly_network =
    abc_assembly_network_mk (num->bool) (num->num->num->int)
                            (num->num->num->int) (num->num->int)
                            (num->num->num->num->int)";;

let abc_assembly_network_d = define
 `abc_assembly_network_d
    (abc_assembly_network_mk (D:num->bool) minus plus via leg) = D`;;

let abc_assembly_network_minus = define
 `abc_assembly_network_minus
    (abc_assembly_network_mk (D:num->bool) minus plus via leg) = minus`;;

let abc_assembly_network_plus = define
 `abc_assembly_network_plus
    (abc_assembly_network_mk (D:num->bool) minus plus via leg) = plus`;;

let abc_assembly_network_via = define
 `abc_assembly_network_via
    (abc_assembly_network_mk (D:num->bool) minus plus via leg) = via`;;

let abc_assembly_network_leg = define
 `abc_assembly_network_leg
    (abc_assembly_network_mk (D:num->bool) minus plus via leg) = leg`;;

let abc_assembly_network = new_definition
 `abc_assembly_network (sc:real#num) (seed:abc_seed) (r:abc_assembly_plan)
    (q:num)
    (P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
            ((num->num->int)->idx->idx->int))
    (net:abc_assembly_network) <=>
    FINITE (abc_assembly_network_d net) /\
    ~(abc_assembly_network_d net = {}) /\
    abc_transport_even_fibers (abc_assembly_network_d net)
      (abc_transport_box (abc_seed_s seed) (abc_assembly_plan_start r))
      (abc_assembly_network_minus net) /\
    abc_transport_even_fibers (abc_assembly_network_d net)
      (abc_transport_box (abc_seed_s seed) (abc_assembly_plan_hub r))
      (abc_assembly_network_plus net) /\
    abc_transport_good (abc_decoder_g (abc_seed_s seed) integer_ring) P
      (abc_assembly_network_d net)
      (abc_assembly_network_minus net) (abc_assembly_network_plus net)
      (abc_assembly_network_via net)
      ((&q * abc_assembly_plan_hub r) * exp(abc_assembly_plan_start r))
      (exp(--abc_scale_lam sc * abc_scale_b sc)) /\
    (!i j. i < abc_scale_big_n sc /\ j < abc_scale_n sc
           ==> abc_transport_good
                 (abc_decoder_g (abc_seed_s seed) integer_ring) P
                 (abc_assembly_network_d net)
                 (abc_assembly_network_plus net)
                 (\x. group_mul (abc_decoder_g (abc_seed_s seed) integer_ring)
                        (abc_assembly_network_plus net x)
                        (abc_decoder_central integer_ring (abc_seed_s seed)
                           (abc_assembly_plan_y seed r i j)))
                 (abc_assembly_network_leg net i j)
                 (((&q * abc_assembly_plan_far r i) *
                   exp(abc_assembly_plan_hub r) + &0) +
                  (&q * abc_assembly_plan_far r i) *
                  exp(abc_assembly_plan_hub r))
                 (exp(--abc_scale_kappa sc * abc_scale_b sc)))`;;
