(* ========================================================================= *)
(* Paired rows (two new rows and a tap of the first), comparison of hot and  *)
(* cold pressures up to o(1) uniformly in admissible pricings                *)
(* (rh_local_data_rel, rh_local_data_balanced) and the paired weight. The    *)
(* paired-rows cancellation law is stated by the theorem that proves it (see *)
(* below).                                                                   *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_press.ml, RH/rh_pressure_tag_local.ml).     *)
(*  - The two new rows are indexed by the idx format ixnums 2: the row of    *)
(*    Ixn 0 is pa and that of Ixn 1 is pb (\i. if i = Ixn 1 then pb else     *)
(*    pa); pj is the tap of the row of Ixn 0. The paired system is           *)
(*    rh_bose_paired r TT pa pj pb.                                          *)
(*  - The comparison of f and g (functions of a pricing and a real, with     *)
(*    values in lib_ereal) is rh_local_data_rel r k p D f g; for all large t *)
(*    is written out: ?t0. !t. t0 <= t ==> ...; the sum of an extended real  *)
(*    with a real is lib_ereal_add.                                          *)
(*  - That TT with the weight w is balanced is                               *)
(*    rh_local_data_balanced r k p D TT w; the paired weight of w is         *)
(*    rh_local_data_paired_weight r k Ls Xs D w (labels Ls, rows Xs; the     *)
(*    weight ring over ixsum Xs (ixnums 2)).                                 *)
(*  - The paired-rows cancellation law (the paired law) has no constant: it  *)
(*    is the statement of the theorem RH_LOCAL_DATA_PAIRED_LAW               *)
(*    (RH/rh_pressure_exchange_paired.ml), polymorphic in the coefficient    *)
(*    and field types; the labels and the rows are sets of idx. The typing   *)
(*    is among its hypotheses: field k, ring_char k = 0, finitely many       *)
(*    labels and rows, prime p, valid data, system and weight.               *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 17 phrases of this file are kept.   *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_press.ml";;
needs "RH/rh_pressure_tag_local.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_bose_paired = new_definition
 `rh_bose_paired (r:A ring) (TT:(A)rh_bose) (pa:real^(2,1)finite_sum)
                 (pj:real^(2,1)finite_sum) (pb:real^(2,1)finite_sum) =
    rh_bose_add_tap
      (rh_bose_add_rows r TT (ixnums 2) (\i. if i = Ixn 1 then pb else pa))
      pj (rh_signal_var r (rh_bose_l TT) (ixinr (Ixn 0)))`;;

let rh_local_data_rel = new_definition
 `rh_local_data_rel (r:A ring) (k:B ring) (p:num) (D:(A,B)rh_local_data)
     (f:pricing
        ->real->lib_ereal)
     (g:pricing
        ->real->lib_ereal) <=>
    !e. &0 < e
        ==> ?t0. !t. t0 <= t
                     ==> !P H. rh_local_data_admissible r k p D t P H
                               ==> lib_ereal_le (f P t)
                                     (lib_ereal_add (g H t) (lib_ereal e))`;;

let rh_local_data_balanced = new_definition
 `rh_local_data_balanced (r:A ring) (k:B ring) (p:num) (D:(A,B)rh_local_data)
     (TT:(A)rh_bose) (w:idx->(idx->num)->B) <=>
    rh_local_data_rel r k p D (\P t. rh_bose_press k TT P t w)
                              (\H t. rh_bose_press k TT H t w)`;;

let rh_local_data_paired_weight = new_definition
 `rh_local_data_paired_weight (r:A ring) (k:B ring) (Ls:idx->bool)
     (Xs:idx->bool) (D:(A,B)rh_local_data) (w:idx->(idx->num)->B) =
    ring_mul (rh_bose_weight_ring k Ls (ixsum Xs (ixnums 2)))
      (rh_bose_weight_rename k Ls ixinl w)
      (rh_local_data_phase k Ls D 0
         (ring_mul (rh_signal_ring r Ls (ixsum Xs (ixnums 2)))
            (ring_neg (rh_signal_ring r Ls (ixsum Xs (ixnums 2)))
               (rh_signal_var r Ls (ixinr (Ixn 0))))
            (rh_signal_var r Ls (ixinr (Ixn 1)))))`;;

let RH_LOCAL_DATA_EREAL_LE_ADD_POS = prove
 (`!a e. &0 < e ==> lib_ereal_le a (lib_ereal_add a (lib_ereal e))`,
  LIB_EREAL_ARITH_TAC);;

let RH_LOCAL_DATA_EREAL_ADD_MONO = prove
 (`!a b e. lib_ereal_le a b
           ==> lib_ereal_le (lib_ereal_add a (lib_ereal e))
                            (lib_ereal_add b (lib_ereal e))`,
  LIB_EREAL_ARITH_TAC);;

let RH_LOCAL_DATA_EREAL_SUB_LE = prove
 (`!a b c e. lib_ereal_le a (lib_ereal_add b (lib_ereal e))
             ==> lib_ereal_le (lib_ereal_sub a (lib_ereal c))
                   (lib_ereal_add (lib_ereal_sub b (lib_ereal c)) (lib_ereal e))`,
  REWRITE_TAC[lib_ereal_sub] THEN LIB_EREAL_ARITH_TAC);;

let RH_LOCAL_DATA_REL_OF_LE = prove
 (`!(r:A ring) (k:B ring) p D f g.
        (!t P H. rh_local_data_admissible r k p D t P H
                 ==> lib_ereal_le (f P t) (g H t))
        ==> rh_local_data_rel r k p D f g`,
  ASM_SMT_TAC[rh_local_data_rel; LIB_EREAL_LE_TRANS;
    RH_LOCAL_DATA_EREAL_LE_ADD_POS]);;

let RH_LOCAL_DATA_REL_MONO = prove
 (`!(r:A ring) (k:B ring) p D f g f' g'.
        rh_local_data_rel r k p D f g /\
        (!t P H. rh_local_data_admissible r k p D t P H
                 ==> lib_ereal_le (f' P t) (f P t)) /\
        (!t P H. rh_local_data_admissible r k p D t P H
                 ==> lib_ereal_le (g H t) (g' H t))
        ==> rh_local_data_rel r k p D f' g'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_local_data_rel] THEN
  ASM_SMT_TAC[LIB_EREAL_LE_TRANS; RH_LOCAL_DATA_EREAL_ADD_MONO]);;

let RH_LOCAL_DATA_REL_SUB = prove
 (`!(r:A ring) (k:B ring) p D f g d.
        rh_local_data_rel r k p D f g
        ==> rh_local_data_rel r k p D
              (\P t. lib_ereal_sub (f P t) (lib_ereal (d t)))
              (\H t. lib_ereal_sub (g H t) (lib_ereal (d t)))`,
  ASM_SMT_TAC[rh_local_data_rel; RH_LOCAL_DATA_EREAL_SUB_LE]);;
