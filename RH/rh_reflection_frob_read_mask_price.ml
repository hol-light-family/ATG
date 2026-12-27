(* ========================================================================= *)
(* Frobenius read extraction (of the ERH paper) in mask price form: an       *)
(* exact copy of a signal with a covering read costs at most a constant      *)
(* over the scale (RH_PRICING_MASK_PRICE_FROB).                              *)
(*                                                                           *)
(* Encoding (RH/rh_activation_mask_price_defs.ml,                            *)
(* RH/rh_reflection_frob_read_propagation.ml).                               *)
(* - The coefficients are integer_mod_ring q with prime q, the pricing       *)
(*   field is a ring kk:B ring with field kk, and the pricing is pr with     *)
(*   rh_pricing.                                                             *)
(* - The view is V:(real^2)view with a FINITE nonempty carrier; the masks    *)
(*   are indexed by a FINITE set As of idx and are M:idx->rh_mask with       *)
(*   rh_mask_valid (M i); the signals are x:idx->idx->int and z:idx->int     *)
(*   with values in the carrier of integer_mod_ring q on As and the labels;  *)
(*   the value of the profile of M i at 0 (negative by hypothesis) is        *)
(*   rh_pl_fun (rh_mask_profile (M i)) (vec 0).                              *)
(* - The system of the masks, the read, the constant signal of z, the        *)
(*   coverage condition, the view with the copy and the mask price are       *)
(*   rh_view_mask_bose, rh_bose_read,                                        *)
(*   rh_signal_c (integer_mod_ring q) (carrier) z,                           *)
(*   rh_frob_cover q (rh_pl_fun f) v Am,                                     *)
(*   rh_view_sup V (rh_view_copy (carrier) v z) and rh_pricing_mask_price;   *)
(*   the constant over the scale is (Am * &q) / t.                           *)
(* - The proof uses RH_PRICING_PRESS_MASK_BOSE                               *)
(*   (RH/rh_activation_mask_price_basic.ml: the mask price as a pressure)    *)
(*   and RH_BOSE_PRESS_FROB.                                                 *)
(* - Lemma RH_PRICING_MASK_PRICE_FROB_LABEL: the label view, the labels and  *)
(*   the rows of rh_view_mask_bose; setting its label view to a view with    *)
(*   the same carrier gives rh_view_mask_bose of that view.                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_frob_read_cover.ml";;
needs "RH/rh_activation_mask_price_basic.ml";;
needs "RH/rh_reflection_frob_read_propagation.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_PRICING_MASK_PRICE_FROB_LABEL = prove
 (`!(r:A ring) (V:(real^2)view) (V':(real^2)view) As M (x:idx->idx->A).
        rh_view_carrier V' = rh_view_carrier V
        ==> rh_bose_set_label (rh_view_mask_bose r V As M x) V' =
            rh_view_mask_bose r V' As M x /\
            rh_bose_label (rh_view_mask_bose r V As M x) = V /\
            rh_bose_l (rh_view_mask_bose r V As M x) = rh_view_carrier V /\
            rh_bose_x (rh_view_mask_bose r V As M x) =
            ixsum {} (ixsigma As (\i. rh_mask_y (M i))) /\
            rh_bose_x (rh_view_mask_bose r V' As M x) =
            rh_bose_x (rh_view_mask_bose r V As M x) /\
            rh_bose_l (rh_view_mask_bose r V' As M x) =
            rh_bose_l (rh_view_mask_bose r V As M x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[rh_view_mask_bose; rh_bose_masks; rh_bose_add_taps;
    rh_bose_add_rows; rh_bose_set_label; rh_bose_empty; rh_bose_label; rh_bose_x;
    rh_bose_row; rh_bose_i; rh_bose_loc; rh_bose_tap; rh_bose_l]);;

let RH_PRICING_MASK_PRICE_FROB = prove
 (`!q (kk:B ring)
    (pr:(B->real)#(plane_price_b#(int->B)))
    (t:real) (V:(real^2)view) (As:idx->bool) (M:idx->rh_mask)
    (x:idx->idx->int) (z:idx->int) (f:pl) (Am:real) (v:real^2).
        prime q /\ field kk /\
        rh_pricing (integer_mod_ring q) kk pr /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i l. i IN As /\ l IN rh_view_carrier V
               ==> x i l IN ring_carrier (integer_mod_ring q)) /\
        (!i. i IN As ==> rh_pl_fun (rh_mask_profile (M i)) (vec 0) < &0) /\
        (!l. l IN rh_view_carrier V
             ==> z l IN ring_carrier (integer_mod_ring q)) /\
        rh_bose_read (integer_mod_ring q)
          (rh_view_mask_bose (integer_mod_ring q) V As M x)
          (rh_signal_c (integer_mod_ring q) (rh_view_carrier V) z) f /\
        &0 < Am /\ rh_frob_cover q (rh_pl_fun f) v Am
        ==> rh_pricing_mask_price (integer_mod_ring q) kk pr t
              (rh_view_sup V (rh_view_copy (rh_view_carrier V) v z)) As M x <=
            rh_pricing_mask_price (integer_mod_ring q) kk pr t V As M x +
            (Am * &q) / t`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `rh_view_carrier (rh_view_sup (V:(real^2)view)
                     (rh_view_copy (rh_view_carrier V) v (z:idx->int))) =
                rh_view_carrier V`
  ASSUME_TAC THENL
   [REWRITE_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COPY; INTER_IDEMPOT];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`integer_mod_ring q`; `V:(real^2)view`;
                 `rh_view_sup (V:(real^2)view)
                    (rh_view_copy (rh_view_carrier V) v (z:idx->int))`;
                 `As:idx->bool`; `M:idx->rh_mask`; `x:idx->idx->int`]
         RH_PRICING_MASK_PRICE_FROB_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `rh_bose (integer_mod_ring q)
                  (rh_view_mask_bose (integer_mod_ring q) V As M (x:idx->idx->int)) /\
                FINITE (ixsum {} (ixsigma As (\i. rh_mask_y ((M:idx->rh_mask) i))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_view_mask_bose; RH_BOSE_MASKS; RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY;
     RH_ACTIVATION_MASK_PRICE_DEFS_SIGNAL_C_IN; TR_BASIC_FINITE_IXSUM; FINITE_EMPTY;
     TR_BASIC_FINITE_IXSIGMA; rh_mask_valid];
    ALL_TAC]) THEN
  (MP_TAC(INST
    [`rh_view_mask_bose (integer_mod_ring q) V As M (x:idx->idx->int)`,
     `TT:(int)rh_bose`;
     `ring_1 (rh_bose_weights (kk:B ring)
        (rh_view_mask_bose (integer_mod_ring q) V As M (x:idx->idx->int)))`,
     `w:idx->(idx->num)->B`] (SPEC_ALL RH_BOSE_PRESS_FROB)) THEN
  ASM_REWRITE_TAC[RING_1] THEN
  SUBGOAL_THEN
   `rh_bose_weights (kk:B ring)
      (rh_view_mask_bose (integer_mod_ring q) V As M (x:idx->idx->int)) =
    rh_bose_weights kk
      (rh_view_mask_bose (integer_mod_ring q)
         (rh_view_sup V (rh_view_copy (rh_view_carrier V) v (z:idx->int))) As M x)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rh_bose_weights]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PRICING_PRESS_MASK_BOSE; lib_ereal_add; LIB_EREAL_LE] THEN
  REAL_ARITH_TAC));;
