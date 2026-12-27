(* ========================================================================= *)
(* Normalized pressure over centered labels. The Bose system applying a      *)
(* family of masks to genuine signals on the labels of a view (all rows are  *)
(* those of the masks), and its normalized pressure as a real number.        *)
(*                                                                           *)
(*   rh_view_mask_bose r V As M x            the Bose system                 *)
(*   rh_pricing_mask_price r k pr t V As M x its normalized pressure         *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_mask_defs.ml, RH/rh_pressure_mask_apply.ml,      *)
(* RH/rh_pressure_bose_defs.ml).                                             *)
(*  - The coefficient ring is r:A ring, the pricing field is k:B ring and    *)
(*    the pricing is a triple pr (rh_pricing r k pr in the users). The       *)
(*    labels are the carrier of the view V:(real^2)view; the masks are       *)
(*    indexed by a set As of idx (FINITE in the users); masks are            *)
(*    M:idx->rh_mask (valid in the users); the signals are x:idx->idx->A     *)
(*    (values in the carrier of r on the labels, in the users).              *)
(*  - The empty system on V is (rh_bose_empty V:(A)rh_bose); the constant    *)
(*    signal of x i is rh_signal_c r (rh_view_carrier V) (x i); the system   *)
(*    TT with the masks M applied to the signals z is                        *)
(*    rh_bose_masks r TT As M z. The normalized pressure is                  *)
(*    rh_bose_norm_press with the weight ring_1 (rh_bose_weights k TT), and  *)
(*    it is made a real number by lib_ereal_to_real (0 at bot and top).      *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_mask_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_view_mask_bose = new_definition
 `rh_view_mask_bose (r:A ring) (V:(real^2)view) (As:idx->bool)
                    (M:idx->rh_mask) (x:idx->idx->A) =
    rh_bose_masks r (rh_bose_empty V:(A)rh_bose) As M
                  (\i. rh_signal_c r (rh_view_carrier V) (x i))`;;

let rh_pricing_mask_price = new_definition
 `rh_pricing_mask_price (r:A ring) (k:B ring)
     (pr:pricing)
     (t:real) (V:(real^2)view) (As:idx->bool) (M:idx->rh_mask)
     (x:idx->idx->A) =
    lib_ereal_to_real
      (rh_bose_norm_press r k (rh_bose_empty V:(A)rh_bose) pr t As M
         (\i. rh_signal_c r (rh_view_carrier V) (x i))
         (ring_1 (rh_bose_weights k (rh_bose_empty V:(A)rh_bose))))`;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: constant signals, the empty system.                     *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_MASK_PRICE_DEFS_SIGNAL_C_IN = prove
 (`!(r:A ring) (Ls:idx->bool) (Xs:idx->bool) (f:idx->A).
        (!l. l IN Ls ==> f l IN ring_carrier r)
        ==> (rh_signal_c r Ls f:idx->(idx->num)->A) IN
            ring_carrier (rh_signal_ring r Ls Xs)`,
  SIMP_TAC[RH_SIGNAL_RING; IN_ELIM_THM; rh_signal_c; RESTRICTION; POLY_CONST;
           EXTENSIONAL]);;

let RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY = prove
 (`!(r:A ring) (V:(real^2)view).
        rh_bose r (rh_bose_empty V:(A)rh_bose) /\
        rh_bose_l (rh_bose_empty V:(A)rh_bose) = rh_view_carrier V /\
        rh_bose_x (rh_bose_empty V:(A)rh_bose) = {} /\
        rh_bose_signals r (rh_bose_empty V:(A)rh_bose) =
        rh_signal_ring r (rh_view_carrier V) {}`,
  REWRITE_TAC[RH_BOSE_EMPTY; rh_bose_signals; rh_bose_l; rh_bose_empty;
              rh_bose_label; rh_bose_x]);;

(* ------------------------------------------------------------------------- *)
(* The system of masks on a view is a Bose system on the labels of the view. *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_LOW_EXPENSE_MASK_BOSE = prove
 (`!(r:A ring) (V:(real^2)view) (As:idx->bool) (M:idx->rh_mask)
    (x:idx->idx->A).
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r)
        ==> rh_bose r (rh_view_mask_bose r V As M x) /\
            rh_bose_l (rh_view_mask_bose r V As M x) = rh_view_carrier V /\
            rh_bose_label (rh_view_mask_bose r V As M x) = V`,
  ASM_SMT_TAC[rh_view_mask_bose; RH_BOSE_MASKS;
    RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY;
    RH_ACTIVATION_MASK_PRICE_DEFS_SIGNAL_C_IN; rh_bose_masks; rh_bose_add_taps;
    rh_bose_add_rows; rh_bose_l; rh_bose_empty; rh_bose_label]);;
