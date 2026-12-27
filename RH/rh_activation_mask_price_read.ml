(* ========================================================================= *)
(* Reading genuine signals from a family of masks. In the masked system of   *)
(* a view, each mask is applied to its genuine signal, on its own rows       *)
(* (RH_VIEW_APPLIED_MASK_BOSE), hence the signal is read with the mask       *)
(* profile (RH_VIEW_READ_MASK_BOSE).                                         *)
(*                                                                           *)
(* Encoding (RH/rh_activation_mask_price_defs.ml,                            *)
(* RH/rh_pressure_mask_embedding.ml).                                        *)
(*  - Applied is rh_mask_applied r (M i) TT j z and read is                  *)
(*    rh_bose_read r TT z f; the rows of the mask i in the masked system are *)
(*    the codes ixinr (ixpair i y); its genuine signal is                    *)
(*    rh_signal_c r (rh_view_carrier V) (x i).                               *)
(*  - The typing is explicit: FINITE As, valid masks, signals x in the       *)
(*    carrier of r on the labels, i IN As.                                   *)
(* RH/rh_pressure_mask_read.ml is loaded for the proofs.                     *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_mask_price_defs.ml";;
needs "RH/rh_pressure_mask_embedding.ml";;
needs "RH/rh_pressure_mask_read.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_VIEW_APPLIED_MASK_BOSE = prove
 (`!(r:A ring) (V:(real^2)view) (As:idx->bool) (M:idx->rh_mask)
    (x:idx->idx->A) i.
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r) /\
        i IN As
        ==> rh_mask_applied r (M i) (rh_view_mask_bose r V As M x)
              (\y. ixinr (ixpair i y)) (rh_signal_c r (rh_view_carrier V) (x i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_view_mask_bose] THEN
  MP_TAC(ISPECL [`r:A ring`; `rh_bose_empty (V:(real^2)view):(A)rh_bose`; `As:idx->bool`;
                 `M:idx->rh_mask`;
                 `\i. (rh_signal_c (r:A ring) (rh_view_carrier (V:(real^2)view))
                         ((x:idx->idx->A) i):idx->(idx->num)->A)`;
                 `i:idx`] RH_BOSE_APPLIED_MASKS) THEN
  ASM_SMT_TAC[RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY;
              RH_ACTIVATION_MASK_PRICE_DEFS_SIGNAL_C_IN; RH_SIGNAL_RENAME_C]);;

let RH_VIEW_READ_MASK_BOSE = prove
 (`!(r:A ring) (V:(real^2)view) (As:idx->bool) (M:idx->rh_mask)
    (x:idx->idx->A) i.
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r) /\
        i IN As
        ==> rh_bose_read r (rh_view_mask_bose r V As M x)
              (rh_signal_c r (rh_view_carrier V) (x i)) (rh_mask_profile (M i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_view_mask_bose] THEN
  MP_TAC(ISPECL [`r:A ring`; `rh_bose_empty (V:(real^2)view):(A)rh_bose`; `As:idx->bool`;
                 `M:idx->rh_mask`;
                 `\i. (rh_signal_c (r:A ring) (rh_view_carrier (V:(real^2)view))
                         ((x:idx->idx->A) i):idx->(idx->num)->A)`;
                 `i:idx`] RH_BOSE_READ_MASKS) THEN
  ASM_SMT_TAC[RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY;
              RH_ACTIVATION_MASK_PRICE_DEFS_SIGNAL_C_IN; RH_SIGNAL_RENAME_C]);;
