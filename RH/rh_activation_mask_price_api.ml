(* ========================================================================= *)
(* Upper bounds for the mask price, specializations of the envelope          *)
(* inequalities for normalized pressure. Comparison via reads in a           *)
(* reference family (RH_PRICING_MASK_PRICE_LE_OF_READ) and up to a per-mask  *)
(* excess budget (RH_PRICING_MASK_PRICE_LE_SUM).                             *)
(*                                                                           *)
(* Encoding (RH/rh_activation_mask_price_basic.ml;                           *)
(* RH/rh_activation_mask_price_read.ml; RH/rh_pressure_mask_envelope.ml).    *)
(* Pricings, labels, masks and signals as in                                 *)
(* RH/rh_activation_mask_price_basic.ml; the second family is a FINITE set   *)
(* Bs of idx with masks N valid and negative at zero on Bs and signals y     *)
(* typed. That the constant signal of x i is read with f in the Bose system  *)
(* of the second family is rh_bose_read r (rh_view_mask_bose r V Bs N y)     *)
(* (rh_signal_c r (rh_view_carrier V) (x i)) f; the reads of                 *)
(* RH_PRICING_MASK_PRICE_LE_SUM are g:idx->pl; the excess integral of the    *)
(* profile of M i over g i is rh_bose_integral t                             *)
(* (\p. max (rh_pl_fun (rh_mask_profile (M i)) p - rh_pl_fun (g i) p) (&0))  *)
(* (0 when not integrable). Internal lemmas:                                 *)
(* RH_ACTIVATION_MASK_PRICE_API_READ_SUP (a constant signal read with a      *)
(* profile is read with its sup with the zero pair) and _ADD_COE (the sum    *)
(* of reals as extended reals).                                              *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_mask_price_basic.ml";;
needs "RH/rh_activation_mask_price_read.ml";;
needs "RH/rh_pressure_mask_envelope.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: reading a constant signal with the sup of a profile and  *)
(* the zero pair; reals as extended reals.                                   *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_MASK_PRICE_API_READ_SUP = prove
 (`!(r:A ring) (TT:(A)rh_bose) (z:idx->A) f.
        rh_bose_read r TT (rh_signal_c r (rh_bose_l TT) z) f /\
        (!l. l IN rh_bose_l TT ==> z l IN ring_carrier r)
        ==> rh_bose_read r TT (rh_signal_c r (rh_bose_l TT) z)
              (rh_pl_sup f (rh_pair_pl (vec 0)))`,
  SMT_TAC[RH_BOSE_READ_RULES; RH_ACTIVATION_MASK_PRICE_BASIC_READ_CENTER]);;

let RH_ACTIVATION_MASK_PRICE_API_ADD_COE = prove
 (`!a b. lib_ereal (a + b) = lib_ereal_add (lib_ereal a) (lib_ereal b)`,
  REWRITE_TAC[lib_ereal_add]);;

let RH_PRICING_MASK_PRICE_LE_OF_READ = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (t:real) (V:(real^2)view) (As:idx->bool) (M:idx->rh_mask)
    (x:idx->idx->A) (Bs:idx->bool) (N:idx->rh_mask) (y:idx->idx->A).
        rh_pricing r k pr /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i. i IN As ==> rh_pl_fun (rh_mask_profile (M i)) (vec 0) < &0) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r) /\
        FINITE Bs /\ (!i. i IN Bs ==> rh_mask_valid (N i)) /\
        (!i. i IN Bs ==> rh_pl_fun (rh_mask_profile (N i)) (vec 0) < &0) /\
        (!i l. i IN Bs /\ l IN rh_view_carrier V ==> y i l IN ring_carrier r) /\
        (!i. i IN As
             ==> rh_bose_read r (rh_view_mask_bose r V Bs N y)
                   (rh_signal_c r (rh_view_carrier V) (x i))
                   (rh_mask_profile (M i)))
        ==> rh_pricing_mask_price r k pr t V As M x <=
            rh_pricing_mask_price r k pr t V Bs N y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `lib_ereal_le
      (lib_ereal (rh_pricing_mask_price (r:A ring) (k:B ring) pr t V As M x))
      (lib_ereal (rh_pricing_mask_price r k pr t V Bs N y))`
  MP_TAC THENL [ALL_TAC; REWRITE_TAC[lib_ereal_le]] THEN
  ASM_SIMP_TAC[RH_PRICING_COE_MASK_PRICE] THEN
  MATCH_MP_TAC RH_BOSE_NORM_PRESS_LE_OF_READ THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[FINITE_EMPTY; RING_1] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC RH_BOSE_SIGNAL_C_IN THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC RH_BOSE_SIGNAL_C_IN THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_SIGNAL_RENAME_C] THEN
  EXISTS_TAC `rh_pl_sup (rh_mask_profile ((M:idx->rh_mask) i))
                        (rh_pair_pl (vec 0))` THEN
  ASM_SMT_TAC[RH_PL_SUP_APPLY; rh_pl_le; RH_PAIR_PL_APPLY;
              RH_PAIR_ZERO_APPLY; RH_ACTIVATION_MASK_PRICE_API_READ_SUP;
              RH_BOSE_REINDEX_MASKS_PROJ; rh_view_mask_bose]);;

let RH_PRICING_MASK_PRICE_LE_SUM = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (t:real) (V:(real^2)view) (As:idx->bool) (M:idx->rh_mask)
    (x:idx->idx->A) (Bs:idx->bool) (N:idx->rh_mask) (y:idx->idx->A)
    (g:idx->pl).
        rh_pricing r k pr /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i. i IN As ==> rh_pl_fun (rh_mask_profile (M i)) (vec 0) < &0) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r) /\
        FINITE Bs /\ (!i. i IN Bs ==> rh_mask_valid (N i)) /\
        (!i. i IN Bs ==> rh_pl_fun (rh_mask_profile (N i)) (vec 0) < &0) /\
        (!i l. i IN Bs /\ l IN rh_view_carrier V ==> y i l IN ring_carrier r) /\
        (!i. i IN As
             ==> rh_bose_read r (rh_view_mask_bose r V Bs N y)
                   (rh_signal_c r (rh_view_carrier V) (x i)) (g i)) /\
        (!i. i IN As
             ==> rh_pl_fun (rh_mask_profile (M i)) (vec 0) <
                 rh_pl_fun (g i) (vec 0))
        ==> rh_pricing_mask_price r k pr t V As M x <=
            rh_pricing_mask_price r k pr t V Bs N y +
            sum As (\i. rh_bose_integral t
                          (\p. max (rh_pl_fun (rh_mask_profile (M i)) p -
                                    rh_pl_fun (g i) p) (&0)))`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[RH_BOSE_INSERTION_SC_REAL_LE_EREAL] THEN
  ASM_SIMP_TAC[RH_ACTIVATION_MASK_PRICE_API_ADD_COE;
    RH_PRICING_COE_MASK_PRICE] THEN
  MATCH_MP_TAC RH_BOSE_NORM_PRESS_LE_SUM THEN
  ASM_SMT_TAC[RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY; FINITE_EMPTY; RING_1;
              RH_BOSE_SIGNAL_C_IN; RH_SIGNAL_RENAME_C; rh_view_mask_bose]);;
