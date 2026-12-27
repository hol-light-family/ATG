(* ========================================================================= *)
(* Changing the coefficient ring or the labels in a masked system. The       *)
(* masked system of a view commutes with ring maps and with pull back of     *)
(* labels; the normalized pressure is the pressure minus the dummies, is     *)
(* invariant under relabelling by a bijection (by the Bose law) and turns a  *)
(* ring map of the signals into a composite pricing.                         *)
(*                                                                           *)
(*   RH_VIEW_MAP_MASK_BOSE                ring maps                          *)
(*   RH_VIEW_COMAP_MASK_BOSE              pull back of labels                *)
(*   RH_PRICING_MASK_PRICE_EQ             the pressure minus the dummies     *)
(*   RH_PRICING_MASK_PRICE_COMAP          relabelling by a bijection         *)
(*   RH_PRICING_MASK_PRICE_MAP            a ring map of the signals          *)
(*                                                                           *)
(* Encoding (RH/rh_activation_mask_price_defs.ml,                            *)
(* RH/rh_pressure_bose_law.ml, RH/rh_pressure_bose_coeff.ml).                *)
(*  - Coefficient rings r:A ring and s:C ring, the field k:B ring; a ring    *)
(*    map is phi:A->C with ring_homomorphism (r,s) phi; the image of the     *)
(*    masked system under phi is its rh_bose_map, the composite pricing is   *)
(*    rh_pricing_comp pr phi, and the signals composed with phi are          *)
(*    \i l. phi (x i l).                                                     *)
(*  - For the pull back, f maps the new label set Ms into the carrier of V   *)
(*    (a hypothesis); the view and a system TT pulled back along f are       *)
(*    rh_view_comap Ms V f and rh_bose_comap TT Ms f; a relabelling is e     *)
(*    with BIJ e Ms (rh_view_carrier V); the signals composed with f are     *)
(*    \i l. x i (f l).                                                       *)
(*  - The Bose law is not a hypothesis: the proof of                         *)
(*    RH_PRICING_MASK_PRICE_COMAP cites the theorem RH_BOSE_LAW              *)
(*    (RH/rh_pressure_bose_proof.ml). The pressure is taken with the weight  *)
(*    one, rh_bose_press k TT pr t (ring_1 (rh_bose_weights k TT)); the sum  *)
(*    of the dummies is the sum over As (FINITE).                            *)
(*  - The typing is explicit: FINITE As, valid masks, signals x in the       *)
(*    carrier of r on the labels, FINITE label sets, valid pricings.         *)
(* The lemmas RH_ACTIVATION_MASK_PRICE_CHANGE_MAP_TAP_SIG and                *)
(* _COMAP_TAP_SIG (the tap signals of a mask under a ring map and under      *)
(* pull back) are internal.                                                  *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_mask_price_defs.ml";;
needs "RH/rh_pressure_bose_law.ml";;
needs "RH/rh_pressure_bose_coeff.ml";;
needs "RH/rh_pressure_bose_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Ring maps and pull back of labels on masked systems.                      *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_MASK_PRICE_CHANGE_ADD_TAPS_CONG = prove
 (`!(TT:(A)rh_bose) J a z z'.
        (!j. j IN J ==> z j = z' j)
        ==> rh_bose_add_taps TT J a z = rh_bose_add_taps TT J a z'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_add_taps] THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[RESTRICTION_EXTENSION; TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE]);;

let RH_ACTIVATION_MASK_PRICE_CHANGE_MAP_EMPTY = prove
 (`!(V:(real^2)view) (h:A->C).
        rh_bose_map (rh_bose_empty V:(A)rh_bose) h = rh_bose_empty V`,
  REWRITE_TAC[rh_bose_map; rh_bose_empty; rh_bose_label; rh_bose_x;
              rh_bose_row; rh_bose_i; rh_bose_loc; rh_bose_tap] THEN
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION; NOT_IN_EMPTY]);;

let RH_ACTIVATION_MASK_PRICE_CHANGE_L_ADD_ROWS = prove
 (`!(r:A ring) (TT:(A)rh_bose) Ys rw.
        rh_bose_l (rh_bose_add_rows r TT Ys rw) = rh_bose_l TT`,
  REWRITE_TAC[rh_bose_add_rows; rh_bose_l; rh_bose_label]);;

let RH_ACTIVATION_MASK_PRICE_CHANGE_MAP_TAP_SIG = prove
 (`!(r:A ring) (s:C ring) (Ls:idx->bool) (Xs:idx->bool) M j z (h:A->C) u.
        ring_homomorphism (r,s) h /\ FINITE (rh_mask_y M) /\
        (!y. y IN rh_mask_y M ==> j y IN Xs) /\
        z IN ring_carrier (rh_signal_ring r Ls Xs) /\ u IN rh_mask_tap M
        ==> rh_signal_map Ls h (rh_mask_tap_sig r Ls Xs M j z u) =
            rh_mask_tap_sig s Ls Xs M j (rh_signal_map Ls h z) u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_mask_tap; TR_BASIC_IN_IXSUM] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_mask_tap_sig; TR_BASIC_IXCASE; RH_MASK_SHARE_NONE] THENL
   [ALL_TAC; MATCH_MP_TAC RH_SIGNAL_MAP_VAR THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `ring_homomorphism (rh_signal_ring (r:A ring) (Ls:idx->bool) (Xs:idx->bool),
                       rh_signal_ring (s:C ring) Ls Xs) (rh_signal_map Ls (h:A->C))`
  ASSUME_TAC THENL [MATCH_MP_TAC RH_SIGNAL_MAP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th; RING_SUM]) THEN
  AP_TERM_TAC THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`\y. rh_signal_var (r:A ring) (Ls:idx->bool) ((j:idx->idx) y)`;
                               `rh_mask_y M`] o MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  ASM_SMT_TAC[RH_SIGNAL_VAR; RING_SUM_EQ; o_THM; RH_SIGNAL_MAP_VAR]);;

let RH_VIEW_MAP_MASK_BOSE = prove
 (`!(r:A ring) (s:C ring) (V:(real^2)view) (As:idx->bool) (M:idx->rh_mask)
    (x:idx->idx->A) (phi:A->C).
        ring_homomorphism (r,s) phi /\
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r)
        ==> rh_bose_map (rh_view_mask_bose r V As M x) phi =
            rh_view_mask_bose s V As M (\i l. phi (x i l))`,
  MAP_EVERY X_GEN_TAC [`r:A ring`; `s:C ring`; `V:(real^2)view`; `As:idx->bool`;
                       `M:idx->rh_mask`; `x:idx->idx->A`; `h:A->C`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[rh_view_mask_bose; rh_bose_masks;
              RH_BOSE_MAP_ADD_TAPS] THEN
  SUBGOAL_THEN `rh_bose (r:A ring) (rh_bose_empty V:(A)rh_bose)` ASSUME_TAC THENL
   [REWRITE_TAC[RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RH_BOSE_MAP_ADD_ROWS
    (CONJ th (ASSUME `ring_homomorphism (r:A ring,s:C ring) h`))]) THEN
  REWRITE_TAC[RH_ACTIVATION_MASK_PRICE_CHANGE_MAP_EMPTY;
              RH_ACTIVATION_MASK_PRICE_CHANGE_L_ADD_ROWS;
              RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY] THEN
  MATCH_MP_TAC RH_ACTIVATION_MASK_PRICE_CHANGE_ADD_TAPS_CONG THEN
  REWRITE_TAC[TR_BASIC_IN_IXSIGMA] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[TR_BASIC_IXPAIR] THEN
  SUBGOAL_THEN `!l. l IN rh_view_carrier (V:(real^2)view) ==> (h:A->C) ((x:idx->idx->A) a l) IN ring_carrier s`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_SIGNAL_RENAME_C] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_ACTIVATION_MASK_PRICE_CHANGE_MAP_TAP_SIG o lhand o snd)
    THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXPAIR_IN_IXSIGMA; rh_mask_valid;
                RH_ACTIVATION_MASK_PRICE_DEFS_SIGNAL_C_IN];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[RH_SIGNAL_MAP_C; o_DEF]);;

let RH_ACTIVATION_MASK_PRICE_CHANGE_SUM_CONST = prove
 (`!(r:A ring) (Ls:idx->bool) (Xs:idx->bool) (Y:idx->bool)
    (p:idx->(idx->num)->A).
        (!y. y IN Y ==> p y IN ring_carrier (poly_ring r Xs))
        ==> ring_sum (rh_signal_ring r Ls Xs) Y (\y. RESTRICTION Ls (\l. p y)) =
            RESTRICTION Ls (\l. ring_sum (poly_ring r Xs) Y p)`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM RING_SUM_SUPPORT] THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `Ls:idx->bool = {}` THENL
   [ASM_SIMP_TAC[RH_SIGNAL_RING; RESTRICTION_EXTENSION; NOT_IN_EMPTY; EMPTY_GSPEC;
      RING_SUM_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. RESTRICTION (Ls:idx->bool) (\l. (p:idx->(idx->num)->A) y) =
        ring_0 (rh_signal_ring (r:A ring) Ls (Xs:idx->bool)) <=>
        p y = ring_0 (poly_ring r Xs)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[RH_SIGNAL_RING; RESTRICTION_EXTENSION; POLY_RING_CLAUSES]; ALL_TAC] THEN
  ABBREV_TAC `S = {a | a IN (Y:idx->bool) /\
                       ~((p:idx->(idx->num)->A) a =
                         ring_0 (poly_ring (r:A ring) (Xs:idx->bool)))}` THEN
  SUBGOAL_THEN `!a. a IN S ==> (p:idx->(idx->num)->A) a IN
                               ring_carrier (poly_ring (r:A ring) (Xs:idx->bool)) /\
                               ~(p a = ring_0 (poly_ring r Xs))`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ASM_CASES_TAC `FINITE (S:idx->bool)` THENL
   [ASM_SMT_TAC[RING_SUM_PRODUCT_RING; PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT;
     rh_signal_ring; RESTRICTION_EXTENSION; RING_SUM_EQ; RESTRICTION];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_TRIVIAL o lhand o snd) THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (Xs:idx->bool)`; `S:idx->bool`;
                 `p:idx->(idx->num)->A`] RING_SUM_TRIVIAL) THEN
  SUBGOAL_THEN
   `{i | i IN S /\ (p:idx->(idx->num)->A) i IN
                   ring_carrier (poly_ring (r:A ring) (Xs:idx->bool)) /\
         ~(p i = ring_0 (poly_ring r Xs))} = S /\
    {i | i IN S /\ RESTRICTION (Ls:idx->bool) (\l:idx. p i) IN
                   ring_carrier (rh_signal_ring r Ls Xs) /\
         ~(RESTRICTION Ls (\l:idx. p i) = ring_0 (rh_signal_ring r Ls Xs))} = S`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[rh_signal_ring; PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT;
                RESTRICTION_EXTENSION]; ALL_TAC] THEN
  ASM_SIMP_TAC[INFINITE; RH_SIGNAL_RING; POLY_RING_CLAUSES]);;

let RH_ACTIVATION_MASK_PRICE_CHANGE_COMAP_SUB = prove
 (`!(r:A ring) (Ls:idx->bool) (Ms:idx->bool) (Xs:idx->bool) (f:idx->idx) a b.
        (!l. l IN Ms ==> f l IN Ls)
        ==> rh_signal_comap Ms f (ring_sub (rh_signal_ring r Ls Xs) a b) =
            ring_sub (rh_signal_ring r Ms Xs) (rh_signal_comap Ms f a)
              (rh_signal_comap Ms f b)`,
  ASM_SIMP_TAC[ring_sub; RH_SIGNAL_RING; rh_signal_comap; RESTRICTION_EXTENSION; RESTRICTION]);;

let RH_ACTIVATION_MASK_PRICE_CHANGE_COMAP_TAP_SIG = prove
 (`!(r:A ring) (Ls:idx->bool) (Ms:idx->bool) (Xs:idx->bool) M j z
    (f:idx->idx) u.
        (!l. l IN Ms ==> f l IN Ls) /\
        (!y. y IN rh_mask_y M ==> j y IN Xs) /\ u IN rh_mask_tap M
        ==> rh_signal_comap Ms f (rh_mask_tap_sig r Ls Xs M j z u) =
            rh_mask_tap_sig r Ms Xs M j (rh_signal_comap Ms f z) u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_mask_tap; TR_BASIC_IN_IXSUM] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_mask_tap_sig; TR_BASIC_IXCASE; RH_MASK_SHARE_NONE] THENL
   [ALL_TAC; MATCH_MP_TAC RH_SIGNAL_COMAP_VAR THEN ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[RH_ACTIVATION_MASK_PRICE_CHANGE_COMAP_SUB] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[rh_signal_var; RH_ACTIVATION_MASK_PRICE_CHANGE_SUM_CONST; POLY_VAR; rh_signal_comap;
    RESTRICTION_EXTENSION; RESTRICTION]);;

let RH_VIEW_COMAP_MASK_BOSE = prove
 (`!(r:A ring) (V:(real^2)view) (As:idx->bool) (M:idx->rh_mask)
    (x:idx->idx->A) (Ms:idx->bool) (f:idx->idx).
        (!l. l IN Ms ==> f l IN rh_view_carrier V)
        ==> rh_bose_comap (rh_view_mask_bose r V As M x) Ms f =
            rh_view_mask_bose r (rh_view_comap Ms V f) As M
              (\i l. x i (f l))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_view_carrier (rh_view_comap Ms (V:(real^2)view) f) = Ms`
  ASSUME_TAC THENL [REWRITE_TAC[RH_VIEW_REL_COMAP] THEN ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_view_mask_bose; rh_bose_masks; rh_bose_comap; rh_bose_add_taps;
    rh_bose_add_rows; rh_bose_empty; rh_bose_label; rh_bose_x; rh_bose_row; rh_bose_i; rh_bose_loc;
    rh_bose_tap; rh_bose_l] THEN AP_TERM_TAC THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; TR_BASIC_IN_IXSUM; NOT_IN_EMPTY] THEN
  ASM_SMT_TAC[RESTRICTION; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE; TR_BASIC_IN_IXSIGMA;
    TR_BASIC_IXPAIR; RH_ACTIVATION_MASK_PRICE_CHANGE_COMAP_TAP_SIG; RH_SIGNAL_COMAP_RENAME;
      RH_SIGNAL_COMAP_C; o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* Normalized pressure: unfolding, relabelling, change of ring.              *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_MASK_PRICE_CHANGE_ONE_NF = prove
 (`!(k:B ring) (TT:(A)rh_bose).
        ring_1 (rh_bose_weights k TT) =
        RESTRICTION (rh_bose_l TT) (\l. poly_1 k)`,
  REWRITE_TAC[rh_bose_weights; RH_BOSE_WEIGHT_RING]);;

let RH_ACTIVATION_MASK_PRICE_CHANGE_WR_ONE = prove
 (`!(k:B ring) (Ls:idx->bool) (f:idx->idx).
        rh_bose_weight_rename k Ls f (RESTRICTION Ls (\l. poly_1 k)) =
        RESTRICTION Ls (\l. poly_1 k)`,
  SIMP_TAC[rh_bose_weight_rename; RESTRICTION_EXTENSION; RESTRICTION; poly_1; RH_MV_RENAME_CONST;
    RING_1]);;

let RH_ACTIVATION_MASK_PRICE_CHANGE_L_MASKS = prove
 (`!(r:A ring) (TT:(A)rh_bose) As M z.
        rh_bose_l (rh_bose_masks r TT As M z) = rh_bose_l TT`,
  REWRITE_TAC[rh_bose_masks; rh_bose_add_taps; rh_bose_add_rows; rh_bose_l;
              rh_bose_label]);;

let RH_ACTIVATION_MASK_PRICE_CHANGE_X_MASKS = prove
 (`!(r:A ring) (TT:(A)rh_bose) As M z.
        rh_bose_x (rh_bose_masks r TT As M z) =
        ixsum (rh_bose_x TT) (ixsigma As (\i. rh_mask_y (M i)))`,
  REWRITE_TAC[rh_bose_masks; rh_bose_add_taps; rh_bose_add_rows; rh_bose_x]);;

let RH_PRICING_MASK_PRICE_EQ = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    t (V:(real^2)view) (As:idx->bool) (M:idx->rh_mask) (x:idx->idx->A).
        FINITE As
        ==> rh_pricing_mask_price r k pr t V As M x =
            lib_ereal_to_real
              (lib_ereal_sub
                 (rh_bose_press k (rh_view_mask_bose r V As M x) pr t
                    (ring_1 (rh_bose_weights k (rh_view_mask_bose r V As M x))))
                 (lib_ereal (sum As (\i. rh_mask_dummy (M i) t))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_pricing_mask_price; rh_view_mask_bose; rh_bose_norm_press;
    RH_ACTIVATION_MASK_PRICE_CHANGE_ONE_NF; RH_ACTIVATION_MASK_PRICE_CHANGE_WR_ONE;
    RH_ACTIVATION_MASK_PRICE_CHANGE_L_MASKS]);;

let RH_ACTIVATION_MASK_PRICE_CHANGE_BOSE = prove
 (`!(r:A ring) (V:(real^2)view) (As:idx->bool) (M:idx->rh_mask)
    (x:idx->idx->A).
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r)
        ==> rh_bose r (rh_view_mask_bose r V As M x) /\
            rh_bose_l (rh_view_mask_bose r V As M x) = rh_view_carrier V /\
            FINITE (rh_bose_x (rh_view_mask_bose r V As M x))`,
  ASM_SMT_TAC[rh_view_mask_bose; RH_ACTIVATION_MASK_PRICE_CHANGE_L_MASKS;
    RH_ACTIVATION_MASK_PRICE_CHANGE_X_MASKS; RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY; RH_BOSE_MASKS;
    RH_ACTIVATION_MASK_PRICE_DEFS_SIGNAL_C_IN; TR_BASIC_FINITE_IXSUM; FINITE_EMPTY;
    TR_BASIC_FINITE_IXSIGMA; rh_mask_valid]);;

let RH_PRICING_MASK_PRICE_COMAP = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    t (V:(real^2)view) (As:idx->bool) (M:idx->rh_mask) (x:idx->idx->A)
    (Ms:idx->bool) (e:idx->idx).
        rh_pricing r k pr /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ FINITE Ms /\
        BIJ e Ms (rh_view_carrier V) /\
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r)
        ==> rh_pricing_mask_price r k pr t (rh_view_comap Ms V e) As M
              (\i l. x i (e l)) =
            rh_pricing_mask_price r k pr t V As M x`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_PRICING_MASK_PRICE_EQ] THEN
  SUBGOAL_THEN `!l. l IN Ms ==> (e:idx->idx) l IN rh_view_carrier (V:(real^2)view)`
  ASSUME_TAC THENL [ASM_SMT_TAC[BIJ; INJ]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RH_VIEW_COMAP_MASK_BOSE] THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_MASK_PRICE_CHANGE_BOSE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `TT = rh_view_mask_bose (r:A ring) V As M x` THEN STRIP_TAC THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `rh_bose_law_at (r:A ring) (k:B ring) pr t` MP_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_LAW]; ALL_TAC] THEN
  REWRITE_TAC[rh_bose_law_at] THEN
  DISCH_THEN(MP_TAC o SPECL [`TT:(A)rh_bose`; `Ms:idx->bool`; `e:idx->idx`;
                             `ring_1 (rh_bose_weights (k:B ring) (TT:(A)rh_bose))`] o
             CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `rh_bose_l (rh_bose_comap (TT:(A)rh_bose) Ms e) = Ms`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_bose_comap; rh_bose_l; rh_bose_label; RH_VIEW_REL_COMAP] THEN
    REWRITE_TAC[GSYM rh_bose_l] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_ACTIVATION_MASK_PRICE_CHANGE_ONE_NF; rh_bose_weight_comap; RESTRICTION_EXTENSION;
    RESTRICTION]);;

let RH_PRICING_MASK_PRICE_MAP = prove
 (`!(r:A ring) (s:C ring) (k:B ring)
    (pr:(B->real)#(plane_price_b#(C->B)))
    t (V:(real^2)view) (As:idx->bool) (M:idx->rh_mask) (x:idx->idx->A)
    (phi:A->C).
        ring_homomorphism (r,s) phi /\ rh_pricing s k pr /\
        FINITE (rh_view_carrier V) /\
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r)
        ==> rh_pricing_mask_price s k pr t V As M (\i l. phi (x i l)) =
            rh_pricing_mask_price r k (rh_pricing_comp pr phi) t V As M x`,
  ASM_SMT_TAC[RH_PRICING_MASK_PRICE_EQ; RH_VIEW_MAP_MASK_BOSE; RH_BOSE_PRESS_MAP; rh_bose_weights;
    rh_bose_map; rh_bose_l; rh_bose_label; rh_bose_x]);;
