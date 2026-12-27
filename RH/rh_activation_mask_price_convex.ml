(* ========================================================================= *)
(* Convexity of the mask price. Scaling each mask by a positive factor:      *)
(* comparison with two scales whose convex combination gives the original    *)
(* masks (RH_PRICING_MASK_PRICE_LE_SCALE). Shifting each mask intercept by   *)
(* its own amount: the price is convex on the shifts keeping every profile   *)
(* negative at zero (RH_PRICING_MASK_PRICE_SHIFT). The raw pressure is       *)
(* convex, the dummies are affine.                                           *)
(*                                                                           *)
(* Encoding (RH/rh_activation_mask_price_basic.ml;                           *)
(* RH/rh_pressure_mask_affine.ml). Pricings, labels, masks and signals as    *)
(* in RH/rh_activation_mask_price_basic.ml. The mask m i scaled by b i is    *)
(* rh_mask_scale (m i) (b i) (0 < b i is a hypothesis on As), and shifted    *)
(* by c i it is rh_mask_shift (m i) (c i). The convexity on the set S of     *)
(* the shifts c with rh_pl_fun (rh_mask_profile (m i)) (vec 0) + c i < &0    *)
(* is stated explicitly for shifts c1 c2:idx->real (used on As) and weights  *)
(* u, v >= 0 with u + v = 1: the combination u c1 + v c2 (pointwise) is in   *)
(* S and the convexity inequality holds. The internal                        *)
(* RH_ACTIVATION_MASK_PRICE_CONVEX_PLACE_LE is stated for three mask         *)
(* families with the same index sets (rows, head and side facets) whose      *)
(* rows, tap locations and dummies combine; the equality of the placed       *)
(* system and the masked system is _PLACE_EQ with _MASKS_SHAPE.              *)
(* Other internal lemmas: _BOSE_ETA, _PLACE_SELF, _TAP_SIG_Y, _MASKS_ROW,    *)
(* _MASKS_LOC, _INTEGRAL_CMUL (the Bose integral is                          *)
(* homogeneous), _PRESS_CONVEX (the convexity of the pressure for systems    *)
(* that differ only in rows and tap locations), _VIEW_FACTS, _SHIFT_COMB,    *)
(* _SCALE_COMB, _SCALE_DUMMY, _SHIFT_DUMMY, _MUL_NEG, _BOUND.                *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_mask_price_defs.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_pressure_mask_affine.ml";;
needs "RH/rh_activation_mask_price_basic.ml";;
needs "RH/rh_pressure_bose_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: placing a Bose system, masked systems with the same      *)
(* index sets, scaling integrals, RH_ACTIVATION_MASK_PRICE_CONVEX_PLACE_LE.  *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_MASK_PRICE_CONVEX_BOSE_ETA = prove
 (`!TT:(A)rh_bose.
        RhBose (rh_bose_label TT) (rh_bose_x TT) (rh_bose_row TT)
               (rh_bose_i TT) (rh_bose_loc TT) (rh_bose_tap TT) = TT`,
  MATCH_MP_TAC rh_bose_INDUCT THEN
  REWRITE_TAC[rh_bose_label; rh_bose_x; rh_bose_row; rh_bose_i; rh_bose_loc;
              rh_bose_tap]);;

let RH_ACTIVATION_MASK_PRICE_CONVEX_PLACE_EQ = prove
 (`!(r:A ring) (TT:(A)rh_bose) UU.
        rh_bose r UU /\ rh_bose_label UU = rh_bose_label TT /\
        rh_bose_x UU = rh_bose_x TT /\ rh_bose_i UU = rh_bose_i TT /\
        rh_bose_tap UU = rh_bose_tap TT
        ==> rh_bose_place TT (rh_bose_row UU) (rh_bose_loc UU) = UU`,
  ASM_SMT_TAC[rh_bose_place; rh_bose; RH_ACTIVATION_MASK_PRICE_CONVEX_BOSE_ETA;
    RESTRICTION_FIXPOINT; IN]);;

let RH_ACTIVATION_MASK_PRICE_CONVEX_PLACE_SELF = prove
 (`!(r:A ring) (TT:(A)rh_bose) rw a.
        rh_bose r TT /\
        (!y. y IN rh_bose_x TT ==> rw y = rh_bose_row TT y) /\
        (!i. i IN rh_bose_i TT ==> a i = rh_bose_loc TT i)
        ==> rh_bose_place TT rw a = TT`,
  ASM_SMT_TAC[rh_bose_place; rh_bose; RH_ACTIVATION_MASK_PRICE_CONVEX_BOSE_ETA;
    RESTRICTION_UNIQUE]);;

let RH_ACTIVATION_MASK_PRICE_CONVEX_TAP_SIG_Y = prove
 (`!(r:A ring) Ls Xs M M' (j:idx->idx) (z:idx->(idx->num)->A).
        rh_mask_y M' = rh_mask_y M
        ==> rh_mask_tap_sig r Ls Xs M' j z = rh_mask_tap_sig r Ls Xs M j z`,
  ASM_SIMP_TAC[rh_mask_tap_sig; rh_mask_share]);;

let RH_ACTIVATION_MASK_PRICE_CONVEX_MASKS_SHAPE = prove
 (`!(r:A ring) (TT:(A)rh_bose) As (M:idx->rh_mask) M' z.
        (!i. i IN As ==> rh_mask_y (M' i) = rh_mask_y (M i) /\
                         rh_mask_i (M' i) = rh_mask_i (M i) /\
                         rh_mask_j (M' i) = rh_mask_j (M i))
        ==> rh_bose_label (rh_bose_masks r TT As M' z) =
            rh_bose_label (rh_bose_masks r TT As M z) /\
            rh_bose_x (rh_bose_masks r TT As M' z) =
            rh_bose_x (rh_bose_masks r TT As M z) /\
            rh_bose_i (rh_bose_masks r TT As M' z) =
            rh_bose_i (rh_bose_masks r TT As M z) /\
            rh_bose_tap (rh_bose_masks r TT As M' z) =
            rh_bose_tap (rh_bose_masks r TT As M z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ixsigma As (\i. rh_mask_y ((M':idx->rh_mask) i)) =
    ixsigma As (\i. rh_mask_y ((M:idx->rh_mask) i)) /\
    ixsigma As (\i. rh_mask_tap ((M':idx->rh_mask) i)) =
    ixsigma As (\i. rh_mask_tap ((M:idx->rh_mask) i))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; TR_BASIC_IN_IXSIGMA; rh_mask_tap] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_bose_masks; rh_bose_add_taps; rh_bose_add_rows;
    rh_bose_label; rh_bose_x; rh_bose_i; rh_bose_tap; RESTRICTION_EXTENSION;
    RH_BOSE_FORALL_IXSUM; RH_MASK_FORALL_IXSIGMA; TR_BASIC_IXCASE;
    TR_BASIC_IXPAIR] THEN
  REPEAT STRIP_TAC THEN AP_THM_TAC THEN
  ASM_SMT_TAC[RH_ACTIVATION_MASK_PRICE_CONVEX_TAP_SIG_Y]);;

let RH_ACTIVATION_MASK_PRICE_CONVEX_MASKS_ROW = prove
 (`!(r:A ring) (TT:(A)rh_bose) As (M:idx->rh_mask) z i y.
        i IN As /\ y IN rh_mask_y (M i)
        ==> rh_bose_row (rh_bose_masks r TT As M z) (ixinr (ixpair i y)) =
            rh_mask_row (M i) y`,
  ASM_SIMP_TAC[rh_bose_masks; rh_bose_add_taps; rh_bose_add_rows; rh_bose_row;
    RESTRICTION; TR_BASIC_IXCASE; TR_BASIC_IXPAIR; TR_BASIC_IXINL_IN_IXSUM;
    TR_BASIC_IXPAIR_IN_IXSIGMA]);;

let RH_ACTIVATION_MASK_PRICE_CONVEX_MASKS_LOC = prove
 (`!(r:A ring) (TT:(A)rh_bose) As (M:idx->rh_mask) z i q.
        i IN As /\ q IN rh_mask_tap (M i)
        ==> rh_bose_loc (rh_bose_masks r TT As M z) (ixinr (ixpair i q)) =
            rh_mask_tap_loc (M i) q`,
  ASM_SIMP_TAC[rh_bose_masks; rh_bose_add_taps; rh_bose_loc;
    RESTRICTION; TR_BASIC_IXCASE; TR_BASIC_IXPAIR;
    TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXPAIR_IN_IXSIGMA]);;

let RH_ACTIVATION_MASK_PRICE_CONVEX_INTEGRAL_CMUL = prove
 (`!t c (f:real^2->real).
        ~(c = &0)
        ==> rh_bose_integral t (\p. c * f p) = c * rh_bose_integral t f`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `rh_bose_integrable t (f:real^2->real)` THENL
   [ASM_SIMP_TAC[rh_bose_integral; RH_BOSE_INSERTION_EXT_INTEGRABLE_CMUL] THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_RZERO] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[rh_bose_integrable]) THEN
    SUBGOAL_THEN `(\p:real^2. lift(rh_bose_measure_density t p * c * f p)) =
                  (\p. c % lift(rh_bose_measure_density t p * f p))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[LIFT_CMUL];
      ASM_SIMP_TAC[INTEGRAL_CMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE;
                   DROP_CMUL]];
    SUBGOAL_THEN `~rh_bose_integrable t (\p:real^2. c * f p)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`t:real`; `inv c:real`; `\p:real^2. c * f p`]
        RH_BOSE_INSERTION_EXT_INTEGRABLE_CMUL) THEN
      ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; ETA_AX];
      ASM_REWRITE_TAC[rh_bose_integral; REAL_MUL_RZERO]]]);;

let RH_ACTIVATION_MASK_PRICE_CONVEX_PRESS_CONVEX = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (t:real) (W:(A)rh_bose) W1 W2 u v w.
        rh_bose_law_at r k pr t /\
        rh_bose r W /\ rh_bose r W1 /\ rh_bose r W2 /\
        FINITE (rh_bose_l W) /\ FINITE (rh_bose_x W) /\
        rh_bose_label W1 = rh_bose_label W /\ rh_bose_x W1 = rh_bose_x W /\
        rh_bose_i W1 = rh_bose_i W /\ rh_bose_tap W1 = rh_bose_tap W /\
        rh_bose_label W2 = rh_bose_label W /\ rh_bose_x W2 = rh_bose_x W /\
        rh_bose_i W2 = rh_bose_i W /\ rh_bose_tap W2 = rh_bose_tap W /\
        &0 <= u /\ &0 <= v /\ u + v = &1 /\
        (!y. y IN rh_bose_x W
             ==> u % rh_bose_row W1 y + v % rh_bose_row W2 y =
                 rh_bose_row W y) /\
        (!q. q IN rh_bose_i W
             ==> u % rh_bose_loc W1 q + v % rh_bose_loc W2 q =
                 rh_bose_loc W q) /\
        w IN ring_carrier (rh_bose_weights k W)
        ==> lib_ereal_le (rh_bose_press k W pr t w)
              (lib_ereal_add (lib_ereal_cmul u (rh_bose_press k W1 pr t w))
                             (lib_ereal_cmul v (rh_bose_press k W2 pr t w)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_bose_place (W:(A)rh_bose) (rh_bose_row W1) (rh_bose_loc W1) = W1 /\
    rh_bose_place W (rh_bose_row W2) (rh_bose_loc W2) = W2 /\
    rh_bose_place W (\y. u % rh_bose_row W1 y + v % rh_bose_row W2 y)
                    (\q. u % rh_bose_loc W1 q + v % rh_bose_loc W2 q) = W`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_MASK_PRICE_CONVEX_PLACE_EQ;
                RH_ACTIVATION_MASK_PRICE_CONVEX_PLACE_SELF];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_BOSE_LAW_AT_CONVEX_FIELD) THEN
  DISCH_THEN(MP_TAC o SPECL [`W:(A)rh_bose`; `rh_bose_row (W1:(A)rh_bose)`;
     `rh_bose_row (W2:(A)rh_bose)`; `rh_bose_loc (W1:(A)rh_bose)`;
     `rh_bose_loc (W2:(A)rh_bose)`; `u:real`; `v:real`;
     `w:idx->(idx->num)->B`]) THEN
  ASM_REWRITE_TAC[]);;

let RH_ACTIVATION_MASK_PRICE_CONVEX_VIEW_FACTS = prove
 (`!(r:A ring) (V:(real^2)view) As (M:idx->rh_mask) (x:idx->idx->A).
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r)
        ==> rh_bose r (rh_view_mask_bose r V As M x) /\
            rh_bose_l (rh_view_mask_bose r V As M x) = rh_view_carrier V /\
            FINITE (rh_bose_x (rh_view_mask_bose r V As M x)) /\
            rh_bose_x (rh_view_mask_bose r V As M x) =
            ixsum {} (ixsigma As (\i. rh_mask_y (M i))) /\
            rh_bose_i (rh_view_mask_bose r V As M x) =
            ixsum {} (ixsigma As (\i. rh_mask_tap (M i)))`,
  ASM_SMT_TAC[RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY; rh_view_mask_bose;
    RH_BOSE_REINDEX_MASKS_PROJ; RH_BOSE_MASKS; RH_BOSE_SIGNAL_C_IN;
    TR_BASIC_FINITE_IXSUM; FINITE_EMPTY; TR_BASIC_FINITE_IXSIGMA; rh_mask_valid;
    rh_bose_masks; rh_bose_add_taps; rh_bose_add_rows; rh_bose_i;
      rh_bose_empty]);;

let RH_ACTIVATION_MASK_PRICE_CONVEX_SHIFT_COMB = prove
 (`!(a:real^(2,1)finite_sum) c1 c2 u v.
        u + v = &1
        ==> u % (a + rh_pair_mk (vec 0) c1) + v % (a + rh_pair_mk (vec 0) c2) =
            a + rh_pair_mk (vec 0) (u * c1 + v * c2)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VECTOR_ARITH
   `u % (a + p) + v % (a + q):real^N = (u % a + v % a) + (u % p + v % q)`] THEN
  ASM_SMT_TAC[VECTOR_ADD_RDISTRIB; VECTOR_MUL_LID; rh_pair_mk; PASTECART_CMUL;
    PASTECART_ADD; LIFT_CMUL; LIFT_ADD]);;

let RH_ACTIVATION_MASK_PRICE_CONVEX_SCALE_COMB = prove
 (`!(a:real^(2,1)finite_sum) b c u v.
        u * b + v * c = &1 ==> u % (b % a) + v % (c % a) = a`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[VECTOR_MUL_ASSOC; GSYM VECTOR_ADD_RDISTRIB; VECTOR_MUL_LID]);;

let RH_ACTIVATION_MASK_PRICE_CONVEX_SCALE_DUMMY = prove
 (`!(M:rh_mask) r t.
        rh_mask_valid M /\ &0 < r
        ==> rh_mask_dummy (rh_mask_scale M r) t = r * rh_mask_dummy M t`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_mask_dummy; RH_MASK_SCALE_DUMMY_PROFILE] THEN
  SUBGOAL_THEN `rh_pl_fun (rh_pl_smul r (rh_mask_dummy_profile M)) =
                (\p. r * rh_pl_fun (rh_mask_dummy_profile M) p)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; RH_PL_SMUL_APPLY];
    ASM_SMT_TAC[RH_ACTIVATION_MASK_PRICE_CONVEX_INTEGRAL_CMUL]]);;

let RH_ACTIVATION_MASK_PRICE_CONVEX_SHIFT_DUMMY = prove
 (`!(M:rh_mask) c t.
        rh_mask_valid M
        ==> rh_mask_dummy (rh_mask_shift M c) t = rh_mask_dummy M t`,
  SIMP_TAC[rh_mask_dummy; RH_MASK_SHIFT_DUMMY_PROFILE]);;

let RH_ACTIVATION_MASK_PRICE_CONVEX_MUL_NEG = prove
 (`!r p. &0 < r /\ p < &0 ==> r * p < &0`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < r * --p ==> r * p < &0`) THEN
  MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC);;

let RH_ACTIVATION_MASK_PRICE_CONVEX_BOUND = prove
 (`!p c1 c2 u v.
        p + c1 < &0 /\ p + c2 < &0 /\ &0 <= u /\ &0 <= v /\ u + v = &1
        ==> p + (u * c1 + v * c2) < &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p + (u * c1 + v * c2) = u * (p + c1) + v * (p + c2)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `u + v = &1` THEN CONV_TAC REAL_RING;
    MATCH_MP_TAC REAL_CONVEX_BOUND_LT THEN ASM_REWRITE_TAC[]]);;

let RH_ACTIVATION_MASK_PRICE_CONVEX_PLACE_LE = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (t:real) (V:(real^2)view) (As:idx->bool) (m:idx->rh_mask)
    (m1:idx->rh_mask) (m2:idx->rh_mask) (x:idx->idx->A) (u:real) (v:real).
        rh_pricing r k pr /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE As /\
        (!i. i IN As ==> rh_mask_valid (m i) /\ rh_mask_valid (m1 i) /\
                         rh_mask_valid (m2 i)) /\
        (!i. i IN As ==> rh_pl_fun (rh_mask_profile (m i)) (vec 0) < &0 /\
                         rh_pl_fun (rh_mask_profile (m1 i)) (vec 0) < &0 /\
                         rh_pl_fun (rh_mask_profile (m2 i)) (vec 0) < &0) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r) /\
        &0 <= u /\ &0 <= v /\ u + v = &1 /\
        (!i. i IN As
             ==> rh_mask_y (m1 i) = rh_mask_y (m i) /\
                 rh_mask_i (m1 i) = rh_mask_i (m i) /\
                 rh_mask_j (m1 i) = rh_mask_j (m i) /\
                 rh_mask_y (m2 i) = rh_mask_y (m i) /\
                 rh_mask_i (m2 i) = rh_mask_i (m i) /\
                 rh_mask_j (m2 i) = rh_mask_j (m i)) /\
        (!i y. i IN As /\ y IN rh_mask_y (m i)
               ==> u % rh_mask_row (m1 i) y + v % rh_mask_row (m2 i) y =
                   rh_mask_row (m i) y) /\
        (!i q. i IN As /\ q IN rh_mask_tap (m i)
               ==> u % rh_mask_tap_loc (m1 i) q + v % rh_mask_tap_loc (m2 i) q =
                   rh_mask_tap_loc (m i) q) /\
        (!i. i IN As
             ==> rh_mask_dummy (m i) t =
                 u * rh_mask_dummy (m1 i) t + v * rh_mask_dummy (m2 i) t)
        ==> rh_pricing_mask_price r k pr t V As m x <=
            u * rh_pricing_mask_price r k pr t V As m1 x +
            v * rh_pricing_mask_price r k pr t V As m2 x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun m -> MP_TAC(SPEC m (GEN `M:idx->rh_mask`
      (SPEC_ALL RH_PRICING_PRESS_MASK_BOSE))))
   [`m:idx->rh_mask`; `m1:idx->rh_mask`; `m2:idx->rh_mask`] THEN
  MAP_EVERY (fun m' -> MP_TAC(ISPECL
    [`r:A ring`; `rh_bose_empty V:(A)rh_bose`; `As:idx->bool`;
     `m:idx->rh_mask`; m';
     `(\i. rh_signal_c (r:A ring) (rh_view_carrier (V:(real^2)view))
             ((x:idx->idx->A) i)):idx->idx->(idx->num)->A`]
    RH_ACTIVATION_MASK_PRICE_CONVEX_MASKS_SHAPE))
   [`m1:idx->rh_mask`; `m2:idx->rh_mask`] THEN
  ASM_SIMP_TAC[GSYM rh_view_mask_bose] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_bose_weights (k:B ring) (rh_view_mask_bose (r:A ring) V As m1 x) =
    rh_bose_weights k (rh_view_mask_bose r V As m x) /\
    rh_bose_weights k (rh_view_mask_bose r V As m2 x) =
    rh_bose_weights k (rh_view_mask_bose r V As m x)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[rh_bose_weights; rh_bose_l]; ALL_TAC] THEN
  MAP_EVERY (fun m -> MP_TAC(SPEC m (GEN `M:idx->rh_mask`
      (SPEC_ALL RH_ACTIVATION_MASK_PRICE_CONVEX_VIEW_FACTS))))
   [`m:idx->rh_mask`; `m1:idx->rh_mask`; `m2:idx->rh_mask`] THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`; `t:real`;
     `rh_view_mask_bose (r:A ring) V As m x`;
     `rh_view_mask_bose (r:A ring) V As m1 x`;
     `rh_view_mask_bose (r:A ring) V As m2 x`; `u:real`; `v:real`;
     `ring_1 (rh_bose_weights (k:B ring)
                (rh_view_mask_bose (r:A ring) V As m x))`]
     RH_ACTIVATION_MASK_PRICE_CONVEX_PRESS_CONVEX) THEN
  ASM_SIMP_TAC[RING_1; RH_BOSE_LAW] THEN ANTS_TAC THENL
  [REWRITE_TAC[RH_BOSE_FORALL_IXSUM; NOT_IN_EMPTY; RH_MASK_FORALL_IXSIGMA] THEN
  ASM_SMT_TAC[rh_view_mask_bose; RH_ACTIVATION_MASK_PRICE_CONVEX_MASKS_ROW;
    rh_mask_tap; RH_ACTIVATION_MASK_PRICE_CONVEX_MASKS_LOC];
   ALL_TAC] THEN
  ASM_SIMP_TAC[lib_ereal_cmul; lib_ereal_add; lib_ereal_le; SUM_ADD;
    SUM_LMUL] THEN
  MATCH_ACCEPT_TAC(REAL_ARITH
    `!p p1 p2 s1 s2 u v:real.
        p + u * s1 + v * s2 <= u * (p1 + s1) + v * (p2 + s2)
        ==> p <= u * p1 + v * p2`));;

let RH_PRICING_MASK_PRICE_LE_SCALE = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (t:real) (V:(real^2)view) (As:idx->bool) (m:idx->rh_mask)
    (x:idx->idx->A) (u:real) (v:real) (b:idx->real) (c:idx->real).
        rh_pricing r k pr /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (m i)) /\
        (!i. i IN As ==> rh_pl_fun (rh_mask_profile (m i)) (vec 0) < &0) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r) /\
        &0 <= u /\ &0 <= v /\ u + v = &1 /\
        (!i. i IN As ==> &0 < b i) /\ (!i. i IN As ==> &0 < c i) /\
        (!i. i IN As ==> u * b i + v * c i = &1)
        ==> rh_pricing_mask_price r k pr t V As m x <=
            u * rh_pricing_mask_price r k pr t V As
                  (\i. rh_mask_scale (m i) (b i)) x +
            v * rh_pricing_mask_price r k pr t V As
                  (\i. rh_mask_scale (m i) (c i)) x`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_ACTIVATION_MASK_PRICE_CONVEX_PLACE_LE THEN
  REWRITE_TAC[rh_mask_scale; rh_mask_y; rh_mask_i; rh_mask_j] THEN
  REWRITE_TAC[GSYM rh_mask_scale] THEN
  ASM_SIMP_TAC[RH_MASK_SCALE_VALID; RH_MASK_SCALE_PROFILE_APPLY;
               RH_ACTIVATION_MASK_PRICE_CONVEX_MUL_NEG; RH_MASK_SCALE_ROW;
               RH_MASK_SCALE_TAP_LOC; RH_ACTIVATION_MASK_PRICE_CONVEX_SCALE_COMB;
               RH_ACTIVATION_MASK_PRICE_CONVEX_SCALE_DUMMY] THEN
  ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_ADD_RDISTRIB; REAL_MUL_LID]);;

let RH_PRICING_MASK_PRICE_SHIFT = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (t:real) (V:(real^2)view) (As:idx->bool) (m:idx->rh_mask)
    (x:idx->idx->A) (c1:idx->real) (c2:idx->real) (u:real) (v:real).
        rh_pricing r k pr /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (m i)) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r) /\
        (!i. i IN As
             ==> rh_pl_fun (rh_mask_profile (m i)) (vec 0) + c1 i < &0) /\
        (!i. i IN As
             ==> rh_pl_fun (rh_mask_profile (m i)) (vec 0) + c2 i < &0) /\
        &0 <= u /\ &0 <= v /\ u + v = &1
        ==> (!i. i IN As
                 ==> rh_pl_fun (rh_mask_profile (m i)) (vec 0) +
                     (u * c1 i + v * c2 i) < &0) /\
            rh_pricing_mask_price r k pr t V As
              (\i. rh_mask_shift (m i) (u * c1 i + v * c2 i)) x <=
            u * rh_pricing_mask_price r k pr t V As
                  (\i. rh_mask_shift (m i) (c1 i)) x +
            v * rh_pricing_mask_price r k pr t V As
                  (\i. rh_mask_shift (m i) (c2 i)) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_MASK_PRICE_CONVEX_BOUND];
    DISCH_TAC] THEN
  MATCH_MP_TAC RH_ACTIVATION_MASK_PRICE_CONVEX_PLACE_LE THEN
  REWRITE_TAC[rh_mask_shift; rh_mask_y; rh_mask_i; rh_mask_j] THEN
  REWRITE_TAC[GSYM rh_mask_shift] THEN
  ASM_SIMP_TAC[RH_MASK_SHIFT_VALID; RH_MASK_SHIFT_PROFILE_APPLY;
               RH_MASK_SHIFT_ROW; RH_MASK_SHIFT_TAP_LOC;
               RH_ACTIVATION_MASK_PRICE_CONVEX_SHIFT_COMB;
               RH_ACTIVATION_MASK_PRICE_CONVEX_SHIFT_DUMMY] THEN
  ASM_SMT_TAC[REAL_ADD_RDISTRIB; REAL_MUL_LID]);;
