(* ========================================================================= *)
(* The calculus of the supply predicate beal_sm_feeds (zero, negatives,      *)
(* differences, finite sums, typing and floor: BEAL_SM_FEEDS_ZERO, _NEG,     *)
(* _SUB, _SUM, _TYPED, _FLOOR) and the supply of a packet output from the    *)
(* markers on both leaves (BEAL_PACKET_FEEDS_OUT). The file has no           *)
(* definition.                                                               *)
(*                                                                           *)
(* Encoding (Beal/beal_jet_bounds_jet_laws.ml has the details).              *)
(* - k:K ring is the number field, Z:beal_sm the scaled model with           *)
(*   beal_sm_scaled_model k v kappa Z (it gives beal_pc_series               *)
(*   (beal_sm_series Z) and number_field k, which the laws of                *)
(*   Beal/beal_sector_tap_basic.ml need), W a world of its series; a value   *)
(*   is x:beal_sm_iota->beal_pc_samples->K, and 0, -x, x - y, the finite     *)
(*   sums are pointwise in the ring operations of k: \z w. ring_0 k,         *)
(*   \z w. ring_neg k (x z w), \z w. ring_sub k (x z w) (y z w),             *)
(*   \z w. ring_sum k d (\i. xs i z w).                                      *)
(* - beal_sm_feeds is normalized (it implies the world, the slot and the     *)
(*   integrality of the value: BEAL_SM_FEEDS_WORLD, _SLOT, _VAL). So a       *)
(*   statement with a hypothesis beal_sm_feeds has none of the three;        *)
(*   BEAL_SM_FEEDS_ZERO and the sums over a possibly empty set, which        *)
(*   conclude beal_sm_feeds of a value that is not built from supplied ones, *)
(*   have the world and the slot as hypotheses.                              *)
(* - BEAL_SM_FEEDS_SUM: the sum of the values is the pointwise sum; the      *)
(*   index set d is a finite set of any type X.                              *)
(* - BEAL_SM_FEEDS_NEG and BEAL_SM_FEEDS_SUB need no hypothesis beyond       *)
(*   beal_sm_feeds (they are consequences of the rules BEAL_SM_FEEDS_SMUL    *)
(*   and BEAL_SM_FEEDS_ADD); BEAL_SM_FEEDS_ZERO, _TYPED, _FLOOR have the     *)
(*   scaled model, because their proofs use the calculus of                  *)
(*   beal_pc_world_has_tap_mod and of beal_pc_world_typed, beal_pc_world_at. *)
(* - BEAL_PACKET_FEEDS_OUT: the packet is P with beal_packet k q A P over    *)
(*   the index set A:idx->bool; x is a value in the set                      *)
(*   beal_packet_assign A P of assignment codes (beal_pc_val); the batch     *)
(*   coordinates n, j are numbers below q; the side of the angle is          *)
(*   beal_angle_side (beal_packet_angle P) b with b:bool; the signals and    *)
(*   the output are beal_packet_sig A P a b j (x z w),                       *)
(*   beal_packet_out k q A P a n (x z w). FINITE A is a hypothesis (the      *)
(*   codes of the assignments exist for a finite index set only); the world  *)
(*   of W is not a hypothesis: the realization at the coordinate n gives it. *)
(* Inputs: Beal/beal_jet_bounds_jet_laws.ml (beal_sm_feeds, its rules and    *)
(* its normalization; through it Beal/beal_packet.ml and                     *)
(* Beal/beal_scaled_model_profile_realization.ml),                           *)
(* Beal/beal_sector_tap_basic.ml (the calculus of                            *)
(* beal_pc_world_has_tap_mod).                                               *)
(* The proofs. BEAL_SM_FEEDS_TYPED, _FLOOR: rule induction with              *)
(* BEAL_PC_WORLD_TYPED_MUL, _TYPED_MAP,                                      *)
(* _TYPED_MONO and BEAL_PC_WORLD_AT_MUL, _AT_MAP, the rule                   *)
(* BEAL_SM_FEEDS_MUL through sigma (inverse sigma y) = y for sigma in the    *)
(* Galois group; BEAL_PACKET_FEEDS_OUT: the rule BEAL_SM_FEEDS_MUL for the   *)
(* signals, bilinearity, the sums of the gate. Three lemmas:                 *)
(* BEAL_JB_MARKER_READINGS_SUM (beal_sm_feeds of a finite sum taken in the   *)
(* ring of integers), BEAL_JB_MARKER_READINGS_SUM_MUL_SUM (a product of two  *)
(* finite linear combinations in a ring), BEAL_JB_MARKER_READINGS_BILINEAR   *)
(* (beal_sm_feeds of a product of two integral linear combinations).         *)
(* Arithmetic priority: real. Natural-number binders (q, n, j) annotated.    *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 13 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_jet_laws.ml";;
needs "Beal/beal_sector_tap_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The calculus of beal_sm_feeds.                                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_SM_FEEDS_ZERO = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c s t.
        beal_sm_scaled_model k v kappa Z /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_packet_slot k s
        ==> beal_sm_feeds k Z W c s t (\z w. ring_0 k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_SM_FEEDS_EXACT THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_ZERO; BEAL_SM_SERIES;
    BEAL_SM_NUMBER_FIELD; NUMBER_FIELD_IMP_FIELD]);;

let BEAL_SM_FEEDS_NEG = prove
 (`!(k:K ring) (Z:beal_sm) W c s t x.
        beal_sm_feeds k Z W c s t x
        ==> beal_sm_feeds k Z W c s t (\z w. ring_neg k (x z w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z w. ring_neg k (x z w)):
    beal_sm_iota->beal_sm_samples->K =
    (\z w. ring_mul k (ring_neg k (ring_1 k)) (x z w))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_FEEDS_VAL; RING_MUL_LNEG; RING_MUL_LID;
     RING_1; RING_OF_INTEGERS];
    ASM_SMT_TAC[BEAL_SM_FEEDS_SMUL; RING_NEG; RING_1; RING_OF_INTEGERS]]);;

let BEAL_SM_FEEDS_SUB = prove
 (`!(k:K ring) (Z:beal_sm) W c s t x y.
        beal_sm_feeds k Z W c s t x /\ beal_sm_feeds k Z W c s t y
        ==> beal_sm_feeds k Z W c s t (\z w. ring_sub k (x z w) (y z w))`,
  ASM_SIMP_TAC[ring_sub; BEAL_SM_FEEDS_ADD; BEAL_SM_FEEDS_NEG]);;

(* d is a finite set of any type; for d = {} the sum is zero and the world   *)
(* and the slot are needed                                                   *)
let BEAL_SM_FEEDS_SUM = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c s t (d:X->bool) xs.
        beal_sm_scaled_model k v kappa Z /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_packet_slot k s /\
        FINITE d /\
        (!i. i IN d ==> beal_sm_feeds k Z W c s t (xs i))
        ==> beal_sm_feeds k Z W c s t (\z w. ring_sum k d (\i. xs i z w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`d:X->bool`,`d:X->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_CLAUSES; BEAL_SM_FEEDS_ZERO];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:X`; `d:X->bool`] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z w. (xs:X->beal_sm_iota->beal_sm_samples->K) i z w IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_FEEDS_VAL; RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; BEAL_SM_FEEDS_ADD; ETA_AX]);;

let BEAL_SM_FEEDS_TYPED = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c s t x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_feeds k Z W c s t x
        ==> beal_pc_world_typed (beal_sm_series Z) W (beal_cut_i c) x`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  ASM_CASES_TAC
   `beal_pc_world (beal_sm_series (Z:beal_sm)) (W:beal_sm_world)` THENL
   [ALL_TAC; ASM_MESON_TAC[BEAL_SM_FEEDS_WORLD]] THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t))
   [`x:beal_sm_iota->beal_sm_samples->K`; `t:real`;
    `s:beal_packet_slot`; `c:beal_cut`] THEN
  MATCH_MP_TAC BEAL_SM_FEEDS_INDUCT THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_TYPED];
    ASM_SIMP_TAC[BEAL_PC_WORLD_TYPED_MUL];
    ASM_SIMP_TAC[BEAL_PC_WORLD_TYPED_MAP];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o
    REWRITE_RULE[beal_packet_slot]) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o MATCH_MP PERMUTES_INVERSES) THEN
  SUBGOAL_THEN
   `!(u:beal_sm_iota->beal_sm_samples->K) sj.
        beal_sm_realizes_profile k Z W (beal_cut_full sj)
          (beal_band_up (beal_angle_leaf a (beal_packet_slot_band s)) (&0) h)
          (\z w. inverse (beal_packet_slot_sigma s) (u z w)) /\
        beal_cone_sector_le sj (beal_angle_all a)
        ==> beal_pc_world_typed (beal_sm_series Z) W (beal_angle_all a) u`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
     (MP_TAC o MATCH_MP BEAL_SM_REALIZES_PROFILE_TYPED) ASSUME_TAC) THEN
    REWRITE_TAC[BEAL_CUT_FULL_I] THEN
    DISCH_THEN(MP_TAC o ISPEC
     `\(z:beal_sm_iota). (beal_packet_slot_sigma s):K->K` o
     MATCH_MP BEAL_PC_WORLD_TYPED_MAP) THEN
    ASM_SIMP_TAC[ETA_AX; BEAL_PC_WORLD_TYPED_MONO];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_ANGLE_CUT_I] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_TYPED_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THENL
   [EXISTS_TAC `beal_angle_left a`; EXISTS_TAC `beal_angle_right a`] THEN
  ASM_REWRITE_TAC[BEAL_ANGLE_LEFT_LE; BEAL_ANGLE_RIGHT_LE]);;

let BEAL_SM_FEEDS_FLOOR = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c s t x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_feeds k Z W c s t x
        ==> beal_pc_world_at (beal_sm_series Z) W (vec 0) x`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  ASM_CASES_TAC
   `beal_pc_world (beal_sm_series (Z:beal_sm)) (W:beal_sm_world)` THENL
   [ALL_TAC; ASM_MESON_TAC[BEAL_SM_FEEDS_WORLD]] THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t))
   [`x:beal_sm_iota->beal_sm_samples->K`; `t:real`;
    `s:beal_packet_slot`; `c:beal_cut`] THEN
  MATCH_MP_TAC BEAL_SM_FEEDS_INDUCT THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_FLOOR];
    ASM_SIMP_TAC[BEAL_PC_WORLD_AT_MUL];
    ASM_SIMP_TAC[BEAL_PC_WORLD_AT_MAP];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o
    REWRITE_RULE[beal_packet_slot]) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o MATCH_MP PERMUTES_INVERSES) THEN
  SUBGOAL_THEN
   `!(u:beal_sm_iota->beal_sm_samples->K) sj.
        beal_sm_realizes_profile k Z W (beal_cut_full sj)
          (beal_band_up (beal_angle_leaf a (beal_packet_slot_band s)) (&0) h)
          (\z w. inverse (beal_packet_slot_sigma s) (u z w))
        ==> beal_pc_world_at (beal_sm_series Z) W (vec 0) u`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP BEAL_SM_REALIZES_PROFILE_FLOOR) THEN
    MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
      `(vec 0):real^2`;
      `\(z:beal_sm_iota) (w:beal_sm_samples).
          inverse (beal_packet_slot_sigma s) ((u z w):K)`;
      `\(z:beal_sm_iota). (beal_packet_slot_sigma s):K->K`]
     BEAL_PC_WORLD_AT_MAP) THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_AT_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THENL
   [EXISTS_TAC `beal_angle_left a`; EXISTS_TAC `beal_angle_right a`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Packet output supplied from markers on both leaves.                       *)
(* ------------------------------------------------------------------------- *)

(* Three lemmas for BEAL_PACKET_FEEDS_OUT. beal_sm_feeds of a finite sum     *)
(* taken in the ring of integers (beal_packet_out and beal_packet_stage_mul  *)
(* sum there; the summands are integral by BEAL_SM_FEEDS_VAL)                *)
let BEAL_JB_MARKER_READINGS_SUM = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c s t (d:X->bool) xs.
        beal_sm_scaled_model k v kappa Z /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_packet_slot k s /\
        FINITE d /\
        (!i. i IN d ==> beal_sm_feeds k Z W c s t (xs i))
        ==> beal_sm_feeds k Z W c s t
              (\z w. ring_sum (ring_of_integers k) d (\i. xs i z w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z w. ring_sum (ring_of_integers k) d (\i. xs i z w)):
    beal_sm_iota->beal_sm_samples->K =
    (\z w. ring_sum k d (\i:X. xs i z w))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_SUM_RING_OF_INTEGERS; BEAL_SM_FEEDS_VAL];
    MATCH_MP_TAC BEAL_SM_FEEDS_SUM THEN ASM_MESON_TAC[]]);;

(* a product of two finite linear combinations in a ring is the double sum *)
let BEAL_JB_MARKER_READINGS_SUM_MUL_SUM = prove
 (`!(r:A ring) (d:X->bool) (e:Y->bool) a b f g.
        FINITE d /\ FINITE e /\
        (!i. i IN d ==> a i IN ring_carrier r /\ f i IN ring_carrier r) /\
        (!j. j IN e ==> b j IN ring_carrier r /\ g j IN ring_carrier r)
        ==> ring_mul r (ring_sum r d (\i. ring_mul r (a i) (f i)))
                       (ring_sum r e (\j. ring_mul r (b j) (g j))) =
            ring_sum r d
              (\i. ring_sum r e
                     (\j. ring_mul r (ring_mul r (a i) (b j))
                                     (ring_mul r (f i) (g j))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RING_SUM_RMUL; RING_SUM; RING_MUL] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:X` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM RING_SUM_LMUL; RING_MUL] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:Y` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul (r:A ring) (ring_mul r x y) (ring_mul r u v) =
    ring_mul r (ring_mul r x u) (ring_mul r y v)`) THEN
  ASM_SIMP_TAC[]);;

(* beal_sm_feeds is bilinear: the product of two integral linear             *)
(* combinations of values is supplied when all the products of the values    *)
(* are                                                                       *)
let BEAL_JB_MARKER_READINGS_BILINEAR = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c s t (d:X->bool) (e:Y->bool) a b f g.
        beal_sm_scaled_model k v kappa Z /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_packet_slot k s /\
        FINITE d /\ FINITE e /\
        (!i. i IN d ==> a i IN ring_carrier (ring_of_integers k)) /\
        (!j. j IN e ==> b j IN ring_carrier (ring_of_integers k)) /\
        (!i z w. i IN d ==> f i z w IN ring_carrier (ring_of_integers k)) /\
        (!j z w. j IN e ==> g j z w IN ring_carrier (ring_of_integers k)) /\
        (!i j. i IN d /\ j IN e
               ==> beal_sm_feeds k Z W c s t
                     (\z w. ring_mul k (f i z w) (g j z w)))
        ==> beal_sm_feeds k Z W c s t
              (\z w. ring_mul k
                       (ring_sum (ring_of_integers k) d
                          (\i. ring_mul k (a i) (f i z w)))
                       (ring_sum (ring_of_integers k) e
                          (\j. ring_mul k (b j) (g j z w))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z w. ring_mul k
             (ring_sum (ring_of_integers k) d
                (\i. ring_mul k (a i) (f i z w)))
             (ring_sum (ring_of_integers k) e
                (\j. ring_mul k (b j) (g j z w)))):
    beal_sm_iota->beal_sm_samples->K =
    (\z w. ring_sum (ring_of_integers k) d
             (\i:X. ring_sum (ring_of_integers k) e
                (\j:Y. ring_mul k (ring_mul k (a i) (b j))
                                  (ring_mul k (f i z w) (g j z w)))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN
    MAP_EVERY X_GEN_TAC [`z:beal_sm_iota`; `w:beal_sm_samples`] THEN
    MP_TAC(ISPECL
     [`ring_of_integers (k:K ring)`; `d:X->bool`; `e:Y->bool`;
      `a:X->K`; `b:Y->K`;
      `\i:X. (f:X->beal_sm_iota->beal_sm_samples->K) i z w`;
      `\j:Y. (g:Y->beal_sm_iota->beal_sm_samples->K) j z w`]
     BEAL_JB_MARKER_READINGS_SUM_MUL_SUM) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_JB_MARKER_READINGS_SUM THEN
  MAP_EVERY EXISTS_TAC [`v:K->bool`; `kappa:real`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:X` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_JB_MARKER_READINGS_SUM THEN
  MAP_EVERY EXISTS_TAC [`v:K->bool`; `kappa:real`] THEN
  ASM_SMT_TAC[BEAL_SM_FEEDS_SMUL; RING_MUL; RING_OF_INTEGERS]);;

let BEAL_PACKET_FEEDS_OUT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W s t (q:num) A P x a h (n:num).
        beal_sm_scaled_model k v kappa Z /\
        FINITE A /\
        beal_packet k q A P /\
        a IN A /\
        n < q /\
        beal_packet_slot k s /\
        beal_pc_val (\z. beal_packet_assign A P) x /\
        &4 * t <= h /\
        (!b (j:num).
            j < q
            ==> beal_sm_realizes_profile k Z W
                  (beal_cut_full (beal_angle_side (beal_packet_angle P) b))
                  (beal_band_up
                     (beal_angle_leaf (beal_packet_angle P)
                                      (beal_packet_slot_band s))
                     (&0) h)
                  (\z w. inverse (beal_packet_slot_sigma s)
                                 (beal_packet_sig A P a b j (x z w))))
        ==> beal_sm_feeds k Z W (beal_angle_cut (beal_packet_angle P)) s t
              (\z w. beal_packet_out k q A P a n (x z w))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "real" o check (is_forall o concl)) THEN
  SUBGOAL_THEN `beal_pc_world (beal_sm_series (Z:beal_sm)) (W:beal_sm_world)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_REALIZES_PROFILE_WORLD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z w. (x:beal_sm_value) z w IN beal_packet_assign A (P:beal_packet)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_pc_val]) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b j z w.
        j < q
        ==> beal_packet_sig A (P:beal_packet) a b j
              ((x:beal_sm_value) z w) IN
            ring_carrier (ring_of_integers (k:K ring))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_PACKET_SIG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j l. j < q /\ l < q
          ==> beal_sm_feeds (k:K ring) (Z:beal_sm)
                (W:beal_sm_world)
                (beal_angle_cut (beal_packet_angle (P:beal_packet))) s t
                (\z w. ring_mul k (beal_packet_sig A P a F j (x z w))
                                  (beal_packet_sig A P a T l (x z w)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC BEAL_SM_FEEDS_MUL THEN EXISTS_TAC `h:real` THEN
    ASM_SMT_TAC[BEAL_ANGLE_SIDE_FALSE; BEAL_ANGLE_SIDE_TRUE];
    ALL_TAC] THEN
  REMOVE_THEN "real" (K ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_packet_sig]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PACKET_STAGE) THEN
  SUBGOAL_THEN
   `!i j. i < q /\ j < q
          ==> beal_sm_feeds (k:K ring) (Z:beal_sm)
                (W:beal_sm_world)
                (beal_angle_cut (beal_packet_angle (P:beal_packet))) s t
                (\z w. ring_mul k
                   (rmatrix_apply (ring_of_integers k)
                      {i | i < q} {j | j < q}
                      (beal_packet_stage_m (beal_packet_stage P))
                      (beal_packet_leaf_sig (beal_packet_leaf P a)
                         (beal_packet_letter A (x z w) a F)) i)
                   (rmatrix_apply (ring_of_integers k)
                      {i | i < q} {j | j < q}
                      (beal_packet_stage_m (beal_packet_stage P))
                      (beal_packet_leaf_sig (beal_packet_leaf P a)
                         (beal_packet_letter A (x z w) a T)) j))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT; IN_ELIM_THM; RING_OF_INTEGERS;
     BEAL_JB_MARKER_READINGS_BILINEAR; FINITE_NUMSEG_LT;
     BEAL_PACKET_STAGE_M_INTEGER];
    ALL_TAC] THEN
  REWRITE_TAC[beal_packet_out; beal_packet_stage_gate; beal_packet_stage_mul;
    CONJUNCT1 RING_OF_INTEGERS; el 4 (CONJUNCTS RING_OF_INTEGERS)] THEN
  MATCH_MP_TAC BEAL_JB_MARKER_READINGS_SUM THEN
  MAP_EVERY EXISTS_TAC [`v:K->bool`; `kappa:real`] THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_JB_MARKER_READINGS_SUM THEN
  MAP_EVERY EXISTS_TAC [`v:K->bool`; `kappa:real`] THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[BEAL_SM_FEEDS_SMUL; BEAL_PACKET_STAGE_DELTA_INTEGER;
    BEAL_SM_FEEDS_ZERO]);;

type_invention_error := false;;
