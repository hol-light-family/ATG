(* ========================================================================= *)
(* The tag pressure comparison (paper: Tag pressure inequality). A finite    *)
(* family of simple masks, eligible for lowering by tag certificates, is     *)
(* exchanged one mask at a time on the thermal and the cold side; the new    *)
(* phases keep the weight good by the phase law, and induction on the size   *)
(* of the family compares the normalized pressures up to o(1), uniformly in  *)
(* the admissible prices, with no finiteness assumption on the pressures.    *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_exchange_cover.ml, RH/rh_pressure_tag_law.ml,    *)
(* RH/rh_pressure_exchange_pressure.ml, RH/rh_pressure_tag_good.ml).         *)
(*  - The phase law is not a hypothesis (it is the theorem                   *)
(*    RH_LOCAL_DATA_PHASE_LAW of RH/rh_pressure_tag_proof.ml, cited at the   *)
(*    coefficient and field types). The typing is explicit: field k,         *)
(*    ring_char k = 0, prime p, rh_local_data_valid r k p D; the system is   *)
(*    valid with FINITE labels and rows and the weight w is in its weight    *)
(*    ring.                                                                  *)
(*  - The family is indexed by a FINITE set As of idx; its simple masks are  *)
(*    sm i, valid on As; the signals z i are typed; that sm i is eligible    *)
(*    for a lowering by n i units is                                         *)
(*    rh_bose_eligible r TT p (z i) (sm i) (n i).                            *)
(*  - The mask of sm i is rh_pressure_exchange_simple_mask_mask (sm i), its  *)
(*    lowering is rh_local_data_lower p D (sm i) (n i), the normalized       *)
(*    pressure is rh_bose_norm_press r k TT P t As M z w, that the weight w  *)
(*    is good is rh_local_data_good r k p D TT w and the comparison is       *)
(*    rh_local_data_rel r k p D.                                             *)
(*  - The internal theorems are RH_LOCAL_DATA_TAG_PRESSURE_ELIGIBLE          *)
(*    (transport of eligibility along embeddings), _SIDE_BOSE, _SIDE_TAPS,   *)
(*    _DUAL_GAP and _GOOD_SWAPPED (the swapped system and why its phase      *)
(*    weight is good), _PEEL and _SPLIT_SIDE (isolating one simple mask of   *)
(*    the family), _SWAP_WEIGHT and _SWAP_COMM (moving the                   *)
(*    exchange system through the remaining family), _STEP_HOT and           *)
(*    _STEP_COLD (exchanging one member of the family) and _RAW (the         *)
(*    induction), with the helpers _PROJ, _ROWS_TAPS,                        *)
(*    _TAP_SIMPLE, _SIDE_SIGNAL and _LOWER_EQ. The swapped system            *)
(*    is written out as rh_bose_phase_side r TT b Ys s, with b the lowered   *)
(*    dual of the head of the simple mask, Ys its row set and s the lowered  *)
(*    duals of its rows; so is the pressure of the family (rh_bose_press of  *)
(*    rh_bose_masks r TT As M z). The induction on the size of the family    *)
(*    is FINITE_INDUCT_STRONG on the index set.                              *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_exchange_cover.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_pressure_tag_law.ml";;
needs "RH/rh_pressure_bose_tap_pl.ml";;
needs "RH/rh_pressure_exchange_pressure.ml";;
needs "RH/rh_pressure_mask_affine.ml";;
needs "RH/rh_pressure_mask_reindex.ml";;
needs "RH/rh_pressure_tag_basic.ml";;
needs "RH/rh_pressure_tag_good.ml";;
needs "RH/rh_pressure_tag_phase.ml";;
needs "RH/rh_pressure_bose_proof.ml";;
needs "RH/rh_pressure_tag_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Transport of eligibility along embeddings.                                *)
(* ------------------------------------------------------------------------- *)

let RH_LOCAL_DATA_TAG_PRESSURE_ELIGIBLE = prove
 (`!(r:A ring) TT UU e p z sm n.
        rh_bose r TT /\ rh_bose r UU /\ rh_bose_embeds r TT UU e /\
        rh_bose_eligible r TT p z sm n
        ==> rh_bose_eligible r UU p (rh_signal_rename r (rh_bose_l TT) e z)
              sm n`,
  ASM_SMT_TAC[rh_bose_eligible; RH_BOSE_EMBEDS_READ; RH_BOSE_EMBEDS_TAG]);;

(* ------------------------------------------------------------------------- *)
(* The swapped system and why its phase weight is good.                      *)
(* ------------------------------------------------------------------------- *)

let RH_LOCAL_DATA_TAG_PRESSURE_PROJ = prove
 (`(!(r:A ring) TT Ys rw.
        rh_bose_l (rh_bose_add_rows r TT Ys rw) = rh_bose_l TT /\
        rh_bose_label (rh_bose_add_rows r TT Ys rw) = rh_bose_label TT /\
        rh_bose_x (rh_bose_add_rows r TT Ys rw) = ixsum (rh_bose_x TT) Ys) /\
   (!(TT:(A)rh_bose) J b z.
        rh_bose_l (rh_bose_add_taps TT J b z) = rh_bose_l TT /\
        rh_bose_label (rh_bose_add_taps TT J b z) = rh_bose_label TT /\
        rh_bose_x (rh_bose_add_taps TT J b z) = rh_bose_x TT /\
        rh_bose_row (rh_bose_add_taps TT J b z) = rh_bose_row TT) /\
   (!(r:A ring) TT b Ys s.
        rh_bose_l (rh_bose_phase_side r TT b Ys s) = rh_bose_l TT /\
        rh_bose_label (rh_bose_phase_side r TT b Ys s) = rh_bose_label TT /\
        rh_bose_x (rh_bose_phase_side r TT b Ys s) =
        ixsum (rh_bose_x TT) {ixunit}) /\
   (!(r:A ring) TT a Ys rw z.
        rh_bose_l (rh_bose_mask_side r TT a Ys rw z) = rh_bose_l TT /\
        rh_bose_label (rh_bose_mask_side r TT a Ys rw z) = rh_bose_label TT /\
        rh_bose_x (rh_bose_mask_side r TT a Ys rw z) =
        ixsum (rh_bose_x TT) Ys)`,
  REWRITE_TAC[rh_bose_phase_side; rh_bose_mask_side; rh_bose_add_tap;
              rh_bose_add_rows; rh_bose_add_taps; rh_bose_l;
              rh_bose_x; rh_bose_label; rh_bose_row]);;

let RH_LOCAL_DATA_TAG_PRESSURE_ROWS_TAPS = prove
 (`!(r:A ring) TT Ys rw J b z.
        rh_bose r TT /\ FINITE J /\
        (!j. j IN J
             ==> z j IN ring_carrier
                   (rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys)))
        ==> rh_bose r (rh_bose_add_taps (rh_bose_add_rows r TT Ys rw) J b z) /\
            rh_bose_embeds r TT
              (rh_bose_add_taps (rh_bose_add_rows r TT Ys rw) J b z) ixinl`,
  SIMP_TAC[RH_BOSE_INSERTION_PROOF_ROWS_TAPS]);;

let RH_LOCAL_DATA_TAG_PRESSURE_SIDE_BOSE = prove
 (`!(r:A ring) TT b Ys s.
        rh_bose r TT /\ FINITE Ys
        ==> rh_bose r (rh_bose_phase_side r TT b Ys s) /\
            rh_bose_embeds r TT (rh_bose_phase_side r TT b Ys s) ixinl`,
  ASM_SMT_TAC[rh_bose_phase_side; RH_LOCAL_DATA_TAG_PRESSURE_ROWS_TAPS; RH_SIGNAL_VAR;
    TR_BASIC_IXINL_IN_IXSUM]);;

let RH_LOCAL_DATA_TAG_PRESSURE_SIDE_TAPS = prove
 (`!(r:A ring) TT b Ys s.
        rh_bose r TT /\ FINITE Ys
        ==> rh_bose_tapped r (rh_bose_phase_side r TT b Ys s)
              (rh_signal_var r (rh_bose_l TT) (ixinr ixunit))
              (rh_pl_finset_sup (b INSERT IMAGE s Ys) rh_pair_pl)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOSE_TAPPED_SUP_PRIME THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; NOT_INSERT_EMPTY; FORALL_IN_INSERT;
    FORALL_IN_IMAGE] THEN CONJ_TAC THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOSE_TAPS_TAPPED THENL
   [MP_TAC(ISPECL [`r:A ring`; `rh_bose_phase_side (r:A ring) TT b Ys s`;
                   `ixinr ixunit`] RH_BOSE_TAPS_ROW_RULE) THEN
    ASM_SIMP_TAC[RH_LOCAL_DATA_TAG_PRESSURE_PROJ; TR_BASIC_IXINL_IN_IXSUM; IN_SING;
      rh_bose_phase_side; rh_bose_add_rows; rh_bose_row; RESTRICTION; TR_BASIC_IXCASE];
    ASM_SIMP_TAC[rh_bose_phase_side; RH_BOSE_TAPS_ADD_TAPS]]);;

let RH_LOCAL_DATA_TAG_PRESSURE_DUAL_GAP = prove
 (`!p (D:(A,B)rh_local_data) n sm (P:real^2).
        rh_pressure_exchange_simple_mask_valid sm
        ==> &n * rh_local_data_beta p D -
            rh_pl_fun
              (rh_pl_finset_sup
                 (rh_local_data_lowered_dual p D n
                    (rh_pressure_exchange_simple_mask_head sm) INSERT
                  IMAGE (\y. rh_local_data_lowered_dual p D n
                               (rh_pressure_exchange_simple_mask_row sm y))
                        (rh_pressure_exchange_simple_mask_y sm))
                 rh_pair_pl) (--P) <=
            rh_pl_fun (rh_pressure_exchange_simple_mask_profile sm) P`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_PRESSURE_EXCHANGE_SIMPLE_MASK_LE_PROFILE] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [rh_pressure_exchange_simple_mask_valid]) THEN
  MP_TAC(ISPEC `rh_local_data_lowered_dual p (D:(A,B)rh_local_data) n
                    (rh_pressure_exchange_simple_mask_head sm) INSERT
                IMAGE (\y. rh_local_data_lowered_dual p D n
                             (rh_pressure_exchange_simple_mask_row sm y))
                      (rh_pressure_exchange_simple_mask_y sm)`
         RH_PRESSURE_EXCHANGE_SIMPLE_MASK_FACETS) THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; NOT_INSERT_EMPTY] THEN
  DISCH_THEN(MP_TAC o SPEC `--P:real^2` o
    ONCE_REWRITE_RULE[SWAP_FORALL_THM] o CONJUNCT1) THEN
  REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[RH_LOCAL_DATA_LOWERED_DUAL_NEG]);;

let RH_LOCAL_DATA_TAG_PRESSURE_GOOD_SWAPPED = prove
 (`!(r:A ring) (k:B ring) p D TT w z sm n.
        field k /\ ring_char k = 0 /\
        prime p /\ rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        rh_local_data_good r k p D TT w /\
        z IN ring_carrier (rh_bose_signals r TT) /\
        rh_pressure_exchange_simple_mask_valid sm /\
        rh_bose_eligible r TT p z sm n
        ==> rh_local_data_good r k p D
              (rh_bose_phase_side r TT
                 (rh_local_data_lowered_dual p D n
                    (rh_pressure_exchange_simple_mask_head sm))
                 (rh_pressure_exchange_simple_mask_y sm)
                 (\y. rh_local_data_lowered_dual p D n
                        (rh_pressure_exchange_simple_mask_row sm y)))
              (rh_local_data_phase_weight r k (rh_bose_l TT) (rh_bose_x TT) D n
                 z w)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [rh_pressure_exchange_simple_mask_valid]) THEN
  ABBREV_TAC
   `UU = rh_bose_phase_side (r:A ring) TT
           (rh_local_data_lowered_dual p (D:(A,B)rh_local_data) n
              (rh_pressure_exchange_simple_mask_head sm))
           (rh_pressure_exchange_simple_mask_y sm)
           (\y. rh_local_data_lowered_dual p D n
                  (rh_pressure_exchange_simple_mask_row sm y))` THEN
  ABBREV_TAC
   `gg = rh_pl_finset_sup
          (rh_local_data_lowered_dual p (D:(A,B)rh_local_data) n
             (rh_pressure_exchange_simple_mask_head sm) INSERT
           IMAGE (\y. rh_local_data_lowered_dual p D n
                        (rh_pressure_exchange_simple_mask_row sm y))
                 (rh_pressure_exchange_simple_mask_y sm))
          rh_pair_pl` THEN
  SUBGOAL_THEN
   `rh_bose (r:A ring) UU /\ rh_bose_embeds r TT UU ixinl /\
    rh_bose_l UU = rh_bose_l TT /\ rh_bose_x UU = ixsum (rh_bose_x TT) {ixunit} /\
    rh_bose_tapped r UU (rh_signal_var r (rh_bose_l TT) (ixinr ixunit)) gg`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_LOCAL_DATA_TAG_PRESSURE_SIDE_BOSE; RH_LOCAL_DATA_TAG_PRESSURE_SIDE_TAPS;
     RH_LOCAL_DATA_TAG_PRESSURE_PROJ];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_bose_eligible]) THEN
  MP_TAC(SPECL
   [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`; `UU:(A)rh_bose`;
    `rh_bose_weight_rename (k:B ring) (rh_bose_l (TT:(A)rh_bose)) ixinl w`;
    `n:num`;
    `rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl z`;
    `rh_signal_var (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (ixinr ixunit)`;
    `l:pl`; `gg:pl`]
   RH_LOCAL_DATA_PHASE_LAW) THEN
  ASM_REWRITE_TAC[rh_bose_weights; rh_bose_signals] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; FINITE_SING] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[rh_bose_weights; RH_BOSE_REINDEX_WEIGHT_INL];
      ASM_SIMP_TAC[RH_LOCAL_DATA_GOOD_RENAME; TR_BASIC_FINITE_IXSUM; FINITE_SING];
      ASM_SMT_TAC[rh_bose_signals; RH_BOSE_REINDEX_SIGNAL_INL];
      ASM_SMT_TAC[RH_SIGNAL_VAR; TR_BASIC_IXINL_IN_IXSUM];
      ASM_SMT_TAC[RH_BOSE_EMBEDS_TAG];
      ASM_SMT_TAC[RH_SIGNAL_VANISHES_VAR; rh_signal_vanishes];
      EXISTS_TAC `delta:real` THEN ASM_SMT_TAC[RH_LOCAL_DATA_TAG_PRESSURE_DUAL_GAP]];
    ASM_SIMP_TAC[rh_local_data_phase_weight]]);;

(* ------------------------------------------------------------------------- *)
(* Isolating one simple mask of the family.                                  *)
(* ------------------------------------------------------------------------- *)

let RH_LOCAL_DATA_TAG_PRESSURE_TAP_SIMPLE = prove
 (`!Ys rw (a:real^(2,1)finite_sum) sd.
        rh_mask_tap (RhMask Ys {ixunit} (\y. {}) rw (\i. a) sd) =
        {ixinl ixunit}`,
  REWRITE_TAC[EXTENSION; rh_mask_tap; rh_mask_i; rh_mask_j;
              TR_BASIC_IN_IXSUM; TR_BASIC_IN_IXSIGMA; NOT_IN_EMPTY; IN_SING] THEN
  MESON_TAC[]);;

let RH_LOCAL_DATA_TAG_PRESSURE_SIDE_SIGNAL = prove
 (`!(r:A ring) UU Ys x.
        FINITE Ys /\ x IN ring_carrier (rh_bose_signals r UU)
        ==> ring_sub (rh_signal_ring r (rh_bose_l UU) (ixsum (rh_bose_x UU) Ys))
              (rh_signal_rename r (rh_bose_l UU) ixinl x)
              (ring_sum (rh_signal_ring r (rh_bose_l UU) (ixsum (rh_bose_x UU) Ys))
                 Ys (\y. rh_signal_var r (rh_bose_l UU) (ixinr y))) IN
            ring_carrier (rh_signal_ring r (rh_bose_l UU) (ixsum (rh_bose_x UU) Ys))`,
  ASM_SMT_TAC[RING_SUB; RING_SUM; RH_BOSE_REINDEX_SIGNAL_INL; rh_bose_signals]);;

let RH_LOCAL_DATA_TAG_PRESSURE_PEEL = prove
 (`!(r:A ring) (k:B ring) pr t UU v Ys rw a sd x.
        rh_bose_law_at r k pr t /\
        rh_bose r UU /\ FINITE (rh_bose_l UU) /\ FINITE (rh_bose_x UU) /\
        rh_mask_valid (RhMask Ys {ixunit} (\y. {}) rw (\i. a) sd) /\
        v IN ring_carrier (rh_bose_weight_ring k (rh_bose_l UU)
                             (ixsum (rh_bose_x UU) Ys)) /\
        x IN ring_carrier (rh_bose_signals r UU)
        ==> rh_bose_press k
              (rh_bose_mask r UU (RhMask Ys {ixunit} (\y. {}) rw (\i. a) sd) x)
              pr t v =
            rh_bose_press k (rh_bose_mask_side r UU a Ys rw x) pr t v`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [rh_mask_valid]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_mask_y]) THEN
  MP_TAC(SPEC_ALL RH_LOCAL_DATA_TAG_PRESSURE_SIDE_SIGNAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `rh_bose (r:A ring) (rh_bose_add_rows r UU Ys rw)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_ADD_ROWS]; ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_LAW_AT_PRESS_YONEDA_ID THEN EXISTS_TAC `r:A ring` THEN
  ASM_REWRITE_TAC[RH_BOSE_REINDEX_MASK_PROJ; RH_LOCAL_DATA_TAG_PRESSURE_PROJ;
                  rh_mask_y] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_MASK THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[rh_bose_mask_side] THEN MATCH_MP_TAC RH_BOSE_ADD_TAP THEN
    ASM_REWRITE_TAC[rh_bose_signals; RH_LOCAL_DATA_TAG_PRESSURE_PROJ];
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM];
    ASM_REWRITE_TAC[rh_bose_weights; RH_BOSE_REINDEX_MASK_PROJ; rh_mask_y];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_bose_mask; rh_bose_mask_side; rh_bose_add_tap; rh_mask_y;
              rh_mask_row] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_ADD_TAPS_EMBEDS_IFF o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RH_LOCAL_DATA_TAG_PRESSURE_TAP_SIMPLE; FINITE_SING; IN_SING; FORALL_UNWIND_THM2;
      rh_mask_tap_sig; TR_BASIC_IXCASE; RH_MASK_SHARE_NONE; rh_mask_y; rh_bose_signals;
      RH_LOCAL_DATA_TAG_PRESSURE_PROJ];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_ADD_TAPS_EMBEDS_IFF o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_SING; rh_bose_signals;
      RH_LOCAL_DATA_TAG_PRESSURE_PROJ];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[RH_LOCAL_DATA_TAG_PRESSURE_TAP_SIMPLE; IN_SING; FORALL_UNWIND_THM2; rh_mask_tap_sig;
    rh_mask_tap_loc; TR_BASIC_IXCASE; RH_MASK_SHARE_NONE; rh_mask_y; rh_mask_head]);;

let RH_LOCAL_DATA_TAG_PRESSURE_SPLIT_SIDE = prove
 (`!(r:A ring) (k:B ring) pr t TT w As M z i Ys rw a sd.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        FINITE As /\
        (!j. j IN As ==> rh_mask_valid (M j) /\
                         z j IN ring_carrier (rh_bose_signals r TT)) /\
        i IN As /\ M i = RhMask Ys {ixunit} (\y. {}) rw (\i. a) sd
        ==> rh_bose_press k (rh_bose_masks r TT As M z) pr t
              (rh_bose_weight_rename k (rh_bose_l TT) ixinl w) =
            rh_bose_press k
              (rh_bose_mask_side r (rh_bose_masks r TT (As DELETE i) M z) a Ys rw
                 (rh_signal_rename r (rh_bose_l TT) ixinl (z i))) pr t
              (rh_bose_weight_rename k (rh_bose_l TT) ixinl
                 (rh_bose_weight_rename k (rh_bose_l TT) ixinl w))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_BOSE_PRESS_MASKS_SPLIT] THEN
  SUBGOAL_THEN `rh_mask_valid (RhMask Ys {ixunit} (\y. {}) rw (\i. a) sd)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [rh_mask_valid]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_mask_y]) THEN
  MATCH_MP_TAC RH_LOCAL_DATA_TAG_PRESSURE_PEEL THEN
  ASM_SMT_TAC[rh_bose_signals; RH_BOSE_REINDEX_MASKS_PROJ; RH_BOSE_MASKS; FINITE_DELETE;
    RH_BOSE_LAW; RH_BOSE_REINDEX_WEIGHT_INL; RH_BOSE_REINDEX_SIGNAL_INL; rh_bose_weights;
      TR_BASIC_FINITE_IXSUM; TR_BASIC_FINITE_IXSIGMA; rh_mask_valid]);;

(* ------------------------------------------------------------------------- *)
(* Moving the exchange system through the remaining family.                  *)
(* ------------------------------------------------------------------------- *)

let RH_LOCAL_DATA_TAG_PRESSURE_SWAP_WEIGHT = prove
 (`!(r:A ring) (k:B ring) p D Ls Xs Zs n x w.
        field k /\ ring_char k = 0 /\ rh_local_data_valid r k p D /\
        FINITE Xs /\ FINITE Zs /\
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\
        w IN ring_carrier (rh_bose_weight_ring k Ls Xs)
        ==> rh_bose_weight_rename k Ls rh_bose_swap_right
              (rh_local_data_phase_weight r k Ls (ixsum Xs Zs) D n
                 (rh_signal_rename r Ls ixinl x)
                 (rh_bose_weight_rename k Ls ixinl w)) =
            rh_bose_weight_rename k Ls ixinl
              (rh_local_data_phase_weight r k Ls Xs D n x w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_local_data_phase_weight] THEN
  SUBGOAL_THEN
   `!x. x IN ixsum (ixsum Xs Zs) {ixunit}
        ==> rh_bose_swap_right x IN ixsum (ixsum Xs {ixunit}) Zs`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_SWAP_RIGHT; BIJ; INJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (ixsum Xs Zs) /\ FINITE (ixsum Xs {ixunit}) /\
    FINITE (ixsum (ixsum Xs Zs) {ixunit})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; FINITE_SING]; ALL_TAC] THEN
  ABBREV_TAC
   `s1 = ring_mul (rh_signal_ring (r:A ring) (Ls:idx->bool)
                      (ixsum (ixsum Xs Zs) {ixunit}))
           (rh_signal_rename r Ls ixinl
              (rh_signal_rename r Ls ixinl (x:idx->(idx->num)->A)))
           (rh_signal_var r Ls (ixinr ixunit))` THEN
  ABBREV_TAC
   `s2 = ring_mul (rh_signal_ring (r:A ring) (Ls:idx->bool) (ixsum Xs {ixunit}))
           (rh_signal_rename r Ls ixinl (x:idx->(idx->num)->A))
           (rh_signal_var r Ls (ixinr ixunit))` THEN
  SUBGOAL_THEN
   `(s1:idx->(idx->num)->A) IN
    ring_carrier (rh_signal_ring (r:A ring) (Ls:idx->bool)
                    (ixsum (ixsum Xs Zs) {ixunit})) /\
    rh_signal_vanishes r Ls s1 /\
    (s2:idx->(idx->num)->A) IN
    ring_carrier (rh_signal_ring (r:A ring) Ls (ixsum Xs {ixunit})) /\
    rh_signal_vanishes r Ls s2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RH_SIGNAL_VANISHES_MUL_LEFT; RH_SIGNAL_VANISHES_VAR;
     RH_BOSE_REINDEX_SIGNAL_INL; RH_SIGNAL_VAR; TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `Ls:idx->bool`; `ixsum (ixsum Xs Zs) {ixunit}`;
                 `ixsum (ixsum Xs {ixunit}) Zs`; `rh_bose_swap_right`]
                RH_BOSE_WEIGHT_RENAME) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_MUL)
    THEN
  MP_TAC(ISPECL [`k:B ring`; `Ls:idx->bool`; `ixsum Xs {ixunit}`;
                 `ixsum (ixsum Xs {ixunit}) Zs`; `ixinl`]
                RH_BOSE_WEIGHT_RENAME) THEN
  ASM_SIMP_TAC[TR_BASIC_IXINL_IN_IXSUM; RH_LOCAL_DATA_PHASE_IN; RH_BOSE_REINDEX_WEIGHT_INL] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `Ls:idx->bool`; `ixsum (ixsum Xs Zs) {ixunit}`;
                 `ixsum (ixsum Xs {ixunit}) Zs`; `rh_bose_swap_right`]
                RH_SIGNAL_RENAME) THEN
  ASM_SIMP_TAC[RH_LOCAL_DATA_PHASE_IN; RH_BOSE_REINDEX_WEIGHT_INL] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_MUL)
    THEN
  MP_TAC(ISPECL [`r:A ring`; `Ls:idx->bool`; `ixsum Xs {ixunit}`;
                 `ixsum (ixsum Xs {ixunit}) Zs`; `ixinl`]
                RH_SIGNAL_RENAME) THEN
  REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  BINOP_TAC THENL
   [ASM_SIMP_TAC[ISPECL [`k:B ring`; `Ls:idx->bool`; `Xs:idx->bool`]
                   RH_BOSE_WEIGHT_RENAME_RENAME] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM; RH_BOSE_SWAP_RIGHT_APPLY];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_LOCAL_DATA_RENAME_PHASE] THEN
  AP_TERM_TAC THEN
  MAP_EVERY EXPAND_TAC ["s1"; "s2"] THEN
  ASM_SIMP_TAC[RH_BOSE_REINDEX_SIGNAL_INL; RH_SIGNAL_VAR;
    TR_BASIC_IXINL_IN_IXSUM; IN_SING] THEN BINOP_TAC THENL
   [ASM_SIMP_TAC[ISPECL [`r:A ring`; `Ls:idx->bool`; `Xs:idx->bool`]
                   RH_SIGNAL_RENAME_RENAME] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM; RH_BOSE_SWAP_RIGHT_APPLY];
    REWRITE_TAC[RH_SIGNAL_RENAME_VAR; RH_BOSE_SWAP_RIGHT_APPLY]]);;

let RH_LOCAL_DATA_TAG_PRESSURE_SWAP_COMM = prove
 (`!(r:A ring) (k:B ring) p D pr t TT w Bs M z b Ys s n x.
        rh_bose_law_at r k pr t /\ field k /\ ring_char k = 0 /\
        rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        FINITE Bs /\
        (!i. i IN Bs ==> rh_mask_valid (M i) /\
                         z i IN ring_carrier (rh_bose_signals r TT)) /\
        FINITE Ys /\ x IN ring_carrier (rh_bose_signals r TT)
        ==> rh_bose_press k
              (rh_bose_phase_side r (rh_bose_masks r TT Bs M z) b Ys s) pr t
              (rh_local_data_phase_weight r k (rh_bose_l TT)
                 (ixsum (rh_bose_x TT) (ixsigma Bs (\i. rh_mask_y (M i)))) D n
                 (rh_signal_rename r (rh_bose_l TT) ixinl x)
                 (rh_bose_weight_rename k (rh_bose_l TT) ixinl w)) =
            rh_bose_press k
              (rh_bose_masks r (rh_bose_phase_side r TT b Ys s) Bs M
                 (\i. rh_signal_rename r (rh_bose_l TT) ixinl (z i))) pr t
              (rh_bose_weight_rename k (rh_bose_l TT) ixinl
                 (rh_local_data_phase_weight r k (rh_bose_l TT) (rh_bose_x TT)
                    D n x w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. i IN Bs ==> FINITE (rh_mask_y ((M:idx->rh_mask) i))`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_mask_valid]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (ixsigma Bs (\i. rh_mask_y ((M:idx->rh_mask) i)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TR_BASIC_FINITE_IXSIGMA THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_bose (r:A ring) (rh_bose_masks r (TT:(A)rh_bose) Bs M z)`
  ASSUME_TAC THENL [MATCH_MP_TAC RH_BOSE_MASKS THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose (r:A ring) (rh_bose_phase_side r (rh_bose_masks r TT Bs M z) b Ys s) /\
    rh_bose r (rh_bose_phase_side r TT b Ys s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_LOCAL_DATA_TAG_PRESSURE_SIDE_BOSE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN Bs
        ==> rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl
              ((z:idx->idx->(idx->num)->A) i) IN
            ring_carrier (rh_bose_signals r (rh_bose_phase_side r TT b Ys s))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose_signals; RH_LOCAL_DATA_TAG_PRESSURE_PROJ; RH_BOSE_REINDEX_SIGNAL_INL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rh_bose_x (TT:(A)rh_bose)`;
                 `ixsigma Bs (\i. rh_mask_y ((M:idx->rh_mask) i))`;
                 `{ixunit}`] RH_BOSE_SWAP_RIGHT) THEN
  STRIP_TAC THEN
  MATCH_MP_TAC RH_BOSE_LAW_AT_PRESS_YONEDA THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `rh_bose_swap_right`] THEN
  ASM_SIMP_TAC[RH_BOSE_REINDEX_MASKS_PROJ; RH_LOCAL_DATA_TAG_PRESSURE_PROJ; RH_BOSE_MASKS] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; FINITE_SING];
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; FINITE_SING];
    ASM_SMT_TAC[rh_bose_weights; RH_BOSE_REINDEX_MASKS_PROJ; RH_LOCAL_DATA_TAG_PRESSURE_PROJ;
      RH_LOCAL_DATA_PAIRED_PHASE_WEIGHT_IN; TR_BASIC_FINITE_IXSUM; RH_BOSE_REINDEX_SIGNAL_INL;
      rh_bose_signals; RH_BOSE_REINDEX_WEIGHT_INL];
    ASM_SIMP_TAC[RH_LOCAL_DATA_TAG_PRESSURE_SWAP_WEIGHT; GSYM rh_bose_weights;
      GSYM rh_bose_signals];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!u v. u IN ixsum (ixsum (rh_bose_x (TT:(A)rh_bose))
                        (ixsigma Bs (\i. rh_mask_y ((M:idx->rh_mask) i))))
                     {ixunit} /\
          v IN ixsum (ixsum (rh_bose_x TT) (ixsigma Bs (\i. rh_mask_y (M i))))
                     {ixunit} /\
          ((f:idx->idx) o rh_bose_swap_right) u = (f o rh_bose_swap_right) v
          ==> u = v`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_BOSE_REINDEX_INJ_COMPOSE THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:idx->idx) (ixinl (ixinr ixunit)) IN rh_bose_x (VV:(A)rh_bose)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM; IN_SING];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_LOCAL_DATA_PAIRED_SIDE_EMBEDS_IFF o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RH_BOSE_REINDEX_MASKS_PROJ] THEN
    ASM_REWRITE_TAC[o_THM; RH_BOSE_SWAP_RIGHT_APPLY];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_MASKS_EMBEDS_IFF o
    lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RH_BOSE_REINDEX_INJ_INL THEN
    EXISTS_TAC `{ixunit}` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_MASKS_EMBEDS_IFF o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RH_LOCAL_DATA_TAG_PRESSURE_PROJ] THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_LOCAL_DATA_PAIRED_SIDE_EMBEDS_IFF o
    lhand o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RH_BOSE_REINDEX_INJ_INL THEN
      EXISTS_TAC `ixsigma Bs (\i. rh_mask_y ((M:idx->rh_mask) i))` THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[o_THM]];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[RH_BOSE_REINDEX_MASKS_PROJ; RH_LOCAL_DATA_TAG_PRESSURE_PROJ;
    RH_BOSE_REINDEX_RENAME_RENAME; ASSUME `!i. i IN Bs ==> rh_mask_valid ((M:idx->rh_mask) i) /\
    (z:idx->idx->(idx->num)->A) i IN ring_carrier (rh_bose_signals (r:A ring) (TT:(A)rh_bose))`;
    o_DEF; RH_BOSE_SWAP_RIGHT_APPLY; CONJ_ACI]);;

(* ------------------------------------------------------------------------- *)
(* Exchanging one member of the family.                                      *)
(* ------------------------------------------------------------------------- *)

let RH_LOCAL_DATA_TAG_PRESSURE_LOWER_EQ = prove
 (`!p (D:(A,B)rh_local_data) sm n.
        rh_local_data_lower p D sm n =
        RhMask (rh_pressure_exchange_simple_mask_y sm) {ixunit} (\y. {})
          (\y. rh_pressure_exchange_simple_mask_row sm y +
               rh_pair_mk (vec 0) (--(&n * rh_local_data_beta p D)))
          (\i. rh_pressure_exchange_simple_mask_head sm +
               rh_pair_mk (vec 0) (--(&n * rh_local_data_beta p D)))
          (\y j. rh_pressure_exchange_simple_mask_row sm y +
                 rh_pair_mk (vec 0) (--(&n * rh_local_data_beta p D)))`,
  REWRITE_TAC[rh_local_data_lower; rh_mask_shift;
              rh_pressure_exchange_simple_mask_mask; rh_mask_y; rh_mask_i;
              rh_mask_j; rh_mask_row; rh_mask_head; rh_mask_side]);;

let RH_LOCAL_DATA_TAG_PRESSURE_STEP_HOT = prove
 (`!(r:A ring) (k:B ring) p D TT w As z sm n i.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        FINITE As /\
        (!j. j IN As ==> z j IN ring_carrier (rh_bose_signals r TT)) /\
        (!j. j IN As ==> rh_pressure_exchange_simple_mask_valid (sm j)) /\
        i IN As /\ rh_bose_eligible r TT p (z i) (sm i) (n i)
        ==> !e. &0 < e
                ==> ?t0. !t. t0 <= t
                       ==> !P H. rh_local_data_admissible r k p D t P H
                             ==> lib_ereal_le
                                   (rh_bose_press k
                                      (rh_bose_masks r TT As
                                         (\j. rh_pressure_exchange_simple_mask_mask
                                                (sm j)) z)
                                      P t
                                      (rh_bose_weight_rename k (rh_bose_l TT)
                                         ixinl w))
                                   (lib_ereal_add
                                      (rh_bose_press k
                                         (rh_bose_masks r
                                            (rh_bose_phase_side r TT
                                               (rh_local_data_lowered_dual p D
                                                  (n i)
                                                  (rh_pressure_exchange_simple_mask_head
                                                     (sm i)))
                                               (rh_pressure_exchange_simple_mask_y
                                                  (sm i))
                                               (\y. rh_local_data_lowered_dual p D
                                                      (n i)
                                                      (rh_pressure_exchange_simple_mask_row
                                                         (sm i) y)))
                                            (As DELETE i)
                                            (\j. rh_pressure_exchange_simple_mask_mask
                                                   (sm j))
                                            (\j. rh_signal_rename r (rh_bose_l TT)
                                                   ixinl (z j)))
                                         P t
                                         (rh_bose_weight_rename k (rh_bose_l TT)
                                            ixinl
                                            (rh_local_data_phase_weight r k
                                               (rh_bose_l TT) (rh_bose_x TT) D
                                               (n i) (z i) w)))
                                      (lib_ereal e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `Mf = \j. rh_pressure_exchange_simple_mask_mask (sm (j:idx))` THEN
  SUBGOAL_THEN
   `!j. j IN As ==> rh_mask_valid ((Mf:idx->rh_mask) j) /\
                    (z:idx->idx->(idx->num)->A) j IN
                    ring_carrier (rh_bose_signals r TT)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Mf" THEN
    ASM_SIMP_TAC[RH_PRESSURE_EXCHANGE_SIMPLE_MASK_MASK_VALID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose (r:A ring) (rh_bose_masks r TT (As DELETE i) Mf z) /\
    rh_bose_embeds r TT (rh_bose_masks r TT (As DELETE i) Mf z) ixinl`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_MASKS; RH_BOSE_EMBEDS_MASKS; FINITE_DELETE; IN_DELETE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (ixsigma (As DELETE i) (\j. rh_mask_y ((Mf:idx->rh_mask) j)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXSIGMA; FINITE_DELETE; rh_mask_valid];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_pressure_exchange_simple_mask_valid (sm (i:idx))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [rh_pressure_exchange_simple_mask_valid]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_bose_eligible]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
    `rh_bose_masks (r:A ring) TT (As DELETE i) Mf z`;
    `rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl
       ((z:idx->idx->(idx->num)->A) i)`;
    `rh_pl_zero`;
    `rh_pressure_exchange_simple_mask_head (sm (i:idx))`;
    `rh_pressure_exchange_simple_mask_y (sm (i:idx))`;
    `rh_pressure_exchange_simple_mask_row (sm (i:idx))`;
    `(n:idx->num) i`;
    `rh_bose_weight_rename (k:B ring) (rh_bose_l (TT:(A)rh_bose)) ixinl w`]
   RH_LOCAL_DATA_EXCHANGE_HOT) THEN
  ASM_REWRITE_TAC[RH_PL_ZERO_APPLY; RH_BOSE_REINDEX_MASKS_PROJ] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_bose_signals; rh_bose_weights; RH_BOSE_REINDEX_MASKS_PROJ; TR_BASIC_FINITE_IXSUM;
     RH_BOSE_REINDEX_SIGNAL_INL; RH_BOSE_REINDEX_WEIGHT_INL; RH_BOSE_EMBEDS_READ];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t0:real` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `t:real` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_FORALL THEN
  X_GEN_TAC `P:pricing` THEN
  MATCH_MP_TAC MONO_FORALL THEN
  X_GEN_TAC `H:pricing` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_local_data_admissible]) THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RH_LOCAL_DATA_TAG_PRESSURE_SPLIT_SIDE THEN
    EXISTS_TAC `\y:idx j:idx. rh_pressure_exchange_simple_mask_row (sm (i:idx)) y` THEN
    ASM_SMT_TAC[rh_pressure_exchange_simple_mask_mask];
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RH_LOCAL_DATA_TAG_PRESSURE_SWAP_COMM THEN
    EXISTS_TAC `p:num` THEN ASM_SMT_TAC[FINITE_DELETE; RH_BOSE_LAW]]);;

let RH_LOCAL_DATA_TAG_PRESSURE_STEP_COLD = prove
 (`!(r:A ring) (k:B ring) p D TT w As z sm n i t P H.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        FINITE As /\
        (!j. j IN As ==> z j IN ring_carrier (rh_bose_signals r TT)) /\
        (!j. j IN As ==> rh_pressure_exchange_simple_mask_valid (sm j)) /\
        i IN As /\ rh_local_data_admissible r k p D t P H
        ==> rh_bose_press k
              (rh_bose_masks r TT As (\j. rh_local_data_lower p D (sm j) (n j)) z)
              H t (rh_bose_weight_rename k (rh_bose_l TT) ixinl w) =
            rh_bose_press k
              (rh_bose_masks r
                 (rh_bose_phase_side r TT
                    (rh_local_data_lowered_dual p D (n i)
                       (rh_pressure_exchange_simple_mask_head (sm i)))
                    (rh_pressure_exchange_simple_mask_y (sm i))
                    (\y. rh_local_data_lowered_dual p D (n i)
                           (rh_pressure_exchange_simple_mask_row (sm i) y)))
                 (As DELETE i)
                 (\j. rh_local_data_lower p D (sm j) (n j))
                 (\j. rh_signal_rename r (rh_bose_l TT) ixinl (z j)))
              H t
              (rh_bose_weight_rename k (rh_bose_l TT) ixinl
                 (rh_local_data_phase_weight r k (rh_bose_l TT) (rh_bose_x TT) D
                    (n i) (z i) w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_local_data_admissible]) THEN
  ABBREV_TAC `Lo = \j:idx. rh_local_data_lower p (D:(A,B)rh_local_data) (sm j) (n j)` THEN
  SUBGOAL_THEN
   `rh_pressure_exchange_simple_mask_valid (sm (i:idx))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [rh_pressure_exchange_simple_mask_valid]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `H:pricing`; `t:real`;
    `TT:(A)rh_bose`; `w:idx->(idx->num)->B`; `As:idx->bool`; `Lo:idx->rh_mask`;
    `z:idx->idx->(idx->num)->A`; `i:idx`;
    `rh_pressure_exchange_simple_mask_y (sm (i:idx))`;
    `\y. rh_pressure_exchange_simple_mask_row (sm (i:idx)) y +
         rh_pair_mk (vec 0) (--(&(n (i:idx)) * rh_local_data_beta p (D:(A,B)rh_local_data)))`;
    `rh_pressure_exchange_simple_mask_head (sm (i:idx)) +
     rh_pair_mk (vec 0) (--(&(n (i:idx)) * rh_local_data_beta p (D:(A,B)rh_local_data)))`;
    `\y:idx j:idx. rh_pressure_exchange_simple_mask_row (sm (i:idx)) y +
         rh_pair_mk (vec 0) (--(&(n (i:idx)) * rh_local_data_beta p (D:(A,B)rh_local_data)))`]
   RH_LOCAL_DATA_TAG_PRESSURE_SPLIT_SIDE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_LOCAL_DATA_TAG_PRESSURE_LOWER_EQ; rh_local_data_lower;
      RH_PRESSURE_EXCHANGE_SIMPLE_MASK_MASK_VALID; RH_MASK_SHIFT_VALID];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`; `P:pricing`;
    `H:pricing`; `t:real`; `rh_bose_masks (r:A ring) TT (As DELETE i) Lo z`;
    `rh_pressure_exchange_simple_mask_head (sm (i:idx)) +
     rh_pair_mk (vec 0) (--(&(n (i:idx)) * rh_local_data_beta p (D:(A,B)rh_local_data)))`;
    `rh_pressure_exchange_simple_mask_y (sm (i:idx))`;
    `\y. rh_pressure_exchange_simple_mask_row (sm (i:idx)) y +
         rh_pair_mk (vec 0) (--(&(n (i:idx)) * rh_local_data_beta p (D:(A,B)rh_local_data)))`;
    `(n:idx->num) i`;
    `rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl
       ((z:idx->idx->(idx->num)->A) i)`;
    `rh_bose_weight_rename (k:B ring) (rh_bose_l (TT:(A)rh_bose)) ixinl w`]
   RH_LOCAL_DATA_EXCHANGE_COLD) THEN
  REWRITE_TAC[RH_BOSE_REINDEX_MASKS_PROJ] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_bose_signals; rh_bose_weights; RH_BOSE_REINDEX_MASKS_PROJ; TR_BASIC_FINITE_IXSUM;
     RH_BOSE_REINDEX_SIGNAL_INL; RH_BOSE_REINDEX_WEIGHT_INL; RH_BOSE_MASKS; FINITE_DELETE;
       rh_local_data_lower; RH_PRESSURE_EXCHANGE_SIMPLE_MASK_MASK_VALID;
         RH_MASK_SHIFT_VALID; TR_BASIC_FINITE_IXSIGMA; rh_mask_valid];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[rh_local_data_lowered_dual] THEN
  MATCH_MP_TAC RH_LOCAL_DATA_TAG_PRESSURE_SWAP_COMM THEN
  EXISTS_TAC `p:num` THEN ASM_SMT_TAC[FINITE_DELETE; RH_BOSE_LAW; rh_local_data_lower;
    RH_PRESSURE_EXCHANGE_SIMPLE_MASK_MASK_VALID; RH_MASK_SHIFT_VALID]);;

(* ------------------------------------------------------------------------- *)
(* Induction on the family.                                                  *)
(* ------------------------------------------------------------------------- *)

let RH_LOCAL_DATA_TAG_PRESSURE_RAW = prove
 (`!(r:A ring) (k:B ring) p D sm n As.
        field k /\ ring_char k = 0 /\ prime p /\ rh_local_data_valid r k p D /\
        FINITE As
        ==> !TT w z.
              rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
              w IN ring_carrier (rh_bose_weights k TT) /\
              rh_local_data_good r k p D TT w /\
              (!i. i IN As ==> z i IN ring_carrier (rh_bose_signals r TT)) /\
              (!i. i IN As ==> rh_pressure_exchange_simple_mask_valid (sm i)) /\
              (!i. i IN As ==> rh_bose_eligible r TT p (z i) (sm i) (n i))
              ==> rh_local_data_rel r k p D
                    (\P t. rh_bose_press k
                             (rh_bose_masks r TT As
                                (\i. rh_pressure_exchange_simple_mask_mask (sm i))
                                z)
                             P t (rh_bose_weight_rename k (rh_bose_l TT) ixinl w))
                    (\H t. rh_bose_press k
                             (rh_bose_masks r TT As
                                (\i. rh_local_data_lower p D (sm i) (n i)) z)
                             H t (rh_bose_weight_rename k (rh_bose_l TT) ixinl w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `FINITE (As:idx->bool)` THEN
  SPEC_TAC(`As:idx->bool`, `As:idx->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_LOCAL_DATA_REL_MONO; rh_local_data_balanced; RH_LOCAL_DATA_GOOD_BALANCED;
      rh_local_data_admissible; RH_BOSE_PRESS_MASKS_EMPTY; LIB_EREAL_LE_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:idx`; `Bs:idx->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `((i:idx) INSERT Bs) DELETE i = Bs` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE ((i:idx) INSERT Bs)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_pressure_exchange_simple_mask_valid (sm (i:idx)) /\
    (z:idx->idx->(idx->num)->A) i IN ring_carrier (rh_bose_signals r TT) /\
    rh_bose_eligible r TT p (z i) (sm i) ((n:idx->num) i)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [rh_pressure_exchange_simple_mask_valid]) THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL
   [`rh_bose_phase_side (r:A ring) TT
       (rh_local_data_lowered_dual p (D:(A,B)rh_local_data) ((n:idx->num) i)
          (rh_pressure_exchange_simple_mask_head (sm (i:idx))))
       (rh_pressure_exchange_simple_mask_y (sm i))
       (\y. rh_local_data_lowered_dual p D (n i)
              (rh_pressure_exchange_simple_mask_row (sm i) y))`;
    `rh_local_data_phase_weight (r:A ring) (k:B ring) (rh_bose_l (TT:(A)rh_bose))
       (rh_bose_x TT) (D:(A,B)rh_local_data) ((n:idx->num) i)
       ((z:idx->idx->(idx->num)->A) i) w`;
    `\j. rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl
           ((z:idx->idx->(idx->num)->A) j)`]) THEN
  REWRITE_TAC[RH_LOCAL_DATA_TAG_PRESSURE_PROJ] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; FINITE_SING;
                 RH_LOCAL_DATA_TAG_PRESSURE_SIDE_BOSE] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[rh_bose_weights; RH_LOCAL_DATA_TAG_PRESSURE_PROJ;
       RH_LOCAL_DATA_PAIRED_PHASE_WEIGHT_IN; rh_bose_signals];
      MATCH_MP_TAC RH_LOCAL_DATA_TAG_PRESSURE_GOOD_SWAPPED THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[rh_bose_signals; RH_LOCAL_DATA_TAG_PRESSURE_PROJ; RH_BOSE_REINDEX_SIGNAL_INL];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IN_INSERT];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_LOCAL_DATA_TAG_PRESSURE_ELIGIBLE THEN
      ASM_SIMP_TAC[IN_INSERT; RH_LOCAL_DATA_TAG_PRESSURE_SIDE_BOSE]];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] RH_LOCAL_DATA_REL_STEP)) THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                   `TT:(A)rh_bose`; `w:idx->(idx->num)->B`; `(i:idx) INSERT Bs`;
                   `z:idx->idx->(idx->num)->A`;
                   `sm:idx->rh_pressure_exchange_simple_mask`; `n:idx->num`;
                   `i:idx`] RH_LOCAL_DATA_TAG_PRESSURE_STEP_HOT) THEN
    ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                   `TT:(A)rh_bose`; `w:idx->(idx->num)->B`; `(i:idx) INSERT Bs`;
                   `z:idx->idx->(idx->num)->A`;
                   `sm:idx->rh_pressure_exchange_simple_mask`; `n:idx->num`;
                   `i:idx`; `t:real`; `P:pricing`; `H:pricing`]
                  RH_LOCAL_DATA_TAG_PRESSURE_STEP_COLD) THEN
    ASM_SMT_TAC[LIB_EREAL_LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Tag pressure comparison.                                                  *)
(* ------------------------------------------------------------------------- *)

let RH_LOCAL_DATA_TAG_PRESSURE = prove
 (`!(r:A ring) (k:B ring) p D TT w As z sm n.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        rh_local_data_good r k p D TT w /\
        FINITE As /\
        (!i. i IN As ==> z i IN ring_carrier (rh_bose_signals r TT)) /\
        (!i. i IN As ==> rh_pressure_exchange_simple_mask_valid (sm i)) /\
        (!i. i IN As ==> rh_bose_eligible r TT p (z i) (sm i) (n i))
        ==> rh_local_data_rel r k p D
              (\P t. rh_bose_norm_press r k TT P t As
                       (\i. rh_pressure_exchange_simple_mask_mask (sm i)) z w)
              (\H t. rh_bose_norm_press r k TT H t As
                       (\i. rh_local_data_lower p D (sm i) (n i)) z w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_LOCAL_DATA_TAG_PRESSURE_RAW) THEN
  ASM_SIMP_TAC[RH_LOCAL_DATA_REL_SUB; rh_mask_dummy; rh_local_data_lower;
    RH_MASK_SHIFT_DUMMY_PROFILE; RH_PRESSURE_EXCHANGE_SIMPLE_MASK_MASK_VALID; rh_bose_norm_press]);;
