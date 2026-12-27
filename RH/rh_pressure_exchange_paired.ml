(* ========================================================================= *)
(* Cancellation of paired rows. Start with a dummy mask with one side row u  *)
(* and exchange its head tap for a row v: this introduces the pairing        *)
(* phase. Cold exchange preserves pressure exactly and thermal pressure      *)
(* drops by o(1) at most, so a balanced paired system gives a balanced       *)
(* dummy-masked system, which cancels by the mask laws: the paired law (one  *)
(* tap of u at one more pair, none for v).                                   *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_exchange_defs.ml, RH/rh_pressure_mask_law.ml,    *)
(* RH/rh_pressure_exchange_cancel.ml,                                        *)
(* RH/rh_pressure_exchange_pressure.ml).                                     *)
(*  - RH_LOCAL_DATA_PAIRED_LAW states the paired law itself (no constant     *)
(*    names it; the statement is polymorphic in the types), for the          *)
(*    coefficient type A and the field type B.                               *)
(*  - The auxiliary systems are written out: the base system is              *)
(*    rh_bose_add_tap (rh_bose_add_rows r TT {ixunit} (\u. pa)) pj (the var  *)
(*    of ixinr ixunit), the signal used on it is the ring_neg of that var, a *)
(*    side without rows has the empty row set {} with any row function, the  *)
(*    dummy mask is RhMask {ixunit} {ixunit} (\y. {ixunit}) (\y. pa)         *)
(*    (\i. rh_pair_dual pb) (\y j. pj). The internal theorems are            *)
(*    RH_LOCAL_DATA_PAIRED_BASE (the base system is valid and reads that     *)
(*    signal), _MASK_EQ, _PHASE_EQ and _BALANCED_DUMMY, with the helpers     *)
(*    _SIGNAL_INL, _WEIGHT_INL, _PROJ, _DUMMY_VALID, _DUMMY_TAP, _NEG_SHARE, *)
(*    _FORALL_IXSUM, _FORALL_NUMS2, _SWAP (the bijection of the rows),       *)
(*    _SIDE_EMBEDS_IFF, _WEIGHT_EQ, _INJ_COMPOSE, _INJ_INL and               *)
(*    _PHASE_WEIGHT_IN.                                                      *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_exchange_defs.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_pressure_bose_yoneda.ml";;
needs "RH/rh_pressure_exchange_cancel.ml";;
needs "RH/rh_pressure_exchange_pressure.ml";;
needs "RH/rh_pressure_tag_phase.ml";;
needs "RH/rh_pressure_bose_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Typing and projections.                                                   *)
(* ------------------------------------------------------------------------- *)

let RH_LOCAL_DATA_PAIRED_SIGNAL_INL = prove
 (`!(r:A ring) (Ls:idx->bool) Xs Ys z.
        z IN ring_carrier (rh_signal_ring r Ls Xs)
        ==> rh_signal_rename r Ls ixinl z IN
            ring_carrier (rh_signal_ring r Ls (ixsum Xs Ys))`,
  MATCH_ACCEPT_TAC RH_BOSE_REINDEX_SIGNAL_INL);;

let RH_LOCAL_DATA_PAIRED_WEIGHT_INL = prove
 (`!(k:B ring) (Ls:idx->bool) Xs Ys w.
        FINITE Xs /\ w IN ring_carrier (rh_bose_weight_ring k Ls Xs)
        ==> rh_bose_weight_rename k Ls ixinl w IN
            ring_carrier (rh_bose_weight_ring k Ls (ixsum Xs Ys))`,
  MATCH_ACCEPT_TAC RH_BOSE_REINDEX_WEIGHT_INL);;

let RH_LOCAL_DATA_PAIRED_PROJ = prove
 (`(!(r:A ring) TT Ys rw.
        rh_bose_l (rh_bose_add_rows r TT Ys rw) = rh_bose_l TT /\
        rh_bose_label (rh_bose_add_rows r TT Ys rw) = rh_bose_label TT /\
        rh_bose_x (rh_bose_add_rows r TT Ys rw) = ixsum (rh_bose_x TT) Ys) /\
   (!(TT:(A)rh_bose) J b z.
        rh_bose_l (rh_bose_add_taps TT J b z) = rh_bose_l TT /\
        rh_bose_label (rh_bose_add_taps TT J b z) = rh_bose_label TT /\
        rh_bose_x (rh_bose_add_taps TT J b z) = rh_bose_x TT /\
        rh_bose_row (rh_bose_add_taps TT J b z) = rh_bose_row TT) /\
   (!(TT:(A)rh_bose) b z.
        rh_bose_l (rh_bose_add_tap TT b z) = rh_bose_l TT /\
        rh_bose_label (rh_bose_add_tap TT b z) = rh_bose_label TT /\
        rh_bose_x (rh_bose_add_tap TT b z) = rh_bose_x TT /\
        rh_bose_row (rh_bose_add_tap TT b z) = rh_bose_row TT) /\
   (!(r:A ring) TT b Ys s.
        rh_bose_l (rh_bose_phase_side r TT b Ys s) = rh_bose_l TT /\
        rh_bose_label (rh_bose_phase_side r TT b Ys s) = rh_bose_label TT /\
        rh_bose_x (rh_bose_phase_side r TT b Ys s) =
        ixsum (rh_bose_x TT) {ixunit}) /\
   (!(r:A ring) TT a Ys rw z.
        rh_bose_l (rh_bose_mask_side r TT a Ys rw z) = rh_bose_l TT /\
        rh_bose_label (rh_bose_mask_side r TT a Ys rw z) = rh_bose_label TT /\
        rh_bose_x (rh_bose_mask_side r TT a Ys rw z) =
        ixsum (rh_bose_x TT) Ys) /\
   (!(r:A ring) TT pa pj pb.
        rh_bose_l (rh_bose_paired r TT pa pj pb) = rh_bose_l TT /\
        rh_bose_label (rh_bose_paired r TT pa pj pb) = rh_bose_label TT /\
        rh_bose_x (rh_bose_paired r TT pa pj pb) =
        ixsum (rh_bose_x TT) (ixnums 2)) /\
   (!(r:A ring) TT M z.
        rh_bose_l (rh_bose_mask r TT M z) = rh_bose_l TT /\
        rh_bose_label (rh_bose_mask r TT M z) = rh_bose_label TT /\
        rh_bose_x (rh_bose_mask r TT M z) = ixsum (rh_bose_x TT) (rh_mask_y M))`,
  REWRITE_TAC[rh_bose_phase_side; rh_bose_mask_side; rh_bose_paired;
              rh_bose_mask; rh_bose_add_tap; rh_bose_add_rows; rh_bose_add_taps;
              rh_bose_l; rh_bose_x; rh_bose_label; rh_bose_row]);;

(* ------------------------------------------------------------------------- *)
(* The base system, the signal used on it and the dummy mask.                *)
(* ------------------------------------------------------------------------- *)

let RH_LOCAL_DATA_PAIRED_BASE = prove
 (`!(r:A ring) TT pa pj.
        rh_bose r TT
        ==> rh_bose r
              (rh_bose_add_tap (rh_bose_add_rows r TT {ixunit} (\u. pa)) pj
                 (rh_signal_var r (rh_bose_l TT) (ixinr ixunit))) /\
            ring_neg (rh_signal_ring r (rh_bose_l TT)
                        (ixsum (rh_bose_x TT) {ixunit}))
              (rh_signal_var r (rh_bose_l TT) (ixinr ixunit)) IN
            ring_carrier
              (rh_bose_signals r
                 (rh_bose_add_tap (rh_bose_add_rows r TT {ixunit} (\u. pa)) pj
                    (rh_signal_var r (rh_bose_l TT) (ixinr ixunit)))) /\
            rh_bose_read r
              (rh_bose_add_tap (rh_bose_add_rows r TT {ixunit} (\u. pa)) pj
                 (rh_signal_var r (rh_bose_l TT) (ixinr ixunit)))
              (ring_neg (rh_signal_ring r (rh_bose_l TT)
                           (ixsum (rh_bose_x TT) {ixunit}))
                 (rh_signal_var r (rh_bose_l TT) (ixinr ixunit)))
              (rh_pair_pl pa)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `rh_bose (r:A ring)
      (rh_bose_add_tap (rh_bose_add_rows r TT {ixunit} (\u. pa)) pj
         (rh_signal_var r (rh_bose_l TT) (ixinr ixunit)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_ADD_TAP; RH_BOSE_ADD_ROWS; rh_bose_signals;
     RH_LOCAL_DATA_PAIRED_PROJ; RH_SIGNAL_VAR; TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[rh_bose_signals; RH_LOCAL_DATA_PAIRED_PROJ; RING_NEG; RH_SIGNAL_VAR;
     TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `rh_bose_add_tap (rh_bose_add_rows (r:A ring) TT {ixunit} (\u. pa)) pj
       (rh_signal_var r (rh_bose_l TT) (ixinr ixunit))`;
    `rh_signal_var (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (ixinr ixunit)`;
    `rh_pair_pl pa`] RH_BOSE_READ_NEG) THEN
  ASM_REWRITE_TAC[rh_bose_signals; RH_LOCAL_DATA_PAIRED_PROJ] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC(CONJUNCT1(SPEC_ALL RH_BOSE_READ_RULES)) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `rh_bose_add_tap (rh_bose_add_rows (r:A ring) TT {ixunit} (\u. pa)) pj
       (rh_signal_var r (rh_bose_l TT) (ixinr ixunit))`;
    `ixinr ixunit`] RH_BOSE_TAPS_ROW_RULE) THEN
  ASM_SIMP_TAC[RH_LOCAL_DATA_PAIRED_PROJ; TR_BASIC_IXINL_IN_IXSUM; IN_SING;
    rh_bose_add_rows; rh_bose_row; RESTRICTION; TR_BASIC_IXCASE]);;

let RH_LOCAL_DATA_PAIRED_DUMMY_VALID = prove
 (`!(pa:real^(2,1)finite_sum) pj pb.
        rh_pair_b pj < rh_pair_b pa /\ --(rh_pair_b pb) < rh_pair_b pa
        ==> rh_mask_valid
              (RhMask {ixunit} {ixunit} (\y. {ixunit}) (\y. pa)
                      (\i. rh_pair_dual pb) (\y j. pj))`,
  ASM_SIMP_TAC[rh_mask_valid; rh_mask_y; rh_mask_i; rh_mask_j; rh_mask_row; rh_mask_head;
    rh_mask_side; RH_PAIR_DUAL_B; FINITE_SING; NOT_INSERT_EMPTY]);;

let RH_LOCAL_DATA_PAIRED_DUMMY_TAP = prove
 (`!(pa:real^(2,1)finite_sum) pj pb.
        rh_mask_tap (RhMask {ixunit} {ixunit} (\y. {ixunit}) (\y. pa)
                            (\i. rh_pair_dual pb) (\y j. pj)) =
        {ixinl ixunit, ixinr (ixpair ixunit ixunit)}`,
  REWRITE_TAC[EXTENSION; rh_mask_tap; rh_mask_i; rh_mask_y; rh_mask_j;
              TR_BASIC_IN_IXSUM; TR_BASIC_IN_IXSIGMA; IN_INSERT;
              NOT_IN_EMPTY] THEN
  MESON_TAC[]);;

let RH_LOCAL_DATA_PAIRED_NEG_SHARE = prove
 (`!(r:A ring) Ls Xs.
        ring_sub (rh_signal_ring r Ls (ixsum Xs {ixunit}))
          (rh_signal_rename r Ls ixinl (ring_0 (rh_signal_ring r Ls Xs)))
          (ring_sum (rh_signal_ring r Ls (ixsum Xs {ixunit})) {ixunit}
             (\y. rh_signal_var r Ls (ixinr y))) =
        ring_neg (rh_signal_ring r (Ls:idx->bool) (ixsum Xs {ixunit}))
          (rh_signal_var r Ls (ixinr ixunit))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `Ls:idx->bool`; `Xs:idx->bool`;
                 `ixsum Xs {ixunit}`; `ixinl`] RH_SIGNAL_RENAME) THEN
  REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  REWRITE_TAC[RING_SUM_SING] THEN
  ASM_SMT_TAC[RH_SIGNAL_VAR; TR_BASIC_IXINL_IN_IXSUM; RING_SUB_LZERO]);;

let RH_LOCAL_DATA_PAIRED_MASK_EQ = prove
 (`!(r:A ring) (k:B ring) pr t TT w pa pj pb (rw:idx->real^(2,1)finite_sum).
        rh_bose_law_at r k pr t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        rh_pair_b pj < rh_pair_b pa /\ --(rh_pair_b pb) < rh_pair_b pa
        ==> rh_bose_press k
              (rh_bose_mask r TT
                 (RhMask {ixunit} {ixunit} (\y. {ixunit}) (\y. pa)
                         (\i. rh_pair_dual pb) (\y j. pj))
                 (ring_0 (rh_bose_signals r TT))) pr t
              (rh_bose_weight_rename k (rh_bose_l TT) ixinl w) =
            rh_bose_press k
              (rh_bose_mask_side r
                 (rh_bose_add_tap (rh_bose_add_rows r TT {ixunit} (\u. pa)) pj
                    (rh_signal_var r (rh_bose_l TT) (ixinr ixunit)))
                 (rh_pair_dual pb) {} rw
                 (ring_neg (rh_signal_ring r (rh_bose_l TT)
                              (ixsum (rh_bose_x TT) {ixunit}))
                    (rh_signal_var r (rh_bose_l TT) (ixinr ixunit)))) pr t
              (rh_bose_weight_rename k (rh_bose_l TT) ixinl
                 (rh_bose_weight_rename k (rh_bose_l TT) ixinl w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_LOCAL_DATA_PAIRED_DUMMY_VALID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_LOCAL_DATA_PAIRED_BASE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_bose (r:A ring) (rh_bose_add_rows r TT {ixunit} (\u. pa))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RH_BOSE_ADD_ROWS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose (r:A ring)
      (rh_bose_add_rows r
         (rh_bose_add_tap (rh_bose_add_rows r TT {ixunit} (\u. pa)) pj
            (rh_signal_var r (rh_bose_l TT) (ixinr ixunit))) {} rw)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RH_BOSE_ADD_ROWS]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_bose_signals; RH_LOCAL_DATA_PAIRED_PROJ]) THEN
  SUBGOAL_THEN
   `ring_sub (rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose))
                (ixsum (ixsum (rh_bose_x TT) {ixunit}) {}))
      (rh_signal_rename r (rh_bose_l TT) ixinl
         (ring_neg (rh_signal_ring r (rh_bose_l TT)
                      (ixsum (rh_bose_x TT) {ixunit}))
            (rh_signal_var r (rh_bose_l TT) (ixinr ixunit))))
      (ring_sum (rh_signal_ring r (rh_bose_l TT)
                   (ixsum (ixsum (rh_bose_x TT) {ixunit}) {}))
         {} (\y. rh_signal_var r (rh_bose_l TT) (ixinr y))) =
    rh_signal_rename r (rh_bose_l TT) ixinl
      (ring_neg (rh_signal_ring r (rh_bose_l TT)
                   (ixsum (rh_bose_x TT) {ixunit}))
         (rh_signal_var r (rh_bose_l TT) (ixinr ixunit))) /\
    rh_signal_rename r (rh_bose_l TT) ixinl
      (ring_neg (rh_signal_ring r (rh_bose_l TT)
                   (ixsum (rh_bose_x TT) {ixunit}))
         (rh_signal_var r (rh_bose_l TT) (ixinr ixunit))) IN
    ring_carrier (rh_signal_ring r (rh_bose_l TT)
                    (ixsum (ixsum (rh_bose_x TT) {ixunit}) {}))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_LOCAL_DATA_PAIRED_SIGNAL_INL; RING_SUM_CLAUSES; RING_SUB_RZERO];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_LAW_AT_PRESS_YONEDA THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `ixinl`] THEN
  ASM_REWRITE_TAC[RH_LOCAL_DATA_PAIRED_PROJ; rh_mask_y] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_MASK THEN ASM_REWRITE_TAC[RING_0];
    REWRITE_TAC[rh_bose_mask_side] THEN MATCH_MP_TAC RH_BOSE_ADD_TAP THEN
    ASM_REWRITE_TAC[rh_bose_signals; RH_LOCAL_DATA_PAIRED_PROJ];
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; FINITE_SING];
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; FINITE_SING; FINITE_EMPTY];
    ASM_SMT_TAC[BIJ; INJ; SURJ; TR_BASIC_IN_IXSUM; TR_BASIC_IXSUM_INJ];
    ASM_SMT_TAC[rh_bose_weights; RH_LOCAL_DATA_PAIRED_PROJ;
      RH_LOCAL_DATA_PAIRED_WEIGHT_INL];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_bose_mask; rh_mask_y; rh_mask_row] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_ADD_TAPS_EMBEDS_IFF o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_LOCAL_DATA_PAIRED_DUMMY_TAP; FINITE_INSERT; FINITE_EMPTY;
      rh_bose_signals; RH_LOCAL_DATA_PAIRED_PROJ; RH_MASK_TAP_SIG_IN; rh_mask_y;
      TR_BASIC_IXINL_IN_IXSUM; RH_LOCAL_DATA_PAIRED_SIGNAL_INL; RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[rh_bose_mask_side; RH_LOCAL_DATA_PAIRED_PROJ] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_ADD_TAP_EMBEDS_IFF o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[rh_bose_signals; RH_LOCAL_DATA_PAIRED_PROJ];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_ADD_ROWS_EMBEDS_IFF o
    lhand o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RH_LOCAL_DATA_PAIRED_PROJ; NOT_IN_EMPTY];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_ADD_TAP_EMBEDS_IFF o
    lhand o lhand o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[rh_bose_signals; RH_LOCAL_DATA_PAIRED_PROJ; RH_SIGNAL_VAR;
      TR_BASIC_IXINL_IN_IXSUM; IN_SING];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RH_LOCAL_DATA_PAIRED_DUMMY_TAP; FORALL_IN_INSERT; NOT_IN_EMPTY;
    RH_LOCAL_DATA_PAIRED_PROJ; rh_mask_tap_sig; rh_mask_tap_loc; TR_BASIC_IXCASE;
    TR_BASIC_IXPAIR; RH_MASK_SHARE_NONE; rh_mask_y; rh_mask_head; rh_mask_side;
    rh_bose_signals; RH_LOCAL_DATA_PAIRED_NEG_SHARE] THEN
  ASM_SMT_TAC[RH_SIGNAL_RENAME_RENAME]);;

(* ------------------------------------------------------------------------- *)
(* The phase side over the base is the paired system.                        *)
(* ------------------------------------------------------------------------- *)

let RH_LOCAL_DATA_PAIRED_FORALL_IXSUM = prove
 (`!X Y P. (!x. x IN ixsum X Y ==> P x) <=>
           (!x. x IN X ==> P (ixinl x)) /\ (!y. y IN Y ==> P (ixinr y))`,
  MATCH_ACCEPT_TAC RH_BOSE_FORALL_IXSUM);;

let RH_LOCAL_DATA_PAIRED_FORALL_NUMS2 = prove
 (`!P. (!z. z IN ixnums 2 ==> P z) <=> P (Ixn 0) /\ P (Ixn 1)`,
  ASM_SMT_TAC[TR_BASIC_IN_IXNUMS]);;

let RH_LOCAL_DATA_PAIRED_SWAP = prove
 (`!Xs. BIJ (ixcase (ixcase ixinl (\v. ixinr (Ixn 0))) (\v. ixinr (Ixn 1)))
            (ixsum (ixsum Xs {ixunit}) {ixunit}) (ixsum Xs (ixnums 2))`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ixsum (ixsum Xs {ixunit}) {ixunit}
        ==> ixcase (ixcase ixinl (\v. ixinr (Ixn 0))) (\v. ixinr (Ixn 1)) x IN
            ixsum Xs (ixnums 2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RH_LOCAL_DATA_PAIRED_FORALL_IXSUM; IN_SING; FORALL_UNWIND_THM2;
                TR_BASIC_IXCASE; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IN_IXNUMS] THEN
    MESON_TAC[ARITH_RULE `0 < 2 /\ 1 < 2`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BIJ; INJ; SURJ; BIJECTIVE_ON_LEFT_RIGHT_INVERSE] THEN
  EXISTS_TAC `ixcase (\x. ixinl (ixinl x))
                     (\i. if i = Ixn 0 then ixinl (ixinr ixunit) else ixinr ixunit)` THEN
  REWRITE_TAC[RH_LOCAL_DATA_PAIRED_FORALL_IXSUM; RH_LOCAL_DATA_PAIRED_FORALL_NUMS2;
              IN_SING; FORALL_UNWIND_THM2; TR_BASIC_IXCASE;
              TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IDX_INJ; ARITH_EQ]);;

let RH_LOCAL_DATA_PAIRED_SIDE_EMBEDS_IFF = prove
 (`!(r:A ring) TT VV b Ys s e.
        rh_bose r TT /\ FINITE Ys /\
        (!u v. u IN ixsum (rh_bose_x TT) {ixunit} /\
               v IN ixsum (rh_bose_x TT) {ixunit} /\ e u = e v ==> u = v) /\
        e (ixinr ixunit) IN rh_bose_x VV
        ==> (rh_bose_embeds r (rh_bose_phase_side r TT b Ys s) VV e <=>
             rh_bose_embeds r TT VV (e o ixinl) /\
             rh_bose_row VV (e (ixinr ixunit)) = b /\
             (!y. y IN Ys
                  ==> rh_bose_taps r VV
                        (rh_signal_var r (rh_bose_l TT) (e (ixinr ixunit)))
                        (s y)))`,
  ASM_SMT_TAC[rh_bose_phase_side; RH_BOSE_ADD_ROWS; RH_BOSE_ADD_TAPS_EMBEDS_IFF;
    rh_bose_signals; RH_LOCAL_DATA_PAIRED_PROJ; RH_SIGNAL_VAR; TR_BASIC_IXINL_IN_IXSUM;
    RH_BOSE_ADD_ROWS_EMBEDS_IFF; RH_SIGNAL_RENAME_VAR]);;

let RH_LOCAL_DATA_PAIRED_WEIGHT_EQ = prove
 (`!(r:A ring) (k:B ring) p D Ls Xs w.
        field k /\ ring_char k = 0 /\ rh_local_data_valid r k p D /\
        FINITE Xs /\ w IN ring_carrier (rh_bose_weight_ring k Ls Xs)
        ==> rh_bose_weight_rename k Ls
              (ixcase (ixcase ixinl (\v. ixinr (Ixn 0))) (\v. ixinr (Ixn 1)))
              (rh_local_data_phase_weight r k Ls (ixsum Xs {ixunit}) D 0
                 (ring_neg (rh_signal_ring r Ls (ixsum Xs {ixunit}))
                    (rh_signal_var r Ls (ixinr ixunit)))
                 (rh_bose_weight_rename k Ls ixinl w)) =
            rh_local_data_paired_weight r k Ls Xs D w`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_local_data_phase_weight; rh_local_data_paired_weight] THEN
  MP_TAC(SPEC_ALL RH_LOCAL_DATA_PAIRED_SWAP) THEN
  ABBREV_TAC
   `e = ixcase (ixcase ixinl (\v:idx. ixinr (Ixn 0))) (\v:idx. ixinr (Ixn 1))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ixsum (ixsum Xs {ixunit}) {ixunit}
        ==> (e:idx->idx) x IN ixsum Xs (ixnums 2)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BIJ; INJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. (e:idx->idx) (ixinl (ixinl x)) = ixinl x) /\
    e (ixinl (ixinr ixunit)) = ixinr (Ixn 0) /\ e (ixinr ixunit) = ixinr (Ixn 1)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN REWRITE_TAC[TR_BASIC_IXCASE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ixsum Xs {ixunit}
        ==> ((e:idx->idx) o ixinl) x IN ixsum Xs (ixnums 2)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[o_THM; TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (ixsum Xs {ixunit}) /\ FINITE (ixsum (ixsum Xs {ixunit}) {ixunit})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; FINITE_SING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_neg (rh_signal_ring (r:A ring) (Ls:idx->bool) (ixsum Xs {ixunit}))
      (rh_signal_var r Ls (ixinr ixunit)) IN
    ring_carrier (rh_signal_ring r Ls (ixsum Xs {ixunit})) /\
    rh_signal_rename r Ls ixinl
      (ring_neg (rh_signal_ring (r:A ring) (Ls:idx->bool) (ixsum Xs {ixunit}))
         (rh_signal_var r Ls (ixinr ixunit))) IN
    ring_carrier (rh_signal_ring r Ls (ixsum (ixsum Xs {ixunit}) {ixunit})) /\
    rh_signal_var (r:A ring) Ls (ixinr ixunit) IN
    ring_carrier (rh_signal_ring r Ls (ixsum (ixsum Xs {ixunit}) {ixunit})) /\
    rh_signal_var (r:A ring) Ls (ixinr ixunit) IN
    ring_carrier (rh_signal_ring r Ls (ixsum Xs {ixunit})) /\
    rh_bose_weight_rename (k:B ring) Ls ixinl
      (rh_bose_weight_rename k Ls ixinl (w:idx->(idx->num)->B)) IN
    ring_carrier (rh_bose_weight_ring k Ls (ixsum (ixsum Xs {ixunit}) {ixunit}))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_NEG; RH_SIGNAL_VAR; TR_BASIC_IXINL_IN_IXSUM; IN_SING;
                 RH_LOCAL_DATA_PAIRED_SIGNAL_INL; RH_LOCAL_DATA_PAIRED_WEIGHT_INL];
    ALL_TAC] THEN
  ABBREV_TAC
   `s1 = ring_mul (rh_signal_ring (r:A ring) (Ls:idx->bool)
                    (ixsum (ixsum Xs {ixunit}) {ixunit}))
           (rh_signal_rename r Ls ixinl
              (ring_neg (rh_signal_ring r Ls (ixsum Xs {ixunit}))
                 (rh_signal_var r Ls (ixinr ixunit))))
           (rh_signal_var r Ls (ixinr ixunit))` THEN
  SUBGOAL_THEN
   `(s1:idx->(idx->num)->A) IN
    ring_carrier (rh_signal_ring (r:A ring) (Ls:idx->bool)
                    (ixsum (ixsum Xs {ixunit}) {ixunit})) /\
    rh_signal_vanishes r Ls s1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s1" THEN
    ASM_SIMP_TAC[RING_MUL; RH_SIGNAL_VANISHES_MUL_LEFT; RH_SIGNAL_VANISHES_VAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_local_data_phase (k:B ring) Ls (D:(A,B)rh_local_data) 0
      (s1:idx->(idx->num)->A) IN
    ring_carrier (rh_bose_weight_ring k Ls (ixsum (ixsum Xs {ixunit}) {ixunit}))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_LOCAL_DATA_PHASE_IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `Ls:idx->bool`; `ixsum (ixsum Xs {ixunit}) {ixunit}`;
                 `ixsum Xs (ixnums 2)`; `e:idx->idx`] RH_BOSE_WEIGHT_RENAME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[] THEN BINOP_TAC THENL
   [ASM_SIMP_TAC[ISPECL [`k:B ring`; `Ls:idx->bool`; `Xs:idx->bool`]
                   RH_BOSE_WEIGHT_RENAME_RENAME] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; o_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_LOCAL_DATA_RENAME_PHASE] THEN
  AP_TERM_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> let v = rhs(concl th) in
                     is_var v && fst(dest_var v) = "s1"))) THEN
  MP_TAC(ISPECL [`r:A ring`; `Ls:idx->bool`; `ixsum (ixsum Xs {ixunit}) {ixunit}`;
                 `ixsum Xs (ixnums 2)`; `e:idx->idx`] RH_SIGNAL_RENAME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[] THEN BINOP_TAC THENL
   [ASM_SIMP_TAC[ISPECL [`r:A ring`; `Ls:idx->bool`; `ixsum Xs {ixunit}`]
                   RH_SIGNAL_RENAME_RENAME] THEN
    MP_TAC(ISPECL [`r:A ring`; `Ls:idx->bool`; `ixsum Xs {ixunit}`;
                   `ixsum Xs (ixnums 2)`; `(e:idx->idx) o ixinl`]
                  RH_SIGNAL_RENAME) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_NEG; RH_SIGNAL_RENAME_VAR; o_THM];
    ASM_REWRITE_TAC[RH_SIGNAL_RENAME_VAR]]);;

let RH_LOCAL_DATA_PAIRED_INJ_COMPOSE = prove
 (`!(f:idx->idx) (e:idx->idx) s t.
        BIJ e s t /\ (!x y. x IN t /\ y IN t /\ f x = f y ==> x = y)
        ==> (!x y. x IN s /\ y IN s /\ (f o e) x = (f o e) y ==> x = y)`,
  REWRITE_TAC[BIJ; INJ; o_THM] THEN MESON_TAC[]);;

let RH_LOCAL_DATA_PAIRED_INJ_INL = prove
 (`!(g:idx->idx) X Y.
        (!x y. x IN ixsum X Y /\ y IN ixsum X Y /\ g x = g y ==> x = y)
        ==> (!x y. x IN X /\ y IN X /\ (g o ixinl) x = (g o ixinl) y ==> x = y)`,
  ASM_SMT_TAC[o_THM; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXSUM_INJ]);;

let RH_LOCAL_DATA_PAIRED_PHASE_WEIGHT_IN = prove
 (`!(r:A ring) (k:B ring) p D Ls Xs n z w.
        rh_local_data_valid r k p D /\ FINITE Xs /\
        z IN ring_carrier (rh_signal_ring r Ls Xs) /\
        w IN ring_carrier (rh_bose_weight_ring k Ls Xs)
        ==> rh_local_data_phase_weight r k Ls Xs D n z w IN
            ring_carrier (rh_bose_weight_ring k Ls (ixsum Xs {ixunit}))`,
  ASM_SMT_TAC[rh_local_data_phase_weight; RING_MUL; RH_LOCAL_DATA_PAIRED_WEIGHT_INL;
    RH_LOCAL_DATA_PHASE_IN; RH_LOCAL_DATA_PAIRED_SIGNAL_INL; RH_SIGNAL_VAR;
    TR_BASIC_IXINL_IN_IXSUM]);;

let RH_LOCAL_DATA_PAIRED_PHASE_EQ = prove
 (`!(r:A ring) (k:B ring) p D pr t TT w pa pj pb (s:idx->real^(2,1)finite_sum).
        rh_bose_law_at r k pr t /\ field k /\ ring_char k = 0 /\
        rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT)
        ==> rh_bose_press k
              (rh_bose_phase_side r
                 (rh_bose_add_tap (rh_bose_add_rows r TT {ixunit} (\u. pa)) pj
                    (rh_signal_var r (rh_bose_l TT) (ixinr ixunit)))
                 pb {} s) pr t
              (rh_local_data_phase_weight r k (rh_bose_l TT)
                 (ixsum (rh_bose_x TT) {ixunit}) D 0
                 (ring_neg (rh_signal_ring r (rh_bose_l TT)
                              (ixsum (rh_bose_x TT) {ixunit}))
                    (rh_signal_var r (rh_bose_l TT) (ixinr ixunit)))
                 (rh_bose_weight_rename k (rh_bose_l TT) ixinl w)) =
            rh_bose_press k (rh_bose_paired r TT pa pj pb) pr t
              (rh_local_data_paired_weight r k (rh_bose_l TT) (rh_bose_x TT) D w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_LOCAL_DATA_PAIRED_BASE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_bose_signals; RH_LOCAL_DATA_PAIRED_PROJ]) THEN
  SUBGOAL_THEN
   `rh_bose (r:A ring) (rh_bose_add_rows r TT {ixunit} (\u. pa)) /\
    rh_bose (r:A ring) (rh_bose_add_rows r TT (ixnums 2)
                          (\i. if i = Ixn 1 then pb else pa))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RH_BOSE_ADD_ROWS]; ALL_TAC] THEN
  MP_TAC(SPEC `rh_bose_x (TT:(A)rh_bose)` RH_LOCAL_DATA_PAIRED_SWAP) THEN
  DISCH_TAC THEN
  MATCH_MP_TAC RH_BOSE_LAW_AT_PRESS_YONEDA THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`;
    `ixcase (ixcase ixinl (\v:idx. ixinr (Ixn 0))) (\v:idx. ixinr (Ixn 1))`] THEN
  ASM_REWRITE_TAC[RH_LOCAL_DATA_PAIRED_PROJ] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_bose_phase_side] THEN MATCH_MP_TAC RH_BOSE_ADD_TAPS THEN
    ASM_SIMP_TAC[RH_BOSE_ADD_ROWS; FINITE_EMPTY; NOT_IN_EMPTY];
    ASM_SMT_TAC[rh_bose_paired; RH_BOSE_ADD_TAP; rh_bose_signals;
      RH_LOCAL_DATA_PAIRED_PROJ; RH_SIGNAL_VAR; TR_BASIC_IXINL_IN_IXSUM;
      TR_BASIC_IN_IXNUMS];
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; FINITE_SING];
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; TR_BASIC_FINITE_IXNUMS];
    ASM_SMT_TAC[rh_bose_weights; RH_LOCAL_DATA_PAIRED_PROJ;
      RH_LOCAL_DATA_PAIRED_PHASE_WEIGHT_IN; TR_BASIC_FINITE_IXSUM; FINITE_SING;
      RH_LOCAL_DATA_PAIRED_WEIGHT_INL];
    ASM_SIMP_TAC[RH_LOCAL_DATA_PAIRED_WEIGHT_EQ; GSYM rh_bose_weights];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:idx->idx) (ixinr (Ixn 0)) IN rh_bose_x (VV:(A)rh_bose) /\
    f (ixinr (Ixn 1)) IN rh_bose_x VV`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IN_IXNUMS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v. u IN ixsum (ixsum (rh_bose_x (TT:(A)rh_bose)) {ixunit}) {ixunit} /\
          v IN ixsum (ixsum (rh_bose_x TT) {ixunit}) {ixunit} /\
          ((f:idx->idx) o
           ixcase (ixcase ixinl (\v:idx. ixinr (Ixn 0))) (\v:idx. ixinr (Ixn 1))) u =
          (f o ixcase (ixcase ixinl (\v:idx. ixinr (Ixn 0))) (\v:idx. ixinr (Ixn 1))) v
          ==> u = v`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_LOCAL_DATA_PAIRED_INJ_COMPOSE];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_LOCAL_DATA_PAIRED_SIDE_EMBEDS_IFF o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RH_LOCAL_DATA_PAIRED_PROJ; FINITE_EMPTY] THEN
    ASM_REWRITE_TAC[o_THM; TR_BASIC_IXCASE];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_ADD_TAP_EMBEDS_IFF o
    lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[rh_bose_signals; RH_LOCAL_DATA_PAIRED_PROJ] THEN
    SIMP_TAC[RH_SIGNAL_VAR; TR_BASIC_IXINL_IN_IXSUM; IN_SING];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_ADD_ROWS_EMBEDS_IFF o
    lhand o lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RH_LOCAL_DATA_PAIRED_INJ_INL];
      ASM_REWRITE_TAC[o_THM; TR_BASIC_IXCASE]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[rh_bose_paired] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_ADD_TAP_EMBEDS_IFF o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_bose_signals; RH_LOCAL_DATA_PAIRED_PROJ; RH_SIGNAL_VAR;
     TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IN_IXNUMS];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_ADD_ROWS_EMBEDS_IFF o
    lhand o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXINL_IN_IXSUM];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RH_LOCAL_DATA_PAIRED_FORALL_NUMS2; IN_SING; FORALL_UNWIND_THM2;
    NOT_IN_EMPTY; RH_LOCAL_DATA_PAIRED_PROJ; RH_SIGNAL_RENAME_VAR; o_DEF;
    TR_BASIC_IXCASE; TR_BASIC_IDX_INJ; ARITH_EQ; CONJ_ACI]);;

(* ------------------------------------------------------------------------- *)
(* Balanced dummy masks, and paired-row cancellation.                        *)
(* ------------------------------------------------------------------------- *)

let RH_LOCAL_DATA_PAIRED_BALANCED_DUMMY = prove
 (`!(r:A ring) (k:B ring) p D TT w pa pj pb.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        rh_pair_b pj < rh_pair_b pa /\ --(rh_pair_b pb) < rh_pair_b pa /\
        rh_local_data_balanced r k p D (rh_bose_paired r TT pa pj pb)
          (rh_local_data_paired_weight r k (rh_bose_l TT) (rh_bose_x TT) D w)
        ==> rh_local_data_balanced r k p D
              (rh_bose_mask r TT
                 (RhMask {ixunit} {ixunit} (\y. {ixunit}) (\y. pa)
                         (\i. rh_pair_dual pb) (\y j. pj))
                 (ring_0 (rh_bose_signals r TT)))
              (rh_bose_weight_rename k (rh_bose_l TT) ixinl w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_LOCAL_DATA_PAIRED_BASE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_bose_weight_rename (k:B ring) (rh_bose_l (TT:(A)rh_bose)) ixinl w IN
    ring_carrier
      (rh_bose_weights k
         (rh_bose_add_tap (rh_bose_add_rows (r:A ring) TT {ixunit} (\u. pa)) pj
            (rh_signal_var r (rh_bose_l TT) (ixinr ixunit))))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose_weights; RH_LOCAL_DATA_PAIRED_PROJ;
     RH_LOCAL_DATA_PAIRED_WEIGHT_INL];
    ALL_TAC] THEN
  REWRITE_TAC[rh_local_data_balanced] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] RH_LOCAL_DATA_REL_STEP) o
   GEN_REWRITE_RULE I [rh_local_data_balanced]) THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
      `rh_bose_add_tap (rh_bose_add_rows (r:A ring) TT {ixunit} (\u. pa)) pj
         (rh_signal_var r (rh_bose_l (TT:(A)rh_bose)) (ixinr ixunit))`;
      `ring_neg (rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose))
                   (ixsum (rh_bose_x TT) {ixunit}))
         (rh_signal_var r (rh_bose_l TT) (ixinr ixunit))`;
      `rh_pair_pl pa`; `rh_pair_dual pb`; `{}:idx->bool`;
      `\y:idx. pa:real^(2,1)finite_sum`; `0`;
      `rh_bose_weight_rename (k:B ring) (rh_bose_l (TT:(A)rh_bose)) ixinl w`]
      RH_LOCAL_DATA_EXCHANGE_HOT) THEN
    ASM_REWRITE_TAC[RH_PAIR_PL_APPLY; RH_PAIR_APPLY_ZERO; RH_PAIR_DUAL_B;
                    FINITE_EMPTY] THEN
    REWRITE_TAC[RH_LOCAL_DATA_PAIRED_PROJ] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; FINITE_SING]; ALL_TAC] THEN
    REWRITE_TAC[RH_LOCAL_DATA_LOWERED_DUAL_ZERO; RH_PAIR_DUAL_DUAL] THEN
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
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RH_LOCAL_DATA_PAIRED_MASK_EQ THEN
      ASM_SIMP_TAC[RH_BOSE_LAW];
      ASM_SIMP_TAC[RH_LOCAL_DATA_PAIRED_PHASE_EQ; RH_BOSE_LAW]];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(MESON[LIB_EREAL_LE_REFL] `x = y ==> lib_ereal_le y x`) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_local_data_admissible]) THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `H:pricing`;
      `t:real`; `TT:(A)rh_bose`; `w:idx->(idx->num)->B`;
      `pa:real^(2,1)finite_sum`; `pj:real^(2,1)finite_sum`;
      `pb:real^(2,1)finite_sum`; `\y:idx. pa:real^(2,1)finite_sum`]
      RH_LOCAL_DATA_PAIRED_MASK_EQ) THEN
    ASM_SIMP_TAC[RH_BOSE_LAW] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
      `P:pricing`; `H:pricing`; `t:real`;
      `rh_bose_add_tap (rh_bose_add_rows (r:A ring) TT {ixunit} (\u. pa)) pj
         (rh_signal_var r (rh_bose_l (TT:(A)rh_bose)) (ixinr ixunit))`;
      `rh_pair_dual pb`; `{}:idx->bool`; `\y:idx. pa:real^(2,1)finite_sum`;
      `0`;
      `ring_neg (rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose))
                   (ixsum (rh_bose_x TT) {ixunit}))
         (rh_signal_var r (rh_bose_l TT) (ixinr ixunit))`;
      `rh_bose_weight_rename (k:B ring) (rh_bose_l (TT:(A)rh_bose)) ixinl w`]
      RH_LOCAL_DATA_EXCHANGE_COLD) THEN
    ASM_SIMP_TAC[RH_LOCAL_DATA_PAIRED_PROJ; TR_BASIC_FINITE_IXSUM; FINITE_SING;
      FINITE_EMPTY; RH_BOSE_LAW; RH_PAIR_DUAL_DUAL; RH_LOCAL_DATA_PAIRED_PHASE_EQ]]);;

let RH_LOCAL_DATA_PAIRED_LAW = prove
 (`!(r:A ring) (k:B ring) p D TT w pa pj pb.
        field k /\ ring_char k = 0 /\ rh_bose r TT /\
        FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        prime p /\ rh_local_data_valid r k p D /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        rh_pair_b pj < rh_pair_b pa /\ --(rh_pair_b pb) < rh_pair_b pa /\
        rh_local_data_balanced r k p D (rh_bose_paired r TT pa pj pb)
          (rh_local_data_paired_weight r k (rh_bose_l TT) (rh_bose_x TT) D w)
        ==> rh_local_data_balanced r k p D TT w`,
  ASM_SMT_TAC[RH_LOCAL_DATA_MASK_ZERO_CANCEL; RH_LOCAL_DATA_PAIRED_DUMMY_VALID;
    RH_LOCAL_DATA_PAIRED_BALANCED_DUMMY]);;
