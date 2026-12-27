(* ========================================================================= *)
(* Applying a mask to a signal z of a Bose system: new rows (the mask rows)  *)
(* and new taps (the head facets read z minus the sum of the new rows, the   *)
(* side facets read the new rows); applying a finite family of masks in      *)
(* parallel.                                                                 *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_mask_basic.ml, RH/rh_pressure_bose_defs.ml).     *)
(*  - The clause indices are the idx format ixoption (rh_mask_y M) (ixnone,  *)
(*    ixsome y, the value HD (ixlist c) of c = ixsome y); a definition by    *)
(*    cases on them is a conditional on c = ixnone. The tap indices are      *)
(*    rh_mask_tap M = ixsum I (ixsigma Y J), with ixcase for definitions by  *)
(*    cases.                                                                 *)
(*  - The shares and the tap signals (signals in an ambient system with      *)
(*    rows X, labels L) take the label and row sets:                         *)
(*    rh_mask_share r Ls Xs M j z and rh_mask_tap_sig r Ls Xs M j z, with    *)
(*    the ring operations of rh_signal_ring r Ls Xs. The map j sends         *)
(*    rh_mask_y M into Xs (a hypothesis where needed).                       *)
(*  - The system with the mask applied is rh_bose_mask r TT M z, rows        *)
(*    ixsum (rh_bose_x TT) (rh_mask_y M); with a family of masks over a      *)
(*    finite set As of idx applied it is rh_bose_masks r TT As M z, the new  *)
(*    rows ixsigma As (\i. rh_mask_y (M i)) and the new taps                 *)
(*    ixsigma As (\i. rh_mask_tap (M i)). They are valid Bose systems by     *)
(*    RH_BOSE_MASK and RH_BOSE_MASKS.                                        *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_defs.ml";;
needs "RH/rh_pressure_mask_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_mask_share = new_definition
 `rh_mask_share (r:A ring) (Ls:idx->bool) (Xs:idx->bool) (M:rh_mask)
                (j:idx->idx) (z:idx->(idx->num)->A) =
    \c. if c = ixnone
        then ring_sub (rh_signal_ring r Ls Xs) z
               (ring_sum (rh_signal_ring r Ls Xs) (rh_mask_y M)
                  (\y. rh_signal_var r Ls (j y)))
        else rh_signal_var r Ls (j (HD (ixlist c)))`;;

let RH_MASK_SHARE_NONE = prove
 (`!(r:A ring) Ls Xs M j z.
        rh_mask_share r Ls Xs M j z ixnone =
        ring_sub (rh_signal_ring r Ls Xs) z
          (ring_sum (rh_signal_ring r Ls Xs) (rh_mask_y M)
             (\y. rh_signal_var r Ls (j y)))`,
  REWRITE_TAC[rh_mask_share]);;

let RH_MASK_SHARE_SOME = prove
 (`!(r:A ring) Ls Xs M j (z:idx->(idx->num)->A) y.
        rh_mask_share r Ls Xs M j z (ixsome y) = rh_signal_var r Ls (j y)`,
  REWRITE_TAC[rh_mask_share; TR_BASIC_IXOPTION_INJ] THEN
  REWRITE_TAC[ixsome; ixlist; HD]);;

let RH_MASK_SUM_SHARE = prove
 (`!(r:A ring) Ls Xs M j z.
        rh_mask_valid M /\ (!y. y IN rh_mask_y M ==> j y IN Xs) /\
        z IN ring_carrier (rh_signal_ring r Ls Xs)
        ==> ring_sum (rh_signal_ring r Ls Xs) (ixoption (rh_mask_y M))
                     (rh_mask_share r Ls Xs M j z) = z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (rh_mask_y M)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_mask_valid]; ALL_TAC] THEN
  ASM_SIMP_TAC[ixoption; RING_SUM_CLAUSES; FINITE_IMAGE; IN_IMAGE;
    GSYM TR_BASIC_IXOPTION_INJ; RH_MASK_SHARE_NONE] THEN
  W(fun (asl,w) -> MP_TAC(ISPECL
     [`rh_signal_ring (r:A ring) (Ls:idx->bool) (Xs:idx->bool)`; `ixsome`;
      `rh_mask_share (r:A ring) Ls Xs M j z`; `rh_mask_y M`] RING_SUM_IMAGE)) THEN
  ANTS_TAC THENL [SIMP_TAC[TR_BASIC_IXOPTION_INJ]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[o_DEF; RH_MASK_SHARE_SOME; RING_SUB;
    RING_RULE `ring_add r (ring_sub r (x:A) y) y = x`; RING_SUM]);;

let rh_mask_tap_sig = new_definition
 `rh_mask_tap_sig (r:A ring) (Ls:idx->bool) (Xs:idx->bool) (M:rh_mask)
                  (j:idx->idx) (z:idx->(idx->num)->A) =
    ixcase (\i. rh_mask_share r Ls Xs M j z ixnone)
           (\q. rh_signal_var r Ls (j (ixfst q)))`;;

let rh_bose_mask = new_definition
 `rh_bose_mask (r:A ring) (TT:(A)rh_bose) (M:rh_mask)
               (z:idx->(idx->num)->A) =
    rh_bose_add_taps (rh_bose_add_rows r TT (rh_mask_y M) (rh_mask_row M))
      (rh_mask_tap M) (rh_mask_tap_loc M)
      (rh_mask_tap_sig r (rh_bose_l TT) (ixsum (rh_bose_x TT) (rh_mask_y M)) M
         ixinr (rh_signal_rename r (rh_bose_l TT) ixinl z))`;;

let rh_bose_masks = new_definition
 `rh_bose_masks (r:A ring) (TT:(A)rh_bose) (As:idx->bool) (M:idx->rh_mask)
                (z:idx->idx->(idx->num)->A) =
    rh_bose_add_taps
      (rh_bose_add_rows r TT (ixsigma As (\i. rh_mask_y (M i)))
         (\y. rh_mask_row (M (ixfst y)) (ixsnd y)))
      (ixsigma As (\i. rh_mask_tap (M i)))
      (\t. rh_mask_tap_loc (M (ixfst t)) (ixsnd t))
      (\t. rh_mask_tap_sig r (rh_bose_l TT)
             (ixsum (rh_bose_x TT) (ixsigma As (\i. rh_mask_y (M i))))
             (M (ixfst t)) (\y. ixinr (ixpair (ixfst t) y))
             (rh_signal_rename r (rh_bose_l TT) ixinl (z (ixfst t))) (ixsnd t))`;;

let RH_MASK_TAP_SIG_IN = prove
 (`!(r:A ring) Ls Xs M j z t.
        (!y. y IN rh_mask_y M ==> j y IN Xs) /\
        z IN ring_carrier (rh_signal_ring r Ls Xs) /\ t IN rh_mask_tap M
        ==> rh_mask_tap_sig r Ls Xs M j z t IN
            ring_carrier (rh_signal_ring r Ls Xs)`,
  REWRITE_TAC[rh_mask_tap; TR_BASIC_IN_IXSUM; TR_BASIC_IN_IXSIGMA] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_mask_tap_sig; TR_BASIC_IXCASE; TR_BASIC_IXPAIR; RH_MASK_SHARE_NONE;
    RING_SUB; RING_SUM; RH_SIGNAL_VAR]);;

let RH_BOSE_MASK = prove
 (`!(r:A ring) TT M z.
        rh_bose r TT /\ rh_mask_valid M /\
        z IN ring_carrier (rh_bose_signals r TT)
        ==> rh_bose r (rh_bose_mask r TT M z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_mask] THEN
  MATCH_MP_TAC RH_BOSE_ADD_TAPS THEN
  ASM_SIMP_TAC[RH_BOSE_ADD_ROWS] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[rh_mask_valid; rh_mask_tap; TR_BASIC_FINITE_IXSUM;
     TR_BASIC_FINITE_IXSIGMA];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_bose_signals; rh_bose_add_rows; rh_bose_l; rh_bose_label;
              rh_bose_x] THEN
  REWRITE_TAC[GSYM rh_bose_l] THEN
  MATCH_MP_TAC RH_MASK_TAP_SIG_IN THEN
  ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT)` THEN
  ASM_SMT_TAC[rh_bose_signals; RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM]);;

let RH_BOSE_MASKS = prove
 (`!(r:A ring) TT As M z.
        rh_bose r TT /\ FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i. i IN As ==> z i IN ring_carrier (rh_bose_signals r TT))
        ==> rh_bose r (rh_bose_masks r TT As M z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_masks] THEN
  MATCH_MP_TAC RH_BOSE_ADD_TAPS THEN
  ASM_SIMP_TAC[RH_BOSE_ADD_ROWS] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXSIGMA; rh_mask_tap; TR_BASIC_FINITE_IXSUM;
     rh_mask_valid];
    ALL_TAC] THEN
  REWRITE_TAC[TR_BASIC_IN_IXSIGMA] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[TR_BASIC_IXPAIR; rh_bose_signals; rh_bose_add_rows; rh_bose_l;
    rh_bose_label; rh_bose_x] THEN
  REWRITE_TAC[GSYM rh_bose_l] THEN
  MATCH_MP_TAC RH_MASK_TAP_SIG_IN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXPAIR_IN_IXSIGMA];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT)` THEN
  ASM_SMT_TAC[rh_bose_signals; RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM]);;
