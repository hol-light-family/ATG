(* ========================================================================= *)
(* Reading from applied masks. Each clause share of an applied mask is       *)
(* tapped at its clause (the clause is convex), so the input signal is read  *)
(* at the whole mask profile; in particular after applying a mask or a       *)
(* family of masks.                                                          *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_mask_embedding.ml,                               *)
(* RH/rh_pressure_bose_tap_pl.ml).                                           *)
(*  - That the mask M is applied in the system TT is the hypothesis          *)
(*    rh_mask_applied r M TT j z; the clauses are indexed by                 *)
(*    c IN ixoption (rh_mask_y M), and the share of the clause c is          *)
(*    rh_mask_share r (rh_bose_l TT) (rh_bose_x TT) M j z c.                 *)
(*  - The typing is explicit: rh_mask_valid M, valid systems, z IN           *)
(*    ring_carrier (rh_bose_signals r TT); a family of masks is indexed by   *)
(*    a FINITE set As of idx with valid masks and typed signals.             *)
(*  - After applying a mask the input signal z is renamed along ixinl:       *)
(*    rh_signal_rename r (rh_bose_l TT) ixinl z.                             *)
(*  - RH_MASK_READ_MONO is the monotonicity rule of reads.                   *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_mask_embedding.ml";;
needs "RH/rh_pressure_bose_tap_pl.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_MASK_APPLIED_TAPPED_SHARE = prove
 (`!(r:A ring) M TT j z c.
        rh_mask_valid M /\ rh_mask_applied r M TT j z /\
        c IN ixoption (rh_mask_y M)
        ==> rh_bose_tapped r TT
              (rh_mask_share r (rh_bose_l TT) (rh_bose_x TT) M j z c)
              (rh_mask_clause M c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RH_MASK_IXOPTION_LEMMA] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[RH_MASK_CLAUSE_NONE; RH_MASK_CLAUSE_SOME] THENL
   [ASM_SMT_TAC[rh_mask_head_profile; RH_BOSE_TAPPED_SUP_PRIME; rh_mask_valid;
     RH_BOSE_TAPS_TAPPED; RH_MASK_APPLIED_HEAD];
    ASM_SMT_TAC[rh_mask_side_profile; RH_MASK_SHARE_SOME; RH_BOSE_TAPPED_SUP_PRIME;
      rh_mask_valid; RH_MASK_IXOPTION_LEMMA; RH_BOSE_TAPS_TAPPED;
      RH_MASK_APPLIED_SIDE_FACET]]);;

let RH_MASK_READ_MONO = prove
 (`!(r:A ring) TT z f g.
        rh_bose_read r TT z f /\ rh_pl_le g f ==> rh_bose_read r TT z g`,
  MESON_TAC[RH_BOSE_READ_RULES]);;

let RH_MASK_APPLIED_READ = prove
 (`!(r:A ring) M TT j z.
        rh_bose r TT /\ rh_mask_valid M /\ rh_mask_applied r M TT j z /\
        z IN ring_carrier (rh_bose_signals r TT)
        ==> rh_bose_read r TT z (rh_mask_profile M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `rh_bose_l (TT:(A)rh_bose)`; `rh_bose_x (TT:(A)rh_bose)`;
                 `M:rh_mask`; `j:idx->idx`; `z:idx->(idx->num)->A`]
         RH_MASK_SUM_SHARE) THEN
  ASM_SMT_TAC[rh_bose_signals; rh_mask_applied; RH_BOSE_READ_SUM;
    RH_MASK_IXOPTION_LEMMA; rh_mask_valid; RH_MASK_READ_MONO; RH_BOSE_TAPPED_READ;
    RH_MASK_APPLIED_TAPPED_SHARE; RH_MASK_CLAUSE_NONE; RH_MASK_CLAUSE_SOME;
    RH_MASK_PROFILE_LE_HEAD; RH_MASK_PROFILE_LE_SIDE]);;

let RH_BOSE_READ_MASK = prove
 (`!(r:A ring) TT M z.
        rh_bose r TT /\ rh_mask_valid M /\
        z IN ring_carrier (rh_bose_signals r TT)
        ==> rh_bose_read r (rh_bose_mask r TT M z)
              (rh_signal_rename r (rh_bose_l TT) ixinl z)
              (rh_mask_profile M)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_MASK_APPLIED_READ THEN
  EXISTS_TAC `ixinr` THEN
  ASM_SIMP_TAC[RH_BOSE_MASK; RH_BOSE_APPLIED_MASK; rh_bose_signals; rh_bose_mask;
    rh_bose_add_taps; rh_bose_add_rows; rh_bose_l; rh_bose_label; rh_bose_x] THEN
  REWRITE_TAC[GSYM rh_bose_l] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT)` THEN
  ASM_SMT_TAC[rh_bose_signals; RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM]);;

let RH_BOSE_READ_MASKS = prove
 (`!(r:A ring) TT As M z i.
        rh_bose r TT /\ FINITE As /\
        (!i. i IN As ==> rh_mask_valid (M i) /\
                         z i IN ring_carrier (rh_bose_signals r TT)) /\
        i IN As
        ==> rh_bose_read r (rh_bose_masks r TT As M z)
              (rh_signal_rename r (rh_bose_l TT) ixinl (z i))
              (rh_mask_profile (M i))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_MASK_APPLIED_READ THEN
  EXISTS_TAC `\y:idx. ixinr (ixpair i y)` THEN
  ASM_SIMP_TAC[RH_BOSE_MASKS; RH_BOSE_APPLIED_MASKS; rh_bose_signals; rh_bose_masks;
    rh_bose_add_taps; rh_bose_add_rows; rh_bose_l; rh_bose_label; rh_bose_x] THEN
  REWRITE_TAC[GSYM rh_bose_l] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT)` THEN
  ASM_SMT_TAC[rh_bose_signals; RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM]);;
