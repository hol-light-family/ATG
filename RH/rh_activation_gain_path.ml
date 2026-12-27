(* ========================================================================= *)
(* Cheap extensions by auxiliary masks. A path from TT to UU adjoins masks   *)
(* one at a time, each mask read below a profile g with the mask profile     *)
(* below g at the origin, the normalized costs (integrals of the positive    *)
(* part of the mask profile minus g, uniformly in t > 0) adding up to at     *)
(* most eps; e is the inclusion of the old rows.                             *)
(*                                                                           *)
(*   rh_bose_path r TT UU e eps          a path from TT to UU                *)
(*   RH_BOSE_PATH_MONO, RH_BOSE_PATH_EMBEDS, RH_BOSE_PATH_FINITE             *)
(*   RH_BOSE_PATH_BOSE     a path from a valid system ends at a valid system *)
(*   RH_BOSE_PATH_L        paths keep the label set                          *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_defs.ml, RH/rh_pressure_mask_apply.ml,      *)
(* RH/rh_pressure_measure_defs.ml).                                          *)
(*  - Bose systems over the coefficient ring r:A ring are (A)rh_bose with    *)
(*    rows a set of idx, so the row maps e are functions idx->idx: I for     *)
(*    the path without a mask, ixinl (the old rows of rh_bose_mask r TT M z) *)
(*    for one mask, d o e for two paths in a row.                            *)
(*  - The reading below g is rh_bose_read r TT z g; the values at x of the   *)
(*    mask profile and of g are rh_pl_fun (rh_mask_profile M) x and          *)
(*    rh_pl_fun g x (the origin is vec 0), the positive part is              *)
(*    max ... (&0), and the integral against the Bose measure at t is        *)
(*    rh_bose_integral t (0 for non-integrable functions).                   *)
(*  - The rule for one mask has the hypotheses rh_mask_valid M and           *)
(*    z IN ring_carrier (rh_bose_signals r TT). The validity of the system,  *)
(*    rh_bose r TT, is a hypothesis of RH_BOSE_PATH_EMBEDS; the hypothesis   *)
(*    of RH_BOSE_PATH_FINITE is FINITE (rh_bose_x TT).                       *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_mask_apply.ml";;
needs "RH/rh_pressure_measure_defs.ml";;
needs "RH/rh_pressure_bose_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_BOSE_PATH_RULES,RH_BOSE_PATH_INDUCT,RH_BOSE_PATH_CASES =
 new_inductive_definition
 `(!(TT:(A)rh_bose) eps.
       &0 <= eps ==> rh_bose_path (r:A ring) TT TT I eps) /\
  (!(TT:(A)rh_bose) M z g eps.
       rh_mask_valid M /\ z IN ring_carrier (rh_bose_signals r TT) /\
       rh_bose_read r TT z g /\
       rh_pl_fun (rh_mask_profile M) (vec 0) < rh_pl_fun g (vec 0) /\
       (!t. &0 < t
            ==> rh_bose_integral t
                  (\x. max (rh_pl_fun (rh_mask_profile M) x - rh_pl_fun g x)
                           (&0)) <= eps)
       ==> rh_bose_path r TT (rh_bose_mask r TT M z) ixinl eps) /\
  (!(TT:(A)rh_bose) UU VV e d eps dl.
       rh_bose_path r TT UU e eps /\ rh_bose_path r UU VV d dl
       ==> rh_bose_path r TT VV (d o e) (eps + dl))`;;

let RH_BOSE_PATH_MONO = prove
 (`!(r:A ring) (TT:(A)rh_bose) UU e eps dl.
        rh_bose_path r TT UU e eps /\ eps <= dl
        ==> rh_bose_path r TT UU e dl`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_bose_path (r:A ring) UU UU I (dl - eps)` ASSUME_TAC THENL
   [MATCH_MP_TAC(CONJUNCT1(SPEC_ALL RH_BOSE_PATH_RULES)) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_BOSE_PATH_RULES; I_O_ID]);;

let RH_BOSE_PATH_L = prove
 (`!(r:A ring) (TT:(A)rh_bose) UU e eps.
        rh_bose_path r TT UU e eps ==> rh_bose_l UU = rh_bose_l TT`,
  GEN_TAC THEN MATCH_MP_TAC RH_BOSE_PATH_INDUCT THEN
  ASM_SMT_TAC[rh_bose_mask; rh_bose_add_taps; rh_bose_add_rows; rh_bose_l;
              rh_bose_label]);;

let RH_BOSE_PATH_BOSE = prove
 (`!(r:A ring) (TT:(A)rh_bose) UU e eps.
        rh_bose r TT /\ rh_bose_path r TT UU e eps ==> rh_bose r UU`,
  GEN_TAC THEN ONCE_REWRITE_TAC[TAUT `a /\ b ==> c <=> b ==> a ==> c`] THEN
  MATCH_MP_TAC RH_BOSE_PATH_INDUCT THEN SIMP_TAC[RH_BOSE_MASK]);;

let RH_ACTIVATION_GAIN_PATH_EMBEDS_MASK = prove
 (`!(r:A ring) TT M z.
        rh_bose r TT /\ rh_mask_valid M /\
        z IN ring_carrier (rh_bose_signals r TT)
        ==> rh_bose_embeds r TT (rh_bose_mask r TT M z) ixinl`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_mask] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM(CONJUNCT1(ISPEC `ixinl` I_O_ID))] THEN
  MATCH_MP_TAC RH_BOSE_EMBEDS_TRANS THEN
  EXISTS_TAC `rh_bose_add_rows (r:A ring) TT (rh_mask_y M) (rh_mask_row M)` THEN
  ASM_SIMP_TAC[RH_BOSE_ADD_ROWS; RH_BOSE_EMBEDS_ADD_ROWS] THEN
  MATCH_MP_TAC RH_BOSE_EMBEDS_ADD_TAPS THEN ASM_SIMP_TAC[RH_BOSE_ADD_ROWS] THEN
  CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[rh_mask_valid]) THEN ASM_SIMP_TAC[rh_mask_tap;
      TR_BASIC_FINITE_IXSUM; TR_BASIC_FINITE_IXSIGMA];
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

let RH_ACTIVATION_GAIN_PATH_BOSE_EMBEDS = prove
 (`!(r:A ring) (TT:(A)rh_bose) UU e eps.
        rh_bose_path r TT UU e eps
        ==> rh_bose r TT ==> rh_bose r UU /\ rh_bose_embeds r TT UU e`,
  GEN_TAC THEN MATCH_MP_TAC RH_BOSE_PATH_INDUCT THEN
  ASM_SMT_TAC[RH_BOSE_EMBEDS_REFL; RH_ACTIVATION_GAIN_PATH_EMBEDS_MASK; RH_BOSE_MASK;
              RH_BOSE_EMBEDS_TRANS]);;

let RH_BOSE_PATH_EMBEDS = prove
 (`!(r:A ring) (TT:(A)rh_bose) UU e eps.
        rh_bose r TT /\ rh_bose_path r TT UU e eps
        ==> rh_bose_embeds r TT UU e`,
  MESON_TAC[RH_ACTIVATION_GAIN_PATH_BOSE_EMBEDS]);;

let RH_BOSE_PATH_FINITE = prove
 (`!(r:A ring) (TT:(A)rh_bose) UU e eps.
        FINITE (rh_bose_x TT) /\ rh_bose_path r TT UU e eps
        ==> FINITE (rh_bose_x UU)`,
  GEN_TAC THEN ONCE_REWRITE_TAC[TAUT `a /\ b ==> c <=> b ==> a ==> c`] THEN
  MATCH_MP_TAC RH_BOSE_PATH_INDUCT THEN
  SIMP_TAC[rh_bose_mask; rh_bose_add_taps; rh_bose_add_rows; rh_bose_x; rh_mask_valid;
    TR_BASIC_FINITE_IXSUM]);;
