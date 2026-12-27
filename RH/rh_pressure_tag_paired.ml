(* ========================================================================= *)
(* Pressure invariances on paired rows (rows u, v at pa, pb, a tap of u at   *)
(* pj): translating u, v in the weight by signals tapped at the requisite    *)
(* pairs (RH_PAIRED_TRANSLATION_PRESS_SHIFT), and scaling u, v in the        *)
(* weight with the corresponding intercept adjustments                       *)
(* (RH_PAIRED_TRANSLATION_PRESS_RESCALE).                                    *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_exchange_defs.ml,                                *)
(* RH/rh_pressure_tag_rescale.ml, RH/rh_pressure_bose_law.ml,                *)
(* RH/rh_pressure_bose_shift_basic.ml, RH/rh_pressure_bose_api.ml).          *)
(*  - The paired system is rh_bose_paired r TT pa pj pb: its two new rows    *)
(*    are ixnums 2 (Ixn 0 is the row u, Ixn 1 the row v); the translating    *)
(*    signals are z:idx->... typed on ixnums 2 (z (Ixn 0), z (Ixn 1)); the   *)
(*    weight w is in rh_bose_weight_ring k (rh_bose_l TT)                    *)
(*    (ixsum (rh_bose_x TT) (ixnums 2)).                                     *)
(*  - The translated weight is rh_bose_weight_shift k (rh_bose_l TT)         *)
(*    (\i. rh_signal_map (rh_bose_l TT) (rh_pricing_map pr) (z i)) w, as in  *)
(*    the shift condition of rh_bose_law_at; the constant coefficients of    *)
(*    the signals vanish by z i l monomial_1 = ring_0 r.                     *)
(*  - The scaling factors are rh_paired_translation_factors k a b (ring_1 k  *)
(*    on the rows of TT, a on the row u, b on the row v); the multiple of a  *)
(*    variable by c i is poly_mul k (poly_const k (c i)) (poly_var k i); the *)
(*    rescalings of power series and of weights are rh_mv_rescale and        *)
(*    rh_bose_weight_rescale (RH/rh_pressure_tag_rescale.ml).                *)
(*  - The Bose law is not a hypothesis (the theorem RH_BOSE_LAW of           *)
(*    RH/rh_pressure_bose_proof.ml, cited in the proof of                    *)
(*    RH_TAG_PAIRED_SHIFT_LE); the typing is explicit (valid system and      *)
(*    pricing, FINITE labels and rows, signals and weights in their rings,   *)
(*    scalars in the carrier of k).                                          *)
(*  - Auxiliary lemmas: RH_TAG_PAIRED_RESTORE, _SHIFT_LE, with _FACTS (the   *)
(*    components of the paired system; also used in                          *)
(*    RH/rh_pressure_tag_proof.ml), _SHIFT_FIELDS, _SHIFT_VAR_POWSER,        *)
(*    _MV_SUBST_LOCAL, and _WEIGHT_SHIFT_IN (it stands in                    *)
(*    RH/rh_pressure_bose_shift_basic.ml), _WEIGHT_SHIFT_LOCAL (row          *)
(*    translations of weights stay in the weight ring and depend only on the *)
(*    translating signals of the new rows) and _CONST_ONE.                   *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 17 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_exchange_defs.ml";;
needs "RH/rh_pressure_tag_rescale.ml";;
needs "RH/rh_pressure_bose_law.ml";;
needs "RH/rh_pressure_bose_shift_basic.ml";;
needs "RH/rh_pressure_bose_api.ml";;
needs "RH/rh_pressure_bose_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Translations.                                                             *)
(* ------------------------------------------------------------------------- *)

let RH_PAIRED_TRANSLATION_EMBEDS = prove
 (`!(r:A ring) TT pa pj pb.
        rh_bose r TT
        ==> rh_bose_embeds r TT (rh_bose_paired r TT pa pj pb) ixinl`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_paired] THEN
  SUBGOAL_THEN `ixinl = I o ixinl` SUBST1_TAC THENL [REWRITE_TAC[I_O_ID]; ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_EMBEDS_TRANS THEN
  EXISTS_TAC `rh_bose_add_rows (r:A ring) TT (ixnums 2)
                (\i. if i = Ixn 1 then pb else pa)` THEN
  ASM_SIMP_TAC[RH_BOSE_EMBEDS_ADD_ROWS; RH_BOSE_ADD_ROWS; rh_bose_add_tap] THEN
  ASM_SMT_TAC[RH_BOSE_EMBEDS_ADD_TAPS; RH_BOSE_ADD_ROWS; FINITE_SING; rh_bose_signals;
    rh_bose_add_rows; rh_bose_l; rh_bose_label; rh_bose_x; RH_SIGNAL_VAR; TR_BASIC_IXINL_IN_IXSUM;
    TR_BASIC_IN_IXNUMS]);;

let RH_TAG_PAIRED_SHIFT_VAR_POWSER = prove
 (`!(k:B ring) Ls z i l.
        l IN Ls
        ==> rh_signal_shift_var k Ls z i l IN ring_carrier (powser_ring k (:idx))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_signal_shift_var; ixcase; CONJUNCT1 POWSER_RING_CLAUSES;
              IN_ELIM_THM; SUBSET_UNIV] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[RH_SIGNAL_VAR_APPLY; RING_POWERSERIES_VAR; RH_SIGNAL_RING;
               RESTRICTION; RING_POWERSERIES_ADD; RH_SIGNAL_RENAME_APPLY;
               RH_MV_RENAME_POWERSERIES]);;

let RH_TAG_PAIRED_MV_SUBST_LOCAL = prove
 (`!(r:A ring) (Zs:X->bool) (a1:X->(X->num)->A) a2 f.
        (!x. x IN Zs ==> a1 x = a2 x) /\
        (!x. a1 x IN ring_carrier (powser_ring r (:X))) /\
        (!x. a2 x IN ring_carrier (powser_ring r (:X))) /\
        f IN ring_carrier (powser_ring r Zs)
        ==> rh_mv_subst r a1 f = rh_mv_subst r a2 f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_mv_subst; FUN_EQ_THM] THEN
  X_GEN_TAC `m:X->num` THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `n:X->num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_CASES_TAC `(f:(X->num)->A) n = ring_0 r` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!a:X->(X->num)->A. (!x. a x IN ring_carrier (powser_ring r (:X)))
        ==> ring_product (powser_ring r (:X)) (monomial_vars n)
              (\x. ring_pow (powser_ring r (:X)) (a x) ((n:X->num) x)) m IN
            ring_carrier r`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`powser_ring (r:A ring) (:X)`; `monomial_vars (n:X->num)`;
                     `\x. ring_pow (powser_ring (r:A ring) (:X)) ((a:X->(X->num)->A) x) ((n:X->num) x)`]
        RING_PRODUCT) THEN
      ASM_SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; ring_powerseries];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
  X_GEN_TAC `x:X` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `(f:(X->num)->A) IN ring_carrier (powser_ring r Zs)` THEN
  REWRITE_TAC[CONJUNCT1 POWSER_RING_CLAUSES; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RH_TAG_RESCALE_POLY_VARS_IN]);;

let RH_TAG_PAIRED_WEIGHT_SHIFT_LOCAL = prove
 (`!(k:B ring) Ls Xs Ys z1 z2 w.
        (!y. y IN Ys ==> z1 y = z2 y) /\
        w IN ring_carrier (rh_bose_weight_ring k Ls (ixsum Xs Ys))
        ==> rh_bose_weight_shift k Ls z1 w = rh_bose_weight_shift k Ls z2 w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RH_BOSE_WEIGHT_RING; IN_ELIM_THM] THEN
  STRIP_TAC THEN REWRITE_TAC[rh_bose_weight_shift; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_TAG_PAIRED_MV_SUBST_LOCAL THEN
  EXISTS_TAC `ixsum (Xs:idx->bool) Ys` THEN
  ASM_SIMP_TAC[RH_TAG_PAIRED_SHIFT_VAR_POWSER; TR_BASIC_IN_IXSUM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_signal_shift_var; TR_BASIC_IXCASE]);;

let RH_TAG_PAIRED_SHIFT_FIELDS = prove
 (`!(r:A ring) TT z.
        rh_bose_label (rh_bose_shift r TT z) = rh_bose_label TT /\
        rh_bose_l (rh_bose_shift r TT z) = rh_bose_l TT /\
        rh_bose_x (rh_bose_shift r TT z) = rh_bose_x TT /\
        rh_bose_row (rh_bose_shift r TT z) = rh_bose_row TT /\
        rh_bose_i (rh_bose_shift r TT z) = rh_bose_i TT /\
        rh_bose_loc (rh_bose_shift r TT z) = rh_bose_loc TT /\
        (!i. i IN rh_bose_i TT
             ==> rh_bose_tap (rh_bose_shift r TT z) i =
                 rh_signal_shift r (rh_bose_l TT) z (rh_bose_tap TT i))`,
  ASM_SIMP_TAC[rh_bose_shift; rh_bose_label; rh_bose_l; rh_bose_x; rh_bose_row; rh_bose_i;
    rh_bose_loc; rh_bose_tap; RESTRICTION]);;

let RH_TAG_PAIRED_FACTS = prove
 (`!(r:A ring) TT pa pj pb.
        rh_bose r TT
        ==> rh_bose r (rh_bose_paired r TT pa pj pb) /\
            rh_bose_label (rh_bose_paired r TT pa pj pb) = rh_bose_label TT /\
            rh_bose_l (rh_bose_paired r TT pa pj pb) = rh_bose_l TT /\
            rh_bose_x (rh_bose_paired r TT pa pj pb) =
              ixsum (rh_bose_x TT) (ixnums 2) /\
            rh_bose_row (rh_bose_paired r TT pa pj pb) (ixinr (Ixn 0)) = pa /\
            rh_bose_row (rh_bose_paired r TT pa pj pb) (ixinr (Ixn 1)) = pb /\
            (!x. x IN rh_bose_x TT
                 ==> rh_bose_row (rh_bose_paired r TT pa pj pb) (ixinl x) =
                     rh_bose_row TT x) /\
            rh_bose_i (rh_bose_paired r TT pa pj pb) = ixsum (rh_bose_i TT) {ixunit} /\
            (!i. i IN rh_bose_i TT
                 ==> rh_bose_tap (rh_bose_paired r TT pa pj pb) (ixinl i) =
                     rh_signal_rename r (rh_bose_l TT) ixinl (rh_bose_tap TT i) /\
                     rh_bose_loc (rh_bose_paired r TT pa pj pb) (ixinl i) =
                     rh_bose_loc TT i) /\
            rh_bose_tap (rh_bose_paired r TT pa pj pb) (ixinr ixunit) =
              rh_signal_var r (rh_bose_l TT) (ixinr (Ixn 0)) /\
            rh_bose_loc (rh_bose_paired r TT pa pj pb) (ixinr ixunit) = pj /\
            rh_bose_embeds r TT (rh_bose_paired r TT pa pj pb) ixinl`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_PAIRED_TRANSLATION_EMBEDS] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[rh_bose_paired; RH_BOSE_ADD_TAP; RH_BOSE_ADD_ROWS; rh_bose_signals;
      rh_bose_add_rows; rh_bose_l; rh_bose_label; rh_bose_x; RH_SIGNAL_VAR; TR_BASIC_IXINL_IN_IXSUM;
      TR_BASIC_IN_IXNUMS];
    ALL_TAC] THEN
  REWRITE_TAC[rh_bose_paired; rh_bose_add_tap; rh_bose_add_taps; rh_bose_add_rows;
              rh_bose_l; rh_bose_label; rh_bose_x; rh_bose_row; rh_bose_i;
              rh_bose_loc; rh_bose_tap] THEN
  ASM_SMT_TAC[RESTRICTION; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE; TR_BASIC_IN_IXNUMS]);;

let RH_TAG_PAIRED_RESTORE = prove
 (`!(r:A ring) TT pa pj pb z.
        rh_bose r TT /\
        (!i. i IN ixnums 2 ==> z i IN ring_carrier (rh_bose_signals r TT)) /\
        rh_bose_taps r TT (z (Ixn 0)) pj
        ==> rh_bose_embeds r TT
              (rh_bose_shift r (rh_bose_paired r TT pa pj pb) z) ixinl /\
            rh_bose_embeds r (rh_bose_paired r TT pa pj pb)
              (rh_bose_shift r (rh_bose_paired r TT pa pj pb) z) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_TAG_PAIRED_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `PP = rh_bose_paired (r:A ring) TT pa pj pb` THEN
  MP_TAC(ISPECL [`r:A ring`; `PP:(A)rh_bose`; `z:idx->idx->(idx->num)->A`]
    RH_TAG_PAIRED_SHIFT_FIELDS) THEN
  STRIP_TAC THEN
  ABBREV_TAC `SS = rh_bose_shift (r:A ring) PP z` THEN
  SUBGOAL_THEN
   `!y. y IN ixnums 2
        ==> (z:idx->idx->(idx->num)->A) y IN
            ring_carrier (rh_signal_ring r (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT))`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_bose_signals]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN rh_bose_i (TT:(A)rh_bose)
        ==> rh_bose_tap (SS:(A)rh_bose) (ixinl i) =
            rh_signal_rename (r:A ring) (rh_bose_l TT) ixinl (rh_bose_tap TT i)`
  (LABEL_TAC "ren") THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[TR_BASIC_IXINL_IN_IXSUM] THEN
    MATCH_MP_TAC RH_SIGNAL_SHIFT_RENAME THEN ASM_SMT_TAC[rh_bose; rh_bose_signals];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_bose_embeds (r:A ring) TT SS ixinl` ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_bose_embeds; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXSUM_INJ; RH_VIEW_LE_REFL] THEN
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN `rh_bose_loc (TT:(A)rh_bose) i = rh_bose_loc (SS:(A)rh_bose) (ixinl i)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "ren" (SUBST1_TAC o SYM o C MATCH_MP
      (ASSUME `i IN rh_bose_i (TT:(A)rh_bose)`)) THEN
    MATCH_MP_TAC RH_BOSE_TAPS_TAP_RULE THEN
    ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `rh_bose (r:A ring) SS` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_SHIFT];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_EMBEDS_ID THEN ASM_REWRITE_TAC[RH_VIEW_LE_REFL] THEN
  X_GEN_TAC `i:idx` THEN REWRITE_TAC[TR_BASIC_IN_IXSUM; IN_SING] THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `x:idx` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
    (X_CHOOSE_THEN `y:idx` (fun th -> SUBST1_TAC(CONJUNCT2 th) THEN
                                      SUBST1_TAC(CONJUNCT1 th)))) THENL
   [SUBGOAL_THEN `rh_bose_tap (PP:(A)rh_bose) (ixinl x) = rh_bose_tap (SS:(A)rh_bose) (ixinl x) /\
                  rh_bose_loc PP (ixinl x) = rh_bose_loc SS (ixinl x)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC RH_BOSE_TAPS_TAP_RULE THEN
    ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `rh_bose_tap (SS:(A)rh_bose) (ixinr ixunit) =
    ring_add (rh_bose_signals (r:A ring) SS)
      (rh_signal_var r (rh_bose_l (TT:(A)rh_bose)) (ixinr (Ixn 0)))
      (rh_signal_rename r (rh_bose_l TT) ixinl ((z:idx->idx->(idx->num)->A) (Ixn 0)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_IXINL_IN_IXSUM; IN_SING] THEN
    MP_TAC(ISPECL [`r:A ring`; `rh_bose_l (TT:(A)rh_bose)`; `rh_bose_x (TT:(A)rh_bose)`;
                   `ixnums 2`; `z:idx->idx->(idx->num)->A`; `ixinr (Ixn 0)`]
      RH_SIGNAL_SHIFT_VAR) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IN_IXNUMS];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[rh_signal_shift_var; TR_BASIC_IXCASE; rh_bose_signals; RH_SIGNAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose_taps (r:A ring) SS
      (rh_signal_rename r (rh_bose_l (TT:(A)rh_bose)) ixinl ((z:idx->idx->(idx->num)->A) (Ixn 0))) pj /\
    rh_bose_taps r SS (rh_bose_tap SS (ixinr ixunit)) pj`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RH_BOSE_EMBEDS_TAPS THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `pj:real^(2,1)finite_sum = rh_bose_loc (SS:(A)rh_bose) (ixinr ixunit)`
      SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC RH_BOSE_TAPS_TAP_RULE THEN
      ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM; IN_SING]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `SS:(A)rh_bose`;
                 `rh_bose_tap (SS:(A)rh_bose) (ixinr ixunit)`;
                 `rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl
                    ((z:idx->idx->(idx->num)->A) (Ixn 0))`;
                 `pj:real^(2,1)finite_sum`] RH_BOSE_TAPS_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `rh_signal_var (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (ixinr (Ixn 0)) IN
      ring_carrier (rh_bose_signals r SS) /\
    rh_signal_rename r (rh_bose_l TT) ixinl ((z:idx->idx->(idx->num)->A) (Ixn 0)) IN
      ring_carrier (rh_bose_signals r SS)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rh_bose_signals] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RH_SIGNAL_VAR; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IN_IXNUMS];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT)` THEN
      ASM_SMT_TAC[RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IN_IXNUMS]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `rh_bose_signals (r:A ring) (SS:(A)rh_bose)`
    (prove(`!r (a:idx->(idx->num)->A) b. a IN ring_carrier r /\ b IN ring_carrier r
                        ==> ring_sub r (ring_add r a b) b = a`,
           REPEAT GEN_TAC THEN CONV_TAC RING_RULE))) THEN
  ASM_SIMP_TAC[]);;

let RH_TAG_PAIRED_SHIFT_LE = prove
 (`!(r:A ring) (k:B ring) pr t TT pa pj pb z w.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        (!i. i IN ixnums 2 ==> z i IN ring_carrier (rh_bose_signals r TT)) /\
        w IN ring_carrier
               (rh_bose_weight_ring k (rh_bose_l TT)
                  (ixsum (rh_bose_x TT) (ixnums 2))) /\
        rh_bose_taps r TT (z (Ixn 0)) pa /\ rh_bose_taps r TT (z (Ixn 0)) pj /\
        rh_bose_taps r TT (z (Ixn 1)) pb /\
        (!i l. i IN ixnums 2 /\ l IN rh_bose_l TT
               ==> z i l monomial_1 = ring_0 r)
        ==> lib_ereal_le
              (rh_bose_press k (rh_bose_paired r TT pa pj pb) pr t
                 (rh_bose_weight_shift k (rh_bose_l TT)
                    (\i. rh_signal_map (rh_bose_l TT) (rh_pricing_map pr) (z i)) w))
              (rh_bose_press k (rh_bose_paired r TT pa pj pb) pr t w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_bose_law_at (r:A ring) (k:B ring) pr t` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_LAW];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (r:A ring,k:B ring) (rh_pricing_map pr)` ASSUME_TAC
  THENL [ASM_SMT_TAC[rh_pricing]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_TAG_PAIRED_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `PP = rh_bose_paired (r:A ring) TT pa pj pb` THEN
  MP_TAC(ISPECL [`r:A ring`; `PP:(A)rh_bose`; `z:idx->idx->(idx->num)->A`]
    RH_TAG_PAIRED_SHIFT_FIELDS) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN ixnums 2
        ==> (z:idx->idx->(idx->num)->A) y IN
            ring_carrier (rh_signal_ring r (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT))`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_bose_signals]; ALL_TAC] THEN
  ABBREV_TAC
   `w1 = rh_bose_weight_shift (k:B ring) (rh_bose_l (TT:(A)rh_bose))
           (\i. rh_signal_map (rh_bose_l TT) (rh_pricing_map
                  (pr:pricing))
                  ((z:idx->idx->(idx->num)->A) i)) w` THEN
  SUBGOAL_THEN
   `(w1:idx->(idx->num)->B) IN ring_carrier
      (rh_bose_weight_ring (k:B ring) (rh_bose_l (TT:(A)rh_bose))
         (ixsum (rh_bose_x TT) (ixnums 2)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "w1" THEN MATCH_MP_TAC RH_TAG_PAIRED_WEIGHT_SHIFT_IN THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT)` THEN
    ASM_SIMP_TAC[RH_SIGNAL_MAP];
    ALL_TAC] THEN
  TRANS_TAC LIB_EREAL_LE_TRANS `rh_bose_press (k:B ring) (rh_bose_shift (r:A ring) PP z)
    (pr:pricing) t (w1:idx->(idx->num)->B)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[rh_bose_law_at; rh_bose_weights; TR_BASIC_FINITE_IXSUM; TR_BASIC_FINITE_IXNUMS;
     RH_BOSE_WEIGHT_RENAME_ID; RH_BOSE_SHIFT; RH_TAG_PAIRED_RESTORE];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o el 6 o CONJUNCTS o GEN_REWRITE_RULE I [rh_bose_law_at]) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`PP:(A)rh_bose`; `rh_bose_x (TT:(A)rh_bose)`; `ixnums 2`;
    `z:idx->idx->(idx->num)->A`; `w:idx->(idx->num)->B`]) THEN
  ASM_SIMP_TAC[rh_bose_weights; TR_BASIC_FINITE_IXNUMS] THEN
  ASM_SMT_TAC[TR_BASIC_IN_IXNUMS; RH_BOSE_EMBEDS_TAPS]);;

let RH_PAIRED_TRANSLATION_PRESS_SHIFT = prove
 (`!(r:A ring) (k:B ring) pr t TT pa pj pb z w.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        (!i. i IN ixnums 2 ==> z i IN ring_carrier (rh_bose_signals r TT)) /\
        w IN ring_carrier
               (rh_bose_weight_ring k (rh_bose_l TT)
                  (ixsum (rh_bose_x TT) (ixnums 2))) /\
        rh_bose_taps r TT (z (Ixn 0)) pa /\ rh_bose_taps r TT (z (Ixn 0)) pj /\
        rh_bose_taps r TT (z (Ixn 1)) pb /\
        (!i l. i IN ixnums 2 /\ l IN rh_bose_l TT
               ==> z i l monomial_1 = ring_0 r)
        ==> rh_bose_press k (rh_bose_paired r TT pa pj pb) pr t
              (rh_bose_weight_shift k (rh_bose_l TT)
                 (\i. rh_signal_map (rh_bose_l TT) (rh_pricing_map pr) (z i)) w) =
            rh_bose_press k (rh_bose_paired r TT pa pj pb) pr t w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM LIB_EREAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RH_TAG_PAIRED_SHIFT_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (r:A ring,k:B ring) (rh_pricing_map pr)` ASSUME_TAC
  THENL [ASM_SMT_TAC[rh_pricing]; ALL_TAC] THEN
  ABBREV_TAC
   `w1 = rh_bose_weight_shift (k:B ring) (rh_bose_l (TT:(A)rh_bose))
           (\i. rh_signal_map (rh_bose_l TT) (rh_pricing_map
                  (pr:pricing))
                  ((z:idx->idx->(idx->num)->A) i)) w` THEN
  SUBGOAL_THEN
   `!y. y IN ixnums 2
        ==> rh_signal_map (rh_bose_l (TT:(A)rh_bose))
              (rh_pricing_map (pr:pricing))
              ((z:idx->idx->(idx->num)->A) y) IN
            ring_carrier (rh_signal_ring (k:B ring) (rh_bose_l TT) (rh_bose_x TT))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT)` THEN
    ASM_SMT_TAC[RH_SIGNAL_MAP; rh_bose_signals];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w1:idx->(idx->num)->B) IN ring_carrier
      (rh_bose_weight_ring (k:B ring) (rh_bose_l (TT:(A)rh_bose))
         (ixsum (rh_bose_x TT) (ixnums 2)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_TAG_PAIRED_WEIGHT_SHIFT_IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `pr:pricing`; `t:real`;
    `TT:(A)rh_bose`; `pa:real^(2,1)finite_sum`; `pj:real^(2,1)finite_sum`;
    `pb:real^(2,1)finite_sum`;
    `\i. ring_neg (rh_bose_signals (r:A ring) (TT:(A)rh_bose))
                  ((z:idx->idx->(idx->num)->A) i)`;
    `w1:idx->(idx->num)->B`] RH_TAG_PAIRED_SHIFT_LE) THEN
  ASM_SIMP_TAC[RING_NEG; RH_BOSE_TAPS_NEG] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[rh_bose_signals; RH_SIGNAL_RING; RESTRICTION; poly_neg; RING_NEG_0];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS `rh_bose_weight_shift (k:B ring) (rh_bose_l (TT:(A)rh_bose)) (\y. ring_neg
    (rh_signal_ring k (rh_bose_l TT) (rh_bose_x TT)) (rh_signal_map (rh_bose_l TT) (rh_pricing_map
    (pr:pricing)) ((z:idx->idx->(idx->num)->A)
    y))) (w1:idx->(idx->num)->B)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_TAG_PAIRED_WEIGHT_SHIFT_LOCAL THEN
    MAP_EVERY EXISTS_TAC [`rh_bose_x (TT:(A)rh_bose)`; `ixnums 2`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `rh_bose_l (TT:(A)rh_bose)`;
                   `rh_bose_x (TT:(A)rh_bose)`; `rh_pricing_map (pr:pricing)`]
      RH_SIGNAL_MAP) THEN
    ASM_SMT_TAC[rh_bose_signals; RING_HOMOMORPHISM_NEG];
    ALL_TAC] THEN
  EXPAND_TAC "w1" THEN MATCH_MP_TAC RH_BOSE_WEIGHT_SHIFT_NEG_SHIFT THEN
  EXISTS_TAC `ixnums 2` THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXNUMS] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_SIGNAL_MAP_APPLY; o_THM] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Scalings.                                                                 *)
(* ------------------------------------------------------------------------- *)

let rh_paired_translation_factors = new_definition
 `rh_paired_translation_factors (k:B ring) (a:B) (b:B) =
    ixcase (\x. ring_1 k) (\i. if i = Ixn 1 then b else a)`;;

let RH_PAIRED_TRANSLATION_RESCALE_X = prove
 (`!(k:B ring) (c:V->B) i.
        c i IN ring_carrier k
        ==> rh_mv_rescale k c (poly_var k i) =
            poly_mul k (poly_const k (c i)) (poly_var k i)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[POWSER_MUL_CONST; ASSUME `(c:V->B) i IN ring_carrier k`; RING_POWERSERIES_VAR;
    rh_mv_rescale; FUN_EQ_THM] THEN X_GEN_TAC `m:V->num` THEN
  REWRITE_TAC[poly_var] THEN
  ASM_CASES_TAC `m:V->num = monomial_var i` THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_RID] THEN
  COND_CASES_TAC THENL
   [ASM_SMT_TAC[TRIVIAL_RING_10; trivial_ring];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MONOMIAL_VARS_VAR; RING_PRODUCT_SING; monomial_var; RING_POW_1; RING_MUL_RID]);;

let RH_PAIRED_TRANSLATION_RESCALE_FACTORS_RENAME = prove
 (`!(k:B ring) a b Xs f.
        FINITE Xs /\ f IN ring_carrier (powser_ring k Xs)
        ==> rh_mv_rescale k (rh_paired_translation_factors k a b)
              (rh_mv_rename k ixinl f) =
            rh_mv_rename k ixinl f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_mv_rescale; FUN_EQ_THM] THEN
  X_GEN_TAC `m:idx->num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_MV_RENAME_NONZERO) THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:idx->num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_product (k:B ring) (monomial_vars (m:idx->num))
      (\i. ring_pow k (rh_paired_translation_factors k a b i) (m i)) = ring_1 k`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ_1 THEN X_GEN_TAC `v:idx` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ixinl`; `m0:idx->num`] RH_MV_PUSH_VARS) THEN
    ASM_REWRITE_TAC[SUBSET; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `v:idx`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:idx` (SUBST_ALL_TAC o CONJUNCT1)) THEN
    REWRITE_TAC[rh_paired_translation_factors; TR_BASIC_IXCASE; RING_POW_ONE];
    ASM_SIMP_TAC[RING_MUL_LID; RH_MV_RENAME_IN]]);;

let RH_PAIRED_TRANSLATION_RESCALE_RENAME = prove
 (`!(k:B ring) a b (Ls:idx->bool) Xs w.
        FINITE Xs /\ w IN ring_carrier (rh_bose_weight_ring k Ls Xs)
        ==> rh_bose_weight_rescale k Ls (rh_paired_translation_factors k a b)
              (rh_bose_weight_rename k Ls ixinl w) =
            rh_bose_weight_rename k Ls ixinl w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RH_BOSE_WEIGHT_RING; IN_ELIM_THM] THEN
  ASM_SMT_TAC[rh_bose_weight_rescale; rh_bose_weight_rename; RESTRICTION_EXTENSION;
    RH_BOSE_WEIGHT_RENAME_APPLY; RH_PAIRED_TRANSLATION_RESCALE_FACTORS_RENAME]);;

let RH_TAG_PAIRED_CONST_ONE = prove
 (`!(k:B ring) (Xs:X->bool) f.
        f IN ring_carrier (powser_ring k Xs)
        ==> poly_mul k (poly_const k (ring_1 k)) f = f`,
  ASM_SMT_TAC[RING_MUL_LID; POWSER_RING_CLAUSES; poly_1]);;

let RH_PAIRED_TRANSLATION_PRESS_RESCALE = prove
 (`!(r:A ring) (k:B ring) pr t TT pa pj pb a b w.
        rh_pricing r k pr /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier
               (rh_bose_weight_ring k (rh_bose_l TT)
                  (ixsum (rh_bose_x TT) (ixnums 2))) /\
        ~(t = &0) /\
        a IN ring_carrier k /\ ~(a = ring_0 k) /\
        b IN ring_carrier k /\ ~(b = ring_0 k)
        ==> rh_bose_press k
              (rh_bose_paired r TT (rh_pricing_adjust pr t a pa)
                 (rh_pricing_adjust pr t a pj) (rh_pricing_adjust pr t b pb))
              pr t
              (rh_bose_weight_rescale k (rh_bose_l TT)
                 (rh_paired_translation_factors k a b) w) =
            rh_bose_press k (rh_bose_paired r TT pa pj pb) pr t w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_1 (k:B ring) = ring_0 k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_pricing; rh_plane_price; rh_price; rh_flex_price; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!J. rh_pricing_adjust (pr:pricing) t (ring_1 (k:B ring)) J = J`
  ASSUME_TAC THENL [ASM_MESON_TAC[RH_PRICING_ADJUST_ONE]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(A)rh_bose)) /\
                (!i. i IN rh_bose_i TT ==> rh_bose_tap TT i IN
                       ring_carrier (rh_signal_ring r (rh_bose_l TT) (rh_bose_x TT)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose; rh_bose_signals];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_TAG_PAIRED_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `TT:(A)rh_bose`; `rh_pricing_adjust (pr:pricing) t (a:B) pa`;
                 `rh_pricing_adjust (pr:pricing) t (a:B) pj`;
                 `rh_pricing_adjust (pr:pricing) t (b:B) pb`] RH_TAG_PAIRED_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`;
                 `rh_bose_paired (r:A ring) TT pa pj pb`; `t:real`;
                 `w:idx->(idx->num)->B`; `rh_paired_translation_factors (k:B ring) a b`;
                 `ixcase (\i:idx. ring_1 (k:B ring)) (\i:idx. (a:B))`]
    RH_BOSE_PRESS_RESCALE) THEN
  ASM_REWRITE_TAC[rh_bose_weights] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; TR_BASIC_FINITE_IXNUMS];
      REWRITE_TAC[TR_BASIC_IN_IXSUM; TR_BASIC_IN_IXNUMS] THEN GEN_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[rh_paired_translation_factors; TR_BASIC_IXCASE; RING_1] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE; RING_1];
      REWRITE_TAC[TR_BASIC_IN_IXSUM; IN_SING] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[TR_BASIC_IXCASE] THENL
       [ASM_SIMP_TAC[] THEN
        SUBGOAL_THEN
         `rh_bose_series (pr:pricing) l
            (rh_bose_tap (TT:(A)rh_bose) x) IN
          ring_carrier (powser_ring (k:B ring) (rh_bose_x TT))`
        ASSUME_TAC THENL
         [MP_TAC(ISPECL [`rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT)`;
                         `powser_ring (k:B ring) (rh_bose_x (TT:(A)rh_bose))`;
                         `\z:idx->(idx->num)->A. rh_bose_series (pr:pricing) (l:idx) z`;
                         `rh_bose_tap (TT:(A)rh_bose) x`]
            RING_HOMOMORPHISM_IN_CARRIER) THEN
          ASM_SIMP_TAC[RH_TAG_RESCALE_SERIES_HOM];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`;
                       `rh_bose_l (TT:(A)rh_bose)`; `rh_bose_x (TT:(A)rh_bose)`; `l:idx`;
                       `ixinl`; `rh_bose_tap (TT:(A)rh_bose) x`] RH_BOSE_SERIES_RENAME) THEN
        ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
        ASM_SIMP_TAC[RH_PAIRED_TRANSLATION_RESCALE_FACTORS_RENAME] THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC RH_TAG_PAIRED_CONST_ONE THEN
        EXISTS_TAC `ixsum (rh_bose_x (TT:(A)rh_bose)) (ixnums 2)` THEN
        ASM_SMT_TAC[RH_MV_RENAME_IN_POWSER; TR_BASIC_IXINL_IN_IXSUM];
        ASM_SIMP_TAC[RH_BOSE_SERIES_VAR; RH_PAIRED_TRANSLATION_RESCALE_X;
          rh_paired_translation_factors; TR_BASIC_IXCASE; TR_BASIC_IDX_INJ; ARITH_EQ]]];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `rh_bose_paired (r:A ring) TT
       (rh_pricing_adjust (pr:pricing) t (a:B) pa)
       (rh_pricing_adjust pr t (a:B) pj) (rh_pricing_adjust pr t (b:B) pb)`;
    `rh_bose_place (rh_bose_paired (r:A ring) TT pa pj pb)
       (\i. rh_pricing_adjust (pr:pricing) t
              (rh_paired_translation_factors (k:B ring) a b i)
              (rh_bose_row (rh_bose_paired r TT pa pj pb) i))
       (\i. rh_pricing_adjust pr t (ixcase (\i:idx. ring_1 (k:B ring)) (\i:idx. (a:B)) i)
              (rh_bose_loc (rh_bose_paired r TT pa pj pb) i))`]
   RH_BOSE_EXT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RH_BOSE_PLACE THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[RH_BOSE_MONO_PLACE] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:idx` THEN REWRITE_TAC[TR_BASIC_IN_IXSUM; TR_BASIC_IN_IXNUMS] THEN
    STRIP_TAC THENL
     [ASM_SIMP_TAC[RESTRICTION; TR_BASIC_IXINL_IN_IXSUM;
                   rh_paired_translation_factors; TR_BASIC_IXCASE];
      SUBGOAL_THEN `(Ixn i) IN ixnums 2` ASSUME_TAC THENL
       [ASM_SMT_TAC[TR_BASIC_IN_IXNUMS]; ALL_TAC] THEN
      (SUBGOAL_THEN `i = 0 \/ i = 1` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
      DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
      ASM_REWRITE_TAC[RESTRICTION; TR_BASIC_IXINL_IN_IXSUM;
                      rh_paired_translation_factors; TR_BASIC_IXCASE;
                      TR_BASIC_IDX_INJ; ARITH_EQ]];
    ASM_SMT_TAC[TR_BASIC_IN_IXSUM; RESTRICTION;
      TR_BASIC_IXCASE]]);;
