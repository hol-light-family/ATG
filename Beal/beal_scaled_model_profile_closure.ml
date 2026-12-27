(* ========================================================================= *)
(* Closure properties of the realization of a profile. The values that       *)
(* realize a profile across a cut are closed under eventual equality, sums,  *)
(* negation, multiples by integers (with the profile shifted by the          *)
(* valuation, exactly, including descent), K-linear combinations and covers  *)
(* of the profile; an exact sector tap realizes every profile below its      *)
(* height.                                                                   *)
(*                                                                           *)
(* The file has no definition. The theorems:                                 *)
(*   the first part (no window law)                                          *)
(*                         BEAL_SM_REALIZES_PROFILE_CONGR, _CONST, _ZERO,    *)
(*                         _ADD, _NEG, _SUB, _SUM                            *)
(*   the second part (with the window laws of the model)                     *)
(*                         BEAL_SM_REALIZES_PROFILE_MONO, _SUP, _OF_EXACT,   *)
(*                         _UP_OF_EXACT, _SMUL,                              *)
(*                         _SMUL_IFF, _SMUL_BOOST, _BOOST,                   *)
(*                         _LINEAR_COMBINATION, _OF_COVER                    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Z is the scaled model, with beal_sm_scaled_model k v kappa Z in every   *)
(*   statement about it (the series, the homomorphisms glob, number_field    *)
(*   k). The window laws of the second part of the file are the HYPOTHESIS   *)
(*   beal_sm_window_laws k v kappa Z (Beal/beal_profile_rules.ml).           *)
(* - A world value with values in the integers of k is                       *)
(*   x:beal_sm_iota->(B,beal_sm_iota)beal_pc_samples->K. The pointwise       *)
(*   operations are written out with the operations of k (as in              *)
(*   Beal/beal_sector_tap_basic.ml): x + y is \z w. ring_add k (x z w)       *)
(*   (y z w); -x, x - y likewise with ring_neg, ring_sub;                    *)
(*   the multiple a . x is \z w. ring_mul k a (x z w); a finite sum is       *)
(*   \z w. ring_sum k s (\i. x i z w) with FINITE s (index type J); 0 is     *)
(*   \z w. ring_0 k; a value that depends on the index alone is \z w. a z.   *)
(* - beal_sm_realizes_profile is NORMALIZED (it contains the world and the   *)
(*   integrality of the value): a hypothesis beal_sm_realizes_profile gives  *)
(*   both, and a statement that concludes it for a value not covered by a    *)
(*   hypothesis has them explicitly: the world in                            *)
(*   BEAL_SM_REALIZES_PROFILE_CONST, _ZERO, _SUM, _LINEAR_COMBINATION (s may *)
(*   be empty); the integrality of y in _CONGR and _LINEAR_COMBINATION, of x *)
(*   in _SMUL_IFF (in _SMUL_IFF the left side gives only the integrality of  *)
(*   a . x).                                                                 *)
(* - The profiles are radial: beal_prof_radial (&0) f. An exact sector tap   *)
(*   of the height d is beal_pc_world_has_tap_mod (beal_sm_series Z) k W c d *)
(*   0 x. Eventually is eventually .. (beal_sm_uu Z).                        *)
(* - The valuation of a is                                                   *)
(*   kappa * --(lib_rlog (tr_arith_fin_place_abv k v a)), the term of        *)
(*   BEAL_SM_VAL_GLOB and of beal_wp_win_slope (a is not zero wherever the   *)
(*   term occurs).                                                           *)
(* - BEAL_SM_REALIZES_PROFILE_LINEAR_COMBINATION: the coefficients a i are   *)
(*   elements of the FIELD (a:J->K with a i IN ring_carrier k for i IN s),   *)
(*   and the hypothesis on y is an equation in k between the integer y z w   *)
(*   and the sum ring_sum k s (\i. ring_mul k (a i) (x i z w)).              *)
(* Inputs: Beal/beal_scaled_model_profile_realization.ml (the predicate),    *)
(* Beal/beal_profile_laws.ml (BEAL_SM_VIEW_MONO, _VIEW_SUP, _VIEW_LE_MASK,   *)
(* BEAL_SM_HAS_VIEW_CONST_MUL, _HAS_VIEW_SCALE,                              *)
(* BEAL_SM_VIEW_PULL_SCALE; through it Beal/beal_profile_rules.ml:           *)
(* beal_sm_window_laws, and Beal/beal_scaled_model_val.ml:                   *)
(* BEAL_SM_VAL_GLOB), Beal/beal_sector_tap_basic.ml                          *)
(* (BEAL_PC_WORLD_HAS_TAP_MOD_SEND_EXACT, _OF_NONPOS).                       *)
(* Proofs, for five of the statements.                                       *)
(* BEAL_SM_REALIZES_PROFILE_SMUL_IFF: forward                                *)
(* BEAL_PC_WORLD_TYPED_OF_FACTORS, _AT_OF_FACTORS (cancellation of a in the  *)
(* field k), BEAL_SM_VIEW_PULL_SCALE with BEAL_SM_VAL_GLOB,                  *)
(* BEAL_PC_WORLD_HAS_PULL, _HAS_TAP; backward BEAL_SM_HAS_VIEW_SCALE (at     *)
(* Beal_shape_id the scaling is ring_mul: BEAL_PROF_SHAPE_XSCALE).           *)
(* BEAL_SM_REALIZES_PROFILE_SMUL_BOOST: BEAL_SM_REALIZES_PROFILE_SMUL_IFF,   *)
(* _MONO, BEAL_PROF_RADIAL_TILT, BEAL_SM_VAL_GLOB_NONNEG.                    *)
(* BEAL_SM_REALIZES_PROFILE_BOOST: the four conditions of beal_prof_radial   *)
(* (the measurability of a case distinction on the measurable set            *)
(* {r | 0 < g r} is REAL_MEASURABLE_ON_CASES).                               *)
(* BEAL_SM_REALIZES_PROFILE_LINEAR_COMBINATION: a common denominator b of    *)
(* the a i in the integers of k (RING_OF_INTEGERS_COMMON_DENOMINATOR of      *)
(* ANT/numfield.ml), then BEAL_SM_REALIZES_PROFILE_SUM, _SMUL_BOOST,         *)
(* _SMUL_IFF, _BOOST, and lib_rlog of a product of two nonzero values of     *)
(* the absolute value (ABSOLUTE_VALUE_MUL for TR_ARITH_FIN_PLACE_ABV with    *)
(* LIB_RLOG_MUL).                                                            *)
(* BEAL_SM_REALIZES_PROFILE_OF_COVER: induction on the finite nonempty set   *)
(* with BEAL_SM_REALIZES_PROFILE_SUP, then _MONO.                            *)
(* Lemmas: BEAL_SM_PROFILE_CLOSURE_SUM_LMUL (b times a linear combination)   *)
(* and BEAL_SM_PROFILE_CLOSURE_COVER_SUP (the induction for                  *)
(* BEAL_SM_REALIZES_PROFILE_OF_COVER: a common upper bound of finitely many  *)
(* realized profiles is realized).                                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 22 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_scaled_model_profile_realization.ml";;
needs "Beal/beal_profile_laws.ml";;
needs "Beal/beal_sector_tap_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Congruence, constants and the additive structure (no window law).         *)
(* ------------------------------------------------------------------------- *)

let BEAL_SM_REALIZES_PROFILE_CONGR = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c f x y.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_realizes_profile k Z W c f x /\
        (!z w. y z w IN ring_carrier (ring_of_integers k)) /\
        eventually (\z. x z = y z) (beal_sm_uu Z)
        ==> beal_sm_realizes_profile k Z W c f y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_sm_realizes_profile] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_WORLD_TYPED_CONGR; BEAL_SM_SERIES_U];
    ASM_SIMP_TAC[BEAL_PC_WORLD_AT_CONGR; BEAL_SM_SERIES_U];
    MATCH_MP_TAC BEAL_PC_WORLD_HAS_CONGR THEN
    MAP_EVERY EXISTS_TAC
     [`beal_sm_series (Z:beal_sm)`; `beal_cut_i c`;
      `\z:beal_sm_iota. ring_additive_group (beal_sm_r (Z:beal_sm) z)`;
      `\z (w:beal_sm_samples). beal_sm_glob (Z:beal_sm) z (x z w)`] THEN
    ASM_REWRITE_TAC[BEAL_SM_SERIES_U; RING_ADDITIVE_GROUP] THEN
    ASM_SMT_TAC[BEAL_SM_VIEW_ID; BEAL_SM_REALIZES_PROFILE_GLOB; EVENTUALLY_MONO]]);;

let BEAL_SM_REALIZES_PROFILE_CONST = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c f (a:beal_sm_iota->K).
        beal_sm_scaled_model k v kappa Z /\
        beal_pc_world (beal_sm_series Z) W /\
        (!z. a z IN ring_carrier (ring_of_integers k))
        ==> beal_sm_realizes_profile k Z W c f (\z w. a z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_sm_realizes_profile] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  ASM_REWRITE_TAC[BEAL_PC_WORLD_TYPED_CONST] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_WORLD_AT_CONST THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC BEAL_PC_WORLD_HAS_CONST THEN
    ASM_SMT_TAC[RING_ADDITIVE_GROUP; BEAL_SM_GLOB_IN; BEAL_SM_VIEW_ID]]);;

let BEAL_SM_REALIZES_PROFILE_ZERO = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c f.
        beal_sm_scaled_model k v kappa Z /\
        beal_pc_world (beal_sm_series Z) W
        ==> beal_sm_realizes_profile k Z W c f (\z w. ring_0 k)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_SM_REALIZES_PROFILE_CONST THEN
  ASM_SMT_TAC[RING_0; RING_OF_INTEGERS]);;

let BEAL_SM_REALIZES_PROFILE_ADD = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c f x y.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_realizes_profile k Z W c f x /\
        beal_sm_realizes_profile k Z W c f y
        ==> beal_sm_realizes_profile k Z W c f
              (\z w. ring_add k (x z w) (y z w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_sm_realizes_profile] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_ADD; RING_OF_INTEGERS];
    ASM_SIMP_TAC[BEAL_PC_WORLD_TYPED_MAP2];
    ASM_SIMP_TAC[BEAL_PC_WORLD_AT_MAP2];
    SUBGOAL_THEN
     `(\z w. beal_sm_glob (Z:beal_sm) z (ring_add k (x z w) (y z w))) =
      beal_pc_val_add (\z. ring_additive_group (beal_sm_r Z z))
        (\z (w:beal_sm_samples). beal_sm_glob Z z (x z w))
        (\z w. beal_sm_glob Z z (y z w))`
    SUBST1_TAC THENL
     [REWRITE_TAC[beal_pc_val_add; FUN_EQ_THM; RING_ADDITIVE_GROUP] THEN
      ASM_SMT_TAC[BEAL_SM_GLOB; ring_homomorphism; RING_OF_INTEGERS];
      ASM_SMT_TAC[BEAL_PC_WORLD_HAS_ADD; BEAL_SM_VIEW_ID]]]);;

let BEAL_SM_REALIZES_PROFILE_NEG = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c f x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_realizes_profile k Z W c f x
        ==> beal_sm_realizes_profile k Z W c f (\z w. ring_neg k (x z w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_sm_realizes_profile] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_NEG; RING_OF_INTEGERS];
    ASM_SIMP_TAC[BEAL_PC_WORLD_TYPED_MAP];
    ASM_SIMP_TAC[BEAL_PC_WORLD_AT_MAP];
    SUBGOAL_THEN
     `(\z w. beal_sm_glob (Z:beal_sm) z (ring_neg k (x z w))) =
      beal_pc_val_neg (\z. ring_additive_group (beal_sm_r Z z))
        (\z (w:beal_sm_samples). beal_sm_glob Z z (x z w))` SUBST1_TAC THENL
     [REWRITE_TAC[beal_pc_val_neg; FUN_EQ_THM; RING_ADDITIVE_GROUP] THEN
      ASM_SMT_TAC[BEAL_SM_GLOB; RING_HOMOMORPHISM_NEG; RING_OF_INTEGERS];
      ASM_SMT_TAC[BEAL_PC_WORLD_HAS_NEG; BEAL_SM_VIEW_ID]]]);;

let BEAL_SM_REALIZES_PROFILE_SUB = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c f x y.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_realizes_profile k Z W c f x /\
        beal_sm_realizes_profile k Z W c f y
        ==> beal_sm_realizes_profile k Z W c f
              (\z w. ring_sub k (x z w) (y z w))`,
  ASM_SIMP_TAC[ring_sub; BEAL_SM_REALIZES_PROFILE_ADD; BEAL_SM_REALIZES_PROFILE_NEG]);;

(* Sums (the index type of the sum is J; the world is a hypothesis because   *)
(* s may be empty)                                                           *)
let BEAL_SM_REALIZES_PROFILE_SUM = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c f (s:J->bool) x.
        beal_sm_scaled_model k v kappa Z /\
        beal_pc_world (beal_sm_series Z) W /\
        FINITE s /\
        (!i. i IN s ==> beal_sm_realizes_profile k Z W c f (x i))
        ==> beal_sm_realizes_profile k Z W c f
              (\z w. ring_sum k s (\i. x i z w))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:J->bool`,`s:J->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_CLAUSES; BEAL_SM_REALIZES_PROFILE_ZERO];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:J`; `s:J->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z w. (x:J->beal_sm_iota->beal_sm_samples->K) i z w IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_REALIZES_PROFILE_VAL; RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES] THEN
  ASM_SMT_TAC[BEAL_SM_REALIZES_PROFILE_ADD]);;

(* ------------------------------------------------------------------------- *)
(* With the window laws of the model.                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_SM_REALIZES_PROFILE_MONO = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c f g x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_sm_realizes_profile k Z W c f x /\
        beal_prof_radial (&0) f /\
        beal_prof_radial (&0) g /\
        (!r. &0 < r ==> g r <= f r)
        ==> beal_sm_realizes_profile k Z W c g x`,
  ASM_SMT_TAC[beal_sm_realizes_profile; BEAL_PC_WORLD_HAS_MONO; BEAL_SM_VIEW_MONO]);;

let BEAL_SM_REALIZES_PROFILE_SUP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c f g x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_sm_realizes_profile k Z W c f x /\
        beal_sm_realizes_profile k Z W c g x /\
        beal_prof_radial (&0) f /\
        beal_prof_radial (&0) g
        ==> beal_sm_realizes_profile k Z W c (\r. max (f r) (g r)) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_sm_realizes_profile] THEN
  ASM_SMT_TAC[BEAL_SM_VIEW_SUP; BEAL_PC_WORLD_HAS_SUP]);;

(* An exact sector tap gives a window through that height *)
let BEAL_SM_REALIZES_PROFILE_OF_EXACT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c f x d.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_pc_world_has_tap_mod (beal_sm_series Z) k W c d 0 x /\
        beal_prof_radial (&0) f /\
        (!r. &0 < r ==> f r <= max (&0) d)
        ==> beal_sm_realizes_profile k Z W c f x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN `field (k:K ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_SM_NUMBER_FIELD; NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  ASM_SIMP_TAC[beal_sm_realizes_profile; BEAL_PC_WORLD_HAS_TAP_MOD_WORLD;
    BEAL_PC_WORLD_HAS_TAP_MOD_VAL; BEAL_PC_WORLD_HAS_TAP_MOD_TYPED;
    BEAL_PC_WORLD_HAS_TAP_MOD_FLOOR] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_MONO THEN
  EXISTS_TAC
   `beal_pc_probe_mask (beal_sm_series (Z:beal_sm)) (beal_cut_i c)
      (\z. beal_prof_shape_xgroup Beal_shape_id (beal_sm_r Z z))
      (beal_cut_j c) (beal_cone_up (&0)) (beal_cone_up (max (&0) d))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[BEAL_CONE_UP_ZERO] THEN
    MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_SEND_EXACT THEN
    EXISTS_TAC `k:K ring` THEN ASM_SMT_TAC[BEAL_SM_SHAPE_GROUPS; BEAL_PROF_SHAPE_ID_X;
      BEAL_PC_WORLD_HAS_TAP_MOD_OF_NONPOS; GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP;
      BEAL_SM_GLOB; BEAL_PC_WORLD_HAS_TAP_MOD_WORLD; BEAL_PC_WORLD_HAS_TAP_MOD_VAL;
        BEAL_PC_WORLD_HAS_TAP_MOD_TYPED; BEAL_PC_WORLD_HAS_TAP_MOD_FLOOR];
    MATCH_MP_TAC BEAL_SM_VIEW_LE_MASK THEN ASM_MESON_TAC[]]);;

let BEAL_SM_REALIZES_PROFILE_UP_OF_EXACT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c x d D.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_pc_world_has_tap_mod (beal_sm_series Z) k W c d 0 x
        ==> beal_sm_realizes_profile k Z W c (beal_band_up D (&0) d) x`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[BEAL_SM_REALIZES_PROFILE_OF_EXACT; BEAL_PROF_WINDOW_TO_RADIAL;
    BEAL_BAND_WINDOW_UP; BEAL_BAND_UP_OF_MEM; BEAL_BAND_UP_OF_NOT_MEM]);;

let BEAL_SM_REALIZES_PROFILE_SMUL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c f x a.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_sm_realizes_profile k Z W c f x /\
        beal_prof_radial (&0) f /\
        a IN ring_carrier (ring_of_integers k)
        ==> beal_sm_realizes_profile k Z W c f (\z w. ring_mul k a (x z w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_sm_realizes_profile] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_OF_INTEGERS];
    ASM_SIMP_TAC[BEAL_PC_WORLD_TYPED_MAP];
    ASM_SIMP_TAC[BEAL_PC_WORLD_AT_MAP];
    SUBGOAL_THEN
     `(\z w. beal_sm_glob (Z:beal_sm) z (ring_mul k a (x z w))) =
      (\z (w:beal_sm_samples).
          ring_mul (beal_sm_r Z z) (beal_sm_glob Z z a)
                   (beal_sm_glob Z z (x z w)))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[BEAL_SM_GLOB; ring_homomorphism; RING_OF_INTEGERS];
      ASM_SIMP_TAC[BEAL_SM_HAS_VIEW_CONST_MUL; BEAL_SM_GLOB_IN]]]);;

(* Change of scalar, exact including descent *)
let BEAL_SM_REALIZES_PROFILE_SMUL_IFF = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c f x a.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial (&0) f /\
        a IN ring_carrier (ring_of_integers k) /\ ~(a = ring_0 k) /\
        (!z w. x z w IN ring_carrier (ring_of_integers k))
        ==> (beal_sm_realizes_profile k Z W c f (\z w. ring_mul k a (x z w)) <=>
             beal_sm_realizes_profile k Z W c
               (\r. max (&0)
                        (f r -
                         (kappa *
                          --(lib_rlog (tr_arith_fin_place_abv k v a))) / r))
               x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN `field (k:K ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_SM_NUMBER_FIELD; NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:K) IN ring_carrier k /\
    (!z w. (x:beal_sm_iota->beal_sm_samples->K) z w IN
           ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_SM_VAL_GLOB) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `d = kappa * --(lib_rlog (tr_arith_fin_place_abv (k:K ring) v a))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. beal_sm_glob (Z:beal_sm) z (a:K) IN ring_carrier (beal_sm_r Z z)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_SM_GLOB_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z w. beal_sm_glob (Z:beal_sm) z (ring_mul k a (x z w))) =
    (\z (w:beal_sm_samples).
        ring_mul (beal_sm_r Z z) (beal_sm_glob Z z a)
                 (beal_sm_glob Z z (x z w)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_GLOB; ring_homomorphism; RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_val (\z. ring_carrier (beal_sm_r (Z:beal_sm) z))
      (\z (w:beal_sm_samples). beal_sm_glob Z z (x z w))` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_REALIZES_PROFILE_GLOB];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_sm_realizes_profile] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `beal_pc_world_typed (beal_sm_series (Z:beal_sm)) W (beal_cut_i c)
        (x:beal_sm_iota->beal_sm_samples->K) /\
      beal_pc_world_at (beal_sm_series Z) W (vec 0) x`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[BEAL_PC_WORLD_TYPED_OF_FACTORS; BEAL_PC_WORLD_AT_OF_FACTORS;
       ALWAYS_EVENTUALLY; INTEGRAL_DOMAIN_MUL_LCANCEL;
         FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `c:beal_cut`;
      `Beal_shape_id`; `&0`; `f:real->real`;
      `\z:beal_sm_iota. beal_sm_glob (Z:beal_sm) z (a:K)`; `d:real`]
     BEAL_SM_VIEW_PULL_SCALE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_PULL; BEAL_SM_SHAPE_GROUPS; BEAL_SM_VIEW;
                 BEAL_PROF_SHAPE_XSCALE] THEN
    ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_TAP; BEAL_SM_SHAPE_GROUPS;
                 BEAL_PROF_SHAPE_ID_XOPS; RING_POW_1; BEAL_PROF_SHAPE_ID_X;
                 RING_ADDITIVE_GROUP; BEAL_CONE_UP_ZERO;
                 BEAL_PC_WORLD_TYPED_MAP; BEAL_PC_WORLD_AT_MAP];
    ASM_SIMP_TAC[BEAL_PC_WORLD_TYPED_MAP; BEAL_PC_WORLD_AT_MAP] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_MUL; RING_OF_INTEGERS];
      MP_TAC(ISPECL
       [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
        `W:beal_sm_world`; `c:beal_cut`; `Beal_shape_id`; `&0`; `f:real->real`;
        `\z:beal_sm_iota. beal_sm_glob (Z:beal_sm) z (a:K)`; `d:real`;
        `\z (w:beal_sm_samples). beal_sm_glob (Z:beal_sm) z (x z w)`]
       BEAL_SM_HAS_VIEW_SCALE) THEN
      ASM_SIMP_TAC[BEAL_PROF_SHAPE_ID_XOPS; RING_POW_1]]]);;

let BEAL_SM_REALIZES_PROFILE_SMUL_BOOST = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c f g x a.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_sm_realizes_profile k Z W c f x /\
        beal_prof_radial (&0) f /\
        beal_prof_radial (&0) g /\
        a IN ring_carrier (ring_of_integers k) /\
        (~(a = ring_0 k)
         ==> !r. &0 < r /\ &0 < g r
                 ==> g r <= f r +
                            (kappa *
                             --(lib_rlog (tr_arith_fin_place_abv k v a))) / r)
        ==> beal_sm_realizes_profile k Z W c g (\z w. ring_mul k a (x z w))`,
  INTRO_TAC "!k v kappa Z W c f g x a; sm laws hx hf hg ha h" THEN
  USE_THEN "hx" (ASSUME_TAC o MATCH_MP BEAL_SM_REALIZES_PROFILE_WORLD) THEN
  USE_THEN "hx" (ASSUME_TAC o MATCH_MP BEAL_SM_REALIZES_PROFILE_VAL) THEN
  ASM_CASES_TAC `a:K = ring_0 k` THENL
   [SUBGOAL_THEN
     `(\z (w:beal_sm_samples).
          ring_mul k (a:K)
            ((x:beal_sm_iota->beal_sm_samples->K) z w)) =
      (\z w. ring_0 k)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_MUL_LZERO; RING_OF_INTEGERS_SUBSET];
      ASM_SIMP_TAC[BEAL_SM_REALIZES_PROFILE_ZERO]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_SM_REALIZES_PROFILE_SMUL_IFF] THEN
  MATCH_MP_TAC BEAL_SM_REALIZES_PROFILE_MONO THEN
  ASM_SMT_TAC[BEAL_PROF_RADIAL_TILT; BEAL_PROF_RADIAL_LE; REAL_LE_DIV;
    BEAL_SM_VAL_GLOB_NONNEG]);;

(* Boost over the existing profile, without introducing new positive         *)
(* support                                                                   *)
let BEAL_SM_REALIZES_PROFILE_BOOST = prove
 (`!g d. beal_prof_radial (&0) g /\ &0 <= d
         ==> ?h. beal_prof_radial (&0) h /\
                 !r. &0 < r
                     ==> h r = if &0 < g r then g r + d / r else &0`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\r. if &0 < (g:real->real) r then g r + d / r else &0` THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_prof_radial]) THEN
  REWRITE_TAC[beal_prof_radial] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_MEASURABLE_ON_CASES THEN
    REWRITE_TAC[REAL_MEASURABLE_ON_0] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `&0` o GEN_REWRITE_RULE I
        [REAL_MEASURABLE_ON_PREIMAGE_HALFSPACE_GT]) THEN
      REWRITE_TAC[real_gt];
      ASM_SMT_TAC[REAL_MEASURABLE_ON_ADD; BEAL_PROF_MEASURABLE_DIV]];
    ASM_SMT_TAC[REAL_LE_DIV];
    EXISTS_TAC `M + d / l` THEN ASM_SMT_TAC[REAL_LE_ADD2; real_div; REAL_LE_LMUL;
      REAL_LE_INV2; REAL_LE_DIV];
    EXISTS_TAC `l:real` THEN ASM_SMT_TAC[]]);;

(* A multiple of a linear combination, for the proof of                      *)
(* BEAL_SM_REALIZES_PROFILE_LINEAR_COMBINATION.                              *)
let BEAL_SM_PROFILE_CLOSURE_SUM_LMUL = prove
 (`!(r:A ring) (s:J->bool) b a x.
        FINITE s /\ b IN ring_carrier r /\
        (!i. i IN s ==> a i IN ring_carrier r /\ x i IN ring_carrier r)
        ==> ring_mul r b (ring_sum r s (\i. ring_mul r (a i) (x i))) =
            ring_sum r s (\i. ring_mul r (ring_mul r b (a i)) (x i))`,
  ASM_SMT_TAC[RING_SUM_LMUL; RING_MUL; RING_SUM_EQ; RING_MUL_ASSOC]);;

(* Windows propagate through K-linear combinations, whenever on the support  *)
(* of the target profile each input profile, shifted by the valuation of     *)
(* its nonzero coefficient, dominates the target. No separate typing         *)
(* hypothesis on the output is needed (beyond its integrality).              *)
let BEAL_SM_REALIZES_PROFILE_LINEAR_COMBINATION = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c g (s:J->bool) (a:J->K) x f y.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_pc_world (beal_sm_series Z) W /\
        FINITE s /\
        (!i. i IN s ==> a i IN ring_carrier k) /\
        (!i. i IN s ==> beal_sm_realizes_profile k Z W c (f i) (x i)) /\
        (!z w. y z w IN ring_carrier (ring_of_integers k)) /\
        (!z w. y z w = ring_sum k s (\i. ring_mul k (a i) (x i z w))) /\
        (!i. i IN s ==> beal_prof_radial (&0) (f i)) /\
        beal_prof_radial (&0) g /\
        (!i. i IN s /\ ~(a i = ring_0 k)
             ==> !r. &0 < r /\ &0 < g r
                     ==> g r <= f i r +
                                (kappa *
                                 --(lib_rlog (tr_arith_fin_place_abv k v
                                                (a i)))) / r)
        ==> beal_sm_realizes_profile k Z W c g y`,
  INTRO_TAC
   "!k v kappa Z W c g s a x f y; sm laws world fin ha hx yint hy hf hg h" THEN
  SUBGOAL_THEN
   `number_field (k:K ring) /\ field k /\ integral_domain k /\
    (v:K->bool) IN tr_arith_fin_place k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_NUMBER_FIELD; NUMBER_FIELD_IMP_FIELD;
                  FIELD_IMP_INTEGRAL_DOMAIN; BEAL_SM_FIN_PLACE];
    ALL_TAC] THEN
  SUBGOAL_THEN `absolute_value (k:K ring) (tr_arith_fin_place_abv k v)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_ABV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `s:J->bool`; `a:J->K`]
    RING_OF_INTEGERS_COMMON_DENOMINATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:K` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(b:K) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i z w. i IN s
            ==> (x:J->beal_sm_iota->beal_sm_samples->K) i z w
                IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; BEAL_SM_REALIZES_PROFILE_VAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z (w:beal_sm_samples).
        ring_mul k b
          ((y:beal_sm_iota->beal_sm_samples->K) z w)) =
    (\z w. ring_sum k s
             (\i:J. ring_mul k (ring_mul k b (a i))
                      ((x:J->beal_sm_iota->beal_sm_samples->K)
                       i z w)))`
   (LABEL_TAC "eby") THENL
   [ASM_SIMP_TAC[BEAL_SM_PROFILE_CLOSURE_SUM_LMUL];
    REMOVE_THEN "hy" (K ALL_TAC)] THEN
  MP_TAC(INST [`b:K`,`a:K`] (SPEC_ALL BEAL_SM_VAL_GLOB_NONNEG)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `d = kappa * --(lib_rlog (tr_arith_fin_place_abv (k:K ring) v b))` THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SM_REALIZES_PROFILE_BOOST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f':real->real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ef"))) THEN
  SUBGOAL_THEN
   `beal_sm_realizes_profile (k:K ring) (Z:beal_sm) W c f'
      (\z (w:beal_sm_samples).
          ring_mul k b
            ((y:beal_sm_iota->beal_sm_samples->K) z w))` MP_TAC THENL
   [REMOVE_THEN "eby" SUBST1_TAC THEN
    MATCH_MP_TAC BEAL_SM_REALIZES_PROFILE_SUM THEN
    MAP_EVERY EXISTS_TAC [`v:K->bool`; `kappa:real`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_SM_REALIZES_PROFILE_SMUL_BOOST THEN
    MAP_EVERY EXISTS_TAC
     [`v:K->bool`; `kappa:real`; `(f:J->real->real) i`] THEN
    ASM_SIMP_TAC[ETA_AX] THEN
    DISCH_TAC THEN X_GEN_TAC `r:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((a:J->K) i = ring_0 k)` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MUL_RZERO];
      ALL_TAC] THEN
    REMOVE_THEN "h" (MP_TAC o SPEC `i:J`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `r:real`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `tr_arith_fin_place_abv (k:K ring) v`; `b:K`; `(a:J->K) i`]
     ABSOLUTE_VALUE_MUL) THEN
    ASM_SMT_TAC[LIB_RLOG_MUL; ABSOLUTE_VALUE_EQ_0; real_div];
    REMOVE_THEN "eby" (K ALL_TAC) THEN
    ASM_SIMP_TAC[BEAL_SM_REALIZES_PROFILE_SMUL_IFF] THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_SM_REALIZES_PROFILE_MONO THEN
    ASM_SMT_TAC[BEAL_PROF_RADIAL_TILT]]);;

(* A value that realizes finitely many profiles realizes a common upper      *)
(* bound (the induction for BEAL_SM_REALIZES_PROFILE_OF_COVER).              *)
let BEAL_SM_PROFILE_CLOSURE_COVER_SUP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c x (f:J->real->real) s.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE s /\ ~(s = {}) /\
        (!i. i IN s ==> beal_sm_realizes_profile k Z W c (f i) x) /\
        (!i. i IN s ==> beal_prof_radial (&0) (f i))
        ==> ?f'. beal_prof_radial (&0) f' /\
                 beal_sm_realizes_profile k Z W c f' x /\
                 !i. i IN s ==> !r. f i r <= f' r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`s:J->bool`,`s:J->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC[NOT_INSERT_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`i:J`; `s:J->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  STRIP_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `s:J->bool = {}` THENL
   [EXISTS_TAC `(f:J->real->real) i` THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY; REAL_LE_REFL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f'':real->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\r. max ((f:J->real->real) i r) (f'' r)` THEN
  ASM_SMT_TAC[BEAL_PROF_RADIAL_SUP; BEAL_SM_REALIZES_PROFILE_SUP]);;

(* Piece together windows *)
let BEAL_SM_REALIZES_PROFILE_OF_COVER = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c g (s:J->bool) f x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE s /\
        (!i. i IN s ==> beal_sm_realizes_profile k Z W c (f i) x) /\
        (!i. i IN s ==> beal_prof_radial (&0) (f i)) /\
        beal_prof_radial (&0) g /\
        (!r. &0 < r ==> ?i. i IN s /\ g r <= f i r)
        ==> beal_sm_realizes_profile k Z W c g x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SM_PROFILE_CLOSURE_COVER_SUP) THEN
  ASM_SMT_TAC[REAL_LT_01; BEAL_SM_REALIZES_PROFILE_MONO]);;

type_invention_error := false;;
