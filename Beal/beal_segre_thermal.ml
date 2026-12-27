(* ========================================================================= *)
(* The Segre bound with square-root and angular losses for the taps of a     *)
(* convolution gate over a finite field F of the residue characteristic, in  *)
(* the series of a scaled model with kappa > 0 (BEAL_SEGRE_THERMAL): the     *)
(* comparison of Beal/beal_segre_comparison.ml for the window of a band,     *)
(* transferred from the stage rings to F by a twin (Beal/beal_segre_twin.ml) *)
(* whose labelling comes from Beal/beal_segre_labels.ml, with the bands of   *)
(* Beal/beal_segre_period.ml, and the loss between the wide and the middle   *)
(* mask.                                                                     *)
(*                                                                           *)
(* Theorems.                                                                 *)
(*   BEAL_SEGRE_WINDOW_LE    under the energy bound it suffices to pull the  *)
(*                           mask back from the stage rings modulo p         *)
(*   BEAL_SEGRE_MATCH_CAP,   the first and the last condition of             *)
(*   BEAL_SEGRE_DESCEND      beal_segre_twin in the proof of                 *)
(*                           BEAL_SEGRE_TRANSFER                             *)
(*   BEAL_SEGRE_TRANSFER     the cost of the outputs for the window over the *)
(*                           stage rings is at most that for the wide mask   *)
(*                           over F                                          *)
(*   BEAL_SEGRE_LOSS         the loss between the wide and the middle mask   *)
(*   BEAL_SEGRE_THERMAL      the bound                                       *)
(*                                                                           *)
(* Encoding (that of Beal/beal_segre_trial.ml and                            *)
(* Beal/beal_segre_comparison.ml).                                           *)
(* - Z:beal_sm with beal_sm_scaled_model k v kappa Z; the window laws are    *)
(*   the hypothesis beal_sm_window_laws k v kappa Z (not in                  *)
(*   BEAL_SEGRE_LOSS). The residue characteristic is                         *)
(*   tr_arith_fin_place_res_prime k v (p in this comment).                   *)
(* - The finite field F is ff:(idx)ring with field ff /\ FINITE              *)
(*   (ring_carrier ff) (the form of beal_segre_taps and                      *)
(*   beal_segre_saturated in Beal/beal_segre_laws.ml); that it has the       *)
(*   residue characteristic is ring_char ff = p (as in                       *)
(*   Beal/beal_segre_labels.ml); the constant family of rings is \z. ff; the *)
(*   cardinality of F is CARD (ring_carrier ff), and its logarithm is log    *)
(*   (the two hypotheses give CARD >= 2).                                    *)
(* - The energy bound on the band D is written out (no constant):            *)
(*   !r. &0 < r ==> r * (beal_band_up D (&0) t r - &0) <= kappa * log(&p).   *)
(* - The stage rings modulo p, as a family of groups of a probe, are         *)
(*   \z. ring_additive_group (beal_segre_modp_ix_ring p (beal_sm_r Z z)),    *)
(*   the copy on idx of the quotient (Beal/beal_segre_labels.ml), and the    *)
(*   reduction modulo p is beal_segre_modp_ix p (beal_sm_r Z z); the pull of *)
(*   a probe P along f is beal_pc_probe_pull (beal_sm_series Z)              *)
(*   (beal_angle_all g) X Y P (vec 0) f with X the family of the result and  *)
(*   Y that of P.                                                            *)
(* - The wide mask is written out (no constant): beal_pc_probe_mask          *)
(*   (beal_sm_series Z) (beal_angle_all g) Y (beal_angle_wide g) (vec 0)     *)
(*   (beal_cone_up t) (the sector of the result first), over F with          *)
(*   Y = \z. ring_additive_group ff.                                         *)
(* - In BEAL_SEGRE_DESCEND the labelling is label:beal_sm_iota->idx->idx,    *)
(*   typed on the carrier of ff; the hypothesis that eventually along        *)
(*   beal_sm_uu Z the labels are a ring homomorphism modulo p has the form   *)
(*   of the last conjunct of BEAL_SEGRE_LABELS_IX; the vector y has          *)
(*   beal_segre_vector n (\z. ff) y; the statement is for every m:num. The   *)
(*   world and the typing of y are hypotheses; they are the premises of the  *)
(*   last condition of beal_segre_twin (BEAL_SEGRE_TWIN_DESCEND).            *)
(* - The hypotheses of BEAL_SEGRE_TRANSFER on the bands D and E (with        *)
(*   beal_prof_covers (&(CARD (ring_carrier ff))) (beal_band_set E) and      *)
(*   beal_prof_energy_le) are literally the conclusions of                   *)
(*   BEAL_SEGRE_PERIODS at q = &(CARD (ring_carrier ff)),                    *)
(*   k = kappa * log(&p).                                                    *)
(* - Costs and defects are sequences up to beal_asym_eq (beal_sm_uu Z); a    *)
(*   constant is \z. c; the real products are associated so that the left    *)
(*   side of BEAL_SEGRE_THERMAL is literally that of beal_segre_saturated    *)
(*   (beal_sm_series Z) at (g, n, ff, t) (FST (beal_sm_series Z) =           *)
(*   beal_sm_uu Z).                                                          *)
(* Inputs: Beal/beal_segre_laws.ml (beal_segre_outputs, beal_segre_taps);    *)
(* Beal/beal_profile_rules.ml (the window laws:                              *)
(* BEAL_SM_WINDOW_LAWS_AT_OF_WIN, _WIN_CONST; BEAL_SM_VAL_P through          *)
(* Beal/beal_scaled_model_val.ml); Beal/beal_degree_degree_bound.ml;         *)
(* Beal/beal_segre_comparison.ml (beal_segre_window, beal_segre_main_term,   *)
(* BEAL_SEGRE_COMPARE; through it Beal/beal_profile_laws.ml:                 *)
(* BEAL_SM_HAS_VIEW_CONGR, _WIN_LE_TAP, _VIEW_FULL, _HAS_VIEW_MUL,           *)
(* _WIN_CAP_UP, _TAP_LE_WIN_ZERO); Beal/beal_segre_period.ml                 *)
(* (BEAL_SEGRE_PERIODS); Beal/beal_segre_twin.ml (beal_segre_twin,           *)
(* BEAL_SEGRE_TWIN_COMPARE, beal_segre_label_all);                           *)
(* Beal/beal_segre_labels.ml (BEAL_SEGRE_LABELS_IX, the reduction modulo p   *)
(* on idx, BEAL_SEGRE_MODP_IX_RING_FINITE); Beal/beal_cone_geometry.ml       *)
(* (BEAL_CONE_SECTOR_DOT_UP); Beal/beal_degree_segre.ml (the Segre bound,    *)
(* used through BEAL_SEGRE_COMPARE); Beal/beal_bose_existence.ml (the Bose   *)
(* laws, used through BEAL_SEGRE_COMPARE).                                   *)
(* Used in Beal/beal_segre.ml (BEAL_SEGRE_SATURATED applies                  *)
(* BEAL_SEGRE_THERMAL).                                                      *)
(* Support of the proofs: BEAL_SEGRE_THM_ALPHA_CONV (a conversion),          *)
(* BEAL_SEGRE_THM_RLOG_CARD, _LEN_TAP_UP, _LEN_MASK (lengths of taps and     *)
(* masks over a constant finite ring), BEAL_SEGRE_THM_MODP (the typing       *)
(* facts of the stage rings of a scaled model and of their reduction         *)
(* modulo p, stated once); BEAL_SEGRE_CMP_GROUPS of                          *)
(* Beal/beal_segre_comparison.ml is used, and FINITE_FIELD_CARD_CHAR_POWER   *)
(* of Library/finite_fields.ml.                                              *)
(* Proofs. BEAL_SEGRE_WINDOW_LE takes a section of the reduction modulo p    *)
(* on the carrier (SKOLEM_THM); BEAL_SEGRE_DESCEND takes at every index a    *)
(* homomorphism of the hypothesis on the labels where one exists and any     *)
(* additive map elsewhere (SKOLEM_THM), then BEAL_PC_WORLD_HAS_CONGR along   *)
(* beal_sm_uu Z; BEAL_SEGRE_THERMAL proves the real inequality from two      *)
(* products of nonnegative factors.                                          *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_segre_laws.ml";;
needs "Beal/beal_profile_rules.ml";;
needs "Beal/beal_degree_degree_bound.ml";;
needs "Beal/beal_segre_comparison.ml";;
needs "Beal/beal_segre_period.ml";;
needs "Beal/beal_segre_twin.ml";;
needs "Beal/beal_segre_labels.ml";;
needs "Beal/beal_cone_geometry.ml";;
needs "Beal/beal_degree_segre.ml";;
needs "Beal/beal_bose_existence.ml";;        (* the Bose laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Support of the proofs.                                                    *)
(* ------------------------------------------------------------------------- *)

(* Bound variables named i are renamed to z: the arithmetic tactic for       *)
(* asymptotic values compares atoms syntactically, and alpha-variant         *)
(* families (of groups, of environments, of rings) are different atoms.      *)
let BEAL_SEGRE_THM_ALPHA_CONV : conv =
  let rename tm =
    let v,bod = dest_abs tm in
    if fst(dest_var v) = "i" &&
       not (exists (fun u -> fst(dest_var u) = "z") (frees bod))
    then ALPHA_CONV (mk_var("z",type_of v)) tm else failwith "rename" in
  DEPTH_CONV rename;;

(* The logarithm of the cardinality of a finite ring *)
let BEAL_SEGRE_THM_RLOG_CARD = prove
 (`!ff:(idx)ring.
        FINITE (ring_carrier ff)
        ==> &0 < &(CARD(ring_carrier ff)) /\
            lib_rlog(&(CARD(ring_carrier ff))) = log(&(CARD(ring_carrier ff)))`,
  ASM_SMT_TAC[LIB_RLOG_POS; CARD_EQ_0; RING_CARRIER_NONEMPTY]);;

(* The length of a tap at height t over a constant finite ring *)
let BEAL_SEGRE_THM_LEN_TAP_UP = prove
 (`!(L:beal_series) si (ff:(idx)ring) t.
        beal_pc_series L /\ FINITE (ring_carrier ff)
        ==> beal_asym_eq (FST L)
              (beal_pc_probe_len L si (\i. ring_additive_group ff)
                 (beal_pc_probe_tap L si (\i. ring_additive_group ff)
                                    (beal_cone_up t)))
              (\i. beal_cone_sector_mass si * t *
                   log(&(CARD(ring_carrier ff))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`;
    `\i:I. ring_additive_group (ff:(idx)ring)`; `beal_cone_up t`]
   BEAL_PC_PROBE_LEN_TAP) THEN
  ASM_SIMP_TAC[BEAL_SEGRE_THM_RLOG_CARD; RING_ADDITIVE_GROUP;
               BEAL_CONE_SECTOR_DOT_UP; GSYM REAL_MUL_ASSOC] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[BEAL_SEGRE_CMP_GROUPS]);;

(* The length of a mask at height t over a constant finite ring *)
let BEAL_SEGRE_THM_LEN_MASK = prove
 (`!(L:beal_series) si sj (ff:(idx)ring) t.
        beal_pc_series L /\ FINITE (ring_carrier ff) /\
        beal_cone_sector_le sj si
        ==> beal_asym_eq (FST L)
              (beal_pc_probe_len L si (\i. ring_additive_group ff)
                 (beal_pc_probe_mask L si (\i. ring_additive_group ff) sj
                    (vec 0) (beal_cone_up t)))
              (\i. beal_cone_sector_mass sj * t *
                   log(&(CARD(ring_carrier ff))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_pc_groups (\i:I. ring_additive_group (ff:(idx)ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_SEGRE_CMP_GROUPS];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_pc_probe_mask; BEAL_PC_PROBE_TAP; BEAL_ASYM_EQ_TRANS;
    BEAL_ASYM_EQ_SYM; BEAL_PC_PROBE_CAP_ZERO; BEAL_PC_PROBE_CAP_FOCUS;
      BEAL_SEGRE_THM_LEN_TAP_UP]);;

(* ------------------------------------------------------------------------- *)
(* From the window to the mask over the finite field.                        *)
(* ------------------------------------------------------------------------- *)

(* The stage rings of a scaled model and their reduction modulo p: the       *)
(* typing facts of the pullback along beal_segre_modp_ix p                   *)
let BEAL_SEGRE_THM_MODP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (p:num).
        beal_sm_scaled_model k v kappa Z
        ==> beal_pc_series (beal_sm_series Z) /\
            (!z. FINITE (ring_carrier (beal_sm_r Z z))) /\
            (!z. ring_homomorphism
                   (beal_sm_r Z z,beal_segre_modp_ix_ring p (beal_sm_r Z z))
                   (beal_segre_modp_ix p (beal_sm_r Z z))) /\
            (!z a. a IN ring_carrier (beal_sm_r Z z)
                   ==> beal_segre_modp_ix p (beal_sm_r Z z) a IN
                       ring_carrier
                         (beal_segre_modp_ix_ring p (beal_sm_r Z z))) /\
            beal_pc_groups (\z. ring_additive_group (beal_sm_r Z z)) /\
            beal_pc_groups
             (\z. ring_additive_group
                    (beal_segre_modp_ix_ring p (beal_sm_r Z z))) /\
            (!z. group_homomorphism
                   (ring_additive_group (beal_sm_r Z z),
                    ring_additive_group
                      (beal_segre_modp_ix_ring p (beal_sm_r Z z)))
                   (beal_segre_modp_ix p (beal_sm_r Z z)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN
   `!z. ring_homomorphism
          (beal_sm_r (Z:beal_sm) z,beal_segre_modp_ix_ring p (beal_sm_r Z z))
          (beal_segre_modp_ix p (beal_sm_r Z z))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_SEGRE_MODP_IX; ring_epimorphism; BEAL_SM_R_FINITE]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_SEGRE_CMP_GROUPS; BEAL_SEGRE_MODP_IX_RING_FINITE;
               GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP; BEAL_SM_R_FINITE] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:beal_sm_iota`) THEN
  REWRITE_TAC[ring_homomorphism] THEN ASM SET_TAC[]);;

(* Under the energy bound it suffices to pull the mask back from the stage   *)
(* rings modulo p                                                            *)
let BEAL_SEGRE_WINDOW_LE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) g D t.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 <= t /\
        (!r. &0 < r
             ==> r * (beal_band_up D (&0) t r - &0) <=
                 kappa * log(&(tr_arith_fin_place_res_prime k v)))
        ==> beal_pc_probe_le (beal_segre_window Z g D t)
              (beal_pc_probe_pull (beal_sm_series Z) (beal_angle_all g)
                 (\z. ring_additive_group (beal_sm_r Z z))
                 (\z. ring_additive_group
                        (beal_segre_modp_ix_ring
                           (tr_arith_fin_place_res_prime k v)
                           (beal_sm_r Z z)))
                 (beal_pc_probe_mask (beal_sm_series Z) (beal_angle_all g)
                    (\z. ring_additive_group
                           (beal_segre_modp_ix_ring
                              (tr_arith_fin_place_res_prime k v)
                              (beal_sm_r Z z)))
                    (beal_angle_wide g) (vec 0) (beal_cone_up t))
                 (vec 0)
                 (\z. beal_segre_modp_ix (tr_arith_fin_place_res_prime k v)
                                         (beal_sm_r Z z)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `p:num` o
    MATCH_MP BEAL_SEGRE_THM_MODP) THEN
  ASM_SIMP_TAC[beal_segre_window; beal_sm_view; beal_pc_probe_mask; BEAL_CUT_MK;
    BEAL_ANGLE_WIDE_LE; BEAL_CONE_UP_ZERO; BEAL_PROF_SHAPE_ID_X; BEAL_PC_PROBE_PULL_FOCUS;
    BEAL_PC_PROBE_TAP] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_FOCUS_MONO THEN
  ASM_SIMP_TAC[BEAL_ANGLE_WIDE_LE; BEAL_PC_PROBE_PULL; BEAL_PC_PROBE_TAP] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_SM_WIN_ID th]) THEN
  REWRITE_TAC[BEAL_PC_PROBE_LE_IFF] THEN
  REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_PULL; BEAL_PC_PROBE_TAP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "x0") MP_TAC) THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `beal_angle_wide g`;
    `\z:beal_sm_iota. ring_additive_group (beal_sm_r (Z:beal_sm) z)`;
    `beal_pc_probe_tap (beal_sm_series (Z:beal_sm)) (beal_angle_wide g)
       (\z. ring_additive_group (beal_sm_r Z z)) (vec 0)`; `W:beal_sm_world`;
    `x:beal_sm_value`] BEAL_PC_PROBE_NORMAL) THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_TAP; GSYM beal_pc_world_has; RING_ADDITIVE_GROUP; beal_pc_val] THEN
  STRIP_TAC THEN
  (* the two taps as typing and position; a section fi of the reduction *)
  REMOVE_THEN "x0" MP_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_TAP; RING_ADDITIVE_GROUP; beal_pc_val] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?fi. !z y a.
           a IN ring_carrier (beal_sm_r (Z:beal_sm) z) /\
           beal_segre_modp_ix p (beal_sm_r Z z) a = y
           ==> fi z y IN ring_carrier (beal_sm_r Z z) /\
               beal_segre_modp_ix p (beal_sm_r Z z) (fi z y) = y`
  (X_CHOOSE_TAC `fi:beal_sm_iota->idx->idx`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `y0 = \(i:beal_sm_iota) (w:beal_sm_samples).
           (fi:beal_sm_iota->idx->idx) i
             (beal_segre_modp_ix p (beal_sm_r (Z:beal_sm) i)
                ((x:beal_sm_value) i w))` THEN
  SUBGOAL_THEN `beal_prof_radial (&0) (beal_band_up D (&0) t)` ASSUME_TAC THENL
   [SIMP_TAC[BEAL_BAND_WINDOW_UP; BEAL_PROF_WINDOW_TO_RADIAL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `W:beal_sm_world`;
    `beal_cut_full (beal_angle_wide g)`; `&0`; `beal_band_up D (&0) t`;
    `\z:beal_sm_iota. ring_of_num (beal_sm_r (Z:beal_sm) z) p`;
    `kappa * log(&p)`; `y0:beal_sm_value`; `x:beal_sm_value`]
   BEAL_SM_HAS_VIEW_CONGR) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_SM_VIEW_FULL th]) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_OF_NUM; BEAL_CONE_UP_ZERO; beal_pc_val; beal_cut_full; BEAL_CUT_MK;
    BEAL_CONE_SECTOR_LE_REFL] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_SM_VAL_P) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC BEAL_PC_WORLD_HAS_MONO THEN
  EXISTS_TAC
   `beal_pc_probe_tap (beal_sm_series (Z:beal_sm)) (beal_angle_wide g)
         (\z. ring_additive_group (beal_sm_r Z z)) (beal_cone_up t)` THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
    `beal_angle_wide g`; `Beal_shape_id`; `&0`; `t:real`;
    `beal_band_up D (&0) t`] BEAL_SM_WIN_LE_TAP) THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_ID_X] THEN ASM_SMT_TAC[BEAL_BAND_UP_OF_MEM;
    BEAL_BAND_UP_OF_NOT_MEM; BEAL_PC_WORLD_HAS_TAP; RING_ADDITIVE_GROUP; beal_pc_val;
      BEAL_PC_WORLD_TYPED_MAP; BEAL_PC_WORLD_AT_MAP];
    ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_SEGRE_MODP_IX_EQ_ZERO; RING_SUB;
      RING_HOMOMORPHISM_SUB; RING_SUB_REFL]]);;

let BEAL_SEGRE_DESCEND = prove
 (`!(k:K ring) v kappa (Z:beal_sm) g (n:num) D t (ff:(idx)ring) label
    W y (m:num).
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        field ff /\ FINITE (ring_carrier ff) /\
        &0 <= t /\
        (!r. &0 < r
             ==> r * (beal_band_up D (&0) t r - &0) <=
                 kappa * log(&(tr_arith_fin_place_res_prime k v))) /\
        (!z x. x IN ring_carrier ff
               ==> label z x IN ring_carrier (beal_sm_r Z z)) /\
        eventually
         (\z. ?ph. ring_homomorphism
                     (ff,beal_segre_modp_ix_ring
                           (tr_arith_fin_place_res_prime k v)
                           (beal_sm_r Z z)) ph /\
                   !x. x IN ring_carrier ff
                       ==> beal_segre_modp_ix
                             (tr_arith_fin_place_res_prime k v)
                             (beal_sm_r Z z) (label z x) = ph x)
         (beal_sm_uu Z) /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_segre_vector n (\z. ff) y /\
        beal_pc_world_assigns (beal_sm_series Z) W
          (\z. beal_segre_env g n (ring_carrier ff)) y /\
        beal_pc_world_has W
          (beal_pc_probe_mask (beal_sm_series Z) (beal_angle_all g)
             (\z. ring_additive_group ff) (beal_angle_wide g) (vec 0)
             (beal_cone_up t))
          (beal_segre_prod_coeff (\z. ff) n y m)
        ==> beal_pc_world_has W (beal_segre_window Z g D t)
              (beal_segre_prod_coeff (beal_sm_r Z) n
                 (beal_segre_label_all n label y) m)`,
  INTRO_TAC "!k v kappa Z g n D t ff label W y m; sm laws fld fin t0 en lab ev \
             wld vec asg has" THEN
  (* BEAL_SEGRE_WINDOW_LE: it suffices to supply the pullback of the mask *)
  MP_TAC(SPEC_ALL BEAL_SEGRE_WINDOW_LE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o
    MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] BEAL_PC_WORLD_HAS_MONO)) THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `p:num` o
    MATCH_MP BEAL_SEGRE_THM_MODP) THEN
  SUBGOAL_THEN
   `beal_pc_groups (\z:beal_sm_iota. ring_additive_group (ff:(idx)ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[BEAL_SEGRE_CMP_GROUPS]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_PULL; BEAL_PC_PROBE_MASK; BEAL_SEGRE_PROD_COEFF_LABEL_ALL] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_TAP; RING_ADDITIVE_GROUP; beal_pc_val; BEAL_SEGRE_COEFF] THEN
   CONJ_TAC THENL
      [BEAL_PC_MAP_TAC[ALWAYS_EVENTUALLY; BEAL_SEGRE_TYPED];
       BEAL_PC_MAP_TAC[]];
    (* at every index a homomorphism of the hypothesis on the labels where   *)
    (* one exists, and any additive map elsewhere                            *)
    SUBGOAL_THEN
     `?ph'. !z. group_homomorphism
                  (ring_additive_group (ff:(idx)ring),
                   ring_additive_group
                     (beal_segre_modp_ix_ring p (beal_sm_r (Z:beal_sm) z)))
                  (ph' z) /\
                ((?ph. ring_homomorphism
                         (ff,beal_segre_modp_ix_ring p (beal_sm_r Z z)) ph /\
                       !x. x IN ring_carrier ff
                           ==> beal_segre_modp_ix p (beal_sm_r Z z)
                                 ((label:beal_sm_iota->idx->idx) z x) = ph x)
                 ==> ring_homomorphism
                       (ff,beal_segre_modp_ix_ring p (beal_sm_r Z z)) (ph' z) /\
                     !x. x IN ring_carrier ff
                         ==> beal_segre_modp_ix p (beal_sm_r Z z) (label z x) =
                             ph' z x)`
    MP_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_SMT_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP;
       GROUP_HOMOMORPHISM_TRIVIAL];
      REWRITE_TAC[FORALL_AND_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `ph':beal_sm_iota->idx->idx`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "phspec")))] THEN
    (* BEAL_PC_WORLD_HAS_MASK_MAP along ph', BEAL_PC_WORLD_HAS_CONGR *)
    USE_THEN "has" (MP_TAC o SPECL
     [`\z:beal_sm_iota. ring_additive_group
          (beal_segre_modp_ix_ring p (beal_sm_r (Z:beal_sm) z))`;
      `ph':beal_sm_iota->idx->idx`] o
     MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] BEAL_PC_WORLD_HAS_MASK_MAP)) THEN
    ASM_REWRITE_TAC[BEAL_ANGLE_WIDE_LE; beal_segre_prod_coeff] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
     [TAUT `a /\ b /\ c /\ d /\ e ==> f <=> c ==> a /\ b /\ d /\ e ==> f`]
     BEAL_PC_WORLD_HAS_CONGR)) THEN
    MAP_EVERY EXISTS_TAC
     [`beal_sm_series (Z:beal_sm)`; `beal_angle_all g`;
      `\z:beal_sm_iota. ring_additive_group
          (beal_segre_modp_ix_ring p (beal_sm_r (Z:beal_sm) z))`] THEN
    ASM_SIMP_TAC[RING_ADDITIVE_GROUP; beal_pc_val; BEAL_SM_SERIES_U;
                 BEAL_PC_PROBE_MASK; BEAL_SEGRE_COEFF] THEN
    USE_THEN "ev" MP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `z:beal_sm_iota` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "phspec" (MP_TAC o SPEC `z:beal_sm_iota`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `w:beal_sm_samples` THEN
    SUBGOAL_THEN
     `!b (j:num). j < n
          ==> beal_segre_dec n
                ((y:beal_sm_value) z w)
                (b,j) IN ring_carrier (ff:(idx)ring)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_SEGRE_DEC_IN THEN
      ASM_SMT_TAC[beal_segre_vector; beal_pc_val];
      ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_SEGRE_MAP_COEFF_HOM] THEN
    MATCH_MP_TAC BEAL_SEGRE_COEFF_CONGR THEN
    ASM_SIMP_TAC[]]);;

let BEAL_SEGRE_MATCH_CAP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) E t (ff:(idx)ring) si.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        field ff /\ FINITE (ring_carrier ff) /\
        &0 <= t /\
        beal_band_len E = log(&(CARD(ring_carrier ff)))
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_pc_probe_defect (beal_sm_series Z) si
                 (\z. ring_additive_group (beal_sm_r Z z))
                 (beal_sm_win Z si Beal_shape_id (&0)
                              (beal_band_up E (&0) t))
                 (beal_pc_probe_tap (beal_sm_series Z) si
                    (\z. ring_additive_group (beal_sm_r Z z)) (vec 0)))
              (beal_pc_probe_defect (beal_sm_series Z) si
                 (\z. ring_additive_group ff)
                 (beal_pc_probe_tap (beal_sm_series Z) si
                    (\z. ring_additive_group ff) (beal_cone_up t))
                 (beal_pc_probe_tap (beal_sm_series Z) si
                    (\z. ring_additive_group ff) (vec 0)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN
   `beal_pc_groups (\z:beal_sm_iota. ring_additive_group (ff:(idx)ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_SEGRE_CMP_GROUPS];
    ALL_TAC] THEN
  (* the left side *)
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_PC_PROBE_DEFECT_OF_GE o
    lhand o snd) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL
     [`si:beal_sector`; `Beal_shape_id`; `beal_band_up E (&0) t`] o
     MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_SM_TAP_LE_WIN_ZERO)) THEN
    ASM_SIMP_TAC[BEAL_PROF_SHAPE_ID_X; BEAL_BAND_WINDOW_UP;
                 BEAL_PROF_WINDOW_TO_RADIAL];
    DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`si:beal_sector`; `&0`; `t:real`; `E:beal_band`] o
   MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_SM_WIN_CAP_UP)) THEN
  ASM_SIMP_TAC[beal_pc_probe_cap; BEAL_CONE_UP_ZERO;
    REAL_ARITH `&0 <= t ==> max (&0) t - &0 = t`] THEN
  DISCH_TAC THEN
  (* the right side *)
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_PC_PROBE_DEFECT_OF_GE o
    rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_PROBE_TAP_MONO; BEAL_CONE_TEMP_UP; BEAL_CONE_TEMP_ZERO];
    DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`beal_sm_series (Z:beal_sm)`; `si:beal_sector`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] BEAL_PC_PROBE_LEN_TAP_ZERO)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`si:beal_sector`; `ff:(idx)ring`; `t:real`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_SEGRE_THM_LEN_TAP_UP)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "beal_asym_eq"
    with Failure _ -> false))) THEN
  REWRITE_TAC[BEAL_SM_SERIES_U] THEN
  CONV_TAC BEAL_SEGRE_THM_ALPHA_CONV THEN REPEAT DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_SEGRE_TRANSFER = prove
 (`!(k:K ring) v kappa (Z:beal_sm) g (n:num) D E t (ff:(idx)ring).
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        field ff /\ FINITE (ring_carrier ff) /\
        ring_char ff = tr_arith_fin_place_res_prime k v /\
        &0 <= t /\
        (!r. &0 < r
             ==> r * (beal_band_up D (&0) t r - &0) <=
                 kappa * log(&(tr_arith_fin_place_res_prime k v))) /\
        beal_prof_covers (&(CARD(ring_carrier ff))) (beal_band_set E) /\
        beal_band_len E = log(&(CARD(ring_carrier ff))) /\
        (!b. beal_prof_energy_le
               (beal_angle_side g b) (beal_angle_side g (~b))
               (beal_angle_wide g)
               (beal_band_up E (&0) (&3 * t)) (\r. &0)
               (beal_band_up D (&0) t))
        ==> beal_asym_le (beal_sm_uu Z)
              (beal_pc_read_cost (beal_sm_series Z)
                 (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z)))
                 (beal_segre_outputs (beal_sm_series Z) g n (beal_sm_r Z)
                    (beal_segre_window Z g D t)))
              (beal_pc_read_cost (beal_sm_series Z)
                 (\z. beal_segre_env g n (ring_carrier ff))
                 (beal_segre_outputs (beal_sm_series Z) g n (\z. ff)
                    (beal_pc_probe_mask (beal_sm_series Z) (beal_angle_all g)
                       (\z. ring_additive_group ff) (beal_angle_wide g)
                       (vec 0) (beal_cone_up t))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN `!z. FINITE (ring_carrier (beal_sm_r (Z:beal_sm) z))`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_SM_R_FINITE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_groups (\z:beal_sm_iota. ring_additive_group (ff:(idx)ring)) /\
    beal_pc_groups (\z. ring_additive_group (beal_sm_r (Z:beal_sm) z))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_SEGRE_CMP_GROUPS]; ALL_TAC] THEN
  MP_TAC(GEN `i:I` (ISPECL
   [`tr_arith_fin_place_res_prime (k:K ring) v`;
    `beal_sm_lab (Z:beal_sm) i`; `ff:(idx)ring`] BEAL_SEGRE_LABELS_IX)) THEN
  FIRST_ASSUM(fun th ->
    ASM_REWRITE_TAC[MATCH_MP BEAL_SM_LAB th; MATCH_MP BEAL_SM_LAB_RING th;
                    SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:I->idx->B` (LABEL_TAC "l")) THEN
  ABBREV_TAC
   `label = \(z:beal_sm_iota) (x:idx).
               beal_sm_red (Z:beal_sm) z ((l:I->idx->B) (FST z) x)` THEN
  SUBGOAL_THEN
   `!z x. (label:beal_sm_iota->idx->idx) z x IN
          ring_carrier (beal_sm_r (Z:beal_sm) z)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_RED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `g:beal_angle`; `n:num`;
    `beal_sm_r (Z:beal_sm)`; `\z:beal_sm_iota. (ff:(idx)ring)`;
    `\b. beal_sm_win (Z:beal_sm) (beal_angle_side g b) Beal_shape_id (&0)
                     (beal_band_up E (&0) (&3 * t))`;
    `\b. beal_pc_probe_tap (beal_sm_series (Z:beal_sm)) (beal_angle_side g b)
           (\z. ring_additive_group (ff:(idx)ring)) (beal_cone_up (&3 * t))`;
    `beal_segre_window (Z:beal_sm) g D t`;
    `beal_pc_probe_mask (beal_sm_series (Z:beal_sm)) (beal_angle_all g)
       (\z. ring_additive_group (ff:(idx)ring)) (beal_angle_wide g)
       (vec 0) (beal_cone_up t)`;
    `label:beal_sm_iota->idx->idx`] BEAL_SEGRE_TWIN_COMPARE) THEN
  REWRITE_TAC[BEAL_SM_SERIES_U] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_SEGRE_SIDES_WIN th;
                                    MATCH_MP BEAL_SEGRE_WINDOW th]) THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_MASK] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[beal_segre_sides; BEAL_PC_PROBE_TAP];
    ALL_TAC] THEN
  REWRITE_TAC[beal_segre_twin; beal_segre_base; BEAL_SM_SERIES_U] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN
     MP_TAC(ISPECL
      [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `E:beal_band`;
       `&3 * t`; `ff:(idx)ring`; `beal_angle_side g b`]
      BEAL_SEGRE_MATCH_CAP) THEN
     ASM_REWRITE_TAC[] THEN
     ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[beal_asym_eq]];
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_TAP; RING_ADDITIVE_GROUP] THEN
    STRIP_TAC THEN DISCH_THEN(LABEL_TAC "win") THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP BEAL_SM_WINDOW_LAWS_AT_OF_WIN) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_carrier (ff:(idx)ring)`; `beal_angle_side g b`; `beal_band_set E`;
      `CARD(ring_carrier (ff:(idx)ring))`; `l:I->idx->B`] THEN
    ASM_REWRITE_TAC[RING_CARRIER_NONEMPTY; BEAL_BAND_IS_BAND] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[FINITE_FIELD_CARD_CHAR_POWER];
      MATCH_MP_TAC ALWAYS_EVENTUALLY THEN REWRITE_TAC[];
      USE_THEN "win" MP_TAC THEN
      EXPAND_TAC "label" THEN REWRITE_TAC[beal_band_up]];
    REPEAT STRIP_TAC THEN REWRITE_TAC[beal_segre_window] THEN
    MATCH_MP_TAC BEAL_SM_HAS_VIEW_MUL THEN
    MAP_EVERY EXISTS_TAC
     [`k:K ring`; `v:K->bool`; `kappa:real`; `beal_angle_side g b`;
      `beal_angle_side g (~b)`; `beal_band_up E (&0) (&3 * t)`;
      `\r:real. &0`] THEN
    ASM_SIMP_TAC[BEAL_BAND_WINDOW_UP; BEAL_PROF_WINDOW_TO_RADIAL; BEAL_PROF_RADIAL_CONST;
      BEAL_CUT_MK; BEAL_ANGLE_WIDE_LE; BEAL_ANGLE_SIDE_LE; BEAL_SM_WINDOW_LAWS_WIN_CONST;
      BEAL_PROF_SHAPE_ID_X; BEAL_CONE_UP_ZERO];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC BEAL_SEGRE_DESCEND THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`;
                          `ff:(idx)ring`] THEN
    ASM_REWRITE_TAC[BEAL_SM_EVENTUALLY_IFF] THEN
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
    REWRITE_TAC[] THEN
    REMOVE_THEN "l" (MP_TAC o CONJUNCT2 o SPEC `i:I`) THEN
    EXPAND_TAC "label" THEN REWRITE_TAC[beal_sm_r; beal_sm_red]]);;

(* ------------------------------------------------------------------------- *)
(* The loss between the wide and the middle mask; the thermal bound.         *)
(* ------------------------------------------------------------------------- *)

let BEAL_SEGRE_LOSS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) g (n:num) t (ff:(idx)ring).
        beal_sm_scaled_model k v kappa Z /\
        field ff /\ FINITE (ring_carrier ff) /\
        &0 <= t
        ==> beal_asym_le (beal_sm_uu Z)
              (beal_pc_read_cost (beal_sm_series Z)
                 (\z. beal_segre_env g n (ring_carrier ff))
                 (beal_segre_outputs (beal_sm_series Z) g n (\z. ff)
                    (beal_pc_probe_mask (beal_sm_series Z) (beal_angle_all g)
                       (\z. ring_additive_group ff) (beal_angle_wide g)
                       (vec 0) (beal_cone_up t))))
              (\z. beal_pc_read_cost (beal_sm_series Z)
                     (\z. beal_segre_env g n (ring_carrier ff))
                     (beal_segre_taps (beal_sm_series Z) g n ff t) z +
                   (&2 * &n) *
                   (((beal_angle_eta g * beal_angle_omega g) * t) *
                    log(&(CARD(ring_carrier ff)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  ABBREV_TAC `X = \z:beal_sm_iota. ring_additive_group (ff:(idx)ring)` THEN
  SUBGOAL_THEN `beal_pc_groups (X:beal_sm_iota->(idx)group)`
  ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN
    ASM_SIMP_TAC[BEAL_SEGRE_CMP_GROUPS];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = beal_pc_probe_mask (beal_sm_series (Z:beal_sm)) (beal_angle_all g)
          X (beal_angle_wide g) (vec 0) (beal_cone_up t)` THEN
  ABBREV_TAC
   `Q = beal_pc_probe_mask (beal_sm_series (Z:beal_sm)) (beal_angle_all g)
          X (beal_angle_mid g) (vec 0) (beal_cone_up t)` THEN
  SUBGOAL_THEN
   `beal_pc_probe (beal_sm_series (Z:beal_sm)) (beal_angle_all g) X P /\
    beal_pc_probe (beal_sm_series (Z:beal_sm)) (beal_angle_all g) X Q`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P"; "Q"] THEN
    ASM_SIMP_TAC[BEAL_PC_PROBE_MASK];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_pc_probe_le (Q:beal_sm_world-> beal_sm_value->bool) P`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P"; "Q"] THEN REWRITE_TAC[beal_pc_probe_mask] THEN
    ASM_SIMP_TAC[GSYM BEAL_PC_PROBE_FOCUS_FOCUS; BEAL_PC_PROBE_TAP; BEAL_ANGLE_MID_LE_WIDE;
      BEAL_ANGLE_WIDE_LE] THEN
    ASM_SMT_TAC[BEAL_PC_PROBE_FOCUS_MONO; BEAL_PC_PROBE_TAP; BEAL_ANGLE_WIDE_LE;
      BEAL_PC_PROBE_FOCUS; beal_pc_probe_mask; BEAL_PC_PROBE_MASK_LE_TAP; BEAL_ANGLE_MID_LE_WIDE;
      BEAL_CONE_TEMP_UP; BEAL_CONE_TEMP_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `g:beal_angle`; `n:num`;
    `\z:beal_sm_iota. (ff:(idx)ring)`; `P:beal_sm_world->beal_sm_value->bool`;
    `Q:beal_sm_world->beal_sm_value->bool`] BEAL_SEGRE_OUTPUTS_COST_LE) THEN
  ASM_REWRITE_TAC[BEAL_SM_SERIES_U] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o ISPECL
   [`beal_sm_series (Z:beal_sm)`; `beal_angle_all g`;
    `X:beal_sm_iota->(idx)group`] o MATCH_MP BEAL_PC_PROBE_DEFECT_OF_GE) THEN
  REWRITE_TAC[BEAL_SM_SERIES_U] THEN DISCH_TAC THEN
  MAP_EVERY (fun sj -> MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `beal_angle_all g`; sj;
    `ff:(idx)ring`; `t:real`] BEAL_SEGRE_THM_LEN_MASK))
   [`beal_angle_wide g`; `beal_angle_mid g`] THEN
  ASM_REWRITE_TAC[BEAL_SM_SERIES_U; BEAL_ANGLE_WIDE_LE; BEAL_ANGLE_MID_LE;
                  BEAL_ANGLE_MASS_MID] THEN
  REPEAT DISCH_TAC THEN
  ABBREV_TAC `lc = log(&(CARD(ring_carrier (ff:(idx)ring))))` THEN
  SUBGOAL_THEN `&0 <= lc` ASSUME_TAC THENL
   [EXPAND_TAC "lc" THEN MATCH_MP_TAC LOG_POS THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LE; ARITH_RULE `1 <= n <=> ~(n = 0)`;
                 CARD_EQ_0; RING_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  ABBREV_TAC `K = ((beal_angle_eta g * beal_angle_omega g) * t) * lc` THEN
  SUBGOAL_THEN
   `beal_cone_sector_mass (beal_angle_wide g) * t * lc -
    beal_angle_omega g * t * lc <= K`
  ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN
    MP_TAC(ISPECL
     [`beal_angle_eta g * beal_angle_omega g + beal_angle_omega g -
       beal_cone_sector_mass (beal_angle_wide g)`; `t * lc`] REAL_LE_MUL) THEN
    ASM_SMT_TAC[REAL_LE_MUL; BEAL_ANGLE_MASS_WIDE_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_asym_le (beal_sm_uu (Z:beal_sm))
      (\i. &(2 * n - 1) *
           beal_pc_probe_defect (beal_sm_series Z) (beal_angle_all g) X P Q i)
      (\i. &(2 * n - 1) * K)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_ASYM_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    BEAL_ASYM_ASM_ARITH_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(2 * n - 1) * K <= (&2 * &n) * K` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_MUL; BEAL_ANGLE_POS; BEAL_ANGLE_OMEGA_POS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_segre_taps] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "beal_asym_le"
    with Failure _ -> false))) THEN
  CONV_TAC BEAL_SEGRE_THM_ALPHA_CONV THEN REPEAT DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_SEGRE_THERMAL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) g (n:num) t (ff:(idx)ring).
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        field ff /\ FINITE (ring_carrier ff) /\
        ring_char ff = tr_arith_fin_place_res_prime k v /\
        &0 < kappa /\ &0 <= t
        ==> beal_asym_le (beal_sm_uu Z)
              (\z. ((t * beal_angle_omega g) *
                    log(&(CARD(ring_carrier ff)))) *
                   ((&2 * &n) * (&1 - &10 * beal_angle_eta g) -
                    sqrt(&2 * &n)))
              (beal_pc_read_cost (beal_sm_series Z)
                 (\z. beal_segre_env g n (ring_carrier ff))
                 (beal_segre_taps (beal_sm_series Z) g n ff t))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  SUBGOAL_THEN `&2 <= &(CARD(ring_carrier (ff:(idx)ring)))` ASSUME_TAC THENL
   [MP_TAC(ISPEC `ff:(idx)ring` FINITE_FIELD_CARD_CHAR_POWER) THEN
    ASM_SIMP_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `e:num` THEN
    STRIP_TAC THEN ASM_SIMP_TAC[REAL_OF_NUM_LE] THEN
    TRANS_TAC LE_TRANS `p EXP 1` THEN ASM_SMT_TAC[LE_EXP; PRIME_GE_2; BEAL_SM_RES_PRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < kappa * log(&p)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; LOG_POS_LT; PRIME_GE_2; BEAL_SM_RES_PRIME];
    ALL_TAC] THEN
  MP_TAC(SPECL [`g:beal_angle`; `&(CARD(ring_carrier (ff:(idx)ring)))`;
                `kappa * log(&p)`; `t:real`] BEAL_SEGRE_PERIODS) THEN
  ASM_SIMP_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`D:beal_band`; `E:beal_band`] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SEGRE_COMPARE) THEN
  MP_TAC(SPEC_ALL BEAL_SEGRE_TRANSFER) THEN
  MP_TAC(SPEC_ALL BEAL_SEGRE_LOSS) THEN
  ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `lc = log(&(CARD(ring_carrier (ff:(idx)ring))))` THEN
  SUBGOAL_THEN
   `((t * beal_angle_omega g) * lc) *
    ((&2 * &n) * (&1 - &10 * beal_angle_eta g) - sqrt(&2 * &n)) <=
    (&2 * &n - sqrt(&2 * &n)) *
    (beal_angle_omega g * (beal_band_len D * t)) -
    (&2 * &n) * (((beal_angle_eta g * beal_angle_omega g) * t) * lc)`
  ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL BEAL_ANGLE_POS) THEN
    MP_TAC(SPEC_ALL BEAL_ANGLE_OMEGA_POS) THEN
    MAP_EVERY ABBREV_TAC
     [`s = sqrt(&2 * &n)`; `w = beal_angle_omega g`;
      `h = beal_angle_eta g`; `d = beal_band_len D`] THEN
    REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`((&2 * &n - s) * w) * t`;
                   `d - (&1 - &6 * h) * lc`] REAL_LE_MUL) THEN
    MP_TAC(ISPECL [`(&6 * &n + &6 * s) * h`; `(t * w) * lc`] REAL_LE_MUL) THEN
    ASM_SMT_TAC[REAL_LE_MUL; SQRT_POS_LE; LOG_POS; BEAL_SEGRE_MAIN_TERM_NONNEG;
      beal_segre_main_term];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "beal_asym_le"
    with Failure _ -> false))) THEN
  REWRITE_TAC[beal_segre_main_term] THEN
  REPEAT DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

type_invention_error := false;;
