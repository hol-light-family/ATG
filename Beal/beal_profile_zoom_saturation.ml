(* ========================================================================= *)
(* The saturation of residue labels in the zoomed world of a scaled model.   *)
(* Reading one logarithmic period of a family of residue labels (integral    *)
(* scalars of the laboratories, fixed by the q-th power map and pairwise     *)
(* distinct modulo the maximal ideal, q a positive power of the residue      *)
(* prime) taps the labels: a world value whose reduced labels are in the     *)
(* window of the rectangular profile of height t on a band that covers the   *)
(* frequencies up to powers of q is at the site beal_cone_up t (the rule     *)
(* BEAL_SM_WINDOW_LAWS_AT_OF_WIN of the window laws of                       *)
(* Beal/beal_profile_rules.ml).                                              *)
(*                                                                           *)
(* The theorems (the file has no definition):                                *)
(*   BEAL_SM_ZOOMING_EXISTS_COVERS   one tail bound serves all stages, at    *)
(*                                   the scale b i                           *)
(*   BEAL_SM_ZOOMING_READ_SAT        reading one logarithmic period taps the *)
(*                                   residue labels                          *)
(*   BEAL_SM_ZOOMING_AT_OF_WIN       the rule of the window laws, with the   *)
(*                                   hypothesis on the labels in the form    *)
(*                                   beal_lm_saturation_labels               *)
(*                                                                           *)
(* Encoding (as Beal/beal_profile_zoom_apply.ml and                          *)
(* Beal/beal_profile_saturation.ml; the rule BEAL_SM_WINDOW_LAWS_AT_OF_WIN   *)
(* as in Beal/beal_profile_rules.ml).                                        *)
(* - The index set of the labels is Y:idx->bool with FINITE Y and            *)
(*   ~(Y = {}); the labels are l:I->idx->B; that eventually along the zoom   *)
(*   ultrafilter l i is a family of labels of the laboratory i is            *)
(*   eventually (\i. beal_lm_saturation_labels (beal_sm_lab Z i) Y q (l i))  *)
(*   (beal_sm_u Z). The rule BEAL_SM_WINDOW_LAWS_AT_OF_WIN has the three     *)
(*   conditions of beal_lm_saturation_labels written out with the            *)
(*   operations of beal_sm_ring Z; the two forms are converted by            *)
(*   REWRITE_TAC[beal_lm_saturation_labels] and BEAL_SM_LAB_RING.            *)
(* - That s covers at q is beal_prof_covers (&q) s; 1 < q is &1 < &q; the    *)
(*   preimage of s under r |-> b i * r is {r | beal_sm_b Z i * r IN s} (the  *)
(*   form of BEAL_PROF_IS_BAND_DILATE, BEAL_PROF_COVERS_DILATE); the cover   *)
(*   of a stage is beal_lm_saturation_cover.                                 *)
(* - The readings are on the atoms (\z. beal_cone_env_atom si Y); the tap    *)
(*   of the labels at the height t is beal_pc_read_tap (beal_sm_series Z)    *)
(*   (atoms) (beal_cone_up t) (\z y. y); the map of the reading of the       *)
(*   window is (\z y. beal_sm_red Z z (l (FST z) y)), at the outer index i   *)
(*   the code beal_lm_saturation_code (beal_sm_lab Z i) (l i) (unfold        *)
(*   beal_sm_red and beal_lm_saturation_code).                               *)
(* - BEAL_SM_ZOOMING_AT_OF_WIN: x is typed by the EXPLICIT hypothesis        *)
(*   beal_pc_val (\z. Y) x, as in the rule (the hypothesis                   *)
(*   beal_pc_world_has W .. types the reduced value only, and                *)
(*   beal_pc_world_at is not normalized).                                    *)
(* The Bose laws: the statements have the typing only, and the file has the  *)
(* needs line of Beal/beal_bose_existence.ml. No proof of this file cites a  *)
(* Bose law itself; the laws enter through BEAL_LM_SATURATION_BOUND and      *)
(* BEAL_SM_ZOOMING_ASSIGN.                                                   *)
(* The proof uses BEAL_SM_ZOOMING_ASYM_PACK_LE_ZERO of                       *)
(* Beal/beal_profile_zoom_scale.ml (a pack of asymptotic values bounded at   *)
(* each stage by constants that tend to zero is at most zero).               *)
(* Proofs.                                                                   *)
(* - BEAL_SM_ZOOMING_EXISTS_COVERS: BEAL_PROF_COVERS_FINITE_TAIL gives A; at *)
(*   r >= A / b i apply it to b i * r in [A, b i * r].                       *)
(* - BEAL_SM_ZOOMING_READ_SAT: BEAL_SM_ZOOMING_READ_WIN at the atoms (the    *)
(*   code is typed at every index: BEAL_SM_RED; atoms are typed for every    *)
(*   map), BEAL_PC_READ_PACK_TAP, BEAL_PC_READ_LE_IFF_UB_ZERO,               *)
(*   BEAL_PC_READ_UB_PACK with the sequence                                  *)
(*   e i = (card - 1) * (A / b i) * max 0 t, which tends to 0 along the zoom *)
(*   ultrafilter (BEAL_SM_TENDSTO_B), so its pack is asymptotically at most  *)
(*   0 (BEAL_SM_ZOOMING_ASYM_PACK_LE_ZERO, with BEAL_PC_READ_UB_WEAKEN: only *)
(*   the inequality is needed); at each i BEAL_LM_SATURATION_BOUND with      *)
(*   BEAL_PROF_IS_BAND_DILATE and the cover of                               *)
(*   BEAL_SM_ZOOMING_EXISTS_COVERS.                                          *)
(* - BEAL_SM_ZOOMING_AT_OF_WIN: BEAL_SM_ZOOMING_ASSIGN and                   *)
(*   BEAL_PC_WORLD_ASSIGNS_ATOM for the reduced value; the codes are         *)
(*   injective eventually (BEAL_LM_SATURATION_LABELS_INJ with                *)
(*   BEAL_SM_EVENTUALLY_IFF), so the typing and the site pass from the       *)
(*   reduced value to x (BEAL_PC_WORLD_TYPED_OF_FACTORS,                     *)
(*   BEAL_PC_WORLD_AT_OF_FACTORS); then BEAL_SM_ZOOMING_READ_SAT with        *)
(*   BEAL_PC_READ_LE_IFF, BEAL_PC_WORLD_SEES_TAP, BEAL_PC_WORLD_SEES_READ.   *)
(* Inputs: Beal/beal_profile_zoom_apply.ml (BEAL_SM_ZOOMING_READ_WIN,        *)
(* _ASSIGN; through it the other zoom files),                                *)
(* Beal/beal_profile_saturation.ml (beal_lm_saturation_labels,               *)
(* beal_lm_saturation_cover, BEAL_LM_SATURATION_BOUND,                       *)
(* BEAL_LM_SATURATION_LABELS_INJ). Uses the Bose laws.                       *)
(* Arithmetic priority: real. The natural number variables q, n are          *)
(* annotated.                                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_zoom_apply.ml";;
needs "Beal/beal_profile_saturation.ml";;
needs "Beal/beal_bose_existence.ml";;        (* the Bose laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The covers of the stages.                                                 *)
(* ------------------------------------------------------------------------- *)

(* One tail bound serves all stages, at the scale b i                        *)
let BEAL_SM_ZOOMING_EXISTS_COVERS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) s (q:num).
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_is_band s /\
        &1 < &q /\
        beal_prof_covers (&q) s
        ==> ?A. &0 < A /\
                !i. beal_lm_saturation_cover q {r | beal_sm_b Z i * r IN s}
                      (A / beal_sm_b Z i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`&q:real`; `s:real->bool`] BEAL_PROF_COVERS_FINITE_TAIL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `A:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:I` THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:I` o MATCH_MP BEAL_SM_B_POS) THEN
  REWRITE_TAC[beal_lm_saturation_cover; IN_ELIM_THM] THEN
  X_GEN_TAC `r:real` THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `beal_sm_b (Z:beal_sm) i * r`) THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num`
   (MP_TAC o SPEC `beal_sm_b (Z:beal_sm) i * r`)) THEN
  ASM_SMT_TAC[IN_REAL_INTERVAL; real_div;
    REAL_MUL_ASSOC]);;

let BEAL_SM_ZOOMING_READ_SAT_LZ = prove
 (`!(L:beal_series) A R S.
      beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S /\
      beal_pc_read_ub L A R S (\i. &0)
      ==> beal_pc_read_le R S`,
  MESON_TAC[BEAL_PC_READ_LE_IFF_UB_ZERO]);;

let BEAL_SM_ZOOMING_READ_SAT_FSTP = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm).
      FST (beal_pc_series_pack u v lab) = beal_asym_tensor u v`,
  REWRITE_TAC[beal_pc_series_pack]);;

let BEAL_SM_ZOOMING_READ_SAT_PHYS_RISE = prove
 (`!(Z:beal_sm) i a t s.
      beal_sm_zooming_phys Z i (beal_prof_rise a t s) =
      beal_prof_rise a t {r | beal_sm_b Z i * r IN s}`,
  REWRITE_TAC[FUN_EQ_THM; beal_sm_zooming_phys; beal_prof_rise;
              IN_ELIM_THM]);;

let BEAL_SM_ZOOMING_READ_SAT_CODE_EQ = prove
 (`!(Lm:beal_lm) l.
      beal_lm_saturation_code Lm l = (\i y. beal_lm_red Lm i (l y))`,
  REWRITE_TAC[FUN_EQ_THM; beal_lm_saturation_code]);;

(* ------------------------------------------------------------------------- *)
(* Reading one logarithmic period taps the residue labels (with the Bose     *)
(* laws).                                                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_SM_ZOOMING_READ_SAT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (Y:idx->bool) si s (q:num) l t.
        beal_sm_scaled_model k v kappa Z /\
        FINITE Y /\
        ~(Y = {}) /\
        beal_prof_is_band s /\
        (?n:num. 0 < n /\ q = tr_arith_fin_place_res_prime k v EXP n) /\
        beal_prof_covers (&q) s /\
        eventually (\i. beal_lm_saturation_labels (beal_sm_lab Z i) Y q (l i))
                   (beal_sm_u Z)
        ==> beal_pc_read_le
              (beal_pc_read_tap (beal_sm_series Z)
                 (\z. beal_cone_env_atom si Y) (beal_cone_up t) (\z y. y))
              (beal_pc_probe_read (beal_sm_series Z) si
                 (\z. ring_additive_group (beal_sm_r Z z))
                 (\z. beal_cone_env_atom si Y)
                 (beal_sm_win Z si Beal_shape_id (&0)
                    (beal_prof_rise (&0) t s))
                 (\z y. beal_sm_red Z z (l (FST z) y)))`,
  let uu = `beal_sm_u (Z:beal_sm)`
  and vv = `beal_lm_u:((B)beal_lm_iota)net`
  and lab = `\(i:I) (j:(B)beal_lm_iota). beal_lm_pm (beal_sm_lab (Z:beal_sm) i)`
  and env = `\(i:I) (j:(B)beal_lm_iota). beal_cone_env_atom si (Y:idx->bool)`
  and rr =
   `\i:I. beal_pc_read_tap
            ((beal_lm_u:((B)beal_lm_iota)net),
             (\j. beal_lm_pm (beal_sm_lab (Z:beal_sm) i)))
            (\j. beal_cone_env_atom si (Y:idx->bool)) (beal_cone_up t)
            (\(j:(B)beal_lm_iota) (y:idx). y)`
  and ss =
   `\i:I. beal_pc_probe_read (beal_lm_series (beal_sm_lab (Z:beal_sm) i)) si
            (\j. ring_additive_group (beal_lm_r (beal_sm_lab Z i) j))
            (\j. beal_cone_env_atom si (Y:idx->bool))
            (beal_sm_zooming_frame Z i si Beal_shape_id (&0)
               (beal_prof_rise (&0) t s))
            (\j y. beal_lm_red (beal_sm_lab Z i) j ((l:I->idx->B) i y))`
  and dd =
   `\(i:I) (j:(B)beal_lm_iota).
       ((&(CARD(Y:idx->bool)) - &1) * (A / beal_sm_b (Z:beal_sm) i)) *
       max (&0) t` in
  let ubp = REWRITE_RULE[]
   (ISPECL [uu; vv; lab; env; rr; ss; dd] BEAL_PC_READ_UB_PACK) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SM_ZOOMING_PACK_TYPING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LAB) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_B_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  SUBGOAL_THEN
   `&1 < &q /\
    ?m:num. q = tr_arith_fin_place_res_prime (k:K ring) v EXP m`
  (CONJUNCTS_THEN ASSUME_TAC) THENL
   [ASM_SMT_TAC[REAL_OF_NUM_LT; LT_EXP; PRIME_GE_2; EXP];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_SM_ZOOMING_EXISTS_COVERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `((\i. ((&(CARD(Y:idx->bool)) - &1) * (A / beal_sm_b (Z:beal_sm) i)) *
          max (&0) t) ---> &0) (beal_sm_u Z)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `((\i. A / beal_sm_b (Z:beal_sm) i) ---> &0) (beal_sm_u Z)`
    ASSUME_TAC THENL
     [REWRITE_TAC[tendsto_real; REAL_SUB_RZERO] THEN X_GEN_TAC `e:real` THEN
      DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `\x:real. A / e < x` o
        REWRITE_RULE[lib_tendsto] o MATCH_MP BEAL_SM_TENDSTO_B) THEN
      REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN
      ANTS_TAC THENL
       [EXISTS_TAC `A / e + &1` THEN REWRITE_TAC[real_ge] THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      ASM_SMT_TAC[EVENTUALLY_MONO; REAL_ABS_DIV; REAL_LT_LDIV_EQ];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `&(CARD(Y:idx->bool)) - &1` o
      MATCH_MP REALLIM_LMUL) THEN
    DISCH_THEN(MP_TAC o SPEC `max (&0) t` o MATCH_MP REALLIM_RMUL) THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:I. beal_pc_envs
            (\j:(B)beal_lm_iota. beal_cone_env_atom si (Y:idx->bool))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[beal_pc_envs; BEAL_CONE_ENV_ATOM]; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[BEAL_PROF_SHAPE_ID_X] (ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `si:beal_sector`;
    `Beal_shape_id`; `&0`; `beal_prof_rise (&0) t s`;
    `\z:beal_sm_iota. beal_cone_env_atom si (Y:idx->bool)`;
    `\(z:beal_sm_iota) (y:idx).
        beal_sm_red (Z:beal_sm) z ((l:I->idx->B) (FST z) y)`]
   BEAL_SM_ZOOMING_READ_WIN)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_ENV_ATOM; BEAL_CONE_ENV_TYPED_ATOM; EVENTUALLY_TRUE;
      beal_pc_envs; BEAL_SM_RED];
    REWRITE_TAC[beal_sm_red] THEN DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [uu; vv; lab; env; `beal_cone_up t`;
    `\(i:I) (j:(B)beal_lm_iota) (y:idx). y`] BEAL_PC_READ_PACK_TAP) THEN
  ASM_REWRITE_TAC[GSYM BEAL_SM_SERIES_PACK] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN (lhand(concl ubp)) STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_PC_READ_TAP];
      X_GEN_TAC `i:I` THEN
      REWRITE_TAC[beal_lm_series] THEN MATCH_MP_TAC BEAL_PC_PROBE_READ THEN
      ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPECL
         [`i:I`; `si:beal_sector`; `Beal_shape_id`; `&0`;
          `beal_prof_rise (&0) t s`]) THEN
        REWRITE_TAC[BEAL_PROF_SHAPE_ID_X];
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_LM_RED]];
      UNDISCH_TAC
       `eventually
         (\i. beal_lm_saturation_labels (beal_sm_lab (Z:beal_sm) i) Y q
                ((l:I->idx->B) i)) (beal_sm_u Z)` THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
      X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`tr_arith_fin_place_res_prime (k:K ring) v`;
        `beal_sm_lab (Z:beal_sm) i`; `Y:idx->bool`; `q:num`;
        `(l:I->idx->B) i`; `si:beal_sector`;
        `{r | beal_sm_b (Z:beal_sm) i * r IN s}`;
        `A / beal_sm_b (Z:beal_sm) i`; `t:real`]
       BEAL_LM_SATURATION_BOUND) THEN
      ASM_SIMP_TAC[BEAL_PROF_IS_BAND_DILATE; REAL_LT_DIV] THEN
      ASM_SMT_TAC[beal_lm_series; BEAL_SM_ZOOMING_READ_SAT_CODE_EQ;
        beal_sm_zooming_frame; BEAL_SM_ZOOMING_READ_SAT_PHYS_RISE]];
    ALL_TAC] THEN
  MP_TAC ubp THEN
  MP_TAC(ISPECL [uu; vv; lab; env; rr] BEAL_PC_READ_PACK) THEN
  MP_TAC(ISPECL [uu; vv; lab; env; ss] BEAL_PC_READ_PACK) THEN
  ASM_SMT_TAC[BEAL_PC_SERIES_PACK; BEAL_SM_ZOOMING_READ_SAT_LZ;
    BEAL_PC_READ_UB_WEAKEN; BEAL_SM_ZOOMING_READ_SAT_FSTP;
    BEAL_SM_ZOOMING_ASYM_PACK_LE_ZERO; ALWAYS_EVENTUALLY; BEAL_ASYM_LE_REFL]);;

(* The rule BEAL_SM_WINDOW_LAWS_AT_OF_WIN of the window laws, with the       *)
(* hypothesis on the labels in the form beal_lm_saturation_labels            *)
let BEAL_SM_ZOOMING_AT_OF_WIN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W (Y:idx->bool) si s (q:num) l x t.
        beal_sm_scaled_model k v kappa Z /\
        FINITE Y /\
        ~(Y = {}) /\
        beal_prof_is_band s /\
        (?n:num. 0 < n /\ q = tr_arith_fin_place_res_prime k v EXP n) /\
        beal_prof_covers (&q) s /\
        eventually (\i. beal_lm_saturation_labels (beal_sm_lab Z i) Y q (l i))
                   (beal_sm_u Z) /\
        beal_pc_val (\z. Y) x /\
        beal_pc_world_has W
          (beal_sm_win Z si Beal_shape_id (&0) (beal_prof_rise (&0) t s))
          (\z w. beal_sm_red Z z (l (FST z) (x z w)))
        ==> beal_pc_world_at (beal_sm_series Z) W (beal_cone_up t) x`,
  let ser = `beal_sm_series (Z:beal_sm)`
  and ww = `W:beal_sm_world`
  and xx = `x:beal_sm_value`
  and xr =
   `\(z:beal_sm_iota) (w:beal_sm_samples).
       beal_sm_red (Z:beal_sm) z
         ((l:I->idx->B) (FST z)
            ((x:beal_sm_value) z w))`
  and env = `\z:beal_sm_iota. beal_cone_env_atom si (Y:idx->bool)`
  and grp = `\z. ring_additive_group (beal_sm_r (Z:beal_sm) z)`
  and win =
   `beal_sm_win (Z:beal_sm) si Beal_shape_id (&0) (beal_prof_rise (&0) t s)`
  and rmap =
   `\(z:beal_sm_iota) (y:idx).
       beal_sm_red (Z:beal_sm) z ((l:I->idx->B) (FST z) y)` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       ASSUME_TAC)))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LAB) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[BEAL_PROF_SHAPE_ID_X] o
    SPECL [`si:beal_sector`; `Beal_shape_id`] o MATCH_MP BEAL_SM_WIN) THEN
  FIRST_ASSUM(fun sm -> FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[BEAL_PROF_SHAPE_ID_X] o
    MATCH_MP (MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_SM_WIN_NORMAL) sm))) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; ww; `si:beal_sector`;
    `Beal_shape_id`; `&0`; `beal_prof_rise (&0) t s`; xr]
   BEAL_SM_ZOOMING_ASSIGN) THEN
  ASM_SIMP_TAC[BEAL_LM_SATURATION_RADIAL; REAL_LE_REFL;
               BEAL_PROF_SHAPE_ID_X] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [ser; ww; `si:beal_sector`;
    `\z. ring_carrier (beal_sm_r (Z:beal_sm) z)`; xr]
   BEAL_PC_WORLD_ASSIGNS_ATOM) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `eventually
     (\z. !w w'. beal_sm_red (Z:beal_sm) z ((l:I->idx->B) (FST z) (x z w)) =
                 beal_sm_red Z z (l (FST z) (x z w'))
                 ==> (x:beal_sm_value)
                     z w = x z w')
     (beal_sm_uu Z)`
  ASSUME_TAC THENL
   [REWRITE_TAC[BEAL_SM_EVENTUALLY_IFF; beal_sm_red] THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; BEAL_LM_SATURATION_LABELS_INJ;
      beal_lm_saturation_code; beal_pc_val];
    ALL_TAC] THEN
  MP_TAC(ISPECL [ser; ww; `si:beal_sector`; xr; xx]
    BEAL_PC_WORLD_TYPED_OF_FACTORS) THEN
  MP_TAC(ISPECL [ser; ww; `vec 0:real^2`; xr; xx]
    BEAL_PC_WORLD_AT_OF_FACTORS) THEN
  ASM_SIMP_TAC[BEAL_SM_SERIES_U] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SM_ZOOMING_READ_SAT) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_LE_IFF] THEN
  DISCH_THEN(MP_TAC o SPECL [ww; xx]) THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_READ; BEAL_PC_WORLD_SEES_TAP;
    BEAL_CONE_ENV_ATOM; RING_ADDITIVE_GROUP; BEAL_CONE_ENV_TYPED_ATOM;
    EVENTUALLY_TRUE; BEAL_SM_RED; ETA_AX; BEAL_PC_WORLD_ASSIGNS_ATOM;
      beal_pc_envs]);;

type_invention_error := false;;
