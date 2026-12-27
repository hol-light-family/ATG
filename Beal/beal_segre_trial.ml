(* ========================================================================= *)
(* The trial reading of a mesh on a convolution gate of a scaled model (the  *)
(* input roof G of the mesh on all inputs, the output roof F on the output   *)
(* coefficients), the bodies it realizes (the trial legs of                  *)
(* Beal/beal_segre_bonus.ml at the lines of the mesh), and the lower bound   *)
(* of its cost over the cost of the fresh inputs by the Segre bound          *)
(* (BEAL_DEG_SEGRE_THEORY_BOUND): BEAL_SEGRE_MESH_TRIAL_LOWER.               *)
(*                                                                           *)
(*   beal_segre_fresh Z g n f        the same profile f on all inputs        *)
(*   beal_segre_mesh_trial Z g n M   the joint trial reading                 *)
(* Theorems: the bodies realized by the readings of a roof                   *)
(* (BEAL_SEGRE_MESH_READ_SUP, _MESH_REALIZES_ROOF); the single-input price   *)
(* and its exposure (BEAL_SEGRE_MESH_ONE_COST_EQ, _MESH_EXPOSED); the bodies *)
(* of the fresh inputs and of the trial (BEAL_SEGRE_MESH_BATCH,              *)
(* _MESH_REALIZES_FRESH, _MESH_REALIZES_TRIAL); the lower bound              *)
(* (BEAL_SEGRE_MESH_TRIAL_LOWER).                                            *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A scaled model is Z:beal_sm with beal_sm_scaled_model k v kappa Z; the  *)
(*   series is beal_sm_series Z on the total index type beal_sm_iota,        *)
(*   beal_sm_uu Z is the ultrafilter of the series, the family of rings is   *)
(*   beal_sm_r Z: the environments of the gate are                           *)
(*   \z. beal_segre_env g n (ring_carrier (beal_sm_r Z z)) and the probes at *)
(*   the shape Beal_shape_id live on \z. ring_additive_group (beal_sm_r Z z) *)
(*   (the convention of Beal/beal_profile_definitions.ml). The window of a   *)
(*   profile f on a sector si is beal_sm_win Z si Beal_shape_id (&0) f; the  *)
(*   price model at z is beal_lm_pm (beal_sm_lab Z (FST z)).                 *)
(* - The window laws are the hypothesis beal_sm_window_laws k v kappa Z next *)
(*   to the typing (Beal/beal_profile_rules.ml). The proofs use the Bose     *)
(*   laws of Beal/beal_bose_existence.ml (through BEAL_SM_REALIZES_HINGE)    *)
(*   and the Segre bound of Beal/beal_degree_segre.ml                        *)
(*   (BEAL_DEG_SEGRE_THEORY_BOUND).                                          *)
(* - A mesh M:beal_mesh (Beal/beal_segre_mesh.ml): its lines are             *)
(*   j IN beal_segre_mesh_j M (a finite set of idx); scores are s:idx->real  *)
(*   constrained on the lines; the roof of the heights of M and the scores s *)
(*   is beal_segre_roof (beal_segre_mesh_j M) (beal_segre_mesh_h M) s.       *)
(* - BEAL_SEGRE_MESH_READ_SUP: the index set is a finite nonempty set        *)
(*   s:C->bool; the supremum of the functions f j is                         *)
(*   \r. sup (IMAGE (\j. f j r) s) (the form of beal_segre_roof:             *)
(*   BEAL_SEGRE_ROOF_AS_SUP); the supremum of the readings is                *)
(*   beal_pc_read_fsup; the hypothesis on f is for j IN s.                   *)
(* - Bodies: the sums over the lines are beal_cone_body_sum over             *)
(*   beal_segre_mesh_j M; a leg at a site is beal_cone_leg_at_site; the      *)
(*   product of a scalar a and a function f is \w. ring_mul (ring) a (f w),  *)
(*   in the ring beal_cone_pm_ring (beal_lm_pm (beal_sm_lab Z (FST z))) (the *)
(*   form of Beal/beal_degree_degree_bound.ml; it is beal_sm_ring Z:         *)
(*   BEAL_SM_LAB_RING). The assignment set of the gate is                    *)
(*   ixpi (ixprod (ixnums 2) (ixnums n)) (\c. ring_carrier (beal_sm_r Z z)), *)
(*   the carrier of the environment (BEAL_SEGRE_ENV_CARRIER).                *)
(* - beal_deg_one_cost, beal_deg_exposed, beal_deg_plain                     *)
(*   (Beal/beal_degree_degree_bound.ml) and beal_segre_mesh_trial_legs       *)
(*   (Beal/beal_segre_bonus.ml) are taken at L = beal_sm_lab Z,              *)
(*   b = beal_sm_b Z, the lines beal_segre_mesh_j M and the inputs           *)
(*   ixprod (ixnums 2) (ixnums n). beal_deg_flat (beal_sm_u Z) =             *)
(*   beal_sm_uu Z (BEAL_SEGRE_FLAT_UU); the statements are written with      *)
(*   beal_sm_uu Z. Costs and capacities are sequences up to beal_asym_eq; a  *)
(*   constant is \z. c.                                                      *)
(* - BEAL_SEGRE_MESH_BATCH is stated for a series L:beal_series (its price   *)
(*   model at z is SND L z); the index sets J, D are finite sets of any      *)
(*   types; the typing of the legs p z j d and of the readings R d is        *)
(*   explicit; beal_pc_envs A covers the empty D.                            *)
(* - BEAL_SEGRE_MESH_REALIZES_ROOF: the hypothesis on x and y is for the     *)
(*   assignments w in the carrier of A z.                                    *)
(* Lemmas.                                                                   *)
(*   BEAL_SEGRE_DEC_AT       the decoding of Beal/beal_segre_laws.ml is      *)
(*       beal_segre_at of Beal/beal_segre_bonus.ml (the two codings of a     *)
(*       letter meet in this file)                                           *)
(*   BEAL_SEGRE_FLAT_UU      (above)                                         *)
(*   BEAL_SEGRE_SIDES_WIN, BEAL_SEGRE_FRESH, BEAL_SEGRE_MESH_TRIAL   the     *)
(*       typing: the windows on the two sides are sides, fresh and trial     *)
(*       are readings (no window law is needed)                              *)
(*   BEAL_SEGRE_MESH_SETTING   the typing facts of the readings on the       *)
(*       inputs of a gate, stated once (the series, the laboratories, the    *)
(*       finite stage rings, the environments, the price models and the      *)
(*       assignment sets)                                                    *)
(*   BEAL_SEGRE_MESH_BATCH_SUP   the companion of BEAL_SEGRE_MESH_BATCH for  *)
(*       the sup of two readings: it realizes the sum over the lines with    *)
(*       the legs added; the price models and the carriers are variables     *)
(*       pm, C tied to the series and the environments by two equations,     *)
(*       so that the lemma applies by matching                               *)
(*   BEAL_SEGRE_MESH_BOUND_TRIAL_LEGS   the Segre bound                      *)
(*       BEAL_DEG_SEGRE_THEORY_BOUND applied to the trial legs (from         *)
(*       BEAL_SEGRE_MESH_BONUS, BEAL_SEGRE_MESH_EXPOSED and                  *)
(*       BEAL_SEGRE_MESH_TRIAL_LEGS)                                         *)
(* Inputs: Beal/beal_segre_mesh.ml (the mesh, its roofs G, F, gain and       *)
(* exposure); Beal/beal_segre_read.ml (beal_segre_inputs, beal_segre_sides,  *)
(* BEAL_SEGRE_INPUTS; through it beal_segre_outputs of                       *)
(* Beal/beal_segre_laws.ml and the public laws of the probe calculus);       *)
(* Beal/beal_profile_laws.ml (BEAL_SM_TAP_LE_WIN_ZERO,                       *)
(* BEAL_PROF_SHAPE_CARD_ID; through it Beal/beal_profile_rules.ml: the       *)
(* predicate beal_sm_window_laws with BEAL_SM_WINDOW_LAWS_WIN_SUP,           *)
(* _WIN_LEN_SUB, and Beal/beal_profile_definitions.ml: beal_sm_win);         *)
(* Beal/beal_degree_degree_bound.ml (beal_deg_one_cost, beal_deg_exposed,    *)
(* beal_deg_multi_cost, beal_deg_plain, beal_deg_val_at);                    *)
(* Beal/beal_segre_bonus.ml (beal_segre_conv_lift,                           *)
(* beal_segre_mesh_trial_legs, BEAL_SEGRE_MESH_BONUS);                       *)
(* Beal/beal_profile_hinge.ml (BEAL_SM_REALIZES_HINGE);                      *)
(* Beal/beal_degree_segre.ml (the Segre bound);                              *)
(* Beal/beal_bose_existence.ml (the Bose laws). The realizes laws            *)
(* (BEAL_PC_READ_REALIZES_FINSET_SUP, _SUP, _CONGR, _COST) are in            *)
(* Beal/beal_probe_calculus_tensor_action.ml, which is loaded through the    *)
(* profile files. Beal/beal_degree_support_sums.ml (for the proofs of        *)
(* BEAL_SEGRE_MESH_BATCH and BEAL_SEGRE_MESH_BATCH_SUP:                      *)
(* BEAL_DEG_SUMS_AT_SITES_SWAP, the interchange of a sum of legs with the    *)
(* sum over the lines, and through it Beal/beal_cone_back.ml:                *)
(* BEAL_CONE_BACK_SUM_ADD, the sum of two families of bodies).               *)
(* Proofs. BEAL_SEGRE_MESH_READ_SUP carries the radiality of the supremum    *)
(* through the induction over the finite set; BEAL_SEGRE_MESH_BATCH cites    *)
(* the interchange lemma BEAL_DEG_SUMS_AT_SITES_SWAP;                        *)
(* BEAL_SEGRE_MESH_EXPOSED takes the neighbourhood                           *)
(* abs t < beal_segre_mesh_s M j of 0.                                       *)
(* Used in Beal/beal_segre_comparison.ml (beal_segre_fresh,                  *)
(* beal_segre_mesh_trial, BEAL_SEGRE_MESH_TRIAL_LOWER).                      *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_segre_mesh.ml";;
needs "Beal/beal_segre_read.ml";;
needs "Beal/beal_profile_laws.ml";;
needs "Beal/beal_degree_degree_bound.ml";;
needs "Beal/beal_segre_bonus.ml";;
needs "Beal/beal_profile_hinge.ml";;
needs "Beal/beal_degree_segre.ml";;
needs "Beal/beal_bose_existence.ml";;        (* the Bose laws *)
needs "Beal/beal_degree_support_sums.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The fresh inputs and the trial reading.                                   *)
(* ------------------------------------------------------------------------- *)

(* The fresh inputs: the same profile on all inputs *)
let beal_segre_fresh = new_definition
 `beal_segre_fresh (Z:beal_sm) (g:beal_angle) (n:num) (f:real->real) =
    beal_segre_inputs (beal_sm_series Z) g n (beal_sm_r Z)
      (\b. beal_sm_win Z (beal_angle_side g b) Beal_shape_id (&0) f)`;;

(* The joint trial reading of a mesh *)
let beal_segre_mesh_trial = new_definition
 `beal_segre_mesh_trial (Z:beal_sm) (g:beal_angle) (n:num) (M:beal_mesh) =
    beal_pc_read_sup
      (beal_segre_fresh Z g n (beal_segre_mesh_g M))
      (beal_segre_outputs (beal_sm_series Z) g n (beal_sm_r Z)
         (beal_sm_win Z (beal_angle_all g) Beal_shape_id (&0)
                      (beal_segre_mesh_f M)))`;;

(* The decoding of Beal/beal_segre_laws.ml in terms of beal_segre_at *)
let BEAL_SEGRE_DEC_AT = prove
 (`!(n:num) x.
        beal_segre_dec n x =
        beal_segre_at (ixapp (ixprod (ixnums 2) (ixnums n)) x)`,
  REWRITE_TAC[FUN_EQ_THM; beal_segre_dec; beal_segre_at]);;

(* The flattened ultrafilter of the laboratories is beal_sm_uu Z *)
let BEAL_SEGRE_FLAT_UU = prove
 (`!Z:beal_sm. beal_deg_flat (beal_sm_u Z) = beal_sm_uu Z`,
  REWRITE_TAC[beal_deg_flat; beal_sm_uu]);;

(* The windows of one profile on the two sides are sides *)
let BEAL_SEGRE_SIDES_WIN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) g a f.
        beal_sm_scaled_model k v kappa Z
        ==> beal_segre_sides (beal_sm_series Z) g (beal_sm_r Z)
              (\b. beal_sm_win Z (beal_angle_side g b) Beal_shape_id a f)`,
  ASM_SMT_TAC[beal_segre_sides; BEAL_SM_WIN_ID]);;

(* The typing of fresh *)
let BEAL_SEGRE_FRESH = prove
 (`!(k:K ring) v kappa (Z:beal_sm) g (n:num) f.
        beal_sm_scaled_model k v kappa Z
        ==> beal_pc_read (beal_sm_series Z)
              (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z)))
              (beal_segre_fresh Z g n f)`,
  ASM_SIMP_TAC[beal_segre_fresh; BEAL_SEGRE_INPUTS; BEAL_SM_SERIES;
    BEAL_SM_R_FINITE; BEAL_SEGRE_SIDES_WIN]);;

(* The typing of trial *)
let BEAL_SEGRE_MESH_TRIAL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) g (n:num) M.
        beal_sm_scaled_model k v kappa Z
        ==> beal_pc_read (beal_sm_series Z)
              (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z)))
              (beal_segre_mesh_trial Z g n M)`,
  ASM_SMT_TAC[beal_segre_mesh_trial; BEAL_SM_SERIES; BEAL_SM_R_FINITE;
    BEAL_SEGRE_FRESH; BEAL_SM_WIN_ID; BEAL_PC_READ_SUP; BEAL_SEGRE_OUTPUTS]);;

(* ------------------------------------------------------------------------- *)
(* The bodies realized by the readings of a roof.                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_SEGRE_MESH_READ_SUP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si A x (f:C->real->real) s.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_pc_envs A /\
        (!z y. y IN beal_cone_env_carrier (A z)
               ==> x z y IN ring_carrier (beal_sm_r Z z)) /\
        eventually (\z. beal_cone_env_typed (A z) si (x z)) (beal_sm_uu Z) /\
        FINITE s /\ ~(s = {}) /\
        (!j. j IN s ==> beal_prof_radial (&0) (f j))
        ==> beal_pc_probe_read (beal_sm_series Z) si
              (\z. ring_additive_group (beal_sm_r Z z)) A
              (beal_sm_win Z si Beal_shape_id (&0)
                 (\r. sup (IMAGE (\j. f j r) s))) x =
            beal_pc_read_fsup (beal_sm_series Z) A s
              (\j. beal_pc_probe_read (beal_sm_series Z) si
                     (\z. ring_additive_group (beal_sm_r Z z)) A
                     (beal_sm_win Z si Beal_shape_id (&0) (f j)) x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN
   `!h. beal_pc_probe (beal_sm_series (Z:beal_sm)) si
          (\z. ring_additive_group (beal_sm_r Z z))
          (beal_sm_win Z si Beal_shape_id (&0) h)`
  ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP BEAL_SM_WIN_ID);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. beal_pc_read (beal_sm_series (Z:beal_sm)) A
          (beal_pc_probe_read (beal_sm_series Z) si
             (\z. ring_additive_group (beal_sm_r Z z)) A
             (beal_sm_win Z si Beal_shape_id (&0) h) x)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_READ; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  (* induction over the finite set, with the radiality of the sup *)
  SUBGOAL_THEN
   `!s:C->bool.
        FINITE s
        ==> ~(s = {}) /\ (!j. j IN s ==> beal_prof_radial (&0) (f j))
            ==> beal_prof_radial (&0) (\r. sup (IMAGE (\j. f j r) s)) /\
                beal_pc_probe_read (beal_sm_series (Z:beal_sm)) si
                  (\z. ring_additive_group (beal_sm_r Z z)) A
                  (beal_sm_win Z si Beal_shape_id (&0)
                     (\r. sup (IMAGE (\j. f j r) s))) x =
                beal_pc_read_fsup (beal_sm_series Z) A s
                  (\j. beal_pc_probe_read (beal_sm_series Z) si
                         (\z. ring_additive_group (beal_sm_r Z z)) A
                         (beal_sm_win Z si Beal_shape_id (&0) (f j)) x)`
  (fun th -> ASM_SMT_TAC[th]) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC[NOT_INSERT_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`j:C`; `t:C->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `t:C->bool = {}` THENL
   [(* one function *)
    ASM_REWRITE_TAC[IMAGE_CLAUSES; SUP_SING; ETA_AX; beal_pc_read_fsup; FUN_EQ_THM;
      IN_SING; FORALL_UNWIND_THM2] THEN
    ASM_SMT_TAC[beal_pc_read_bot; BEAL_PC_READ_NORMAL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\r. sup (IMAGE (\i. (f:C->real->real) i r) (j INSERT t))) =
    (\r. max (f j r) ((\r. sup (IMAGE (\i. f i r) t)) r))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; IMAGE_CLAUSES] THEN X_GEN_TAC `r:real` THEN
    ASM_SIMP_TAC[SUP_INSERT_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY];
    ALL_TAC] THEN
  ABBREV_TAC `g' = \r. sup (IMAGE (\i. (f:C->real->real) i r) t)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`&0`; `(f:C->real->real) j`; `g':real->real`]
      BEAL_PROF_RADIAL_SUP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`si:beal_sector`; `Beal_shape_id`; `&0`; `(f:C->real->real) j`;
    `g':real->real`] o MATCH_MP BEAL_SM_WINDOW_LAWS_WIN_SUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_READ_SUP; RING_ADDITIVE_GROUP; BEAL_SM_SERIES_U;
    beal_pc_read_fsup; beal_pc_read_sup; FUN_EQ_THM; IN_INSERT] THEN
  ASM_SMT_TAC[]);;

let BEAL_SEGRE_MESH_REALIZES_ROOF = prove
 (`!(k:K ring) v kappa (Z:beal_sm) M si A (s:idx->real)
    (x:beal_sm_iota->idx->B) y.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_pc_envs A /\
        (!j. j IN beal_segre_mesh_j M ==> &0 < s j) /\
        (!z. beal_cone_env_typed (A z) si (x z)) /\
        (!z w. w IN beal_cone_env_carrier (A z)
               ==> x z w IN beal_lm_s (beal_sm_lab Z (FST z)) (SND z) /\
                   beal_sm_red Z z (x z w) = y z w)
        ==> beal_pc_read_realizes (beal_sm_series Z) A
              (beal_pc_probe_read (beal_sm_series Z) si
                 (\z. ring_additive_group (beal_sm_r Z z)) A
                 (beal_sm_win Z si Beal_shape_id (&0)
                    (beal_segre_roof (beal_segre_mesh_j M)
                                     (beal_segre_mesh_h M) s)) y)
              (\z. beal_cone_body_sum (beal_lm_pm (beal_sm_lab Z (FST z)))
                     (beal_cone_env_carrier (A z)) (beal_segre_mesh_j M)
                     (\j. beal_cone_leg_at_site
                            (beal_lm_pm (beal_sm_lab Z (FST z)))
                            (beal_cone_env_carrier (A z))
                            (beal_cone_leg_power
                               (beal_lm_pm (beal_sm_lab Z (FST z)))
                               (beal_cone_env_carrier (A z))
                               (\w. ring_mul
                                      (beal_cone_pm_ring
                                         (beal_lm_pm (beal_sm_lab Z (FST z))))
                                      (beal_cone_pm_scl
                                         (beal_lm_pm (beal_sm_lab Z (FST z)))
                                         (s j / beal_sm_b Z (FST z)))
                                      (x z w)))
                            (beal_cone_up (beal_segre_mesh_h M j))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LAB) THEN
  (* y is the reduction of x on the carriers *)
  SUBGOAL_THEN
   `beal_pc_probe_read (beal_sm_series (Z:beal_sm)) si
      (\z. ring_additive_group (beal_sm_r Z z)) A
      (beal_sm_win Z si Beal_shape_id (&0)
         (beal_segre_roof (beal_segre_mesh_j M) (beal_segre_mesh_h M) s))
      (y:beal_sm_iota->idx->idx) =
    beal_pc_probe_read (beal_sm_series Z) si
      (\z. ring_additive_group (beal_sm_r Z z)) A
      (beal_sm_win Z si Beal_shape_id (&0)
         (beal_segre_roof (beal_segre_mesh_j M) (beal_segre_mesh_h M) s))
      (\z w. beal_sm_red Z z ((x:beal_sm_iota->idx->B) z w))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_READ_AGREE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `si:beal_sector`;
    `A:beal_sm_iota->beal_env`;
    `\(z:beal_sm_iota) (w:idx). beal_sm_red (Z:beal_sm) z
                                   ((x:beal_sm_iota->idx->B) z w)`;
    `\(j:idx) (r:real). max (&0) (beal_segre_mesh_h M j - s j / r)`;
    `beal_segre_mesh_j M`] BEAL_SEGRE_MESH_READ_SUP) THEN
  ASM_REWRITE_TAC[BEAL_SEGRE_MESH_FIN; BEAL_SEGRE_MESH_NE;
    GSYM BEAL_SEGRE_ROOF_AS_SUP; ETA_AX] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SMT_TAC[beal_sm_red; beal_sm_r; BEAL_LM_RED];
      ASM_SMT_TAC[ALWAYS_EVENTUALLY; beal_cone_env_typed];
      ASM_SMT_TAC[BEAL_PROF_RADIAL_HINGE]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM BEAL_SM_SERIES_LAB] THEN
  MATCH_MP_TAC BEAL_PC_READ_REALIZES_FINSET_SUP THEN
  ASM_REWRITE_TAC[BEAL_SEGRE_MESH_FIN; BEAL_SM_SERIES_LAB] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `j:idx` THENL
   [DISCH_TAC THEN MATCH_MP_TAC BEAL_PC_PROBE_READ THEN
    ASM_SIMP_TAC[RING_ADDITIVE_GROUP] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP BEAL_SM_WIN_ID);
      REPEAT STRIP_TAC THEN ASM_SMT_TAC[beal_sm_red; beal_sm_r; BEAL_LM_RED]];
    ASM_SMT_TAC[BEAL_CONE_LEG_AT_SITE; BEAL_CONE_LEG_POWER; beal_pc_envs;
      BEAL_LM_PM];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `si:beal_sector`;
    `beal_segre_mesh_h M j`; `(s:idx->real) j`;
    `\i:I. beal_cone_pm_scl (beal_lm_pm (beal_sm_lab (Z:beal_sm) i))
                            (s (j:idx) / beal_sm_b Z i)`;
    `A:beal_sm_iota->beal_env`; `x:beal_sm_iota->idx->B`]
   BEAL_SM_REALIZES_HINGE) THEN
  ASM_SIMP_TAC[BEAL_SM_LAB_RING] THEN
  ASM_SMT_TAC[BEAL_CONE_PM_SCL; BEAL_LM_PM;
    ALWAYS_EVENTUALLY; BEAL_CONE_PM_AV_SCL; BEAL_SM_LAB_RING]);;

(* ------------------------------------------------------------------------- *)
(* The single-input price and its exposure.                                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_SEGRE_MESH_ONE_COST_EQ = prove
 (`!(k:K ring) v kappa (Z:beal_sm) M si (s:idx->real).
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        (!j. j IN beal_segre_mesh_j M ==> &0 < s j)
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_deg_one_cost (beal_sm_lab Z) (beal_sm_b Z)
                 (beal_segre_mesh_j M) si (vec 0)
                 (\j. beal_cone_up (beal_segre_mesh_h M j)) s)
              (beal_pc_probe_cap (beal_sm_series Z) si
                 (\z. ring_additive_group (beal_sm_r Z z))
                 (beal_sm_win Z si Beal_shape_id (&0)
                    (beal_segre_roof (beal_segre_mesh_j M)
                                     (beal_segre_mesh_h M) s))
                 (vec 0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LAB) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_R_FINITE) THEN
  ABBREV_TAC
   `A = \z:beal_sm_iota. beal_cone_env_atom si
                            (ring_carrier (beal_sm_r (Z:beal_sm) z))` THEN
  SUBGOAL_THEN `beal_pc_envs (A:beal_sm_iota->beal_env)` ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN
    ASM_REWRITE_TAC[BEAL_PC_ENVS_ATOM; RING_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:beal_sm_iota. beal_cone_env_carrier ((A:beal_sm_iota->beal_env) z) =
                     ring_carrier (beal_sm_r (Z:beal_sm) z)`
  ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN REWRITE_TAC[BEAL_CONE_ENV_ATOM]; ALL_TAC] THEN
  ABBREV_TAC
   `P = beal_sm_win (Z:beal_sm) si Beal_shape_id (&0)
          (beal_segre_roof (beal_segre_mesh_j M) (beal_segre_mesh_h M) s)` THEN
  (* BEAL_SEGRE_MESH_REALIZES_ROOF at the atoms, with the lifts *)
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `M:beal_mesh`;
    `si:beal_sector`; `A:beal_sm_iota->beal_env`; `s:idx->real`;
    `\z:beal_sm_iota. beal_lm_lift (beal_sm_lab (Z:beal_sm) (FST z)) (SND z)`;
    `\(z:beal_sm_iota) (w:idx). w`] BEAL_SEGRE_MESH_REALIZES_ROOF) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_ENV_TYPED_ATOM; beal_sm_red; beal_sm_r; BEAL_LM_LIFT_MEM;
      BEAL_LM_RED_LIFT];
    DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
   [TAUT `a /\ b /\ c /\ d ==> e <=> d ==> a /\ b /\ c ==> e`]
   BEAL_PC_READ_REALIZES_COST)) THEN
  ASM_REWRITE_TAC[BEAL_SM_SERIES_LAB; BEAL_SM_SERIES_U] THEN
  SUBGOAL_THEN
   `beal_pc_probe (beal_sm_series (Z:beal_sm)) si
      (\z. ring_additive_group (beal_sm_r Z z)) P`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP BEAL_SM_WIN_ID);
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_READ; RING_ADDITIVE_GROUP; BEAL_LM_PM;
     BEAL_CONE_BODY_SUM; BEAL_SEGRE_MESH_FIN; BEAL_CONE_LEG_AT_SITE;
     BEAL_CONE_LEG_POWER];
    DISCH_THEN(LABEL_TAC "cost")] THEN
  (* the cost of the identity reading *)
  FIRST_ASSUM(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ_ALT] BEAL_PC_PROBE_COST_READ_ID)) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; BEAL_SM_SERIES_U] THEN
  REMOVE_THEN "cost" MP_TAC THEN
  EXPAND_TAC "A" THEN REWRITE_TAC[beal_deg_one_cost; beal_sm_r] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    MATCH_MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_ASYM_EQ_TRANS)
     (MATCH_MP BEAL_ASYM_EQ_TRANS
       (CONJ (ONCE_REWRITE_RULE[BEAL_ASYM_EQ_SYM] th1) th2))))) THEN
  REWRITE_TAC[GSYM beal_sm_r] THEN
  ASM_SMT_TAC[beal_pc_probe_cap; BEAL_SM_SERIES_U; BEAL_PC_PROBE_DEFECT_OF_GE;
    BEAL_SM_TAP_LE_WIN_ZERO; BEAL_SM_SHAPE_GROUPS_ID; BEAL_SEGRE_RADIAL_ROOF;
    BEAL_SEGRE_MESH_FIN; BEAL_SEGRE_MESH_NE]);;

let BEAL_SEGRE_MESH_EXPOSED = prove
 (`!(k:K ring) v kappa (Z:beal_sm) M si.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z
        ==> beal_deg_exposed (beal_sm_u Z) (beal_sm_lab Z) (beal_sm_b Z)
              (beal_segre_mesh_j M) si (vec 0)
              (\j. beal_cone_up (beal_segre_mesh_h M j))
              (beal_segre_mesh_s M)
              (\j. beal_cone_sector_mass si * beal_segre_mesh_exposure M j)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_deg_exposed; BEAL_SEGRE_FLAT_UU] THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_segre_mesh_j M`; `beal_segre_mesh_h M`; `beal_segre_mesh_s M`;
    `j:idx`] BEAL_SEGRE_EXPOSURE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_SEGRE_MESH_FIN; BEAL_SEGRE_MESH_HPOS; BEAL_SEGRE_MESH_SPOS;
     BEAL_SEGRE_MESH_INJ];
    DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  REWRITE_TAC[GSYM beal_segre_mesh_exposure] THEN
  DISCH_THEN(MP_TAC o SPEC `beal_cone_sector_mass si` o
    MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
  REWRITE_TAC[REAL_MUL_RNEG] THEN DISCH_TAC THEN
  EXISTS_TAC
   `\t. beal_cone_sector_mass si *
        beal_meas_integral_on beal_prof_log_haar (:real)
          (\r. beal_segre_roof (beal_segre_mesh_j M) (beal_segre_mesh_h M)
                 (\i. beal_segre_mesh_s M i + (if i = j then t else &0)) r -
               beal_segre_roof (beal_segre_mesh_j M) (beal_segre_mesh_h M)
                 (beal_segre_mesh_s M) r)` THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `beal_segre_mesh_s M j` THEN
  ASM_SIMP_TAC[BEAL_SEGRE_MESH_SPOS] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  ABBREV_TAC
   `s' = \i:idx. beal_segre_mesh_s M i + (if i = j then t else &0)` THEN
  SUBGOAL_THEN `!i:idx. i IN beal_segre_mesh_j M ==> &0 < s' i`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SEGRE_MESH_SPOS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_prof_radial (&0)
      (beal_segre_roof (beal_segre_mesh_j M) (beal_segre_mesh_h M) s') /\
    beal_prof_radial (&0)
      (beal_segre_roof (beal_segre_mesh_j M) (beal_segre_mesh_h M)
                       (beal_segre_mesh_s M))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SEGRE_RADIAL_ROOF; BEAL_SEGRE_MESH_FIN];
    ALL_TAC] THEN
  (* the difference of the two roofs is integrable *)
  SUBGOAL_THEN
   `beal_meas_integrable_on beal_prof_log_haar (:real)
      (\r. beal_segre_roof (beal_segre_mesh_j M) (beal_segre_mesh_h M) s' r -
           beal_segre_roof (beal_segre_mesh_j M) (beal_segre_mesh_h M)
                           (beal_segre_mesh_s M) r)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PROF_RADIAL_LOG_INTEGRABLE_SUB THEN
    MAP_EVERY EXISTS_TAC [`&0`; `abs(t:real)`] THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`beal_segre_mesh_j M`; `beal_segre_mesh_h M`; `beal_segre_mesh_s M`;
      `j:idx`; `t:real`; `&0`; `r:real`] BEAL_SEGRE_ROOF_LIP) THEN
    ASM_REWRITE_TAC[BEAL_SEGRE_MESH_FIN; COND_ID; REAL_ADD_RID; ETA_AX;
                    REAL_SUB_RZERO];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`si:beal_sector`; `Beal_shape_id`; `&0`;
    `beal_segre_roof (beal_segre_mesh_j M) (beal_segre_mesh_h M) s'`;
    `beal_segre_roof (beal_segre_mesh_j M) (beal_segre_mesh_h M)
                     (beal_segre_mesh_s M)`] o
    MATCH_MP BEAL_SM_WINDOW_LAWS_WIN_LEN_SUB) THEN
  ASM_REWRITE_TAC[BEAL_SM_SHAPE_GROUPS_ID; BEAL_PROF_SHAPE_CARD_ID] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `M:beal_mesh`;
    `si:beal_sector`; `s':idx->real`] BEAL_SEGRE_MESH_ONE_COST_EQ) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `M:beal_mesh`;
    `si:beal_sector`; `beal_segre_mesh_s M`] BEAL_SEGRE_MESH_ONE_COST_EQ) THEN
  ASM_SIMP_TAC[BEAL_SEGRE_MESH_SPOS; beal_pc_probe_cap] THEN
  ABBREV_TAC
   `II = beal_meas_integral_on beal_prof_log_haar (:real)
      (\r. beal_segre_roof (beal_segre_mesh_j M) (beal_segre_mesh_h M) s' r -
           beal_segre_roof (beal_segre_mesh_j M) (beal_segre_mesh_h M)
                           (beal_segre_mesh_s M) r)` THEN
  REPEAT DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The bodies of the fresh inputs and of the trial; the lower bound.         *)
(* ------------------------------------------------------------------------- *)

let BEAL_SEGRE_MESH_BATCH = prove
 (`!(L:beal_series) A (J:U->bool) (D:C->bool) (a:U->real^2)
    (R:C->beal_probe) (p:I->U->C->beal_leg).
        beal_pc_series L /\ beal_pc_envs A /\ FINITE J /\ FINITE D /\
        (!d. d IN D ==> beal_pc_read L A (R d)) /\
        (!z j d. j IN J /\ d IN D
                 ==> beal_cone_leg (SND L z) (beal_cone_env_carrier (A z))
                                   (p z j d)) /\
        (!d. d IN D
             ==> beal_pc_read_realizes L A (R d)
                   (\z. beal_cone_body_sum (SND L z)
                          (beal_cone_env_carrier (A z)) J
                          (\j. beal_cone_leg_at_site (SND L z)
                                 (beal_cone_env_carrier (A z))
                                 (p z j d) (a j))))
        ==> beal_pc_read_realizes L A (beal_pc_read_fsup L A D R)
              (\z. beal_cone_body_sum (SND L z)
                     (beal_cone_env_carrier (A z)) J
                     (\j. beal_cone_leg_at_site (SND L z)
                            (beal_cone_env_carrier (A z))
                            (beal_cone_leg_sum (SND L z)
                               (beal_cone_env_carrier (A z)) D
                               (\d. p z j d))
                            (a j)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!z:I. beal_cone_price_model (SND (L:beal_series) z)`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_series]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(z:I) (d:C). d IN D
        ==> beal_cone_body (SND (L:beal_series) z)
              (beal_cone_env_carrier ((A:I->beal_env) z))
              (beal_cone_body_sum (SND L z) (beal_cone_env_carrier (A z))
                 (J:U->bool)
                 (\j. beal_cone_leg_at_site (SND L z)
                        (beal_cone_env_carrier (A z)) (p z j d) (a j)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_SUM; BEAL_CONE_LEG_AT_SITE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `A:I->beal_env`; `D:C->bool`; `R:C->beal_probe`;
    `\(d:C) (z:I). beal_cone_body_sum (SND (L:beal_series) z)
        (beal_cone_env_carrier ((A:I->beal_env) z)) (J:U->bool)
        (\j. beal_cone_leg_at_site (SND L z)
               (beal_cone_env_carrier (A z)) (p z j d) (a j))`]
   BEAL_PC_READ_REALIZES_FINSET_SUP) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  (* congruence, and the interchange of the two sums *)
  MATCH_MP_TAC BEAL_PC_READ_REALIZES_CONGR THEN
  EXISTS_TAC
   `\z:I. beal_cone_body_sum (SND (L:beal_series) z)
            (beal_cone_env_carrier ((A:I->beal_env) z)) (D:C->bool)
            (\d. beal_cone_body_sum (SND L z) (beal_cone_env_carrier (A z))
                   (J:U->bool)
                   (\j. beal_cone_leg_at_site (SND L z)
                          (beal_cone_env_carrier (A z)) (p z j d) (a j)))` THEN
  ASM_SIMP_TAC[BEAL_PC_READ_FSUP] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_SUM];
    ASM_SMT_TAC[BEAL_CONE_BODY_SUM; BEAL_CONE_LEG_AT_SITE; BEAL_CONE_LEG_SUM];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `z:I` THEN
    ASM_SIMP_TAC[BEAL_DEG_SUMS_AT_SITES_SWAP]]);;

(* The typing facts of the readings of a scaled model on the inputs of a     *)
(* gate with n inputs                                                        *)
let BEAL_SEGRE_MESH_SETTING = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (g:beal_angle) (n:num).
        beal_sm_scaled_model k v kappa Z
        ==> beal_pc_series (beal_sm_series Z) /\
            (!i. beal_lm_local_model (tr_arith_fin_place_res_prime k v)
                                     (beal_sm_lab Z i)) /\
            (!z. FINITE (ring_carrier (beal_sm_r Z z))) /\
            beal_pc_envs
             (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z))) /\
            FINITE (ixprod (ixnums 2) (ixnums n)) /\
            (!z. beal_cone_price_model (beal_lm_pm (beal_sm_lab Z (FST z))) /\
                 FINITE (ixpi (ixprod (ixnums 2) (ixnums n))
                              (\c. ring_carrier (beal_sm_r Z z))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LAB) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_R_FINITE) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_SEGRE_ENVS THEN ASM_REWRITE_TAC[RING_CARRIER_NONEMPTY];
    ASM_SMT_TAC[BEAL_LM_PM; TR_BASIC_FINITE_IXPI; TR_BASIC_FINITE_IXPROD;
      TR_BASIC_FINITE_IXNUMS]]);;

let BEAL_SEGRE_MESH_REALIZES_FRESH = prove
 (`!(k:K ring) v kappa (Z:beal_sm) g (n:num) M.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z
        ==> beal_pc_read_realizes (beal_sm_series Z)
              (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z)))
              (beal_segre_fresh Z g n (beal_segre_mesh_g M))
              (\z. beal_cone_body_sum (beal_lm_pm (beal_sm_lab Z (FST z)))
                     (ixpi (ixprod (ixnums 2) (ixnums n))
                           (\c. ring_carrier (beal_sm_r Z z)))
                     (beal_segre_mesh_j M)
                     (\j. beal_cone_leg_at_site
                            (beal_lm_pm (beal_sm_lab Z (FST z)))
                            (ixpi (ixprod (ixnums 2) (ixnums n))
                                  (\c. ring_carrier (beal_sm_r Z z)))
                            (beal_deg_plain (beal_sm_lab Z) (beal_sm_b Z)
                               (ixprod (ixnums 2) (ixnums n))
                               (\c. beal_segre_mesh_s M) z j)
                            (beal_cone_up (beal_segre_mesh_h M j))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPECL [`g:beal_angle`; `n:num`] o
    MATCH_MP BEAL_SEGRE_MESH_SETTING) THEN
  REWRITE_TAC[beal_segre_fresh; beal_segre_inputs; beal_deg_plain;
              GSYM beal_sm_r; GSYM BEAL_SM_SERIES_LAB;
              GSYM(ISPEC `g:beal_angle` BEAL_SEGRE_ENV_CARRIER)] THEN
  MATCH_MP_TAC BEAL_SEGRE_MESH_BATCH THEN
  ASM_REWRITE_TAC[BEAL_SEGRE_MESH_FIN; BEAL_SM_SERIES_LAB;
                  BEAL_SEGRE_ENV_CARRIER] THEN
  SUBGOAL_THEN
   `!(c:idx) (z:beal_sm_iota) w.
        c IN ixprod (ixnums 2) (ixnums n) /\
        w IN ixpi (ixprod (ixnums 2) (ixnums n))
                  (\c:idx. ring_carrier (beal_sm_r (Z:beal_sm) z))
        ==> ixapp (ixprod (ixnums 2) (ixnums n)) w c IN
            ring_carrier (beal_sm_r Z z)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_PROBE_READ; RING_ADDITIVE_GROUP; BEAL_SEGRE_ENV_CARRIER;
      BEAL_SM_WIN_ID];
    ASM_SMT_TAC[BEAL_CONE_LEG_POWER];
    X_GEN_TAC `c:idx` THEN DISCH_TAC] THEN
  REWRITE_TAC[beal_deg_val_at; beal_segre_mesh_g;
              GSYM(ISPEC `g:beal_angle` BEAL_SEGRE_ENV_CARRIER)] THEN
  MATCH_MP_TAC(INST [`beal_segre_mesh_s M`,`s:idx->real`]
    (SPEC_ALL BEAL_SEGRE_MESH_REALIZES_ROOF)) THEN
  ASM_SIMP_TAC[BEAL_SEGRE_ENV_CARRIER; BEAL_SEGRE_MESH_SPOS] THEN CONJ_TAC THENL
   [(* the typing of the inputs, at every index *)
    X_GEN_TAC `z:beal_sm_iota` THEN
    UNDISCH_TAC `(c:idx) IN ixprod (ixnums 2) (ixnums n)` THEN
    SPEC_TAC(`c:idx`,`c:idx`) THEN
    ASM_SIMP_TAC[BEAL_SEGRE_FORALL_IX; BEAL_SEGRE_IX_PROJ; beal_cone_env_typed;
      BEAL_SEGRE_ENV_REL; BEAL_SEGRE_DEC_PAIR; BEAL_CONE_SECTOR_LE_REFL];
    ASM_SMT_TAC[beal_sm_red; BEAL_LM_LIFT_MEM; BEAL_LM_RED_LIFT; beal_sm_r]]);;

(* The sup of two readings that realize sums over the sites of J realizes    *)
(* the sum with the legs added; pm and C name the price models and the       *)
(* carriers of the environments                                              *)
let BEAL_SEGRE_MESH_BATCH_SUP = prove
 (`!(L:beal_series) A (J:U->bool) (a:U->real^2) R S pm C
    (p:I->U->beal_leg) (q:I->U->beal_leg).
        beal_pc_series L /\ FINITE J /\
        (!z. SND L z = pm z) /\ (!z. beal_cone_env_carrier (A z) = C z) /\
        beal_pc_read L A R /\ beal_pc_read L A S /\
        (!z j. j IN J ==> beal_cone_leg (pm z) (C z) (p z j)) /\
        (!z j. j IN J ==> beal_cone_leg (pm z) (C z) (q z j)) /\
        beal_pc_read_realizes L A R
          (\z. beal_cone_body_sum (pm z) (C z) J
                 (\j. beal_cone_leg_at_site (pm z) (C z) (p z j) (a j))) /\
        beal_pc_read_realizes L A S
          (\z. beal_cone_body_sum (pm z) (C z) J
                 (\j. beal_cone_leg_at_site (pm z) (C z) (q z j) (a j)))
        ==> beal_pc_read_realizes L A (beal_pc_read_sup R S)
              (\z. beal_cone_body_sum (pm z) (C z) J
                     (\j. beal_cone_leg_at_site (pm z) (C z)
                            (beal_cone_leg_add (pm z) (C z) (p z j) (q z j))
                            (a j)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `!z:I. beal_cone_price_model (SND (L:beal_series) z)`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_series]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z:I. beal_cone_body (SND (L:beal_series) z)
             (beal_cone_env_carrier ((A:I->beal_env) z))
             (beal_cone_body_sum (SND L z) (beal_cone_env_carrier (A z))
                (J:U->bool)
                (\j. beal_cone_leg_at_site (SND L z)
                       (beal_cone_env_carrier (A z))
                       ((p:I->U->beal_leg) z j) (a j)))) /\
    (!z:I. beal_cone_body (SND (L:beal_series) z)
             (beal_cone_env_carrier ((A:I->beal_env) z))
             (beal_cone_body_sum (SND L z) (beal_cone_env_carrier (A z))
                (J:U->bool)
                (\j. beal_cone_leg_at_site (SND L z)
                       (beal_cone_env_carrier (A z))
                       ((q:I->U->beal_leg) z j) (a j))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_SUM; BEAL_CONE_LEG_AT_SITE]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_REALIZES_CONGR THEN
  EXISTS_TAC
   `\z:I. beal_cone_body_add (SND (L:beal_series) z)
            (beal_cone_env_carrier ((A:I->beal_env) z))
            (beal_cone_body_sum (SND L z) (beal_cone_env_carrier (A z))
               (J:U->bool)
               (\j. beal_cone_leg_at_site (SND L z)
                      (beal_cone_env_carrier (A z))
                      ((p:I->U->beal_leg) z j) (a j)))
            (beal_cone_body_sum (SND L z) (beal_cone_env_carrier (A z)) J
               (\j. beal_cone_leg_at_site (SND L z)
                      (beal_cone_env_carrier (A z))
                      ((q:I->U->beal_leg) z j) (a j)))` THEN
  ASM_SIMP_TAC[BEAL_PC_READ_SUP; BEAL_CONE_BODY_ADD] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_SUM; BEAL_CONE_LEG_AT_SITE; BEAL_CONE_LEG_ADD];
    MATCH_MP_TAC BEAL_PC_READ_REALIZES_SUP THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_CONE_BACK_SUM_ADD; BEAL_CONE_LEG_AT_SITE;
      beal_cone_body_sum; beal_cone_body_monoid; BEAL_CONE_CSUM_EQ;
      BEAL_CONE_BODY_MONOID; BEAL_CONE_LEG_AT_SITE_ADD]]);;

let BEAL_SEGRE_MESH_REALIZES_TRIAL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) g (n:num) M.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z
        ==> beal_pc_read_realizes (beal_sm_series Z)
              (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z)))
              (beal_segre_mesh_trial Z g n M)
              (\z. beal_cone_body_sum (beal_lm_pm (beal_sm_lab Z (FST z)))
                     (ixpi (ixprod (ixnums 2) (ixnums n))
                           (\c. ring_carrier (beal_sm_r Z z)))
                     (beal_segre_mesh_j M)
                     (\j. beal_cone_leg_at_site
                            (beal_lm_pm (beal_sm_lab Z (FST z)))
                            (ixpi (ixprod (ixnums 2) (ixnums n))
                                  (\c. ring_carrier (beal_sm_r Z z)))
                            (beal_segre_mesh_trial_legs Z M n z j)
                            (beal_cone_up (beal_segre_mesh_h M j))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPECL [`g:beal_angle`; `n:num`] o
    MATCH_MP BEAL_SEGRE_MESH_SETTING) THEN
  (* the sup of the fresh inputs and of the outputs: the legs of the inputs  *)
  (* and the legs of the discounted convolution powers, summed over m        *)
  REWRITE_TAC[beal_segre_mesh_trial; beal_segre_mesh_trial_legs;
              GSYM beal_sm_r] THEN
  MATCH_MP_TAC BEAL_SEGRE_MESH_BATCH_SUP THEN
  ASM_REWRITE_TAC[BEAL_SEGRE_MESH_FIN; BEAL_SM_SERIES_LAB;
                  BEAL_SEGRE_ENV_CARRIER] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_SEGRE_FRESH];
    ASM_SMT_TAC[BEAL_SEGRE_OUTPUTS; BEAL_SM_WIN_ID];
    MP_TAC(ISPECL
     [`tr_arith_fin_place_res_prime (k:K ring) v`;
      `beal_sm_lab (Z:beal_sm)`; `beal_sm_b (Z:beal_sm)`;
      `beal_segre_mesh_j M`; `ixprod (ixnums 2) (ixnums n)`;
      `\c:idx. beal_segre_mesh_s M`] BEAL_DEG_PLAIN) THEN
    ASM_REWRITE_TAC[beal_deg_legs; GSYM beal_sm_r];
    ASM_SIMP_TAC[BEAL_CONE_LEG_SUM; FINITE_NUMSEG_LT; BEAL_CONE_LEG_POWER];
    ASM_SIMP_TAC[BEAL_SEGRE_MESH_REALIZES_FRESH];
    ALL_TAC] THEN
  (* the outputs realize the discounted convolution powers *)
  REWRITE_TAC[beal_segre_outputs; GSYM BEAL_SM_SERIES_LAB;
              GSYM(ISPEC `g:beal_angle` BEAL_SEGRE_ENV_CARRIER)] THEN
  MATCH_MP_TAC BEAL_SEGRE_MESH_BATCH THEN
  ASM_REWRITE_TAC[BEAL_SEGRE_MESH_FIN; BEAL_SM_SERIES_LAB;
                  BEAL_SEGRE_ENV_CARRIER; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_READ; RING_ADDITIVE_GROUP; BEAL_SEGRE_COEFF;
     BEAL_SM_WIN_ID];
    ASM_SMT_TAC[BEAL_CONE_LEG_POWER];
    (* BEAL_SEGRE_MESH_REALIZES_ROOF with the lift beal_segre_conv_lift *)
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    REWRITE_TAC[beal_segre_mesh_f;
                GSYM(ISPEC `g:beal_angle` BEAL_SEGRE_ENV_CARRIER)] THEN
    MATCH_MP_TAC(INST [`beal_segre_mesh_so M`,`s:idx->real`]
      (SPEC_ALL BEAL_SEGRE_MESH_REALIZES_ROOF)) THEN
    ASM_SMT_TAC[BEAL_SEGRE_ENV_CARRIER; BEAL_SEGRE_MESH_SOPOS; BEAL_SEGRE_TYPED;
      BEAL_SEGRE_CONV_LIFT_SPEC; BEAL_SEGRE_DEC_AT]]);;

(* The Segre bound (BEAL_DEG_SEGRE_THEORY_BOUND, Beal/beal_degree_segre.ml)  *)
(* at the trial legs of a mesh, from BEAL_SEGRE_MESH_BONUS,                  *)
(* BEAL_SEGRE_MESH_EXPOSED, the rate of a scaled model and the conditions of *)
(* the mesh                                                                  *)
let BEAL_SEGRE_MESH_BOUND_TRIAL_LEGS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) g (n:num) M.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z
        ==> beal_asym_le (beal_sm_uu Z)
              (\z. (&2 * &n - sqrt(&2 * &n)) / &2 *
                   sum (beal_segre_mesh_j M)
                       (\j. beal_segre_mesh_e M j *
                            (beal_angle_omega g *
                             beal_segre_mesh_exposure M j)))
              (\z. beal_deg_multi_cost (beal_sm_lab Z) (beal_segre_mesh_j M)
                     (ixprod (ixnums 2) (ixnums n))
                     (\c. beal_angle_side g (ixfst c = Ixn 1)) (vec 0)
                     (\j. beal_cone_up (beal_segre_mesh_h M j))
                     (beal_segre_mesh_trial_legs Z M n) z -
                   beal_deg_multi_cost (beal_sm_lab Z) (beal_segre_mesh_j M)
                     (ixprod (ixnums 2) (ixnums n))
                     (\c. beal_angle_side g (ixfst c = Ixn 1)) (vec 0)
                     (\j. beal_cone_up (beal_segre_mesh_h M j))
                     (beal_deg_plain (beal_sm_lab Z) (beal_sm_b Z)
                        (ixprod (ixnums 2) (ixnums n))
                        (\c. beal_segre_mesh_s M)) z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM BEAL_SEGRE_FLAT_UU] THEN
  MATCH_MP_TAC BEAL_DEG_SEGRE_THEORY_BOUND THEN
  EXISTS_TAC `tr_arith_fin_place_res_prime (k:K ring) v` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_U) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LAB) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RATE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SEGRE_MESH_TRIAL_LEGS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SEGRE_MESH_BONUS) THEN
  ASM_SIMP_TAC[BEAL_SEGRE_MESH_FIN; BEAL_SEGRE_MESH_SPOS; BEAL_SEGRE_MESH_ELE;
    BEAL_SEGRE_MESH_ENONNEG] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; BEAL_SEGRE_MESH_EXPOSURE_NONNEG; BEAL_ANGLE_OMEGA_POS];
    X_GEN_TAC `c:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `M:beal_mesh`;
      `beal_angle_side g (ixfst (c:idx) = Ixn 1)`] BEAL_SEGRE_MESH_EXPOSED) THEN
    ASM_REWRITE_TAC[BEAL_ANGLE_MASS_SIDE]]);;

let BEAL_SEGRE_MESH_TRIAL_LOWER = prove
 (`!(k:K ring) v kappa (Z:beal_sm) g (n:num) M.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z
        ==> beal_asym_le (beal_sm_uu Z)
              (\z. (&2 * &n - sqrt(&2 * &n)) / &2 *
                   (beal_angle_omega g * beal_segre_mesh_gain M))
              (\z. beal_pc_read_cost (beal_sm_series Z)
                     (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z)))
                     (beal_segre_mesh_trial Z g n M) z -
                   beal_pc_read_cost (beal_sm_series Z)
                     (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z)))
                     (beal_segre_fresh Z g n (beal_segre_mesh_g M)) z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPECL [`g:beal_angle`; `n:num`] o
    MATCH_MP BEAL_SEGRE_MESH_SETTING) THEN
  (* the legs of the two families *)
  MP_TAC(ISPECL
   [`tr_arith_fin_place_res_prime (k:K ring) v`;
    `beal_sm_lab (Z:beal_sm)`; `beal_sm_b (Z:beal_sm)`;
    `beal_segre_mesh_j M`; `ixprod (ixnums 2) (ixnums n)`;
    `\c:idx. beal_segre_mesh_s M`] BEAL_DEG_PLAIN) THEN
  MP_TAC(SPEC_ALL BEAL_SEGRE_MESH_TRIAL_LEGS) THEN
  ASM_REWRITE_TAC[beal_deg_legs; GSYM beal_sm_r] THEN
  REPEAT DISCH_TAC THEN
  (* BEAL_PC_READ_REALIZES_COST: the costs of the two readings are the      *)
  (* prices beal_deg_multi_cost of their legs                               *)
  SUBGOAL_THEN
   `beal_asym_eq (beal_sm_uu (Z:beal_sm))
      (beal_pc_read_cost (beal_sm_series Z)
         (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z)))
         (beal_segre_mesh_trial Z g n M))
      (beal_deg_multi_cost (beal_sm_lab Z) (beal_segre_mesh_j M)
         (ixprod (ixnums 2) (ixnums n))
         (\c. beal_angle_side g (ixfst c = Ixn 1)) (vec 0)
         (\j. beal_cone_up (beal_segre_mesh_h M j))
         (beal_segre_mesh_trial_legs Z M n)) /\
    beal_asym_eq (beal_sm_uu Z)
      (beal_pc_read_cost (beal_sm_series Z)
         (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z)))
         (beal_segre_fresh Z g n (beal_segre_mesh_g M)))
      (beal_deg_multi_cost (beal_sm_lab Z) (beal_segre_mesh_j M)
         (ixprod (ixnums 2) (ixnums n))
         (\c. beal_angle_side g (ixfst c = Ixn 1)) (vec 0)
         (\j. beal_cone_up (beal_segre_mesh_h M j))
         (beal_deg_plain (beal_sm_lab Z) (beal_sm_b Z)
            (ixprod (ixnums 2) (ixnums n)) (\c. beal_segre_mesh_s M)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC_ALL BEAL_SEGRE_MESH_REALIZES_TRIAL);
      MP_TAC(SPEC_ALL BEAL_SEGRE_MESH_REALIZES_FRESH)] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
     [TAUT `a /\ b /\ c /\ d ==> e <=> d ==> a /\ b /\ c ==> e`]
     BEAL_PC_READ_REALIZES_COST)) THEN
    ASM_REWRITE_TAC[BEAL_SM_SERIES_LAB; BEAL_SM_SERIES_U;
                    BEAL_SEGRE_ENV_CARRIER] THEN
    (ANTS_TAC THENL
      [ASM_SMT_TAC[BEAL_SEGRE_MESH_TRIAL; BEAL_SEGRE_FRESH; BEAL_CONE_BODY_SUM;
        BEAL_SEGRE_MESH_FIN; BEAL_CONE_LEG_AT_SITE];
       REWRITE_TAC[beal_deg_multi_cost; beal_segre_env; beal_sm_r]]);
    ALL_TAC] THEN
  (* the Segre bound at the trial legs *)
  MP_TAC(SPEC_ALL BEAL_SEGRE_MESH_BOUND_TRIAL_LEGS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `beal_angle_omega g * beal_segre_mesh_gain M =
    sum (beal_segre_mesh_j M)
        (\j. beal_segre_mesh_e M j *
             (beal_angle_omega g * beal_segre_mesh_exposure M j))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[beal_segre_mesh_gain; SUM_LMUL; SUM_EQ];
    ALL_TAC] THEN
  DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

type_invention_error := false;;
