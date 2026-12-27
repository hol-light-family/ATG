(* ========================================================================= *)
(* The comparison of the Segre bound: the cost of the outputs of a           *)
(* convolution gate of a scaled model read through the rectangular window    *)
(* of a band D at height t on the wide sector is at least                    *)
(* beal_segre_main_term n * (beal_angle_omega g * (beal_band_len D * t))     *)
(* (BEAL_SEGRE_COMPARE): by joint interpolation between the window and the   *)
(* doubled input roof of a fitting mesh, glued across the cut of the wide    *)
(* sector, and the lower bound BEAL_SEGRE_MESH_TRIAL_LOWER of the trial      *)
(* reading; the meshes come from Beal/beal_segre_grid.ml.                    *)
(*                                                                           *)
(*   beal_segre_window Z g D t     the rectangular output probe of the       *)
(*                                 comparison                                *)
(*   beal_segre_main_term n        &2 * &n - sqrt(&2 * &n)                   *)
(*   BEAL_SEGRE_WINDOW             the window is a probe on beal_angle_all g *)
(*   BEAL_SEGRE_MAIN_TERM_NONNEG   the main term is not negative             *)
(*   BEAL_SEGRE_GLUE               gluing a condition across a cut           *)
(*   BEAL_SEGRE_HALF_MEM           &0 <= &1 / &2 /\ &1 / &2 <= &1            *)
(*   BEAL_SEGRE_MESH_FRESH_INTERP  the fresh reading of the input roof       *)
(*                                 interpolates between the bottom reading   *)
(*                                 and the fresh reading of the doubled roof *)
(*   BEAL_SEGRE_MESH_PIECE         the interpolation on one piece            *)
(*   BEAL_SEGRE_MESH_TRIAL_INTERP  the joint interpolation                   *)
(*   BEAL_SEGRE_MESH_FRESH_COST    the cost of a fresh reading               *)
(*   BEAL_SEGRE_MESH_FRESH_DOUBLE  the cost for the doubled input roof is    *)
(*                                 twice the cost for the input roof         *)
(*   BEAL_SEGRE_MESH_COMPARE       the comparison for a fitting mesh         *)
(*   BEAL_SEGRE_COMPARE            the comparison for a band                 *)
(*                                                                           *)
(* Encoding (that of Beal/beal_segre_trial.ml).                              *)
(* - Z:beal_sm with beal_sm_scaled_model k v kappa Z; the window laws are    *)
(*   the hypothesis beal_sm_window_laws k v kappa Z. The Bose laws and the   *)
(*   Segre bound are no hypotheses of BEAL_SEGRE_MESH_COMPARE and            *)
(*   BEAL_SEGRE_COMPARE: the proofs use the theorems of the two files named  *)
(*   under Inputs.                                                           *)
(* - The cuts are written with the constructor: the cut of the wide sector   *)
(*   is beal_cut_mk (beal_angle_all g) (beal_angle_wide g), and the cut of a *)
(*   sector si with beal_cone_sector_le si (beal_angle_all g) is             *)
(*   beal_cut_mk (beal_angle_all g) si (BEAL_CUT_MK gives the components     *)
(*   under the order hypothesis).                                            *)
(* - A band is D:beal_band, with beal_band_up D (&0) t, beal_band_len D and  *)
(*   r IN beal_band_set D; membership in a sector is                         *)
(*   z IN beal_cone_sector_set si, and the interior of the wide sector is    *)
(*   the open real_interval (the hypothesis t <= w r of                      *)
(*   BEAL_SEGRE_MESH_PIECE is literally that of                              *)
(*   BEAL_SEGRE_MESH_FITS_ENERGY).                                           *)
(* - The interpolation of readings at 1/2 is                                 *)
(*   beal_pc_read_interp (series) (envs) (&1 / &2) Ra Rb Rm; the bottom      *)
(*   reading is beal_pc_read_bot (series) (envs).                            *)
(* - BEAL_SEGRE_GLUE is stated for a series L, a family of groups X and      *)
(*   sectors sa and sb; the condition C is a predicate on the type           *)
(*   beal_probe, and its two closure hypotheses (downwards along             *)
(*   beal_pc_probe_le, under beal_pc_probe_sup) are required for probes of   *)
(*   L on sa only; the probe Q that exists for each piece is a probe of L    *)
(*   on sa.                                                                  *)
(* - Costs are sequences up to beal_asym_eq (beal_sm_uu Z); the sum over     *)
(*   the inputs is the sum over the codes ixprod (ixnums 2) (ixnums n),      *)
(*   with (ixfst c = Ixn 1) for the truth value of the input c; twice a      *)
(*   cost x is \z. &2 * x z; a constant c is \z. c.                          *)
(* Support lemmas of the proofs: BEAL_SEGRE_CMP_ENVS, _GROUPS, _INPUT_READ,  *)
(* _OUTPUT_READ, _OUTPUTS (typings in the series of a scaled model, in       *)
(* first-order form for MATCH_MP_TAC).                                       *)
(* Proofs. BEAL_SEGRE_GLUE is the induction                                  *)
(* BEAL_CONE_SECTOR_SUBSECTOR_INDUCTION on the sectors between sb and sa;    *)
(* BEAL_SEGRE_COMPARE takes, for every e > 0, a fitting mesh with gain       *)
(* above b = beal_band_len D * t - e / (c + 1),                              *)
(* c = beal_segre_main_term n * beal_angle_omega g                           *)
(* (BEAL_SEGRE_MESH_EXISTS_GAIN_GT).                                         *)
(* Inputs: Beal/beal_segre_laws.ml (beal_segre_outputs);                     *)
(* Beal/beal_profile_laws.ml (BEAL_SM_INTERP_WIN, _HAS_VIEW_MUL,             *)
(* _TAP_LE_VIEW, _VIEW_CONST, _VIEW_RES, _TAP_LE_WIN_ZERO; through it        *)
(* Beal/beal_profile_rules.ml: BEAL_SM_WINDOW_LAWS_INTERP_VIEW, _WIN_RES,    *)
(* _WIN_CAP_MU, and Beal/beal_profile_band.ml: BEAL_BAND_WINDOW_UP);         *)
(* Beal/beal_degree_degree_bound.ml; Beal/beal_segre_trial.ml                *)
(* (beal_segre_fresh, beal_segre_mesh_trial, BEAL_SEGRE_MESH_TRIAL_LOWER;    *)
(* through it Beal/beal_segre_read.ml: BEAL_SEGRE_OUTPUTS_LE, _OUTPUTS_SUP,  *)
(* _OUTPUTS_LE_INPUTS, _INPUTS_COST, _INPUTS_TAP_ZERO, _TYPED_INPUT,         *)
(* _TYPED_OUTPUT); Beal/beal_segre_grid.ml                                   *)
(* (BEAL_SEGRE_MESH_EXISTS_GAIN_GT; through it Beal/beal_segre_mesh.ml:      *)
(* BEAL_SEGRE_MESH_FITS_ENERGY, _RESIDUAL_MID, the radial roofs              *)
(* BEAL_SEGRE_MESH_RADIAL_...); Beal/beal_probe_calculus_partition.ml        *)
(* (BEAL_CONE_SECTOR_SUBSECTOR_INDUCTION, for BEAL_SEGRE_GLUE);              *)
(* Beal/beal_degree_segre.ml (the Segre bound, used through                  *)
(* BEAL_SEGRE_MESH_TRIAL_LOWER); Beal/beal_bose_existence.ml (the Bose       *)
(* laws, used through BEAL_SEGRE_MESH_TRIAL_LOWER).                          *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_segre_laws.ml";;
needs "Beal/beal_profile_laws.ml";;
needs "Beal/beal_degree_degree_bound.ml";;
needs "Beal/beal_segre_trial.ml";;
needs "Beal/beal_segre_grid.ml";;
needs "Beal/beal_probe_calculus_partition.ml";;
needs "Beal/beal_degree_segre.ml";;
needs "Beal/beal_bose_existence.ml";;        (* the Bose laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The window and the main term.                                             *)
(* ------------------------------------------------------------------------- *)

(* The window: the rectangular output probe in the comparison *)
let beal_segre_window = new_definition
 `beal_segre_window (Z:beal_sm) (g:beal_angle) (D:beal_band) (t:real) =
    beal_sm_view Z (beal_cut_mk (beal_angle_all g) (beal_angle_wide g))
                 Beal_shape_id (&0) (beal_band_up D (&0) t)`;;

(* The typing of the window: a probe on beal_angle_all g *)
let BEAL_SEGRE_WINDOW = prove
 (`!(k:K ring) v kappa (Z:beal_sm) g D t.
        beal_sm_scaled_model k v kappa Z
        ==> beal_pc_probe (beal_sm_series Z) (beal_angle_all g)
              (\z. ring_additive_group (beal_sm_r Z z))
              (beal_segre_window Z g D t)`,
  ASM_SMT_TAC[beal_segre_window; BEAL_SM_VIEW_ID; BEAL_CUT_MK;
    BEAL_ANGLE_WIDE_LE]);;

(* The main term: the square-root degree loss applied *)
let beal_segre_main_term = new_definition
 `beal_segre_main_term (n:num) = &2 * &n - sqrt(&2 * &n)`;;

let BEAL_SEGRE_MAIN_TERM_NONNEG = prove
 (`!n:num. &0 <= beal_segre_main_term n`,
  GEN_TAC THEN REWRITE_TAC[beal_segre_main_term; REAL_SUB_LE] THEN
  ASM_SMT_TAC[REAL_LE_LSQRT; REAL_OF_NUM_POW; LE_SQUARE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Gluing a condition (joint interpolation) across a cut.                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_SEGRE_GLUE = prove
 (`!(L:beal_series) (X:I->(idx)group) sa sb (C:beal_probe->bool) P.
        beal_pc_series L /\ beal_pc_groups X /\
        beal_cone_sector_le sb sa /\
        (!P Q. beal_pc_probe L sa X P /\ beal_pc_probe L sa X Q /\
               beal_pc_probe_le P Q /\ C Q
               ==> C P) /\
        (!P Q. beal_pc_probe L sa X P /\ beal_pc_probe L sa X Q /\
               C P /\ C Q
               ==> C (beal_pc_probe_sup P Q)) /\
        beal_pc_probe L sa X P /\
        (!si. beal_cone_sector_le si sa /\
              (sb = si \/ beal_cone_sector_apart sb si)
              ==> ?Q. beal_pc_probe L sa X Q /\ C Q /\
                      beal_pc_probe_le (beal_pc_probe_res L sa X P si)
                                       (beal_pc_probe_res L sa X Q si))
        ==> C P`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!si. beal_cone_sector_le sb si
         ==> beal_cone_sector_le si sa
             ==> ?Q. beal_pc_probe (L:beal_series) sa (X:I->(idx)group) Q /\
                     (C:beal_probe->bool) Q /\
                     beal_pc_probe_le (beal_pc_probe_res L sa X P si)
                                      (beal_pc_probe_res L sa X Q si)`
  MP_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_SECTOR_SUBSECTOR_INDUCTION THEN CONJ_TAC THENL
     [DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`si:beal_sector`; `sj:beal_sector`;
                         `sk:beal_sector`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "ih")))) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `beal_cone_sector_le sj si /\ beal_cone_sector_le sk si`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[BEAL_CONE_SECTOR_BISECT_LEFT_LE;
                    BEAL_CONE_SECTOR_BISECT_RIGHT_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `beal_cone_sector_le sj sa /\ beal_cone_sector_le sk sa`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[BEAL_CONE_SECTOR_LE_TRANS]; ALL_TAC] THEN
    SUBGOAL_THEN `beal_cone_sector_apart sb sk` ASSUME_TAC THENL
     [ASM_SMT_TAC[BEAL_CONE_SECTOR_APART_MONO; BEAL_CONE_SECTOR_LE_REFL;
        BEAL_CONE_SECTOR_BISECT_APART];
      ALL_TAC] THEN
    REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:beal_probe` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `sk:beal_sector`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `R:beal_probe` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `beal_pc_probe_sup (Q:beal_probe) (R:beal_probe)` THEN
    ASM_SIMP_TAC[BEAL_PC_PROBE_SUP] THEN
    SUBGOAL_THEN
     `beal_pc_probe_le
        (beal_pc_probe_res (L:beal_series) sa (X:I->(idx)group) P sj)
        (beal_pc_probe_res L sa X (beal_pc_probe_sup Q R) sj) /\
      beal_pc_probe_le
        (beal_pc_probe_res L sa X P sk)
        (beal_pc_probe_res L sa X (beal_pc_probe_sup Q R) sk)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[BEAL_PC_PROBE_LE_TRANS; BEAL_PC_PROBE_RES_MONO;
                  BEAL_PC_PROBE_LE_SUP_LEFT; BEAL_PC_PROBE_LE_SUP_RIGHT;
                    BEAL_PC_PROBE_SUP];
      ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN (fun th ->
      ASM_SIMP_TAC[BEAL_PC_PROBE_RES; BEAL_PC_PROBE_RES_RES;
        ISPECL [`L:beal_series`; `X:I->(idx)group`]
         (MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] BEAL_PC_PROBE_LE_SPLIT) th);
            BEAL_PC_PROBE_SUP]) o
     GEN_REWRITE_RULE I [beal_cone_sector_bisect]);
    ASM_SMT_TAC[BEAL_CONE_SECTOR_LE_REFL; BEAL_PC_PROBE_RES_SELF]]);;

(* ------------------------------------------------------------------------- *)
(* Support lemmas of the proofs: the typings in the series of a scaled       *)
(* model.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* The environments of the stage rings of a scaled model *)
let BEAL_SEGRE_CMP_ENVS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) g (n:num).
        beal_sm_scaled_model k v kappa Z
        ==> beal_pc_envs
              (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z)))`,
  ASM_SIMP_TAC[BEAL_SEGRE_ENVS; RING_CARRIER_NONEMPTY; BEAL_SM_R_FINITE]);;

(* The additive groups of a family of finite rings *)
let BEAL_SEGRE_CMP_GROUPS = prove
 (`!R:I->(idx)ring.
        (!i. FINITE (ring_carrier (R i)))
        ==> beal_pc_groups (\i. ring_additive_group (R i))`,
  SIMP_TAC[beal_pc_groups; RING_ADDITIVE_GROUP;
           ABELIAN_RING_ADDITIVE_GROUP]);;

(* The typing of the reading of one input *)
let BEAL_SEGRE_CMP_INPUT_READ = prove
 (`!(Z:beal_sm) g (n:num) si P k.
        (!z. FINITE (ring_carrier (beal_sm_r Z z))) /\
        beal_pc_probe (beal_sm_series Z) si
                      (\z. ring_additive_group (beal_sm_r Z z)) P /\
        k IN ixprod (ixnums 2) (ixnums n)
        ==> beal_pc_read (beal_sm_series Z)
              (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z)))
              (beal_pc_probe_read (beal_sm_series Z) si
                 (\z. ring_additive_group (beal_sm_r Z z))
                 (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z))) P
                 (\i x. ixapp (ixprod (ixnums 2) (ixnums n)) x k))`,
  ASM_SIMP_TAC[BEAL_PC_PROBE_READ; RING_ADDITIVE_GROUP; BEAL_SEGRE_ENV_CARRIER;
    BEAL_SEGRE_ENVS; RING_CARRIER_NONEMPTY; TR_BASIC_IXAPP_IN_IXPI;
    TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS]);;

(* The typing of the reading of one output *)
let BEAL_SEGRE_CMP_OUTPUT_READ = prove
 (`!(Z:beal_sm) g (n:num) si P (k:num).
        (!z. FINITE (ring_carrier (beal_sm_r Z z))) /\
        beal_pc_probe (beal_sm_series Z) si
                      (\z. ring_additive_group (beal_sm_r Z z)) P
        ==> beal_pc_read (beal_sm_series Z)
              (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z)))
              (beal_pc_probe_read (beal_sm_series Z) si
                 (\z. ring_additive_group (beal_sm_r Z z))
                 (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z))) P
                 (\i x. beal_segre_coeff (beal_sm_r Z i) n
                                         (beal_segre_dec n x) k))`,
  ASM_SIMP_TAC[BEAL_PC_PROBE_READ; RING_ADDITIVE_GROUP; BEAL_SEGRE_COEFF;
    BEAL_SEGRE_ENVS; RING_CARRIER_NONEMPTY]);;

(* The typing of outputs in the series of a scaled model *)
let BEAL_SEGRE_CMP_OUTPUTS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) g (n:num) P.
        beal_sm_scaled_model k v kappa Z /\
        beal_pc_probe (beal_sm_series Z) (beal_angle_all g)
          (\z. ring_additive_group (beal_sm_r Z z)) P
        ==> beal_pc_read (beal_sm_series Z)
              (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z)))
              (beal_segre_outputs (beal_sm_series Z) g n (beal_sm_r Z) P)`,
  ASM_SMT_TAC[BEAL_SEGRE_OUTPUTS; BEAL_SM_SERIES; BEAL_SM_R_FINITE]);;

(* ------------------------------------------------------------------------- *)
(* Joint trial interpolation.                                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_SEGRE_HALF_MEM = prove
 (`&0 <= &1 / &2 /\ &1 / &2 <= &1`,
  REAL_ARITH_TAC);;

let BEAL_SEGRE_MESH_FRESH_INTERP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) g (n:num) M.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z
        ==> beal_pc_read_interp (beal_sm_series Z)
              (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z)))
              (&1 / &2)
              (beal_pc_read_bot (beal_sm_series Z)
                 (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z))))
              (beal_segre_fresh Z g n (beal_segre_mesh_g2 M))
              (beal_segre_fresh Z g n (beal_segre_mesh_g M))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN `!z. FINITE (ring_carrier (beal_sm_r (Z:beal_sm) z))`
  ASSUME_TAC THENL [ASM_MESON_TAC[BEAL_SM_R_FINITE]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o SPECL [`g:beal_angle`; `n:num`] o
    MATCH_MP BEAL_SEGRE_CMP_ENVS) THEN
  ASM_SIMP_TAC[GSYM BEAL_SEGRE_INPUTS_TAP_ZERO; beal_segre_fresh;
    beal_segre_inputs] THEN
  MATCH_MP_TAC BEAL_PC_READ_INTERP_FINSET_SUP THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS] THEN
  CONJ_TAC THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THENL
   [ASM_SIMP_TAC[BEAL_SEGRE_CMP_INPUT_READ; BEAL_PC_PROBE_TAP;
      BEAL_SEGRE_CMP_GROUPS; BEAL_SM_WIN_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
    `beal_angle_side g (ixfst (j:idx) = Ixn 1)`; `Beal_shape_id`;
    `&0`; `&0`; `&0`; `\r:real. &0`; `beal_segre_mesh_g2 M`;
    `beal_segre_mesh_g M`; `&1 / &2`;
    `\z:beal_sm_iota. beal_segre_env g n (ring_carrier (beal_sm_r (Z:beal_sm) z))`;
    `\(i:beal_sm_iota) (x:idx). ixapp (ixprod (ixnums 2) (ixnums n)) x (j:idx)`]
   BEAL_SM_INTERP_WIN) THEN
  ASM_REWRITE_TAC[BEAL_PROF_RADIAL_CONST; BEAL_SEGRE_MESH_RADIAL_G2;
                  BEAL_SEGRE_MESH_RADIAL_G; BEAL_PROF_SHAPE_ID_X;
                  BEAL_SEGRE_ENV_CARRIER] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_SM_WINDOW_LAWS_WIN_CONST th]) THEN
  REWRITE_TAC[BEAL_PROF_SHAPE_ID_X; BEAL_CONE_UP_ZERO] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REAL_ARITH_TAC;
    REAL_ARITH_TAC;
    REWRITE_TAC[beal_segre_mesh_g2] THEN REAL_ARITH_TAC;
    ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; TR_BASIC_FINITE_IXPROD;
      TR_BASIC_FINITE_IXNUMS];
    ASM_SIMP_TAC[BEAL_SEGRE_TYPED_INPUT]]);;

(* On each piece, use the target window as applicable (given by the          *)
(* profile w), then fill in the complementary endpoint using the             *)
(* residual-output profile                                                   *)
let BEAL_SEGRE_MESH_PIECE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) g (n:num) D t M si w.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_segre_mesh_fits M g D t /\
        beal_cone_sector_le si (beal_angle_all g) /\
        beal_prof_radial (&0) w /\
        (!z r. z IN beal_cone_sector_set si /\
               z IN real_interval(beal_cone_sector_lo (beal_angle_wide g),
                                  beal_cone_sector_hi (beal_angle_wide g)) /\
               r IN beal_band_set D
               ==> t <= w r) /\
        beal_pc_probe_le
          (beal_sm_view Z (beal_cut_mk (beal_angle_all g) si)
                        Beal_shape_id (&0) w)
          (beal_segre_window Z g D t)
        ==> beal_pc_read_interp (beal_sm_series Z)
              (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z)))
              (&1 / &2)
              (beal_segre_outputs (beal_sm_series Z) g n (beal_sm_r Z)
                 (beal_segre_window Z g D t))
              (beal_segre_fresh Z g n (beal_segre_mesh_g2 M))
              (beal_segre_outputs (beal_sm_series Z) g n (beal_sm_r Z)
                 (beal_sm_view Z (beal_cut_mk (beal_angle_all g) si)
                               Beal_shape_id (&0) (beal_segre_mesh_f M)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN `!z. FINITE (ring_carrier (beal_sm_r (Z:beal_sm) z))`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_SM_R_FINITE]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o SPECL [`g:beal_angle`; `n:num`] o
    MATCH_MP BEAL_SEGRE_CMP_ENVS) THEN
  ABBREV_TAC `c = beal_cut_mk (beal_angle_all g) si` THEN
  SUBGOAL_THEN `beal_cut_i c = beal_angle_all g /\ beal_cut_j c = si`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN MATCH_MP_TAC BEAL_CUT_MK THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. beal_pc_probe (beal_sm_series (Z:beal_sm)) (beal_angle_all g)
          (\z. ring_additive_group (beal_sm_r Z z))
          (beal_sm_view Z c Beal_shape_id (&0) f)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_VIEW_ID];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o SPECL [`g:beal_angle`; `D:beal_band`; `t:real`] o
    MATCH_MP BEAL_SEGRE_WINDOW) THEN
  SUBGOAL_THEN
   `!P. beal_pc_probe (beal_sm_series (Z:beal_sm)) (beal_angle_all g)
          (\z. ring_additive_group (beal_sm_r Z z)) P
        ==> beal_pc_read (beal_sm_series Z)
              (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z)))
              (beal_segre_outputs (beal_sm_series Z) g n (beal_sm_r Z) P)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SEGRE_CMP_OUTPUTS]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_INTERP_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`beal_segre_outputs (beal_sm_series (Z:beal_sm)) g n (beal_sm_r Z)
       (beal_sm_view Z c Beal_shape_id (&0) w)`;
    `beal_segre_outputs (beal_sm_series (Z:beal_sm)) g n (beal_sm_r Z)
       (beal_sm_view Z c Beal_shape_id (&0) (beal_segre_mesh_residual M w))`;
    `beal_segre_outputs (beal_sm_series (Z:beal_sm)) g n (beal_sm_r Z)
       (beal_sm_view Z c Beal_shape_id (&0) (beal_segre_mesh_f M))`] THEN
  ASM_SIMP_TAC[BEAL_PC_READ_LE_REFL] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_SEGRE_FRESH th]) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[beal_segre_outputs] THEN
    MATCH_MP_TAC BEAL_PC_READ_INTERP_FINSET_SUP THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THENL
     [ASM_SIMP_TAC[BEAL_SEGRE_CMP_OUTPUT_READ];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o ISPECL
     [`c:beal_cut`; `Beal_shape_id`; `&0`; `&0`; `&0`; `w:real->real`;
      `beal_segre_mesh_residual M w`; `beal_segre_mesh_f M`; `&1 / &2`;
      `\z:beal_sm_iota.
          beal_segre_env g n (ring_carrier (beal_sm_r (Z:beal_sm) z))`;
      `\(i:beal_sm_iota) (x:idx).
          beal_segre_coeff (beal_sm_r (Z:beal_sm) i) n
                           (beal_segre_dec n x) j`] o
     MATCH_MP BEAL_SM_WINDOW_LAWS_INTERP_VIEW) THEN
    ASM_REWRITE_TAC[BEAL_PROF_SHAPE_ID_X; BEAL_SEGRE_MESH_RADIAL_F;
                    BEAL_SEGRE_MESH_RESIDUAL_MID; BEAL_SEGRE_COEFF] THEN
    ASM_SMT_TAC[BEAL_SEGRE_MESH_RADIAL_RESIDUAL; BEAL_SEGRE_TYPED_OUTPUT];
    ASM_SMT_TAC[BEAL_SEGRE_OUTPUTS_LE];
    REWRITE_TAC[beal_segre_fresh] THEN
    MATCH_MP_TAC BEAL_SEGRE_OUTPUTS_LE_INPUTS THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_SEGRE_SIDES_WIN th]) THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_SM_HAS_VIEW_MUL THEN
    MAP_EVERY EXISTS_TAC
     [`k:K ring`; `v:K->bool`; `kappa:real`; `beal_angle_side g F`;
      `beal_angle_side g T`; `beal_segre_mesh_g2 M`;
      `beal_segre_mesh_g2 M`] THEN
    ASM_SMT_TAC[BEAL_SEGRE_MESH_RADIAL_G2; BEAL_SEGRE_MESH_RADIAL_RESIDUAL;
      BEAL_ANGLE_SIDE_LE; beal_angle_side; BEAL_SEGRE_MESH_FITS_ENERGY]]);;

let BEAL_SEGRE_MESH_TRIAL_INTERP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) g (n:num) D t M.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_segre_mesh_fits M g D t
        ==> beal_pc_read_interp (beal_sm_series Z)
              (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z)))
              (&1 / &2)
              (beal_segre_outputs (beal_sm_series Z) g n (beal_sm_r Z)
                 (beal_segre_window Z g D t))
              (beal_segre_fresh Z g n (beal_segre_mesh_g2 M))
              (beal_segre_mesh_trial Z g n M)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN `!z. FINITE (ring_carrier (beal_sm_r (Z:beal_sm) z))`
  ASSUME_TAC THENL [ASM_MESON_TAC[BEAL_SM_R_FINITE]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o SPECL [`g:beal_angle`; `n:num`] o
    MATCH_MP BEAL_SEGRE_CMP_ENVS) THEN
  FIRST_ASSUM(ASSUME_TAC o SPECL [`g:beal_angle`; `D:beal_band`; `t:real`] o
    MATCH_MP BEAL_SEGRE_WINDOW) THEN
  SUBGOAL_THEN
   `!P. beal_pc_probe (beal_sm_series (Z:beal_sm)) (beal_angle_all g)
          (\z. ring_additive_group (beal_sm_r Z z)) P
        ==> beal_pc_read (beal_sm_series Z)
              (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z)))
              (beal_segre_outputs (beal_sm_series Z) g n (beal_sm_r Z) P)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SEGRE_CMP_OUTPUTS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. beal_pc_read (beal_sm_series (Z:beal_sm))
              (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z)))
              (beal_segre_fresh Z g n f)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SEGRE_FRESH]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`;
    `\z:beal_sm_iota. ring_additive_group (beal_sm_r (Z:beal_sm) z)`;
    `beal_angle_all g`; `beal_angle_wide g`;
    `\P. beal_pc_read_interp (beal_sm_series (Z:beal_sm))
              (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z)))
              (&1 / &2)
              (beal_segre_outputs (beal_sm_series Z) g n (beal_sm_r Z)
                 (beal_segre_window Z g D t))
              (beal_segre_fresh Z g n (beal_segre_mesh_g2 M))
              (beal_segre_outputs (beal_sm_series Z) g n (beal_sm_r Z) P)`;
    `beal_sm_win (Z:beal_sm) (beal_angle_all g) Beal_shape_id (&0)
                 (beal_segre_mesh_f M)`] BEAL_SEGRE_GLUE) THEN
  ASM_SIMP_TAC[BEAL_SEGRE_CMP_GROUPS; BEAL_ANGLE_WIDE_LE] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_SM_WIN_ID th]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [(* the condition is antitone *)
      ASM_SMT_TAC[BEAL_PC_READ_INTERP_MONO; BEAL_PC_READ_LE_REFL;
        BEAL_SEGRE_OUTPUTS_LE];
      (* the condition is closed under sup *)
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_SEGRE_OUTPUTS_SUP] THEN
      GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
       [GSYM BEAL_PC_READ_SUP_IDEM] THEN
      GEN_REWRITE_TAC (RATOR_CONV o RATOR_CONV o RAND_CONV)
       [GSYM BEAL_PC_READ_SUP_IDEM] THEN
      MATCH_MP_TAC BEAL_PC_READ_INTERP_SUP THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    (* the pieces *)
    X_GEN_TAC `si:beal_sector` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN DISCH_TAC THEN
    ABBREV_TAC `c = beal_cut_mk (beal_angle_all g) si` THEN
    SUBGOAL_THEN `beal_cut_i c = beal_angle_all g /\ beal_cut_j c = si`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN MATCH_MP_TAC BEAL_CUT_MK THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `beal_sm_view (Z:beal_sm) c Beal_shape_id (&0)
                             (beal_segre_mesh_f M)` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_SM_VIEW_ID];
      FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
       [MP_TAC(ISPECL [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
                       `g:beal_angle`; `n:num`; `D:beal_band`; `t:real`;
                       `M:beal_mesh`; `si:beal_sector`;
                       `beal_band_up D (&0) t`]
          BEAL_SEGRE_MESH_PIECE) THEN
        ASM_SMT_TAC[BEAL_BAND_WINDOW_UP; BEAL_PROF_WINDOW_TO_RADIAL;
          BEAL_BAND_UP_OF_MEM; beal_segre_window; BEAL_PC_PROBE_LE_REFL];
        MP_TAC(ISPECL [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
                       `g:beal_angle`; `n:num`; `D:beal_band`; `t:real`;
                       `M:beal_mesh`; `si:beal_sector`; `\r:real. &0`]
          BEAL_SEGRE_MESH_PIECE) THEN
        ASM_REWRITE_TAC[BEAL_PROF_RADIAL_CONST] THEN
        DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
         [ASM_SMT_TAC[beal_cone_sector_apart; beal_cone_sector_set;
           IN_REAL_INTERVAL];
          ALL_TAC] THEN
        ASM_SMT_TAC[BEAL_SM_VIEW_CONST; beal_segre_window; BEAL_SM_TAP_LE_VIEW;
          BEAL_BAND_WINDOW_UP; BEAL_PROF_WINDOW_TO_RADIAL; BEAL_CUT_MK;
          BEAL_ANGLE_WIDE_LE]];
      FIRST_ASSUM(MP_TAC o SPECL
       [`beal_angle_all g`; `si:beal_sector`; `Beal_shape_id`; `&0`;
        `beal_segre_mesh_f M`] o MATCH_MP BEAL_SM_WINDOW_LAWS_WIN_RES) THEN
      FIRST_ASSUM(MP_TAC o SPECL
       [`c:beal_cut`; `Beal_shape_id`; `&0`; `beal_segre_mesh_f M`] o
       MATCH_MP BEAL_SM_VIEW_RES) THEN
      ASM_SIMP_TAC[BEAL_PROF_SHAPE_ID_X; BEAL_SEGRE_MESH_RADIAL_F;
        BEAL_PC_PROBE_LE_REFL]];
    ALL_TAC] THEN
  (* BEAL_PC_READ_INTERP_SUP with the interpolation of the fresh inputs *)
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SEGRE_MESH_FRESH_INTERP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o MATCH_MP
   (ONCE_REWRITE_RULE
     [TAUT `a /\ b /\ c /\ d /\ e /\ f /\ g /\ h /\ i ==> j <=>
            h /\ i ==> a /\ b /\ c /\ d /\ e /\ f /\ g ==> j`]
     BEAL_PC_READ_INTERP_SUP) o CONJ th)) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_BOT; BEAL_PC_READ_SUP_IDEM; BEAL_PC_READ_BOT_SUP;
               beal_segre_mesh_trial; BEAL_SM_WIN_ID]);;

(* ------------------------------------------------------------------------- *)
(* The costs: the comparison for a fitting mesh and for a band.              *)
(* ------------------------------------------------------------------------- *)

let BEAL_SEGRE_MESH_FRESH_COST = prove
 (`!(k:K ring) v kappa (Z:beal_sm) g (n:num) f.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial (&0) f
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_pc_read_cost (beal_sm_series Z)
                 (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z)))
                 (beal_segre_fresh Z g n f))
              (\z. sum (ixprod (ixnums 2) (ixnums n))
                     (\c. beal_pc_probe_cap (beal_sm_series Z)
                            (beal_angle_side g (ixfst c = Ixn 1))
                            (\z. ring_additive_group (beal_sm_r Z z))
                            (beal_sm_win Z
                               (beal_angle_side g (ixfst c = Ixn 1))
                               Beal_shape_id (&0) f)
                            (beal_cone_up (&0)) z))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `g:beal_angle`; `n:num`;
    `beal_sm_r (Z:beal_sm)`;
    `\b. beal_sm_win (Z:beal_sm) (beal_angle_side g b) Beal_shape_id (&0) f`]
   BEAL_SEGRE_INPUTS_COST) THEN
  ASM_SIMP_TAC[GSYM beal_segre_fresh; BEAL_SM_SERIES_U; BEAL_SM_R_FINITE] THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP BEAL_SEGRE_SIDES_WIN);
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[BEAL_ASYM_EQ_TRANS]
   `!(u:(I)net) x y z.
        beal_asym_eq u y z ==> beal_asym_eq u x y ==> beal_asym_eq u x z`) THEN
  MATCH_MP_TAC BEAL_ASYM_EQ_SUM THEN
  SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS] THEN
  X_GEN_TAC `c:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_pc_probe_cap; BEAL_CONE_UP_ZERO; GSYM BEAL_SM_SERIES_U;
              ETA_AX] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_DEFECT_OF_GE THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
    `beal_angle_side g (ixfst (c:idx) = Ixn 1)`; `Beal_shape_id`;
    `f:real->real`] BEAL_SM_TAP_LE_WIN_ZERO) THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_ID_X]);;

let BEAL_SEGRE_MESH_FRESH_DOUBLE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) g (n:num) M.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_pc_read_cost (beal_sm_series Z)
                 (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z)))
                 (beal_segre_fresh Z g n (beal_segre_mesh_g2 M)))
              (\z. &2 *
                   beal_pc_read_cost (beal_sm_series Z)
                     (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z)))
                     (beal_segre_fresh Z g n (beal_segre_mesh_g M)) z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
                 `g:beal_angle`; `n:num`; `beal_segre_mesh_g2 M`]
    BEAL_SEGRE_MESH_FRESH_COST) THEN
  MP_TAC(ISPECL [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
                 `g:beal_angle`; `n:num`; `beal_segre_mesh_g M`]
    BEAL_SEGRE_MESH_FRESH_COST) THEN
  ASM_REWRITE_TAC[BEAL_SEGRE_MESH_RADIAL_G; BEAL_SEGRE_MESH_RADIAL_G2] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    REWRITE_TAC[MATCH_MP BEAL_ASYM_EQ_CONG
     (CONJ th2 (SPEC `&2` (MATCH_MP BEAL_ASYM_EQ_LMUL th1)))])) THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN
  MATCH_MP_TAC BEAL_ASYM_EQ_SUM THEN
  SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS] THEN
  X_GEN_TAC `c:idx` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(SPECL [`beal_angle_side g (ixfst (c:idx) = Ixn 1)`;
                  `Beal_shape_id`; `&0`; `beal_segre_mesh_g2 M`]
             (MATCH_MP BEAL_SM_WINDOW_LAWS_WIN_CAP_MU th)) THEN
    MP_TAC(SPECL [`beal_angle_side g (ixfst (c:idx) = Ixn 1)`;
                  `Beal_shape_id`; `&0`; `beal_segre_mesh_g M`]
             (MATCH_MP BEAL_SM_WINDOW_LAWS_WIN_CAP_MU th))) THEN
  REWRITE_TAC[BEAL_SEGRE_MESH_RADIAL_G; BEAL_SEGRE_MESH_RADIAL_G2;
              BEAL_PROF_SHAPE_ID_X; REAL_SUB_RZERO; beal_segre_mesh_g2;
              BEAL_MEAS_INTEGRAL_CMUL; ETA_AX] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    BEAL_ASYM_ARITH_TAC[th1; th2])));;

let BEAL_SEGRE_MESH_COMPARE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) g (n:num) D t M.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_segre_mesh_fits M g D t
        ==> beal_asym_le (beal_sm_uu Z)
              (\z. beal_segre_main_term n *
                   (beal_angle_omega g * beal_segre_mesh_gain M))
              (beal_pc_read_cost (beal_sm_series Z)
                 (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z)))
                 (beal_segre_outputs (beal_sm_series Z) g n (beal_sm_r Z)
                    (beal_segre_window Z g D t)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  (* BEAL_PC_READ_INTERP_COST at the joint trial interpolation *)
  MP_TAC(SPEC_ALL BEAL_SEGRE_MESH_TRIAL_INTERP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
   [TAUT `a /\ b /\ c /\ d /\ e /\ f /\ g ==> h <=>
          e ==> a /\ b /\ c /\ d /\ f /\ g ==> h`]
   BEAL_PC_READ_INTERP_COST)) THEN
  ASM_SIMP_TAC[BEAL_SM_SERIES_U; BEAL_SEGRE_HALF_MEM; BEAL_SEGRE_CMP_OUTPUTS;
               BEAL_SEGRE_WINDOW; BEAL_SEGRE_FRESH; BEAL_SEGRE_MESH_TRIAL] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SEGRE_MESH_FRESH_DOUBLE) THEN
  MP_TAC(SPEC_ALL BEAL_SEGRE_MESH_TRIAL_LOWER) THEN
  ASM_REWRITE_TAC[beal_segre_main_term] THEN
  REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_SEGRE_COMPARE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) g (n:num) D t.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 <= t
        ==> beal_asym_le (beal_sm_uu Z)
              (\z. beal_segre_main_term n *
                   (beal_angle_omega g * (beal_band_len D * t)))
              (beal_pc_read_cost (beal_sm_series Z)
                 (\z. beal_segre_env g n (ring_carrier (beal_sm_r Z z)))
                 (beal_segre_outputs (beal_sm_series Z) g n (beal_sm_r Z)
                    (beal_segre_window Z g D t)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_ASYM_LE_OF_FORALL_LE_ADD_CONST THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC `c = beal_segre_main_term n * beal_angle_omega g` THEN
  SUBGOAL_THEN `&0 <= c` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; BEAL_SEGRE_MAIN_TERM_NONNEG; BEAL_ANGLE_OMEGA_POS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`g:beal_angle`; `D:beal_band`; `t:real`;
                `beal_band_len D * t - e / (c + &1)`]
    BEAL_SEGRE_MESH_EXISTS_GAIN_GT) THEN
  SUBGOAL_THEN `&0 < e / (c + &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:beal_mesh` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL BEAL_SEGRE_MESH_COMPARE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_segre_main_term n * (beal_angle_omega g * (beal_band_len D * t)) <=
    beal_segre_main_term n * (beal_angle_omega g * beal_segre_mesh_gain M) + e`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[REAL_ARITH `m * (w * x) = (m * w) * x`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH
     `!d. c * (l - g) <= c * d /\ c * d <= e ==> c * l <= c * g + e`) THEN
    EXISTS_TAC `e / (c + &1)` THEN ASM_SMT_TAC[REAL_LE_LMUL; REAL_DIV_LMUL];
    ALL_TAC] THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

type_invention_error := false;;
