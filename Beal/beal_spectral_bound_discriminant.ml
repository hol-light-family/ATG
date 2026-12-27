(* ========================================================================= *)
(* A covering set of places exists for every input; the two sides            *)
(* beal_sb_target_l, beal_sb_target_r of the spectral inequality after       *)
(* multiplication by the degree and addition of the discriminant term; the   *)
(* local charge beal_sb_charge, whose weighted sum over the small places     *)
(* of a scene is beal_sb_target_l (the product formula for the               *)
(* discriminant).                                                            *)
(*                                                                           *)
(*   BEAL_SB_EXISTS_COVERS         a covering set of places exists           *)
(*   BEAL_SB_SCENE_T_POS, BEAL_SB_SCENE_U_POS, BEAL_SB_READY_TOP_POS,        *)
(*   BEAL_SB_READY_DENOM_POS       positivity of beal_sb_scene_t z,          *)
(*                                 beal_sb_scene_u z, beal_cal_state_top st, *)
(*                                 beal_cal_state_denom q A st               *)
(*   beal_sb_summand k s v         the local contribution to the target      *)
(*                                 inequality                                *)
(*   beal_sb_charge k s v          the charged contribution                  *)
(*   beal_sb_target_l k s, beal_sb_target_r k s                              *)
(*                                 the two sides of the target inequality    *)
(*   BEAL_SB_BOUND_IFF             beal_spectral_input_bound k s as an       *)
(*                                 inequality between the two sides          *)
(*   BEAL_SB_TOTAL_DISC            the total of the logarithms of the        *)
(*                                 discriminant at the finite places         *)
(*   BEAL_SB_SCENE_SUM_CHARGE      the weighted sum of the charge over the   *)
(*                                 small places is beal_sb_target_l k s      *)
(*                                                                           *)
(* Encoding (that of Beal/beal_spectral_bound_comparison.ml).                *)
(* - beal_spectral_input_bound k s (Beal/beal_spectral.ml) is the            *)
(*   conclusion of beal_spectral_inequality; BEAL_SB_BOUND_IFF turns it      *)
(*   into beal_sb_target_l k s <= beal_sb_target_r k s, the form in which    *)
(*   Beal/beal_spectral_bound_total_cost.ml and                              *)
(*   Beal/beal_spectral_bound_global_estimate.ml prove it.                   *)
(* - The weighted sum over the finite places is beal_weighted_wsum k f, and  *)
(*   beal_weighted_total k f a states its value a with finiteness            *)
(*   (Beal/beal_weighted.ml); the logarithm of the root discriminant is      *)
(*   beal_log_root_disc k.                                                   *)
(* - The logarithm of the absolute value of the discriminant in              *)
(*   beal_sb_charge and in BEAL_SB_TOTAL_DISC is lib_rlog (as in             *)
(*   beal_sb_scene_gain and BEAL_WEIGHTED_TOTAL_LOG).                        *)
(* - The covering set small of BEAL_SB_EXISTS_COVERS is a finite set of      *)
(*   finite places: FINITE small and small SUBSET tr_arith_fin_place k.      *)
(* - BEAL_SB_BOUND_IFF and BEAL_SB_SCENE_SUM_CHARGE need number_field k      *)
(*   only (no input: the scene has the covering set);                        *)
(*   BEAL_SB_READY_DENOM_POS needs no scene and no valid state;              *)
(*   BEAL_SB_READY_TOP_POS needs the scene (BEAL_SB_SCENE_LOW_POS).          *)
(* - BEAL_SB_TOTAL_DISC is stated for every number field k:K ring.           *)
(* Inputs: Beal/beal_spectral_bound_comparison.ml (beal_sb_covers,           *)
(* beal_sb_scene, beal_sb_ready), Beal/beal_spectral_basic.ml                *)
(* (BEAL_SPECTRAL_INPUT_FINITE_DELTA, BEAL_SPECTRAL_FLAG_NULL_PSI_EQ_ZERO),  *)
(* Beal/beal_weighted_sum.ml (BEAL_WSUM_TOTAL_EQ_SUM; with it                *)
(* Beal/beal_weighted.ml: beal_weighted_wsum, beal_weighted_total,           *)
(* BEAL_WEIGHTED_TOTAL_LOG, _TOTAL_MUL, _TOTAL_SUB);                         *)
(* TR_ARITH_FIN_PLACE_EVENTUALLY_ONE of Tensor/tr_arith_place_value.ml,      *)
(* Beal/beal_lib_log_root_disc.ml.                                           *)
(* BEAL_SB_TOTAL_DISC and through it BEAL_SB_SCENE_SUM_CHARGE rest on        *)
(* BEAL_WEIGHTED_TOTAL_LOG of Beal/beal_weighted.ml.                         *)
(* Arithmetic priority: real. Natural-number binders (q, m) annotated.       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_spectral_bound_comparison.ml";;
needs "Beal/beal_spectral_basic.ml";;
needs "Beal/beal_weighted_sum.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A covering set of places, and the elementary consequences of the scene.   *)
(* ------------------------------------------------------------------------- *)

(* The covering set small is a finite set of finite places *)
let BEAL_SB_EXISTS_COVERS = prove
 (`!k emb s.
        beal_spectral_field k /\ beal_spectral_input k emb s
        ==> ?small. FINITE small /\ small SUBSET tr_arith_fin_place k /\
                    beal_sb_covers k s small`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  EXISTS_TAC
   `{v | v IN tr_arith_fin_place k /\
         ~beal_spectral_flag_null (beal_spectral_input_flag s v)} UNION
    {v | v IN tr_arith_fin_place k /\
         ~(beal_spectral_input_delta k s v = &0)} UNION
    {v | v IN tr_arith_fin_place k /\
         ~(tr_arith_fin_place_abv k v
             (ring_of_int k (number_field_discriminant k)) = &1)}` THEN
  ASM_SMT_TAC[FINITE_UNION; BEAL_SPECTRAL_INPUT_FINITE;
    BEAL_SPECTRAL_INPUT_FINITE_DELTA; TR_ARITH_FIN_PLACE_EVENTUALLY_ONE;
    BEAL_LOG_ROOT_DISC_CAST; RING_OF_INTEGERS_SUBSET; beal_sb_covers]);;

let BEAL_SB_SCENE_T_POS = prove
 (`!k s z. beal_sb_scene k s z ==> &0 < beal_sb_scene_t z`,
  ASM_SMT_TAC[BEAL_SB_SCENE_WIDTH_LT; BEAL_BAND_WIDTH_POS]);;

let BEAL_SB_SCENE_U_POS = prove
 (`!k s z. beal_sb_scene k s z ==> &0 < beal_sb_scene_u z`,
  ASM_SMT_TAC[BEAL_SB_SCENE_T_POS; BEAL_SB_SCENE_T_LT]);;

let BEAL_SB_READY_TOP_POS = prove
 (`!k s (q:num) A z st (m:num) H.
        beal_sb_scene k s z /\ beal_sb_ready s q A z st m H
        ==> &0 < beal_cal_state_top st`,
  ASM_SMT_TAC[BEAL_SB_SCENE_LOW_POS; BEAL_SB_READY_LOW_LE]);;

let BEAL_SB_READY_DENOM_POS = prove
 (`!s (q:num) A z st (m:num) H.
        FINITE A /\ ~(A = {}) /\ beal_sb_ready s q A z st m H
        ==> &0 < beal_cal_state_denom q A st`,
  ASM_SMT_TAC[BEAL_CAL_STATE_DENOM_POS; BEAL_SB_READY_Q_POS]);;

(* ------------------------------------------------------------------------- *)
(* The two sides of the target inequality.                                   *)
(* ------------------------------------------------------------------------- *)

(* The local contribution to the target spectral inequality *)
let beal_sb_summand = new_definition
 `beal_sb_summand (k:complex ring) (s:beal_input) (v:complex->bool) =
    beal_spectral_flag_psi (beal_spectral_input_flag s v)
                           (beal_spectral_input_band s) +
    &2 * beal_band_width (beal_spectral_input_band s) *
    beal_spectral_input_delta k s v -
    beal_spectral_flag_w (beal_spectral_input_flag s v) *
    beal_spectral_input_s k s v`;;

(* The charged contribution *)
let beal_sb_charge = new_definition
 `beal_sb_charge (k:complex ring) (s:beal_input) (v:complex->bool) =
    &(extension_degree (subfield_generated k {},k) I) *
    beal_sb_summand k s v -
    &2 * beal_band_width (beal_spectral_input_band s) *
    lib_rlog (tr_arith_fin_place_abv k v
                (ring_of_int k (number_field_discriminant k)))`;;

let beal_sb_target_l = new_definition
 `beal_sb_target_l (k:complex ring) (s:beal_input) =
    &(extension_degree (subfield_generated k {},k) I) *
    beal_weighted_wsum k (beal_sb_summand k s) +
    &2 * beal_band_width (beal_spectral_input_band s) *
    (&(extension_degree (subfield_generated k {},k) I) *
     beal_log_root_disc k)`;;

let beal_sb_target_r = new_definition
 `beal_sb_target_r (k:complex ring) (s:beal_input) =
    &(extension_degree (subfield_generated k {},k) I) *
    (beal_band_width (beal_spectral_input_band s) *
     (beal_spectral_input_j k s +
      &2 * beal_band_len (beal_spectral_input_band s) +
      &4 * beal_spectral_theta (beal_spectral_input_band s))) +
    &2 * beal_band_width (beal_spectral_input_band s) *
    (&(extension_degree (subfield_generated k {},k) I) *
     beal_log_root_disc k)`;;

let BEAL_SB_BOUND_IFF = prove
 (`!k s. number_field k
         ==> (beal_spectral_input_bound k s <=>
              beal_sb_target_l k s <= beal_sb_target_r k s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_sb_target_l; beal_sb_target_r; REAL_LE_RADD] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_DEGREE_POS) THEN
  SUBGOAL_THEN
   `&0 < &(extension_degree (subfield_generated (k:complex ring) {},k) I)`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LMUL_EQ; beal_spectral_input_bound; beal_weighted_wsum;
    beal_sb_summand]);;

(* The total of the logarithms of the discriminant (for every number field) *)
let BEAL_SB_TOTAL_DISC = prove
 (`!k:K ring.
        number_field k
        ==> beal_weighted_total k
              (\v. lib_rlog (tr_arith_fin_place_abv k v
                               (ring_of_int k (number_field_discriminant k))))
              (--(&(extension_degree (subfield_generated k {},k) I) *
                  beal_log_root_disc k))`,
  ASM_SMT_TAC[BEAL_WEIGHTED_TOTAL_LOG; BEAL_LOG_ROOT_DISC_EMBEDDINGS;
    BEAL_LOG_ROOT_DISC_CAST; RING_OF_INTEGERS_SUBSET]);;

let BEAL_SB_SCENE_SUM_CHARGE = prove
 (`!k s z.
        number_field k /\ beal_sb_scene k s z
        ==> sum (beal_sb_scene_small z)
                (\v. tr_arith_place_weight k (INR v) * beal_sb_charge k s v) =
            beal_sb_target_l k s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_SCENE_COVERS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_SCENE_SMALL_FINITE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_SCENE_SMALL_SUBSET) THEN
  SUBGOAL_THEN
   `beal_weighted_total k (beal_sb_summand k s)
                        (beal_weighted_wsum k (beal_sb_summand k s))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_WEIGHTED_TOTAL_WSUM THEN ASM_SMT_TAC[FINITE_SUBSET;
     BEAL_SB_COVERS_FLAG; BEAL_SB_COVERS_DELTA; beal_sb_summand;
     BEAL_SPECTRAL_FLAG_NULL_PSI_EQ_ZERO; beal_spectral_flag_null];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o
    SPEC `&2 * beal_band_width (beal_spectral_input_band s)` o
    MATCH_MP BEAL_WEIGHTED_TOTAL_MUL o MATCH_MP BEAL_SB_TOTAL_DISC) THEN
  FIRST_ASSUM(MP_TAC o
    SPEC `&(extension_degree (subfield_generated (k:complex ring) {},k) I)` o
    MATCH_MP BEAL_WEIGHTED_TOTAL_MUL) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_WEIGHTED_TOTAL_SUB) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `beal_sb_scene_small z` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_WSUM_TOTAL_EQ_SUM)) THEN
  ASM_SIMP_TAC[BEAL_SB_COVERS_FLAG; BEAL_SB_COVERS_DELTA; beal_sb_summand;
    BEAL_SPECTRAL_FLAG_NULL_PSI_EQ_ZERO] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_SB_COVERS_DISC; LIB_RLOG_1; BEAL_SB_COVERS_FLAG;
      beal_spectral_flag_null];
    ALL_TAC] THEN
  REWRITE_TAC[beal_sb_charge; beal_sb_target_l] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC (rand(concl th)) THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[SUM_EQ; beal_sb_summand];
      SUBST1_TAC(SYM th) THEN REAL_ARITH_TAC]));;

type_invention_error := false;;
