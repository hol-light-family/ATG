(* ========================================================================= *)
(* The selection: rate estimates for the levels, depths, lengths and widths  *)
(* of a run and for the bands of its levels; a valid node gives valid sweep  *)
(* data, so its gap is bounded above; a chosen node gives a regular and      *)
(* sharp snapshot; a bottleneck among the levels gives a chosen node, hence  *)
(* a sharp snapshot for every run; the bounds hold eventually in the rate;   *)
(* so the width laws and the sweep upper bound give beal_cal_tree_selection  *)
(* (BEAL_CAL_TREE_SELECTION), and with the moves, the polar bound and the    *)
(* taper inequality beal_cal_calibrated (BEAL_CAL_TREE_CALIBRATE, the end    *)
(* theorem of the tree chain, used in Beal/beal_calibration_calibrate.ml).   *)
(*                                                                           *)
(* Encoding (see Beal/beal_calibration_tree_definitions.ml and the three     *)
(* files above it).                                                          *)
(* - The exponents of the powers of a rate are integers: beal_rate_r g i     *)
(*   with i:int.                                                             *)
(* - For all sufficiently large rates is ?g0. !g. beal_rate_le g0 g ==> ..   *)
(*   (the sweep hypothesis of BEAL_CAL_TREE_SELECTION and                    *)
(*   BEAL_CAL_TREE_CALIBRATE; BEAL_CAL_TREE_EVENTUAL_BOUNDS).                *)
(* - BEAL_CAL_TREE_RUN_EXISTS_SHARP gives ?q A st base with FINITE A,        *)
(*   ~(A = {}) and beal_cal_state k s q A st, the body of                    *)
(*   beal_cal_tree_selection.                                                *)
(* - That k is a Galois extension of the rationals is                        *)
(*   galois_extension (subfield_generated k {},k) I.                         *)
(* - BEAL_CAL_TREE_RUN_LOG_LO, _RUN_LOG_HI, _RUN_SEPARATION and the seven    *)
(*   rate lemmas (BEAL_CAL_TREE_RUN_R_MUL to _RUN_LENGTH) have no run in     *)
(*   their statements; BEAL_CAL_TREE_EVENTUAL_BOUNDS has no hypothesis at    *)
(*   all (it is proved for every k and s).                                   *)
(* Inputs: Beal/beal_calibration_tree_validity.ml,                           *)
(* Beal/beal_calibration_tree_close.ml, Beal/beal_packet_laws.ml             *)
(* (BEAL_PACKET_LEAF_WIDTH_NONNEG).                                          *)
(* Auxiliary lemmas (prefix BEAL_CAL_TREE_SELECT_):                          *)
(* BEAL_CAL_TREE_SELECT_MEAN_BOUNDS (the mean of a function with values in   *)
(* an interval), _GAP_ARITH, _LOWER_RATE, _UPPER_RATE, _BARE_RATE (the rate  *)
(* arithmetic of the three slacks of BEAL_CAL_TREE_RUN_CHOSEN_SHARP).        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_tree_validity.ml";;
needs "Beal/beal_calibration_tree_close.ml";;
needs "Beal/beal_packet_laws.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Estimates: rate arithmetic.                                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_TREE_RUN_R_MUL = prove
 (`!g (i:int) (j:int) x y.
        x <= beal_rate_r g i /\ y <= beal_rate_r g j /\ &0 <= y
        ==> x * y <= beal_rate_r g (i + j)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_RATE_R_ADD] THEN
  TRANS_TAC REAL_LE_TRANS `beal_rate_r g i * y` THEN ASM_SMT_TAC[REAL_LE_LMUL;
    BEAL_RATE_R_POS]);;

let BEAL_CAL_TREE_RUN_R_TWO = prove
 (`!g. &2 <= beal_rate_r g (&1)`,
  ASM_SMT_TAC[BEAL_RATE_BIG]);;

let BEAL_CAL_TREE_RUN_GROW = prove
 (`!g (i:int) (k:int) x.
        x <= beal_rate_r g i /\ i <= k ==> x <= beal_rate_r g k`,
  ASM_SMT_TAC[BEAL_RATE_R_MONOTONE]);;

let BEAL_CAL_TREE_RUN_R_ADD = prove
 (`!g (i:int) (j:int) (k:int) x y.
        x <= beal_rate_r g i /\ y <= beal_rate_r g j /\ i < k /\ j < k
        ==> x + y <= beal_rate_r g k`,
  ASM_SMT_TAC[BEAL_CAL_TREE_STEP_SUM]);;

let BEAL_CAL_TREE_RUN_LEVEL_R = prove
 (`!g (l:num).
        l <= beal_rate_n g 10000 ==> &l <= beal_rate_r g (&10000)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[GSYM BEAL_RATE_CAST_N; REAL_OF_NUM_LE]);;

let BEAL_CAL_TREE_RUN_DEPTH = prove
 (`!g (l:num) x.
        l <= beal_rate_n g 10000 /\
        abs(x - beal_rate_r g (&11000)) <= &l * beal_rate_r g (&1)
        ==> beal_rate_r g (&6000) <= x /\ x <= beal_rate_r g (&12000)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`g:beal_rate`; `&10000:int`; `&1:int`; `&l:real`;
                `beal_rate_r g (&1)`] BEAL_CAL_TREE_RUN_R_MUL) THEN
  ASM_SIMP_TAC[BEAL_CAL_TREE_RUN_LEVEL_R; REAL_LE_REFL; REAL_LT_IMP_LE; BEAL_RATE_R_POS] THEN
  ASM_SMT_TAC[BEAL_CAL_TREE_STEP_SUM]);;

let BEAL_CAL_TREE_RUN_LENGTH = prove
 (`!g (l:num) x y.
        l <= beal_rate_n g 10000 /\
        abs(x - &2 * y) <= &l * beal_rate_r g (&1) /\
        beal_rate_r g (&490000) <= y /\ y <= beal_rate_r g (&510000)
        ==> &0 <= x /\ x <= beal_rate_r g (&600000)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`g:beal_rate`; `&10000:int`; `&1:int`; `&l:real`;
                `beal_rate_r g (&1)`] BEAL_CAL_TREE_RUN_R_MUL) THEN
  ASM_SIMP_TAC[BEAL_CAL_TREE_RUN_LEVEL_R; REAL_LE_REFL; REAL_LT_IMP_LE; BEAL_RATE_R_POS] THEN
  MP_TAC(SPECL [`g:beal_rate`; `&490000:int`] BEAL_RATE_R_POS) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`g:beal_rate`; `&1:int`; `&510000:int`; `&2:real`;
                `y:real`] BEAL_CAL_TREE_RUN_R_MUL) THEN
  ASM_SMT_TAC[BEAL_CAL_TREE_STEP_SUM]);;

let BEAL_CAL_TREE_RUN_WIDTH_BOUNDS = prove
 (`!k emb s C (D:num) g e fam (l:num) (n:num).
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_tree_run k s C D g e fam /\
        l <= beal_rate_n g 10000 /\
        beal_rate_n g 500000 <= n /\ n <= beal_rate_n g 500000 + 2 * l
        ==> beal_rate_r g (&490000) <=
            beal_packet_leaf_width k (beal_width_family_q fam)
              (beal_width_family_leaf fam n) /\
            beal_packet_leaf_width k (beal_width_family_q fam)
              (beal_width_family_leaf fam n) <=
            beal_rate_r g (&510000)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_FAM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_GOOD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_LOG_ONE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_BOUNDS_STEP o
    MATCH_MP BEAL_CAL_TREE_RUN_BOUNDS) THEN
  FIRST_ASSUM(fun th ->
    ONCE_REWRITE_TAC[MATCH_MP BEAL_WIDTH_FAMILY_GOOD_WIDTH_EQ th]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_FAMILY_GOOD_WIDTH_ZERO) THEN
  SUBGOAL_THEN
   `beal_rate_r g (&500000) <= &n /\ &n <= beal_rate_r g (&501000)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM BEAL_RATE_CAST_N; REAL_OF_NUM_LE] THEN
    TRANS_TAC LE_TRANS `beal_rate_n g 500000 + 2 * l` THEN
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_LE;
      GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL; BEAL_RATE_CAST_N] THEN
    ASM_SMT_TAC[BEAL_CAL_TREE_RUN_LEVEL_R; BEAL_CAL_TREE_STEP_SUM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`&n:real`; `&1`; `lib_rlog (&D)`] REAL_LE_LMUL) THEN
    ASM_SMT_TAC[BEAL_RATE_R_MONOTONE; BEAL_PACKET_LEAF_WIDTH_NONNEG; BEAL_WIDTH_FAMILY_LEAF];
    MP_TAC(SPECL [`g:beal_rate`; `&501000:int`; `&1:int`; `&n:real`;
                  `lib_rlog (&D)`] BEAL_CAL_TREE_RUN_R_MUL) THEN
    ASM_SMT_TAC[BEAL_CAL_TREE_STEP_SUM]]);;

let BEAL_CAL_TREE_RUN_LOG_LO = prove
 (`!s g (l:num).
        log (beal_band_lo (beal_cal_tree_band s g l)) =
        (beal_rate_r g (&10000) - &l) * beal_rate_r g (&50000) +
        log (beal_band_lo (beal_spectral_input_band s))`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[BEAL_CAL_TREE_BAND; LOG_MUL; BEAL_CAL_TREE_FREQ_POS;
    BEAL_BAND_POS; beal_cal_tree_freq; LOG_EXP]);;

let BEAL_CAL_TREE_RUN_LOG_HI = prove
 (`!s g (l:num).
        log (beal_band_hi (beal_cal_tree_band s g l)) =
        (beal_rate_r g (&10000) - &l) * beal_rate_r g (&50000) +
        log (beal_band_hi (beal_spectral_input_band s))`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[BEAL_CAL_TREE_BAND; LOG_MUL; BEAL_CAL_TREE_FREQ_POS;
    BEAL_BAND_HI_POS; beal_cal_tree_freq; LOG_EXP]);;

let BEAL_CAL_TREE_RUN_BAND_LO = prove
 (`!k emb s C (D:num) g e fam (l:num).
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_tree_run k s C D g e fam /\
        l <= beal_rate_n g 10000
        ==> exp(--(beal_rate_r g (&70000))) <=
            beal_band_lo (beal_cal_tree_band s g l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_BOUNDS_BAND_LO o
    MATCH_MP BEAL_CAL_TREE_RUN_BOUNDS) THEN
  SIMP_TAC[GSYM LOG_MONO_LE; BEAL_BAND_POS; REAL_EXP_POS_LT; LOG_EXP; BEAL_CAL_TREE_RUN_LOG_LO] THEN
  MP_TAC(SPECL [`beal_rate_r g (&10000) - &l`; `beal_rate_r g (&50000)`]
    REAL_LE_MUL) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; BEAL_RATE_R_POS; REAL_SUB_LE; BEAL_CAL_TREE_RUN_LEVEL_R] THEN
  ASM_SMT_TAC[BEAL_RATE_R_MONOTONE]);;

let BEAL_CAL_TREE_RUN_BAND_HI = prove
 (`!k emb s C (D:num) g e fam (l:num).
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_tree_run k s C D g e fam
        ==> beal_band_hi (beal_cal_tree_band s g l) <=
            exp(beal_rate_r g (&70000))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_BOUNDS_BAND_HI o
    MATCH_MP BEAL_CAL_TREE_RUN_BOUNDS) THEN
  SIMP_TAC[GSYM LOG_MONO_LE; BEAL_BAND_HI_POS; REAL_EXP_POS_LT; LOG_EXP;
    BEAL_CAL_TREE_RUN_LOG_HI] THEN
  MP_TAC(SPECL [`g:beal_rate`; `&10000:int`; `&50000:int`]
    BEAL_RATE_R_ADD) THEN
  MP_TAC(SPECL [`g:beal_rate`; `&60000:int`; `&1:int`; `&70000:int`] BEAL_CAL_TREE_STEP_SUM) THEN
  MP_TAC(SPECL [`beal_rate_r g (&50000)`; `&0`; `&l:real`] REAL_LE_LMUL) THEN
  ASM_SMT_TAC[BEAL_RATE_R_POS]);;

let BEAL_CAL_TREE_RUN_SEPARATION = prove
 (`!g (l:num) (t:num).
        t < l
        ==> (beal_rate_r g (&10000) - &l) * beal_rate_r g (&50000) +
            beal_rate_r g (&50000) <=
            (beal_rate_r g (&10000) - &t) * beal_rate_r g (&50000)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&t + &1 <= &l` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`beal_rate_r g (&50000)`; `&t + &1`; `&l:real`]
    REAL_LE_LMUL) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; BEAL_RATE_R_POS] THEN REAL_ARITH_TAC);;

let BEAL_CAL_TREE_RUN_BAND_APART = prove
 (`!k emb s C (D:num) g e fam (l:num) (t:num).
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_tree_run k s C D g e fam /\
        t < l
        ==> beal_band_hi (beal_cal_tree_band s g l) <=
            beal_band_lo (beal_cal_tree_band s g t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CAL_TREE_BOUNDS_BAND_LEN o
    MATCH_MP BEAL_CAL_TREE_RUN_BOUNDS) THEN
  REWRITE_TAC[BEAL_BAND_LEN_EQ] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`beal_band_hi (beal_cal_tree_band s g l)`;
                `beal_band_lo (beal_cal_tree_band s g t)`] LOG_MONO_LE) THEN
  ASM_SMT_TAC[BEAL_BAND_POS; BEAL_CAL_TREE_RUN_LOG_LO; BEAL_CAL_TREE_RUN_LOG_HI;
    BEAL_CAL_TREE_RUN_SEPARATION; BEAL_RATE_R_MONOTONE]);;

let BEAL_CAL_TREE_RUN_FREQ_BOUNDS = prove
 (`!k emb s C (D:num) g e fam (l:num) (t:num).
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_tree_run k s C D g e fam /\
        t < l /\ l <= beal_rate_n g 10000
        ==> exp(beal_rate_r g (&49000)) <=
            beal_band_lo (beal_cal_tree_band s g t) / beal_cal_tree_freq g l /\
            beal_band_lo (beal_cal_tree_band s g t) / beal_cal_tree_freq g l <=
            exp(beal_rate_r g (&70000))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_TREE_FREQ_POS) THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_BOUNDS_BAND_LO o
      MATCH_MP BEAL_CAL_TREE_RUN_BOUNDS) THEN
    ASM_SIMP_TAC[GSYM LOG_MONO_LE; BEAL_BAND_POS; REAL_EXP_POS_LT;
      BEAL_CAL_TREE_RUN_LOG_LO; beal_cal_tree_freq; GSYM REAL_EXP_ADD; LOG_EXP] THEN
    ASM_SMT_TAC[BEAL_CAL_TREE_RUN_SEPARATION; BEAL_CAL_TREE_STEP_SUM];
    TRANS_TAC REAL_LE_TRANS `beal_band_hi (beal_cal_tree_band s g t)` THEN
    CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `beal_band_lo (beal_cal_tree_band s g t)` THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; BEAL_BAND_LT; REAL_LE_LDIV_EQ] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      ASM_SMT_TAC[REAL_LE_LMUL; BEAL_BAND_POS; beal_cal_tree_freq; REAL_EXP_LE_X;
        REAL_LE_MUL; BEAL_RATE_R_POS; BEAL_CAL_TREE_RUN_LEVEL_R];
      ASM_SMT_TAC[BEAL_CAL_TREE_RUN_BAND_HI]]]);;

(* ------------------------------------------------------------------------- *)
(* Valid and chosen nodes.                                                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_TREE_RUN_VALID_COUNT = prove
 (`!k emb s C (D:num) g e fam A J (l:num) x.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_cal_tree_run k s C D g e fam /\
        FINITE A /\ FINITE J /\ beal_cal_tree_node k A J x /\
        beal_cal_tree_run_valid k s g fam A J l x
        ==> CARD J <= beal_rate_n g 12000`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_NODE_F) THEN
  SUBGOAL_THEN
   `finite_extension (subfield_generated k {},k) (I:complex->complex)`
  ASSUME_TAC THENL [ASM_SMT_TAC[number_field]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_EXTENSION_EQ_CARD) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `G = group_carrier
          (galois_group (subfield_generated (k:complex ring) {},k) I)` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `tag:idx->num` STRIP_ASSUME_TAC o
    MATCH_MP BEAL_CAL_TREE_RUN_VALID_TAGS) THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> beal_packet_slot_sigma
              (beal_cal_rebate_slot
                 (beal_cal_tree_frame_reb (beal_cal_tree_node_f x) j)) IN
            (G:(complex->complex)->bool)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_TREE_FRAME_REB; BEAL_CAL_REBATE_SLOT; beal_packet_slot];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD (J:idx->bool) <=
    CARD ({t:num | t < l} CROSS (G:(complex->complex)->bool))`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [inst [`:complex`,`:K`]
       `\j:idx. (tag:idx->num) j,
                beal_packet_slot_sigma
                  (beal_cal_rebate_slot
                     (beal_cal_tree_frame_reb
                        (beal_cal_tree_node_f (x:beal_cal_tree_node)) j))`;
      `J:idx->bool`] CARD_IMAGE_INJ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[PAIR_EQ] THEN ASM_MESON_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[CARD_SUBSET; FINITE_CROSS; FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE; IN_CROSS;
      IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_CROSS; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  MATCH_MP_TAC(ARITH_RULE `(b:num) <= c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_MUL; BEAL_RATE_CAST_N] THEN
  MATCH_MP_TAC BEAL_CAL_TREE_RUN_GROW THEN
  EXISTS_TAC `&10000 + &1:int` THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CAL_TREE_RUN_R_MUL THEN ASM_SMT_TAC[BEAL_CAL_TREE_RUN_LEVEL_R;
     BEAL_CAL_TREE_RUN_VALID_LEVEL; BEAL_CAL_TREE_BOUNDS_DEGREE; BEAL_CAL_TREE_RUN_BOUNDS];
    CONV_TAC INT_REDUCE_CONV]);;

(* The mean of a function with values in an interval *)
let BEAL_CAL_TREE_SELECT_MEAN_BOUNDS = prove
 (`!A (f:idx->real) lo hi.
        FINITE A /\ ~(A = {}) /\ (!a. a IN A ==> lo <= f a /\ f a <= hi)
        ==> lo <= sum A (\a. f a) / &(CARD A) /\
            sum A (\a. f a) / &(CARD A) <= hi`,
  ASM_SMT_TAC[CARD_EQ_0; REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ; SUM_LE; SUM_CONST]);;

(* A valid node gives valid sweep data: the sweep hypotheses *)
let BEAL_CAL_TREE_RUN_VALID_DATA_VALID = prove
 (`!k emb s C (D:num) g e fam A J (l:num) x.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_cal_tree_run k s C D g e fam /\
        FINITE A /\ ~(A = {}) /\ FINITE J /\ beal_cal_tree_node k A J x /\
        beal_cal_tree_run_valid k s g fam A J l x
        ==> beal_cal_sweep_data_valid k (beal_width_family_q fam) A J
              (beal_cal_tree_run_data g fam A J x) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_NODE_F) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_FAM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_GOOD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_VALID_LEVEL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_VALID_SOUND) THEN
  FIRST_ASSUM(LABEL_TAC "scale" o MATCH_MP BEAL_CAL_TREE_RUN_VALID_SCALE) THEN
  SUBGOAL_THEN
   (inst [`:complex`,`:K`]
    `!a. a IN A
         ==> beal_rate_r g (&6000) <=
             beal_cal_tree_frame_h
               (beal_cal_tree_node_f (x:beal_cal_tree_node)) a /\
             beal_cal_tree_frame_h (beal_cal_tree_node_f x) a <=
             beal_rate_r g (&12000)`)
  (LABEL_TAC "depth") THENL
   [ASM_SMT_TAC[BEAL_CAL_TREE_RUN_DEPTH; BEAL_CAL_TREE_RUN_VALID_H];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`A:idx->bool`;
    inst [`:complex`,`:K`]
     `beal_cal_tree_frame_h (beal_cal_tree_node_f (x:beal_cal_tree_node))`;
    `beal_rate_r g (&6000)`; `beal_rate_r g (&12000)`]
   BEAL_CAL_TREE_SELECT_MEAN_BOUNDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "depth" ACCEPT_TAC; STRIP_TAC] THEN
  REWRITE_TAC[beal_cal_sweep_data_valid] THEN
  REPEAT CONJ_TAC THENL
   [(* q_pos *)
    ASM_SMT_TAC[BEAL_CAL_TREE_RUN_Q_POS];
    (* angle *)
    ASM_SMT_TAC[BEAL_CAL_TREE_RUN_DATA_CLAUSES; BEAL_WIDTH_FAMILY_PACKET_ANGLE;
      BEAL_WIDTH_FAMILY_GOOD_ETA_EQ];
    (* tame *)
    ASM_SMT_TAC[BEAL_CAL_TREE_RUN_DATA_CLAUSES; BEAL_WIDTH_FAMILY_PACKET_STAGE;
      BEAL_WIDTH_FAMILY_PACKET_LEAF; BEAL_WIDTH_FAMILY_GOOD_TAME];
    (* width *)
    ASM_SMT_TAC[BEAL_CAL_TREE_RUN_DATA_CLAUSES; BEAL_WIDTH_FAMILY_PACKET_LEAF;
      BEAL_CAL_TREE_RUN_WIDTH_BOUNDS; BEAL_CAL_TREE_RUN_VALID_IX];
    (* base_lo *)
    REWRITE_TAC[BEAL_CAL_TREE_RUN_DATA_CLAUSES] THEN ASM_REAL_ARITH_TAC;
    (* base_hi *)
    ASM_SMT_TAC[BEAL_CAL_TREE_RUN_DATA_CLAUSES; BEAL_RATE_R_POS];
    (* depth *)
    ASM_SMT_TAC[BEAL_CAL_TREE_RUN_DATA_CLAUSES];
    (* top *)
    REWRITE_TAC[BEAL_CAL_TREE_RUN_DATA_CLAUSES];
    (* slots *)
    REWRITE_TAC[BEAL_CAL_TREE_RUN_DATA_CLAUSES; beal_cal_tree_frame_slots];
    (* rebate *)
    ASM_SIMP_TAC[BEAL_CAL_TREE_RUN_DATA_CLAUSES; BEAL_CAL_TREE_FRAME_SOUND_REBATE];
    (* freq_lo *)
    REWRITE_TAC[BEAL_CAL_TREE_RUN_DATA_CLAUSES] THEN
    X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL BEAL_CAL_TREE_RUN_VALID_BAND_OF_LABEL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:num`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MATCH_MP_TAC BEAL_CAL_TREE_RUN_BAND_LO THEN
    ASM_SMT_TAC[];
    (* freq_hi *)
    ASM_SMT_TAC[BEAL_CAL_TREE_RUN_DATA_CLAUSES; BEAL_CAL_TREE_RUN_VALID_BAND_OF_LABEL;
      BEAL_CAL_TREE_RUN_BAND_HI];
    (* apart *)
    ASM_SMT_TAC[BEAL_CAL_TREE_RUN_DATA_CLAUSES; BEAL_CAL_TREE_RUN_VALID_TAGS;
      BEAL_CAL_TREE_RUN_BAND_APART];
    (* count *)
    ASM_SMT_TAC[BEAL_CAL_TREE_RUN_VALID_COUNT];
    (* diag *)
    ASM_SIMP_TAC[BEAL_CAL_TREE_RUN_DATA_CLAUSES; BEAL_CAL_TREE_FRAME_SOUND_DIAG];
    (* tri *)
    ASM_SIMP_TAC[BEAL_CAL_TREE_RUN_DATA_CLAUSES; BEAL_CAL_TREE_FRAME_SOUND_TRI];
    (* norm_sq *)
    REWRITE_TAC[BEAL_CAL_TREE_RUN_DATA_CLAUSES;
                BEAL_WIDTH_FAMILY_PACKET_LEAF] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`sg:complex->complex`; `a:idx`] o
      MATCH_MP BEAL_CAL_TREE_FRAME_SOUND_NORM_SQ) THEN
    ASM_SMT_TAC[SUM_EQ];
    (* total *)
    ASM_SIMP_TAC[BEAL_CAL_TREE_RUN_DATA_CLAUSES; BEAL_WIDTH_FAMILY_PACKET_LEAF;
      BEAL_CAL_TREE_FRAME_SOUND_TOTAL];
    (* len *)
    REWRITE_TAC[BEAL_CAL_TREE_RUN_DATA_CLAUSES] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC BEAL_CAL_TREE_RUN_LENGTH THEN
    MAP_EVERY EXISTS_TAC
     [`l:num`;
      inst [`:complex`,`:K`]
       `beal_packet_leaf_width (k:K ring) (beal_width_family_q fam)
          (beal_width_family_leaf fam (beal_rate_n g 500000))`] THEN
    ASM_SIMP_TAC[BEAL_CAL_TREE_RUN_VALID_LEN; BEAL_CAL_TREE_RUN_WIDTH_BOUNDS; LE_REFL; LE_ADD];
    (* mean *)
    REWRITE_TAC[BEAL_CAL_TREE_RUN_DATA_CLAUSES] THEN REAL_ARITH_TAC;
    (* tail *)
    REWRITE_TAC[BEAL_CAL_TREE_RUN_DATA_CLAUSES] THEN
    ASM_SMT_TAC[BEAL_CAL_TREE_MGF_TAIL; BEAL_CAL_TREE_RUN_LEVEL_R;
      BEAL_CAL_TREE_RUN_VALID_MOMENT]]);;

(* The two normalizations of the sweep bound *)
let BEAL_CAL_TREE_SELECT_GAP_ARITH = prove
 (`!c q om n p r.
        c / (q * om * n) <= p + r ==> c / (om * q * n) - p <= r`,
  ASM_SMT_TAC[]);;

let BEAL_CAL_TREE_RUN_VALID_GAP_LE = prove
 (`!k emb s C (D:num) g e fam A J (l:num) x.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_cal_tree_run k s C D g e fam /\
        FINITE A /\ ~(A = {}) /\ FINITE J /\ beal_cal_tree_node k A J x /\
        beal_cal_tree_run_valid k s g fam A J l x
        ==> beal_cal_tree_run_gap k C g fam A J x <= beal_rate_r g (&7500)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_FAM) THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [inst [`:complex`,`:K`] `beal_width_family_q (fam:beal_width_family)`;
    `A:idx->bool`; `J:idx->bool`;
    inst [`:complex`,`:K`]
     `beal_cal_tree_run_data g (fam:beal_width_family) A J
        (x:beal_cal_tree_node)`] o
   GEN_REWRITE_RULE I [beal_cal_sweep_upper] o
   MATCH_MP BEAL_CAL_TREE_RUN_SWEEP) THEN
  ASM_SMT_TAC[BEAL_CAL_TREE_RUN_DATA; BEAL_CAL_TREE_RUN_VALID_DATA_VALID; beal_cal_tree_run_gap;
    beal_cal_tree_run_price; beal_cal_tree_run_denom; BEAL_CAL_TREE_RUN_DATA_PRED;
    BEAL_CAL_TREE_RUN_DATA_CLAUSES; BEAL_WIDTH_FAMILY_PACKET_ANGLE;
    BEAL_CAL_TREE_SELECT_GAP_ARITH]);;

let BEAL_CAL_TREE_RUN_CHOSEN_REGULAR = prove
 (`!k emb s C (D:num) g e fam A J (l:num) x.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_cal_tree_run k s C D g e fam /\
        FINITE A /\ FINITE J /\ beal_cal_tree_node k A J x /\
        beal_cal_tree_run_chosen k s C g fam A J l x
        ==> beal_cal_state_regular k s (beal_width_family_q fam) A
              (beal_cal_tree_run_snap g fam J l x) g e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_CHOSEN_VALID) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_CHOSEN_ROOM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_NODE_F) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_FAM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_GOOD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_VALID_LEVEL) THEN
  REWRITE_TAC[beal_cal_state_regular] THEN
  REPEAT CONJ_TAC THENL
   [(* d_bounds *)
    ASM_SMT_TAC[BEAL_CAL_TREE_RUN_SNAP_CLAUSES; BEAL_RATE_R_POS; BEAL_CAL_TREE_RUN_DEPTH;
      BEAL_CAL_TREE_RUN_VALID_H];
    (* top *)
    REWRITE_TAC[BEAL_CAL_TREE_RUN_SNAP_CLAUSES];
    (* q_lo *)
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP BEAL_WIDTH_FAMILY_GOOD_Q_LO);
    (* q_hi *)
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP BEAL_WIDTH_FAMILY_GOOD_Q_HI);
    (* eta *)
    ASM_SMT_TAC[BEAL_CAL_TREE_RUN_SNAP_CLAUSES; BEAL_WIDTH_FAMILY_PACKET_ANGLE;
      BEAL_WIDTH_FAMILY_GOOD_ETA_EQ];
    (* width_le *)
    REWRITE_TAC[BEAL_CAL_TREE_RUN_SNAP_CLAUSES; BEAL_WIDTH_FAMILY_PACKET_LEAF;
                beal_cal_state_ix; TR_BASIC_FORALL_IN_IXPROD;
                TR_BASIC_IXPAIR] THEN
    MAP_EVERY X_GEN_TAC [`b:idx`; `i:idx`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(MESON[]
     `(?lo:real. lo <= w /\ w <= hi) ==> w <= hi`) THEN
    EXISTS_TAC `beal_rate_r g (&490000)` THEN
    MATCH_MP_TAC BEAL_CAL_TREE_RUN_WIDTH_BOUNDS THEN
    MAP_EVERY EXISTS_TAC
     [`emb:(complex->bool)->complex->real`; `s:beal_input`;
      `C:beal_env->((complex)beal_wp_cmd#real->num)->real`; `D:num`;
      `e:real`; `l + 1`] THEN
    ASM_SMT_TAC[BEAL_CAL_TREE_RUN_IX_STEP; BEAL_CAL_TREE_RUN_VALID_IX];
    (* width_flat *)
    REWRITE_TAC[BEAL_CAL_TREE_RUN_SNAP_CLAUSES; BEAL_WIDTH_FAMILY_PACKET_LEAF;
                TR_BASIC_IXPAIR; BEAL_CAL_TREE_INC];
    (* shaped *)
    ASM_SMT_TAC[BEAL_CAL_TREE_RUN_SNAP_CLAUSES; BEAL_WIDTH_FAMILY_PACKET_LEAF;
      BEAL_WIDTH_FAMILY_GOOD_SHAPED];
    (* count *)
    REWRITE_TAC[BEAL_CAL_TREE_RUN_SNAP_CLAUSES] THEN
    ASM_SMT_TAC[BEAL_CAL_TREE_FRAME_CARD_SLOTS_LE; BEAL_CAL_TREE_RUN_VALID_COUNT];
    (* len *)
    ASM_SMT_TAC[BEAL_CAL_TREE_RUN_SNAP_CLAUSES; BEAL_CAL_TREE_FRAME_OF_MEM_SLOTS;
      BEAL_CAL_TREE_RUN_VALID_BAND_LEN];
    (* freq *)
    REWRITE_TAC[BEAL_CAL_TREE_RUN_SNAP_CLAUSES] THEN
    ASM_SMT_TAC[BEAL_CAL_TREE_FRAME_OF_MEM_SLOTS; BEAL_CAL_TREE_RUN_VALID_BAND_OF_LABEL;
      BEAL_CAL_TREE_RUN_FREQ_BOUNDS]]);;

(* Rate arithmetic for BEAL_CAL_TREE_RUN_CHOSEN_SHARP: the slack of the      *)
(* lower bound                                                               *)
let BEAL_CAL_TREE_SELECT_LOWER_RATE = prove
 (`!g cl. cl <= beal_rate_r g (&1)
          ==> cl * (&2 * beal_rate_r g (-- &10000)) <=
              beal_rate_r g (-- &1500)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CAL_TREE_RUN_GROW THEN
  EXISTS_TAC `&1 + (&1 + -- &10000):int` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CAL_TREE_RUN_R_MUL; BEAL_CAL_TREE_RUN_R_TWO; REAL_LE_REFL; REAL_LT_IMP_LE;
      BEAL_RATE_R_POS; REAL_LE_MUL; REAL_POS];
    CONV_TAC INT_REDUCE_CONV]);;

(* Rate arithmetic for BEAL_CAL_TREE_RUN_CHOSEN_SHARP: the slack of the      *)
(* upper bound                                                               *)
let BEAL_CAL_TREE_SELECT_UPPER_RATE = prove
 (`!g cl. cl <= beal_rate_r g (&1)
          ==> cl * beal_rate_r g (-- &2000) <= beal_rate_r g (-- &1500)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CAL_TREE_RUN_GROW THEN
  EXISTS_TAC `&1 + -- &2000:int` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CAL_TREE_RUN_R_MUL; REAL_LE_REFL; REAL_LT_IMP_LE; BEAL_RATE_R_POS];
    CONV_TAC INT_REDUCE_CONV]);;

(* Rate arithmetic for BEAL_CAL_TREE_RUN_CHOSEN_SHARP: the slack of the      *)
(* bare bound                                                                *)
let BEAL_CAL_TREE_SELECT_BARE_RATE = prove
 (`!g cl len hh dg.
        &0 <= cl /\ cl <= beal_rate_r g (&1) /\
        &0 <= len /\ len <= beal_rate_r g (&1) /\
        &0 <= hh /\ hh <= beal_rate_r g (&12000) /\
        &0 <= dg /\ dg <= beal_rate_r g (&1)
        ==> cl * beal_rate_r g (-- &2000) +
            &2 * len * beal_rate_r g (&12000) * (cl * hh + dg) <=
            beal_rate_r g (&30000)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `cl * hh + dg <= beal_rate_r g (&13000) /\ &0 <= cl * hh + dg`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_CAL_TREE_RUN_R_ADD THEN
      MAP_EVERY EXISTS_TAC [`&1 + &12000:int`; `&1:int`] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC BEAL_CAL_TREE_RUN_R_MUL THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        CONV_TAC INT_REDUCE_CONV;
        CONV_TAC INT_REDUCE_CONV];
      MATCH_MP_TAC REAL_LE_ADD THEN ASM_SIMP_TAC[REAL_LE_MUL]];
    ALL_TAC] THEN
  ABBREV_TAC `X = cl * hh + dg` THEN
  MATCH_MP_TAC BEAL_CAL_TREE_RUN_R_ADD THEN
  MAP_EVERY EXISTS_TAC
   [`&1 + -- &2000:int`; `&1 + (&1 + (&12000 + &13000)):int`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CAL_TREE_RUN_R_MUL; REAL_LE_REFL; REAL_LT_IMP_LE; BEAL_RATE_R_POS];
    MATCH_MP_TAC BEAL_CAL_TREE_RUN_R_MUL THEN
    ASM_SIMP_TAC[BEAL_CAL_TREE_RUN_R_TWO; BEAL_CAL_TREE_RUN_R_MUL; REAL_LE_REFL; REAL_LE_MUL;
      REAL_LT_IMP_LE; BEAL_RATE_R_POS];
    CONV_TAC INT_REDUCE_CONV;
    CONV_TAC INT_REDUCE_CONV]);;

let BEAL_CAL_TREE_RUN_CHOSEN_SHARP = prove
 (`!k emb s C (D:num) g e fam A J (l:num) x.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_cal_tree_run k s C D g e fam /\
        FINITE A /\ ~(A = {}) /\ FINITE J /\ beal_cal_tree_node k A J x /\
        beal_cal_tree_run_chosen k s C g fam A J l x
        ==> beal_cal_tree_sharp k s (beal_width_family_q fam) A
              (beal_cal_tree_run_snap g fam J l x) C D g e
              (beal_cal_tree_run_ref_price k s C D g fam A J x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_CHOSEN_VALID) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_CHOSEN_ROOM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_NODE_F) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_FAM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_GOOD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_VALID_LEVEL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_BOUNDS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_BOUNDS_LETTERS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_BOUNDS_DEGREE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_BOUNDS_BAND_LEN) THEN
  REWRITE_TAC[beal_cal_tree_sharp] THEN
  REPEAT CONJ_TAC THENL
   [(* regular *)
    ASM_SIMP_TAC[BEAL_CAL_TREE_RUN_CHOSEN_REGULAR];
    (* dvd_pow *)
    ASM_SMT_TAC[BEAL_CAL_TREE_RUN_SNAP_CLAUSES; BEAL_WIDTH_FAMILY_PACKET_STAGE;
      BEAL_WIDTH_FAMILY_GOOD_DVD_POW];
    (* lower *)
    MP_TAC(SPEC_ALL BEAL_CAL_TREE_RUN_IDLE_LOWER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP BEAL_CAL_TREE_RUN_VALID_SOUND);
        X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
        MATCH_MP_TAC BEAL_CAL_TREE_RUN_GROW THEN
        ASM_SMT_TAC[BEAL_CAL_TREE_RUN_DEPTH; BEAL_CAL_TREE_RUN_VALID_H]];
      ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_CAL_TREE_SELECT_LOWER_RATE];
    (* upper *)
    X_GEN_TAC `a:beal_cal_tree_move` THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL BEAL_CAL_TREE_RUN_UPPER_EXACT) THEN
    ASM_SMT_TAC[BEAL_CAL_TREE_RUN_VALID_CHILD; BEAL_CAL_TREE_SELECT_UPPER_RATE];
    (* bare *)
    X_GEN_TAC `a:beal_cal_tree_move` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `beal_cal_tree_run_valid k s g fam (beal_cal_state_ix s A)
        (ixsum J (beal_cal_tree_gal k)) (l + 1)
        (beal_cal_tree_run_child k s D g A l x a)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[BEAL_CAL_TREE_RUN_VALID_CHILD];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_VALID_ERASE) THEN
    MP_TAC(SPEC_ALL BEAL_CAL_TREE_RUN_BARE_EXACT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC(MESON[]
       `(?lo:real. lo <= w /\ w <= hi) ==> w <= hi`) THEN
      EXISTS_TAC `beal_rate_r g (&6000)` THEN
      MATCH_MP_TAC BEAL_CAL_TREE_RUN_DEPTH THEN EXISTS_TAC `l + 1` THEN
      ASM_SMT_TAC[BEAL_CAL_TREE_RUN_VALID_REBATE];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `c <= d ==> x <= rp + ch - b + c ==> x <= rp + ch - b + d`) THEN
    MATCH_MP_TAC BEAL_CAL_TREE_SELECT_BARE_RATE THEN
    ASM_SIMP_TAC[REAL_POS; REAL_LT_IMP_LE; BEAL_BAND_LEN_POS; beal_cal_state_h;
      BEAL_CAL_TREE_RUN_SNAP_CLAUSES] THEN
    MATCH_MP_TAC BEAL_CAL_TREE_SELECT_MEAN_BOUNDS THEN
    ASM_SMT_TAC[BEAL_RATE_CAST_N; BEAL_CAL_TREE_FRAME_CARD_SLOTS_LE;
      BEAL_CAL_TREE_RUN_VALID_COUNT]]);;

let BEAL_CAL_TREE_RUN_BOTTLENECK = prove
 (`!(s:num->real->bool) b ta (n:num).
        (?x. x IN s 0 /\ b <= x) /\
        (!x. x IN s n ==> x < b + &n * ta)
        ==> ?l. l < n /\
                ?x. x IN s l /\ !y. y IN s (l + 1) ==> y <= x + ta`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `?l. l < n /\
        ?x. x IN (s:num->real->bool) l /\
            !y. y IN s (l + 1) ==> y <= x + ta` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; NOT_FORALL_THM; NOT_IMP;
    TAUT `~(p /\ q) <=> p ==> ~q`; REAL_NOT_LE]) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!l. l <= n ==> ?x. x IN (s:num->real->bool) l /\ b + &l * ta <= x`
  (MP_TAC o SPEC `n:num`) THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID] THEN ASM_MESON_TAC[];
      ASM_SMT_TAC[ADD1]];
    REWRITE_TAC[LE_REFL] THEN ASM_MESON_TAC[REAL_NOT_LE]]);;

let BEAL_CAL_TREE_RUN_EXISTS_SHARP = prove
 (`!k emb s C (D:num) g e fam.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_cal_tree_run k s C D g e fam
        ==> ?(q:num) A st base.
                FINITE A /\ ~(A = {}) /\ beal_cal_state k s q A st /\
                beal_cal_tree_sharp k s q A st C D g e base`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_FAM) THEN
  MP_TAC(ISPECL
   [`beal_cal_tree_run_heights k s C g fam`;
    `--(beal_rate_r g (-- &10000))`; `beal_rate_r g (-- &2000)`;
    `beal_rate_n g 10000`] BEAL_CAL_TREE_RUN_BOTTLENECK) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_CAL_TREE_RUN_HEIGHTS_GAP; FINITE_SING; FINITE_EMPTY; BEAL_CAL_TREE_RUN_ROOT;
        BEAL_CAL_TREE_RUN_VALID_ROOT; BEAL_CAL_TREE_RUN_ROOT_GAP];
      X_GEN_TAC `y:real` THEN REWRITE_TAC[BEAL_CAL_TREE_RUN_HEIGHTS] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `beal_rate_n g 10000`
       (GEN `l:num` (SPEC_ALL BEAL_CAL_TREE_RUN_VALID_GAP_LE))) THEN
      ASM_REWRITE_TAC[BEAL_RATE_CAST_N; GSYM BEAL_RATE_R_ADD] THEN
      ASM_SMT_TAC[BEAL_CAL_TREE_STEP_SUM]];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_CAL_TREE_RUN_HEIGHTS; beal_cal_tree_run_chosen; BEAL_CAL_TREE_RUN_SNAP;
    BEAL_CAL_TREE_RUN_CHOSEN_SHARP]);;

(* ------------------------------------------------------------------------- *)
(* The selection and the calibration.                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_TREE_EVENTUAL_BOUNDS = prove
 (`!k s (D:num). ?g0. !g. beal_rate_le g0 g ==> beal_cal_tree_bounds k s D g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cal_tree_bounds] THEN
  REPEAT(MATCH_MP_TAC BEAL_RATE_EVENTUALLY_AND THEN CONJ_TAC) THEN
  REWRITE_TAC[BEAL_RATE_BIG_R]);;

let BEAL_CAL_TREE_SELECTION = prove
 (`!k emb s C.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_width_api k C /\
        (?g0. !g. beal_rate_le g0 g ==> beal_cal_sweep_upper k g C)
        ==> beal_cal_tree_selection k s C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[beal_cal_tree_selection] THEN
  X_GEN_TAC `D:num` THEN STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`D:num`; `e:real`] o
    MATCH_MP BEAL_WIDTH_API_EVENTUAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `g1:beal_rate`) THEN
  X_CHOOSE_TAC `g2:beal_rate`
   (SPEC_ALL BEAL_CAL_TREE_EVENTUAL_BOUNDS) THEN
  MP_TAC(SPECL [`g0:beal_rate`; `g1:beal_rate`; `g2:beal_rate`] (prove
   (`!a b c. ?m. !g. beal_rate_le m g
                     ==> beal_rate_le a g /\ beal_rate_le b g /\
                         beal_rate_le c g`,
    SUBGOAL_THEN
     `!a b. ?m. !g. beal_rate_le m g
                    ==> beal_rate_le a g /\ beal_rate_le b g`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[BEAL_RATE_LE_TOTAL; BEAL_RATE_LE_TRANS];
      REPEAT GEN_TAC THEN
      FIRST_ASSUM(X_CHOOSE_TAC `m1:beal_rate` o
        SPECL [`a:beal_rate`; `b:beal_rate`]) THEN
      FIRST_X_ASSUM(X_CHOOSE_TAC `m2:beal_rate` o
        SPECL [`m1:beal_rate`; `c:beal_rate`]) THEN
      EXISTS_TAC `m2:beal_rate` THEN ASM_MESON_TAC[]]))) THEN
  ASM_SMT_TAC[BEAL_CAL_TREE_RUN_EXISTS_SHARP; beal_cal_tree_run]);;

(* Combining all five component results via BEAL_CAL_TREE_SELECTION *)
let BEAL_CAL_TREE_CALIBRATE = prove
 (`!k emb s C.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_width_api k C /\
        (?g0. !g. beal_rate_le g0 g ==> beal_cal_sweep_upper k g C) /\
        beal_cal_moves_api k s /\ beal_cal_polar k s C /\ beal_cal_taper k s C
        ==> beal_cal_calibrated k s C`,
  ASM_SMT_TAC[BEAL_CAL_TREE_CALIBRATION_OF_SELECTION; BEAL_CAL_TREE_SELECTION]);;

type_invention_error := false;;
