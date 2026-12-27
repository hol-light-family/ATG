(* ========================================================================= *)
(* Prices along the selection tree: the positivity of the batch size and of  *)
(* the normalization of a run, the growth of the widths of its leaves, the   *)
(* gap of the root; across one width step, the price of the parent against   *)
(* the net price (with reserve, minus the capacity budget) of the widened    *)
(* packets, and the lower bound of the idle move at the snapshot; along an   *)
(* edge, the bands of the labels of a valid node, the prediction of a child  *)
(* against the baseline price and the charge of the move, the price of a     *)
(* child and of its erased node, and the two exact upper bounds for a chosen *)
(* node (with and without the markers of the move).                          *)
(*                                                                           *)
(*   beal_cal_tree_run_basic k C g fam A J x w                               *)
(*       the cost of the node x on the width variant w, without reserve      *)
(*   beal_cal_tree_run_net k C D g fam A J x w                               *)
(*       the same with reserve, minus the capacity budget                    *)
(* The theorems (prefix BEAL_CAL_TREE_RUN_):                                 *)
(*   BEAL_CAL_TREE_RUN_Q_POS, _DENOM_POS, _WIDTH_ADD, _ROOT_GAP              *)
(*       the batch size, the normalization, the widths, the gap of the root  *)
(*   _PRICE_BASIC, _DIV_TRANSFER, _STEP, _DIV_TRANSFER_P, _NET_LE_BASIC,     *)
(*   _NET_LOWER, _IDLE_LOWER                                                 *)
(*       across one width step                                               *)
(*   _VALID_BAND_OF_LABEL, _VALID_BAND_LEN, _SLOPE_B, _PRED_BRIDGE,          *)
(*   _PRICE_SCALE_AUX, _PRICE_CHILD, _PRICE_CHILD_ERASE, _CHILD_COUNT,       *)
(*   _UPPER_EXACT, _BARE_EXACT                                               *)
(*       along an edge                                                       *)
(*                                                                           *)
(* Encoding (see Beal/beal_calibration_tree_definitions.ml: a run is its     *)
(* family fam with beal_cal_tree_run k s C D g e fam; a node on (A,J) is a   *)
(* pair x with beal_cal_tree_node k A J x; the child of x for a move a is    *)
(* on (beal_cal_state_ix s A, ixsum J (beal_cal_tree_gal k)); the erased     *)
(* node is the same node on the label set {}).                               *)
(* - Everything is at the type complex. beal_cal_tree_run_basic and          *)
(*   beal_cal_tree_run_net take, after k, C, (D,) g, fam, the index sets     *)
(*   A, J, the node x and the width indices w:idx->num; the packet           *)
(*   beal_width_family_packet fam w is written out; the sum of three tests   *)
(*   associates to the left; the last argument 0 of beal_packet_taps is      *)
(*   explicit.                                                               *)
(* - The logarithms of D and of D^2 are lib_rlog (&D) and                    *)
(*   lib_rlog (&(D EXP 2)) (as in                                            *)
(*   Beal/beal_calibration_tree_definitions.ml; for a run 1 < D).            *)
(* - Expectations over A are sum A f / &(CARD A); the number of the letters  *)
(*   is &(CARD (beal_cal_letter (beal_spectral_input_m s))); the cardinal of *)
(*   a multiset of slots is nsum (:slot) of the multiplicity function, at    *)
(*   complex nsum (:(complex->complex)#beal_band).                           *)
(* - The erased child is the child read on the label set {}                  *)
(*   (BEAL_CAL_TREE_RUN_PRICE_CHILD_ERASE; the second validity hypothesis    *)
(*   of BEAL_CAL_TREE_RUN_BARE_EXACT).                                       *)
(* - The hypothesis on the rebates in BEAL_CAL_TREE_RUN_BARE_EXACT is for    *)
(*   the labels j of the child and the packets i of the child.               *)
(* - BEAL_CAL_TREE_RUN_PRICE_SCALE_AUX has FINITE A only (no run: it holds   *)
(*   for every family, also when the normalization is 0) and is generic in   *)
(*   the field type.                                                         *)
(* - BEAL_CAL_TREE_RUN_PRICE_BASIC: the price of a node is                   *)
(*   beal_cal_tree_run_basic at its own width indices.                       *)
(* - The common hypotheses of the statements: beal_spectral_field k /\       *)
(*   beal_spectral_input k emb s, beal_cal_tree_run k s C D g e fam,         *)
(*   FINITE A, ~(A = {}), FINITE J, beal_cal_tree_node k A J x,              *)
(*   beal_cal_tree_move k s D a,                                             *)
(*   galois_extension (subfield_generated k {},k) I.                         *)
(* Inputs: Beal/beal_calibration_tree_definitions.ml,                        *)
(* Beal/beal_packet_laws.ml (BEAL_PACKET_MARKERS_ZERO,                       *)
(* BEAL_PACKET_MARKERS_ADD).                                                 *)
(* Lemmas of the proofs (prefix BEAL_CAL_TREE_PRICE_): _AVG_SUB, _LOG_SQ,    *)
(* _STEP_ARITH, _DENOM_AVG, _STEP_TWO (two width steps), _SUM_LOWER,         *)
(* _SUM_NET, _OLD_SLOTS, _LETTER_FINITE, _RES_COST, _SLOPE_ARITH,            *)
(* _MARKERS_SPLIT (the markers of old slots plus, if marked, new slots),     *)
(* _SLOTS_ERASE, _TEST_ZERO_ADD, _CARD_ADD, _SUM_IXPROD_ADD, _COUNT_TENSOR   *)
(* (the number of slots of a tensor frame), _COUNT_ARITH, _BARE_ARITH; and   *)
(* the OCaml function beal_cal_tree_price_cx (terms about nodes and          *)
(* families at the field type complex).                                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_tree_definitions.ml";;
needs "Beal/beal_packet_laws.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The batch size, the normalization, the widths, the gap of the root.       *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_TREE_RUN_Q_POS = prove
 (`!k s C (D:num) g e fam.
        beal_cal_tree_run k s C D g e fam ==> 0 < beal_width_family_q fam`,
  ASM_SMT_TAC[BEAL_CAL_TREE_RUN_GOOD; BEAL_WIDTH_FAMILY_GOOD_Q_LO; BEAL_RATE_N_POS]);;

let BEAL_CAL_TREE_RUN_DENOM_POS = prove
 (`!k s C (D:num) g e fam A.
        beal_cal_tree_run k s C D g e fam /\ FINITE A /\ ~(A = {})
        ==> &0 < beal_cal_tree_run_denom fam A`,
  ASM_SMT_TAC[beal_cal_tree_run_denom; REAL_LT_MUL; BEAL_ANGLE_OMEGA_POS;
    BEAL_CAL_TREE_RUN_Q_POS; CARD_EQ_0]);;

let BEAL_CAL_TREE_RUN_WIDTH_ADD = prove
 (`!k s C (D:num) g e fam (n:num) (i:num).
        beal_cal_tree_run k s C D g e fam
        ==> beal_packet_leaf_width k (beal_width_family_q fam)
              (beal_width_family_leaf fam (n + i)) =
            beal_packet_leaf_width k (beal_width_family_q fam)
              (beal_width_family_leaf fam n) +
            &i * lib_rlog (&D)`,
  ASM_SMT_TAC[BEAL_CAL_TREE_RUN_GOOD; BEAL_WIDTH_FAMILY_GOOD_WIDTH_EQ]);;

(* BEAL_CAL_TREE_FRAME_SLOTS_ERASE as an equation of functions *)
let BEAL_CAL_TREE_PRICE_SLOTS_ERASE = prove
 (`!y:beal_cal_tree_frame. beal_cal_tree_frame_slots {} y = (\a z. 0)`,
  REWRITE_TAC[FUN_EQ_THM; BEAL_CAL_TREE_FRAME_SLOTS_ERASE]);;

let BEAL_CAL_TREE_RUN_ROOT_GAP = prove
 (`!k emb s C (D:num) g e fam.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_tree_run k s C D g e fam
        ==> --(beal_rate_r g (-- &10000)) <=
            beal_cal_tree_run_gap k C g fam {ixunit} {}
              (beal_cal_tree_run_root k g fam)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  ASM_SIMP_TAC[beal_cal_tree_run_gap; BEAL_CAL_TREE_RUN_PRICE; BEAL_CAL_TREE_RUN_ROOT_CLAUSES;
    BEAL_CAL_TREE_PRICE_SLOTS_ERASE; BEAL_CAL_TREE_FRAME_PRED_ROOT; BEAL_PACKET_MARKERS_ZERO;
    FINITE_SING; CARD_SING; REAL_MUL_RID; beal_wp_test_add; beal_wp_test_zero; ADD_CLAUSES;
    ETA_AX; BEAL_CAL_TREE_FRAME_ROOT_CLAUSES] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_WIDTH_FAMILY_GOOD_LAUNCH o
              MATCH_MP BEAL_CAL_TREE_RUN_GOOD) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`beal_rate_n g 500000`; `beal_rate_r g (&11000)`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_RATE_N_MONOTONE; BEAL_RATE_R_POS; BEAL_RATE_R_MONOTONE];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `H * &2 * dg * W - R <= Y ==> --R <= Y - H * (dg * (&2 * W))`) THEN
  ASM_SMT_TAC[REAL_LT_MUL; REAL_LE_RDIV_EQ; BEAL_ANGLE_OMEGA_POS;
    BEAL_CAL_TREE_RUN_Q_POS]);;

(* ------------------------------------------------------------------------- *)
(* Across one width step: the cost on width variants, with or without        *)
(* reserve, minus the capacity budget in the former case.                    *)
(* ------------------------------------------------------------------------- *)

(* The cost on the width variant w, without reserve *)
let beal_cal_tree_run_basic = new_definition
 `beal_cal_tree_run_basic
     (k:complex ring)
     (C:beal_env->((complex)beal_wp_cmd#real->num)->real)
     (g:beal_rate) fam (A:idx->bool) (J:idx->bool) x (w:idx->num) =
    C (beal_packet_env A (beal_width_family_packet fam w))
      (beal_wp_test_add
         (beal_packet_markers k (beal_width_family_q fam) A
            (beal_width_family_packet fam w)
            (beal_cal_tree_frame_slots J (beal_cal_tree_node_f x))
            (beal_rate_r g (&200000)))
         (beal_packet_taps k (beal_width_family_q fam) A
            (beal_width_family_packet fam w)
            (beal_cal_tree_frame_mat (beal_cal_tree_node_f x))
            (beal_cal_tree_frame_h (beal_cal_tree_node_f x)) 0)) /
    beal_cal_tree_run_denom fam A`;;

(* The cost on the width variant w with reserve, minus the capacity budget *)
let beal_cal_tree_run_net = new_definition
 `beal_cal_tree_run_net
     (k:complex ring)
     (C:beal_env->((complex)beal_wp_cmd#real->num)->real)
     (D:num) (g:beal_rate) fam (A:idx->bool) (J:idx->bool) x (w:idx->num) =
    C (beal_packet_env A (beal_width_family_packet fam w))
      (beal_wp_test_add
         (beal_wp_test_add
            (beal_packet_markers k (beal_width_family_q fam) A
               (beal_width_family_packet fam w)
               (beal_cal_tree_frame_slots J (beal_cal_tree_node_f x))
               (beal_rate_r g (&200000)))
            (beal_packet_taps k (beal_width_family_q fam) A
               (beal_width_family_packet fam w)
               (beal_cal_tree_frame_mat (beal_cal_tree_node_f x))
               (beal_cal_tree_frame_h (beal_cal_tree_node_f x)) 0))
         (beal_packet_taps k (beal_width_family_q fam) A
            (beal_width_family_packet fam w)
            (beal_cal_tree_frame_mat (beal_cal_tree_node_f x))
            (\a:idx. beal_rate_r g (&500000)) (D EXP 2))) /
    beal_cal_tree_run_denom fam A -
    sum A (\a. (beal_rate_r g (&500000) -
                beal_cal_tree_frame_h (beal_cal_tree_node_f x) a) *
               (&(extension_degree (subfield_generated k {},k) I) *
                lib_rlog (&(D EXP 2)))) /
    &(CARD A)`;;

(* The price of a node is beal_cal_tree_run_basic at its own width indices   *)
let BEAL_CAL_TREE_RUN_PRICE_BASIC = prove
 (`!k C g fam A J x.
        beal_cal_tree_run_basic k C g fam A J x (beal_cal_tree_node_ix x) =
        beal_cal_tree_run_price k C g fam A J x`,
  REWRITE_TAC[beal_cal_tree_run_basic; BEAL_CAL_TREE_RUN_PRICE;
              beal_cal_tree_run_denom]);;

let BEAL_CAL_TREE_RUN_DIV_TRANSFER = prove
 (`!a b c d. &0 < d /\ a + d * c <= b ==> a / d + c <= b / d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a / d + c = (a + d * c) / d` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ]]);;

(* Terms about nodes and frames at the field type complex *)
let beal_cal_tree_price_cx = inst [`:complex`,`:K`];;

(* The expectation of an affine function of the depths *)
let BEAL_CAL_TREE_PRICE_AVG_SUB = prove
 (`!A (h:idx->real) R c.
        FINITE A /\ ~(A = {})
        ==> sum A (\a. (R - h a) * c) / &(CARD A) =
            (R - sum A (\a. h a) / &(CARD A)) * c`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SUM_RMUL; SUM_SUB; SUM_CONST; ETA_AX] THEN
  SUBGOAL_THEN `~(&(CARD(A:idx->bool)) = &0)` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_EQ; CARD_EQ_0]; CONV_TAC REAL_FIELD]);;

(* The logarithm of the square of the width step *)
let BEAL_CAL_TREE_PRICE_LOG_SQ = prove
 (`!D:num. lib_rlog (&(D EXP 2)) = &2 * lib_rlog (&D)`,
  REWRITE_TAC[GSYM REAL_OF_NUM_POW; LIB_RLOG_POW]);;

(* The arithmetic of BEAL_CAL_TREE_RUN_STEP *)
let BEAL_CAL_TREE_PRICE_STEP_ARITH = prove
 (`!a b d Eh dg L R r.
        &0 < d /\ a + d * (R * &2 * dg * L - r) <= b
        ==> a / d + (Eh * dg * (&2 * L) - r) <=
            b / d - (R - Eh) * (dg * (&2 * L))`,
  ASM_SMT_TAC[BEAL_CAL_TREE_RUN_DIV_TRANSFER]);;

let BEAL_CAL_TREE_RUN_STEP = prove
 (`!k emb s C (D:num) g e fam A J x (w:idx->num).
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_tree_run k s C D g e fam /\
        FINITE A /\ ~(A = {}) /\ FINITE J /\ beal_cal_tree_node k A J x /\
        beal_cal_tree_frame_sound k A J (beal_cal_tree_node_f x) /\
        (!i. i IN A
             ==> beal_cal_tree_frame_h (beal_cal_tree_node_f x) i <=
                 beal_rate_r g (&500000))
        ==> beal_cal_tree_run_basic k C g fam A J x w +
            (sum A (\i. beal_cal_tree_frame_h (beal_cal_tree_node_f x) i) /
             &(CARD A) *
             &(extension_degree (subfield_generated k {},k) I) *
             (&2 * lib_rlog (&D)) -
             beal_rate_r g (-- &10000)) <=
            beal_cal_tree_run_net k C D g fam A J x (\i. w i + 1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_FAM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_NODE_F) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_WIDTH_FAMILY_GOOD_STEP o
              MATCH_MP BEAL_CAL_TREE_RUN_GOOD) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`A:idx->bool`; `w:idx->num`;
    beal_cal_tree_price_cx
     `beal_cal_tree_frame_mat (beal_cal_tree_node_f (x:beal_cal_tree_node))`;
    beal_cal_tree_price_cx
     `beal_cal_tree_frame_slots J (beal_cal_tree_node_f (x:beal_cal_tree_node))`;
    `beal_rate_r g (&200000)`;
    beal_cal_tree_price_cx
     `beal_cal_tree_frame_h (beal_cal_tree_node_f (x:beal_cal_tree_node))`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_TREE_FRAME_MAT_INTEGER; BEAL_CAL_TREE_FRAME_SOUND_UNIT;
     BEAL_CAL_TREE_FRAME_SLOTS; BEAL_RATE_R_MONOTONE];
    DISCH_TAC] THEN
  ASM_SIMP_TAC[beal_cal_tree_run_basic; beal_cal_tree_run_net; BEAL_CAL_TREE_PRICE_AVG_SUB;
    BEAL_CAL_TREE_PRICE_LOG_SQ] THEN
  ASM_SMT_TAC[BEAL_CAL_TREE_PRICE_STEP_ARITH; BEAL_CAL_TREE_RUN_DENOM_POS;
    beal_cal_tree_run_denom]);;

let BEAL_CAL_TREE_RUN_DIV_TRANSFER_P = prove
 (`!a b c d. &0 < d /\ a <= b + d * c ==> a / d - c <= b / d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a / d - c = (a - d * c) / d` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN ASM_REAL_ARITH_TAC]);;

(* The normalization times an expectation *)
let BEAL_CAL_TREE_PRICE_DENOM_AVG = prove
 (`!om q A S. FINITE A /\ ~(A = {})
              ==> (om * q * &(CARD(A:idx->bool))) * S / &(CARD A) = om * q * S`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(&(CARD(A:idx->bool)) = &0)` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_EQ; CARD_EQ_0]; CONV_TAC REAL_FIELD]);;

let BEAL_CAL_TREE_RUN_NET_LE_BASIC = prove
 (`!k emb s C (D:num) g e fam A J x (w:idx->num).
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_tree_run k s C D g e fam /\
        FINITE A /\ ~(A = {}) /\ FINITE J /\ beal_cal_tree_node k A J x /\
        (!i. i IN A
             ==> beal_cal_tree_frame_h (beal_cal_tree_node_f x) i <=
                 beal_rate_r g (&500000))
        ==> beal_cal_tree_run_net k C D g fam A J x w <=
            beal_cal_tree_run_basic k C g fam A J x w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_FAM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_NODE_F) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_ONE) THEN
  SUBGOAL_THEN `~(D EXP 2 = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_WIDTH_API_RESERVE o
              MATCH_MP BEAL_CAL_TREE_RUN_WIDTH) THEN
  DISCH_THEN(MP_TAC o SPECL
   [beal_cal_tree_price_cx `beal_width_family_q (fam:beal_width_family)`;
    `A:idx->bool`;
    beal_cal_tree_price_cx
     `beal_width_family_packet (fam:beal_width_family) w`;
    beal_cal_tree_price_cx
     `beal_packet_markers (k:K ring) (beal_width_family_q fam) A
        (beal_width_family_packet fam w)
        (beal_cal_tree_frame_slots J (beal_cal_tree_node_f x))
        (beal_rate_r g (&200000))`;
    beal_cal_tree_price_cx
     `beal_cal_tree_frame_mat (beal_cal_tree_node_f (x:beal_cal_tree_node))`;
    beal_cal_tree_price_cx
     `beal_cal_tree_frame_h (beal_cal_tree_node_f (x:beal_cal_tree_node))`;
    `beal_rate_r g (&500000)`; `D EXP 2`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_WIDTH_FAMILY_PACKET; BEAL_PACKET_MARKERS] THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP BEAL_CAL_TREE_FRAME_MAT_INTEGER);
    REWRITE_TAC[BEAL_WIDTH_FAMILY_PACKET_ANGLE] THEN DISCH_TAC] THEN
  REWRITE_TAC[beal_cal_tree_run_basic; beal_cal_tree_run_net] THEN
  MATCH_MP_TAC BEAL_CAL_TREE_RUN_DIV_TRANSFER_P THEN ASM_SIMP_TAC[BEAL_CAL_TREE_RUN_DENOM_POS;
    beal_cal_tree_run_denom; BEAL_CAL_TREE_PRICE_DENOM_AVG; LIB_RLOG_NUM]);;

(* Two width steps (the case of an X letter in BEAL_CAL_TREE_RUN_NET_LOWER) *)
let BEAL_CAL_TREE_PRICE_STEP_TWO = prove
 (`!k emb s C (D:num) g e fam A J x (w:idx->num).
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_tree_run k s C D g e fam /\
        FINITE A /\ ~(A = {}) /\ FINITE J /\ beal_cal_tree_node k A J x /\
        beal_cal_tree_frame_sound k A J (beal_cal_tree_node_f x) /\
        (!i. i IN A
             ==> beal_cal_tree_frame_h (beal_cal_tree_node_f x) i <=
                 beal_rate_r g (&500000))
        ==> beal_cal_tree_run_basic k C g fam A J x w +
            (sum A (\i. beal_cal_tree_frame_h (beal_cal_tree_node_f x) i) /
             &(CARD A) *
             &(extension_degree (subfield_generated k {},k) I) *
             (&2 * (&2 * lib_rlog (&D))) -
             &2 * beal_rate_r g (-- &10000)) <=
            beal_cal_tree_run_net k C D g fam A J x (\a. w a + 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_TREE_RUN_STEP) THEN
  MP_TAC(INST [`\i:idx. (w:idx->num) i + 1`,`w:idx->num`]
    (SPEC_ALL BEAL_CAL_TREE_RUN_NET_LE_BASIC)) THEN
  MP_TAC(INST [`\i:idx. (w:idx->num) i + 1`,`w:idx->num`]
    (SPEC_ALL BEAL_CAL_TREE_RUN_STEP)) THEN
  ASM_SMT_TAC[FUN_EQ_THM]);;

let BEAL_CAL_TREE_RUN_NET_LOWER = prove
 (`!k emb s C (D:num) g e fam A J x i.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_tree_run k s C D g e fam /\
        FINITE A /\ ~(A = {}) /\ FINITE J /\ beal_cal_tree_node k A J x /\
        beal_cal_tree_frame_sound k A J (beal_cal_tree_node_f x) /\
        (!a. a IN A
             ==> beal_cal_tree_frame_h (beal_cal_tree_node_f x) a <=
                 beal_rate_r g (&500000)) /\
        i IN beal_cal_letter (beal_spectral_input_m s)
        ==> beal_cal_tree_run_price k C g fam A J x +
            (sum A (\a. beal_cal_tree_frame_h (beal_cal_tree_node_f x) a) /
             &(CARD A) *
             &(extension_degree (subfield_generated k {},k) I) *
             beal_cal_tree_shift D i -
             &2 * beal_rate_r g (-- &10000)) <=
            beal_cal_tree_run_net k C D g fam A J x
              (\a. beal_cal_tree_node_ix x a + beal_cal_tree_inc i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM BEAL_CAL_TREE_RUN_PRICE_BASIC] THEN
  UNDISCH_TAC `i IN beal_cal_letter (beal_spectral_input_m s)` THEN
  REWRITE_TAC[beal_cal_letter; TR_BASIC_IN_IXSUM] THEN
  DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `c:idx`
    (SUBST1_TAC o CONJUNCT2))) THEN
  REWRITE_TAC[beal_cal_tree_shift; BEAL_CAL_TREE_INC; REAL_MUL_LID] THENL
   [ASM_SMT_TAC[BEAL_CAL_TREE_PRICE_STEP_TWO];
    ASM_SMT_TAC[BEAL_RATE_R_POS; BEAL_CAL_TREE_RUN_STEP]]);;

(* A sum of lower bounds with a common price and a common slack *)
let BEAL_CAL_TREE_PRICE_SUM_LOWER = prove
 (`!L (N:idx->real) p E dg (sh:idx->real) r.
        FINITE L /\ (!i. i IN L ==> p + (E * dg * sh i - r) <= N i)
        ==> (&(CARD L) * p + E * dg * sum L (\i. sh i)) - &(CARD L) * r <=
            sum L (\i. N i)`,
  ASM_SMT_TAC[SUM_LE; SUM_ADD; SUM_SUB; SUM_CONST; SUM_LMUL]);;

(* A sum of normalized costs minus a common budget *)
let BEAL_CAL_TREE_PRICE_SUM_NET = prove
 (`!L (c:idx->real) d z.
        FINITE L
        ==> sum L (\i. c i / d - z) = sum L (\i. c i) / d - &(CARD L) * z`,
  SIMP_TAC[SUM_SUB; SUM_CONST; real_div; SUM_RMUL; ETA_AX]);;

(* beal_cal_state_old_slots unfolded as a function *)
let BEAL_CAL_TREE_PRICE_OLD_SLOTS = prove
 (`!st. beal_cal_state_old_slots st = (\j. beal_cal_state_old st (ixfst j))`,
  REWRITE_TAC[FUN_EQ_THM; beal_cal_state_old_slots]);;

(* The letters are a finite set (without the cardinal) *)
let BEAL_CAL_TREE_PRICE_LETTER_FINITE = prove
 (`!m:num. FINITE (beal_cal_letter m)`,
  REWRITE_TAC[BEAL_CAL_LETTER_FINITE]);;

(* The capacity budget of the idle move at a snapshot *)
let BEAL_CAL_TREE_PRICE_RES_COST = prove
 (`!A L (h:idx->real) R c.
        FINITE L
        ==> sum A (\x. sum L (\i:idx. (R - (h x + &0)) * c)) / &(CARD A) =
            &(CARD L) * sum A (\a. (R - h a) * c) / &(CARD A)`,
  SIMP_TAC[SUM_CONST; REAL_ADD_RID] THEN REWRITE_TAC[SUM_LMUL] THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC]);;

let BEAL_CAL_TREE_RUN_IDLE_LOWER = prove
 (`!k emb s C (D:num) g e fam A J (l:num) x.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_tree_run k s C D g e fam /\
        FINITE A /\ ~(A = {}) /\ FINITE J /\ beal_cal_tree_node k A J x /\
        beal_cal_tree_frame_sound k A J (beal_cal_tree_node_f x) /\
        (!i. i IN A
             ==> beal_cal_tree_frame_h (beal_cal_tree_node_f x) i <=
                 beal_rate_r g (&500000))
        ==> beal_cal_tree_run_ref_price k s C D g fam A J x -
            &(CARD (beal_cal_letter (beal_spectral_input_m s))) *
            (&2 * beal_rate_r g (-- &10000)) <=
            beal_cal_state_res_net k s (beal_width_family_q fam) A
              (beal_cal_tree_run_snap g fam J l x) C (beal_cal_act_idle k)
              (D EXP 2) (beal_rate_r g (&500000))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_FAM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_NODE_F) THEN
  TRANS_TAC REAL_LE_TRANS `sum (beal_cal_letter (beal_spectral_input_m s)) (\i.
    beal_cal_tree_run_net k C D g fam A J x (\a. beal_cal_tree_node_ix x a + beal_cal_tree_inc
    i))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[beal_cal_tree_run_ref_price] THEN
    ASM_SIMP_TAC[BEAL_CAL_TREE_PRICE_SUM_LOWER; BEAL_CAL_LETTER_FINITE;
      BEAL_CAL_TREE_RUN_NET_LOWER];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN
  REWRITE_TAC[beal_cal_state_res_net; beal_cal_state_cost;
              beal_cal_tree_run_net] THEN
  SIMP_TAC[BEAL_CAL_TREE_PRICE_SUM_NET; BEAL_CAL_TREE_PRICE_LETTER_FINITE] THEN
  BINOP_TAC THENL
   [BINOP_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[beal_cal_tree_run_denom; beal_cal_state_denom;
                  BEAL_CAL_TREE_RUN_SNAP_CLAUSES;
                  BEAL_WIDTH_FAMILY_PACKET_ANGLE]];
    SIMP_TAC[beal_cal_state_res_cost; BEAL_CAL_TREE_RUN_SNAP_CLAUSES;
      BEAL_CAL_ACT_IDLE_CLAUSES; BEAL_CAL_TREE_PRICE_RES_COST;
      BEAL_CAL_TREE_PRICE_LETTER_FINITE]] THEN
  CONV_TAC SYM_CONV THEN
  REWRITE_TAC[beal_cal_state_old_marks; beal_cal_state_taps;
              beal_cal_state_reserve; BEAL_CAL_TREE_RUN_SNAP_CLAUSES;
              BEAL_CAL_ACT_IDLE_CLAUSES; beal_cal_mat_kron; REAL_ADD_RID;
              beal_cal_state_ix; BEAL_CAL_TREE_PRICE_OLD_SLOTS] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_WIDTH_API_SLICE_RESERVE o
              MATCH_MP BEAL_CAL_TREE_RUN_WIDTH) THEN
  DISCH_THEN(MP_TAC o SPECL
   [beal_cal_tree_price_cx `beal_width_family_q (fam:beal_width_family)`;
    `A:idx->bool`; `beal_cal_letter (beal_spectral_input_m s)`;
    beal_cal_tree_price_cx
     `beal_width_family_packet (fam:beal_width_family)
        (\i. beal_cal_tree_node_ix (x:beal_cal_tree_node) (ixfst i) +
             beal_cal_tree_inc (ixsnd i))`;
    beal_cal_tree_price_cx
     `beal_cal_tree_frame_slots J (beal_cal_tree_node_f (x:beal_cal_tree_node))`;
    `beal_rate_r g (&200000)`;
    beal_cal_tree_price_cx
     `beal_cal_tree_frame_mat (beal_cal_tree_node_f (x:beal_cal_tree_node))`;
    beal_cal_tree_price_cx
     `beal_cal_tree_frame_h (beal_cal_tree_node_f (x:beal_cal_tree_node))`;
    `beal_rate_r g (&500000)`; `D EXP 2`]) THEN
  ASM_SIMP_TAC[BEAL_WIDTH_FAMILY_PACKET; BEAL_CAL_TREE_PRICE_LETTER_FINITE;
    BEAL_CAL_TREE_FRAME_SLOTS; BEAL_CAL_TREE_FRAME_MAT_INTEGER;
    BEAL_WIDTH_FAMILY_PACKET_SLICE; TR_BASIC_IXPAIR]);;

(* ------------------------------------------------------------------------- *)
(* Prediction along an edge.                                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_TREE_RUN_VALID_BAND_OF_LABEL = prove
 (`!k s g fam A J (l:num) x j.
        beal_cal_tree_run_valid k s g fam A J l x /\ j IN J
        ==> ?t:num. t < l /\
                    beal_packet_slot_band
                      (beal_cal_rebate_slot
                         (beal_cal_tree_frame_reb (beal_cal_tree_node_f x) j)) =
                    beal_cal_tree_band s g t`,
  ASM_SMT_TAC[BEAL_CAL_TREE_RUN_VALID_TAGS]);;

let BEAL_CAL_TREE_RUN_VALID_BAND_LEN = prove
 (`!k s g fam A J (l:num) x j.
        beal_cal_tree_run_valid k s g fam A J l x /\ j IN J
        ==> beal_band_len
              (beal_packet_slot_band
                 (beal_cal_rebate_slot
                    (beal_cal_tree_frame_reb (beal_cal_tree_node_f x) j))) =
            beal_band_len (beal_spectral_input_band s)`,
  ASM_SMT_TAC[BEAL_CAL_TREE_RUN_VALID_BAND_OF_LABEL; BEAL_CAL_TREE_BAND_LEN]);;

(* The arithmetic of BEAL_CAL_TREE_RUN_SLOPE_B *)
let BEAL_CAL_TREE_PRICE_SLOPE_ARITH = prove
 (`!dg SW n B hh L.
        ~(n = &0)
        ==> dg * (&2 * SW) / n - &2 * B * hh / n =
            &2 * dg * (SW + n * &2 * L) / n - &2 * B * hh / n -
            dg * &4 * L`,
  CONV_TAC REAL_FIELD);;

let BEAL_CAL_TREE_RUN_SLOPE_B = prove
 (`!k emb s C (D:num) g e fam A J (l:num) x.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_tree_run k s C D g e fam /\
        FINITE A /\ ~(A = {}) /\ FINITE J /\ beal_cal_tree_node k A J x /\
        beal_cal_tree_run_valid k s g fam A J l x
        ==> sum A (\i. beal_cal_tree_frame_slope k J
                         (beal_cal_tree_node_f x) i) / &(CARD A) =
            beal_cal_state_b k s (beal_width_family_q fam) A
              (beal_cal_tree_run_snap g fam J l x) -
            &(extension_degree (subfield_generated k {},k) I) *
            (&4 * lib_rlog (&D))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_NODE_F) THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `A:idx->bool`; `J:idx->bool`;
    beal_cal_tree_price_cx `beal_cal_tree_node_f (x:beal_cal_tree_node)`;
    `beal_band_len (beal_spectral_input_band s)`]
   BEAL_CAL_TREE_FRAME_MEAN_SLOPE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_TREE_RUN_VALID_SOUND; BEAL_CAL_TREE_RUN_VALID_BAND_LEN];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  REWRITE_TAC[beal_cal_state_b; beal_cal_state_width; beal_cal_state_h;
              BEAL_CAL_TREE_RUN_SNAP_CLAUSES; BEAL_WIDTH_FAMILY_PACKET_LEAF;
              TR_BASIC_IXPAIR; BEAL_CAL_TREE_INC] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP BEAL_CAL_TREE_RUN_WIDTH_ADD th]) THEN
  SUBGOAL_THEN
   (beal_cal_tree_price_cx
    `sum A (\i. beal_cal_tree_frame_scale
                  (beal_cal_tree_node_f (x:beal_cal_tree_node)) i) =
     sum A (\i. &2 * beal_packet_leaf_width (k:K ring)
                       (beal_width_family_q fam)
                       (beal_width_family_leaf fam
                          (beal_cal_tree_node_ix x i)))`)
  SUBST1_TAC THENL
   [ASM_SMT_TAC[SUM_EQ; BEAL_CAL_TREE_RUN_VALID_SCALE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_ADD; SUM_CONST] THEN ASM_SMT_TAC[SUM_LMUL; BEAL_CAL_TREE_PRICE_SLOPE_ARITH;
    CARD_EQ_0]);;

let BEAL_CAL_TREE_RUN_PRED_BRIDGE = prove
 (`!k emb s C (D:num) g e fam A J (l:num) x a.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_cal_tree_run k s C D g e fam /\
        FINITE A /\ ~(A = {}) /\ FINITE J /\ beal_cal_tree_node k A J x /\
        beal_cal_tree_move k s D a /\
        beal_cal_tree_run_valid k s g fam A J l x
        ==> &(CARD (beal_cal_letter (beal_spectral_input_m s))) *
            (beal_cal_tree_frame_pred k (beal_cal_state_ix s A)
               (ixsum J (beal_cal_tree_gal k))
               (beal_cal_tree_node_f
                  (beal_cal_tree_run_child k s D g A l x a))
               (beal_rate_r g (&200000)) +
             beal_cal_tree_run_gap k C g fam A J x) =
            beal_cal_tree_run_ref_price k s C D g fam A J x +
            beal_cal_tree_move_charge k s (beal_width_family_q fam) A
              (beal_cal_tree_run_snap g fam J l x) a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `A:idx->bool`;
    `beal_cal_letter (beal_spectral_input_m s)`; `J:idx->bool`;
    `beal_cal_tree_gal (k:complex ring)`;
    beal_cal_tree_price_cx `beal_cal_tree_node_f (x:beal_cal_tree_node)`;
    `beal_cal_tree_move_frame k s D a (beal_cal_tree_band s g l)`;
    `beal_rate_r g (&200000)`] BEAL_CAL_TREE_FRAME_PRED_TENSOR) THEN
  ASM_SIMP_TAC[BEAL_CAL_TREE_PRICE_LETTER_FINITE; BEAL_CAL_TREE_GAL_FINITE;
    BEAL_CAL_TREE_MOVE_SUM_ROW; BEAL_CAL_TREE_MOVE_SUM_SLOPE; BEAL_CAL_TREE_RUN_SLOPE_B;
    BEAL_CAL_TREE_MOVE_FRAME_CLAUSES; beal_cal_tree_run_gap; beal_cal_tree_run_ref_price;
    beal_cal_tree_move_charge; BEAL_CAL_TREE_RUN_CHILD_CLAUSES; beal_cal_state_ix;
    BEAL_CAL_TREE_RUN_SNAP_CLAUSES; BEAL_CAL_TREE_BAND_LEN; ETA_AX; real_div] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN CONV_TAC REAL_RING);;

let BEAL_CAL_TREE_RUN_PRICE_SCALE_AUX = prove
 (`!s (fam:beal_width_family) A z.
        FINITE A
        ==> z / beal_cal_tree_run_denom fam A =
            &(CARD (beal_cal_letter (beal_spectral_input_m s))) *
            (z / beal_cal_tree_run_denom fam (beal_cal_state_ix s A))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_cal_tree_run_denom; BEAL_CAL_STATE_IX_FINITE;
    BEAL_CAL_LETTER_FINITE; GSYM REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN `~(&(2 * beal_spectral_input_m s + 8) = &0)` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`&(2 * beal_spectral_input_m s + 8)`,`c:real`) THEN
  GEN_TAC THEN REWRITE_TAC[real_div; REAL_INV_MUL] THEN
  CONV_TAC REAL_FIELD);;

(* The markers of a family of slots that is old slots plus, if marked, new  *)
(* slots on the index set                                                   *)
let BEAL_CAL_TREE_PRICE_MARKERS_SPLIT = prove
 (`!(k:K ring) q IX P ss old nw mk top.
        FINITE IX /\
        (!i. i IN IX ==> beal_wp_multiset (old i) /\ beal_wp_multiset (nw i)) /\
        (!i. i IN IX
             ==> ss i = (\z. old i z + (if mk then nw i z else 0)))
        ==> beal_packet_markers k q IX P ss top =
            (if mk
             then beal_wp_test_add (beal_packet_markers k q IX P old top)
                                   (beal_packet_markers k q IX P nw top)
             else beal_packet_markers k q IX P old top)`,
  ASM_SMT_TAC[EQ_TRANS; BEAL_PACKET_EQ_MARKERS; BEAL_PACKET_EQ_REFL;
    BEAL_PACKET_MARKERS_ADD]);;

let BEAL_CAL_TREE_RUN_PRICE_CHILD = prove
 (`!k emb s C (D:num) g e fam A J (l:num) x a.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_tree_run k s C D g e fam /\
        FINITE A /\ FINITE J /\ beal_cal_tree_node k A J x /\
        beal_cal_tree_move k s D a
        ==> beal_cal_state_cost s (beal_width_family_q fam) A
              (beal_cal_tree_run_snap g fam J l x) C
              (beal_cal_tree_move_test k s (beal_width_family_q fam) A
                 (beal_cal_tree_run_snap g fam J l x) a) =
            &(CARD (beal_cal_letter (beal_spectral_input_m s))) *
            beal_cal_tree_run_price k C g fam (beal_cal_state_ix s A)
              (ixsum J (beal_cal_tree_gal k))
              (beal_cal_tree_run_child k s D g A l x a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_FAM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_NODE_F) THEN
  REWRITE_TAC[beal_cal_tree_run_price; beal_cal_state_cost;
    GSYM(MATCH_MP BEAL_CAL_TREE_RUN_PRICE_SCALE_AUX (ASSUME `FINITE(A:idx->bool)`))] THEN
  BINOP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[beal_cal_state_denom; beal_cal_tree_run_denom;
                BEAL_CAL_TREE_RUN_SNAP_CLAUSES;
                BEAL_WIDTH_FAMILY_PACKET_ANGLE]] THEN
  BINOP_TAC THENL
   [REWRITE_TAC[BEAL_CAL_TREE_RUN_SNAP_CLAUSES;
                BEAL_CAL_TREE_RUN_DATA_CLAUSES;
                BEAL_CAL_TREE_RUN_CHILD_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[beal_cal_tree_move_test; beal_cal_sweep_data_test;
              BEAL_CAL_TREE_RUN_DATA_CLAUSES] THEN
  BINOP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[beal_cal_state_taps; BEAL_CAL_TREE_RUN_SNAP_CLAUSES;
                BEAL_CAL_TREE_RUN_CHILD_CLAUSES;
                BEAL_CAL_TREE_FRAME_TENSOR_CLAUSES;
                BEAL_CAL_TREE_MOVE_FRAME_CLAUSES]] THEN
  CONV_TAC SYM_CONV THEN
  REWRITE_TAC[beal_cal_state_marks; beal_cal_state_old_marks;
              beal_cal_state_new_marks; BEAL_CAL_TREE_RUN_SNAP_CLAUSES;
              BEAL_CAL_TREE_RUN_CHILD_CLAUSES] THEN
  MATCH_MP_TAC BEAL_CAL_TREE_PRICE_MARKERS_SPLIT THEN
  ASM_SIMP_TAC[BEAL_CAL_STATE_IX_FINITE] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PACKET_SLOTS_MULTISET; BEAL_CAL_STATE_OLD_SLOTS; BEAL_CAL_TREE_RUN_SNAP;
      BEAL_CAL_STATE_NEW_SLOTS];
    REWRITE_TAC[beal_cal_state_ix] THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
    ASM_SMT_TAC[BEAL_CAL_TREE_FRAME_SLOTS_TENSOR; BEAL_CAL_TREE_GAL_FINITE;
      BEAL_CAL_TREE_MOVE_SLOTS; beal_cal_state_old_slots; beal_cal_state_new_slots;
      BEAL_CAL_TREE_RUN_SNAP_CLAUSES; BEAL_CAL_TREE_RUN_SNAP_BAND]]);;

(* The zero test is a left unit of the sum of tests *)
let BEAL_CAL_TREE_PRICE_TEST_ZERO_ADD = prove
 (`!t:beal_wp_test. beal_wp_test_add beal_wp_test_zero t = t`,
  REWRITE_TAC[beal_wp_test_add; beal_wp_test_zero; ADD_CLAUSES; ETA_AX]);;

(* The price of the erased child: the erased child is the child on the       *)
(* label set {}                                                              *)
let BEAL_CAL_TREE_RUN_PRICE_CHILD_ERASE = prove
 (`!k emb s C (D:num) g e fam A J (l:num) x a.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_tree_run k s C D g e fam /\
        FINITE A /\ FINITE J /\ beal_cal_tree_node k A J x /\
        beal_cal_tree_move k s D a
        ==> beal_cal_state_cost s (beal_width_family_q fam) A
              (beal_cal_tree_run_snap g fam J l x) C
              (beal_cal_state_taps k s (beal_width_family_q fam) A
                 (beal_cal_tree_run_snap g fam J l x)
                 (beal_cal_tree_move_act a)) =
            &(CARD (beal_cal_letter (beal_spectral_input_m s))) *
            beal_cal_tree_run_price k C g fam (beal_cal_state_ix s A) {}
              (beal_cal_tree_run_child k s D g A l x a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_cal_tree_run_price; beal_cal_state_cost;
    GSYM(MATCH_MP BEAL_CAL_TREE_RUN_PRICE_SCALE_AUX (ASSUME `FINITE(A:idx->bool)`))] THEN
  BINOP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[beal_cal_state_denom; beal_cal_tree_run_denom;
                BEAL_CAL_TREE_RUN_SNAP_CLAUSES;
                BEAL_WIDTH_FAMILY_PACKET_ANGLE]] THEN
  ASM_SIMP_TAC[BEAL_CAL_TREE_RUN_SNAP_CLAUSES; BEAL_CAL_TREE_RUN_DATA_CLAUSES;
    BEAL_CAL_TREE_RUN_CHILD_CLAUSES; beal_cal_sweep_data_test;
    BEAL_CAL_TREE_PRICE_SLOTS_ERASE; BEAL_PACKET_MARKERS_ZERO; BEAL_CAL_STATE_IX_FINITE;
    BEAL_CAL_TREE_PRICE_TEST_ZERO_ADD; beal_cal_state_taps;
    BEAL_CAL_TREE_FRAME_TENSOR_CLAUSES; BEAL_CAL_TREE_MOVE_FRAME_CLAUSES]);;

(* The cardinal of a sum of two multisets *)
let BEAL_CAL_TREE_PRICE_CARD_ADD = prove
 (`!(f:Z->num) g.
        beal_wp_multiset f /\ beal_wp_multiset g
        ==> nsum (:Z) (\z. f z + g z) = nsum (:Z) f + nsum (:Z) g`,
  ASM_SIMP_TAC[beal_wp_multiset; NSUM_ADD_GEN; IN_UNIV]);;

(* A sum over a product index set of a sum of functions of the components *)
let BEAL_CAL_TREE_PRICE_SUM_IXPROD_ADD = prove
 (`!A L (F':idx->real) (G:idx->real).
        FINITE A /\ FINITE L
        ==> sum (ixprod A L) (\i. F' (ixfst i) + G (ixsnd i)) =
            &(CARD L) * sum A F' + &(CARD A) * sum L G`,
  ASM_SIMP_TAC[RH_PRICE_ARCH_SUM_IXPROD_LEMMA; TR_BASIC_IXPAIR; SUM_ADD; SUM_CONST;
    SUM_LMUL]);;

(* The number of slots of a tensor frame, summed over the packets *)
let BEAL_CAL_TREE_PRICE_COUNT_TENSOR = prove
 (`!(k:K ring) A L J J' x y.
        FINITE A /\ FINITE L /\ FINITE J /\ FINITE J' /\
        beal_cal_tree_frame k A J x /\ beal_cal_tree_frame k L J' y
        ==> sum (ixprod A L)
                (\i. &(nsum (:beal_packet_slot)
                            (beal_cal_tree_frame_slots (ixsum J J')
                               (beal_cal_tree_frame_tensor k A L x y) i))) =
            &(CARD L) *
            sum A (\a. &(nsum (:beal_packet_slot)
                              (beal_cal_tree_frame_slots J x a))) +
            &(CARD A) *
            sum L (\i. &(nsum (:beal_packet_slot)
                              (beal_cal_tree_frame_slots J' y i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`A:idx->bool`; `L:idx->bool`;
    `\a:idx. &(nsum (:beal_packet_slot)
                    (beal_cal_tree_frame_slots J (x:beal_cal_tree_frame) a))`;
    `\i:idx. &(nsum (:beal_packet_slot)
                    (beal_cal_tree_frame_slots J' (y:beal_cal_tree_frame) i))`]
   BEAL_CAL_TREE_PRICE_SUM_IXPROD_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_CAL_TREE_FRAME_SLOTS_TENSOR; REAL_OF_NUM_ADD; REAL_OF_NUM_EQ] THEN
  ASM_SMT_TAC[BEAL_CAL_TREE_PRICE_CARD_ADD; BEAL_PACKET_SLOTS_MULTISET;
    BEAL_CAL_TREE_FRAME_SLOTS]);;

(* The arithmetic of BEAL_CAL_TREE_RUN_CHILD_COUNT *)
let BEAL_CAL_TREE_PRICE_COUNT_ARITH = prove
 (`!cl ca SA dg.
        ~(cl = &0) /\ ~(ca = &0)
        ==> cl * (cl * SA + ca * dg) / (ca * cl) = cl * SA / ca + dg`,
  CONV_TAC REAL_FIELD);;

let BEAL_CAL_TREE_RUN_CHILD_COUNT = prove
 (`!k emb s C (D:num) g e fam A J (l:num) x a.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_cal_tree_run k s C D g e fam /\
        FINITE A /\ ~(A = {}) /\ FINITE J /\ beal_cal_tree_node k A J x /\
        beal_cal_tree_move k s D a /\ beal_cal_tree_move_mark a
        ==> &(CARD (beal_cal_letter (beal_spectral_input_m s))) *
            (sum (beal_cal_state_ix s A)
                 (\i. &(nsum (:(complex->complex)#beal_band)
                             (beal_cal_tree_frame_slots
                                (ixsum J (beal_cal_tree_gal k))
                                (beal_cal_tree_node_f
                                   (beal_cal_tree_run_child k s D g A l x a))
                                i))) /
             &(CARD (beal_cal_state_ix s A))) =
            &(CARD (beal_cal_letter (beal_spectral_input_m s))) *
            beal_cal_state_h A (beal_cal_tree_run_snap g fam J l x) +
            &(extension_degree (subfield_generated k {},k) I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_NODE_F) THEN
  REWRITE_TAC[beal_cal_state_ix; BEAL_CAL_TREE_RUN_CHILD_CLAUSES;
              beal_cal_state_h; BEAL_CAL_TREE_RUN_SNAP_CLAUSES] THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `A:idx->bool`;
    `beal_cal_letter (beal_spectral_input_m s)`; `J:idx->bool`;
    `beal_cal_tree_gal (k:complex ring)`;
    beal_cal_tree_price_cx `beal_cal_tree_node_f (x:beal_cal_tree_node)`;
    `beal_cal_tree_move_frame k s D a (beal_cal_tree_band s g l)`]
   BEAL_CAL_TREE_PRICE_COUNT_TENSOR) THEN
  ASM_SMT_TAC[BEAL_CAL_TREE_GAL_FINITE;
    BEAL_CAL_TREE_MOVE_FRAME; REAL_OF_NUM_SUM; BEAL_CAL_TREE_MOVE_COUNT; TR_BASIC_CARD_IXPROD;
    REAL_OF_NUM_MUL; BEAL_CAL_TREE_PRICE_COUNT_ARITH; BEAL_CAL_LETTER_FINITE;
    CARD_EQ_0]);;

let BEAL_CAL_TREE_RUN_UPPER_EXACT = prove
 (`!k emb s C (D:num) g e fam A J (l:num) x a.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_cal_tree_run k s C D g e fam /\
        FINITE A /\ ~(A = {}) /\ FINITE J /\ beal_cal_tree_node k A J x /\
        beal_cal_tree_move k s D a /\
        beal_cal_tree_run_chosen k s C g fam A J l x /\
        beal_cal_tree_run_valid k s g fam (beal_cal_state_ix s A)
          (ixsum J (beal_cal_tree_gal k)) (l + 1)
          (beal_cal_tree_run_child k s D g A l x a)
        ==> beal_cal_state_cost s (beal_width_family_q fam) A
              (beal_cal_tree_run_snap g fam J l x) C
              (beal_cal_tree_move_test k s (beal_width_family_q fam) A
                 (beal_cal_tree_run_snap g fam J l x) a) <=
            beal_cal_tree_run_ref_price k s C D g fam A J x +
            beal_cal_tree_move_charge k s (beal_width_family_q fam) A
              (beal_cal_tree_run_snap g fam J l x) a +
            &(CARD (beal_cal_letter (beal_spectral_input_m s))) *
            beal_rate_r g (-- &2000)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_CHOSEN_VALID) THEN
  ASM_SIMP_TAC[BEAL_CAL_TREE_RUN_PRICE_CHILD] THEN
  MP_TAC(SPEC_ALL BEAL_CAL_TREE_RUN_PRED_BRIDGE) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CAL_TREE_RUN_CHOSEN_NEXT) THEN
  DISCH_THEN(MP_TAC o SPEC
   `beal_cal_tree_run_gap k C g fam (beal_cal_state_ix s A)
      (ixsum J (beal_cal_tree_gal k))
      (beal_cal_tree_run_child k s D g A l x a)`) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_TREE_RUN_HEIGHTS_GAP; BEAL_CAL_TREE_RUN_CHILD_IX;
     BEAL_CAL_TREE_RUN_CHILD];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [beal_cal_tree_run_gap] THEN
  DISCH_THEN(MP_TAC o
    SPEC `CARD (beal_cal_letter (beal_spectral_input_m s))` o
    MATCH_MP (prove
     (`!p q gp r. p - q <= gp + r
                  ==> !c:num. &c * p <= &c * (q + gp) + &c * r`,
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`&c`; `p:real`; `q + gp + r`] REAL_LE_LMUL) THEN
      REWRITE_TAC[REAL_POS] THEN ASM_REAL_ARITH_TAC))) THEN
  REAL_ARITH_TAC);;

(* The arithmetic of BEAL_CAL_TREE_RUN_BARE_EXACT *)
let BEAL_CAL_TREE_PRICE_BARE_ARITH = prove
 (`!cl pr0 RP CH B top X r2 H P0 gx PJ E.
        &0 <= cl /\ pr0 - P0 <= gx + r2 /\
        P0 <= PJ - &2 * B * (top - H) * E /\
        cl * (PJ + gx) = RP + CH /\ cl * E = X
        ==> cl * pr0 <=
            RP + CH - &2 * B * top * X + (cl * r2 + &2 * B * H * X)`,
  ASM_SMT_TAC[REAL_LE_LMUL]);;

let BEAL_CAL_TREE_RUN_BARE_EXACT = prove
 (`!k emb s C (D:num) g e fam A J (l:num) x a.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_cal_tree_run k s C D g e fam /\
        FINITE A /\ ~(A = {}) /\ FINITE J /\ beal_cal_tree_node k A J x /\
        beal_cal_tree_move k s D a /\
        beal_cal_tree_run_chosen k s C g fam A J l x /\
        beal_cal_tree_move_mark a /\
        beal_cal_tree_run_valid k s g fam (beal_cal_state_ix s A)
          (ixsum J (beal_cal_tree_gal k)) (l + 1)
          (beal_cal_tree_run_child k s D g A l x a) /\
        beal_cal_tree_run_valid k s g fam (beal_cal_state_ix s A) {} (l + 1)
          (beal_cal_tree_run_child k s D g A l x a) /\
        (!j i. j IN ixsum J (beal_cal_tree_gal k) /\
               i IN beal_cal_state_ix s A
               ==> beal_cal_rebate_f
                     (beal_cal_tree_frame_reb
                        (beal_cal_tree_node_f
                           (beal_cal_tree_run_child k s D g A l x a)) j) i <=
                   beal_rate_r g (&12000))
        ==> beal_cal_state_cost s (beal_width_family_q fam) A
              (beal_cal_tree_run_snap g fam J l x) C
              (beal_cal_state_taps k s (beal_width_family_q fam) A
                 (beal_cal_tree_run_snap g fam J l x)
                 (beal_cal_tree_move_act a)) <=
            beal_cal_tree_run_ref_price k s C D g fam A J x +
            beal_cal_tree_move_charge k s (beal_width_family_q fam) A
              (beal_cal_tree_run_snap g fam J l x) a -
            beal_cal_state_budget k s A (beal_cal_tree_run_snap g fam J l x) +
            (&(CARD (beal_cal_letter (beal_spectral_input_m s))) *
             beal_rate_r g (-- &2000) +
             &2 * beal_band_len (beal_spectral_input_band s) *
             beal_rate_r g (&12000) *
             (&(CARD (beal_cal_letter (beal_spectral_input_m s))) *
              beal_cal_state_h A (beal_cal_tree_run_snap g fam J l x) +
              &(extension_degree (subfield_generated k {},k) I)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_RUN_CHOSEN_VALID) THEN
  SUBGOAL_THEN
   `beal_cal_tree_node k (beal_cal_state_ix s A)
      (ixsum J (beal_cal_tree_gal k))
      (beal_cal_tree_run_child k s D g A l x a)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_TREE_RUN_CHILD]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CAL_TREE_RUN_PRICE_CHILD_ERASE; beal_cal_state_budget;
    BEAL_CAL_TREE_RUN_SNAP_CLAUSES] THEN
  MATCH_MP_TAC BEAL_CAL_TREE_PRICE_BARE_ARITH THEN
  MAP_EVERY EXISTS_TAC
   [`beal_cal_tree_frame_pred k (beal_cal_state_ix s A) {}
       (beal_cal_tree_node_f (beal_cal_tree_run_child k s D g A l x a))
       (beal_rate_r g (&200000))`;
    `beal_cal_tree_run_gap k C g fam A J x`;
    `beal_cal_tree_frame_pred k (beal_cal_state_ix s A)
       (ixsum J (beal_cal_tree_gal k))
       (beal_cal_tree_node_f (beal_cal_tree_run_child k s D g A l x a))
       (beal_rate_r g (&200000))`;
    `sum (beal_cal_state_ix s A)
         (\i. &(nsum (:(complex->complex)#beal_band)
                     (beal_cal_tree_frame_slots
                        (ixsum J (beal_cal_tree_gal k))
                        (beal_cal_tree_node_f
                           (beal_cal_tree_run_child k s D g A l x a)) i))) /
     &(CARD (beal_cal_state_ix s A))`] THEN
  REWRITE_TAC[REAL_POS] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC
     `beal_cal_tree_run_gap k C g fam (beal_cal_state_ix s A) {}
        (beal_cal_tree_run_child k s D g A l x a)` o
      MATCH_MP BEAL_CAL_TREE_RUN_CHOSEN_NEXT) THEN
    ASM_SIMP_TAC[BEAL_CAL_TREE_RUN_HEIGHTS_GAP; FINITE_EMPTY; BEAL_CAL_TREE_NODE_ERASE;
      beal_cal_tree_run_gap; BEAL_CAL_TREE_RUN_CHILD_IX];
    MATCH_MP_TAC BEAL_CAL_TREE_FRAME_PRED_ERASE THEN
    ASM_SMT_TAC[BEAL_CAL_TREE_NODE_F; BEAL_BAND_LEN_POS;
      BEAL_CAL_TREE_RUN_VALID_BAND_LEN; BEAL_CAL_TREE_RUN_CHILD_IX];
    ASM_SIMP_TAC[BEAL_CAL_TREE_RUN_PRED_BRIDGE];
    ASM_SIMP_TAC[BEAL_CAL_TREE_RUN_CHILD_COUNT]]);;

type_invention_error := false;;
