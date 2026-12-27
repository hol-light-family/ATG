(* ========================================================================= *)
(* What a world of a scaled model sees in the readings of the tap tests of a *)
(* calibration state: the reading of a single tap (beal_cal_state_ask) is    *)
(* seen at an assignment exactly when the tapped signal has the sector tap   *)
(* (BEAL_CAL_STATE_SEES_ASK); the readings of the taps and of the reserve of *)
(* a state exactly when every component of every response has it             *)
(* (BEAL_CAL_STATE_SEES_TAPS, BEAL_CAL_STATE_SEES_RESERVE).                  *)
(*                                                                           *)
(* Encoding (that of Beal/beal_calibration_state.ml, _primed.ml,             *)
(* Beal/beal_window_price_read.ml and Beal/beal_packet_sees.ml; nothing      *)
(* new).                                                                     *)
(* - Everything is at the type complex (a state depends on an input s):      *)
(*   k:complex ring, s:beal_input, st:beal_cal_state on the index set A; an  *)
(*   action a is a pair with beal_cal_act k (beal_spectral_input_m s) a (its *)
(*   type is inferred; the abbreviation beal_cal_act has the type variable   *)
(*   K). The scaled model is                                                 *)
(*   Z:(complex->B)#(I)net#(I->beal_lm)#(I->real)#(I->real) (the             *)
(*   abbreviation beal_sm has the type variable K) with                      *)
(*   beal_sm_scaled_model k v kappa Z; W is a world of beal_sm_series Z.     *)
(* - The environment of the packet of the state is beal_packet_env           *)
(*   (beal_cal_state_ix s A) (beal_cal_state_p st), its assignments are      *)
(*   beal_packet_assign of the same arguments, and a world value x on the    *)
(*   assignments is typed by beal_pc_val (\z. beal_packet_assign ..) x (the  *)
(*   form of Beal/beal_packet_sees.ml). The reading of a test t on that      *)
(*   environment is beal_wp_test_read k v kappa Z (beal_packet_env ..) t.    *)
(* - A function f of a world value x is \z om. f (x z om) (z the total       *)
(*   index, om the sample; n is the batch coordinate here and w a window     *)
(*   elsewhere).                                                             *)
(* - THE ROW INDEX is the pair of arguments (j:idx) (n:num) with j IN A and  *)
(*   n < q (Beal/beal_calibration_primed.ml); a letter is i IN               *)
(*   beal_cal_letter (beal_spectral_input_m s). So for all row indices and   *)
(*   letters is !j n i. j IN A /\ n < q /\ i IN beal_cal_letter .. ==> ..    *)
(* - A signal is f:idx->complex, an integer of k on the assignments          *)
(*   (hypothesis of BEAL_CAL_STATE_SEES_ASK). Its typing is                  *)
(*   BEAL_PACKET_TYPED.                                                      *)
(* - BEAL_CAL_STATE_SEES_TAPS and _SEES_RESERVE have the hypotheses          *)
(*   beal_pc_world (beal_sm_series Z) W and the typing of x;                 *)
(*   BEAL_CAL_STATE_SEES_ASK has the typing of x only (the left sides are    *)
(*   normalized; on the right beal_pc_world_assigns is not, and for q = 0 or *)
(*   A empty nothing else is said; in BEAL_CAL_STATE_SEES_ASK the sector tap *)
(*   on the right gives the world but not the typing of x). These are the    *)
(*   forms of BEAL_PACKET_SEES_TAPS and BEAL_WP_TAP_SEES_READ.               *)
(* - BEAL_CAL_STATE_SEES_ASK, _READ_ASK and _SEES_ASK_SUM are proved without *)
(*   the validity of the input s (only the state is used), so                *)
(*   beal_spectral_field k /\ beal_spectral_input k emb s is not among their *)
(*   hypotheses; BEAL_CAL_STATE_SEES_TAPS and _SEES_RESERVE have the full    *)
(*   hypothesis set of BEAL_CAL_STATE_TAPS_EQ.                               *)
(* Two further statements.                                                   *)
(* - BEAL_CAL_STATE_READ_ASK: the reading of a single tap is the sector tap  *)
(*   of its signal, beal_pc_read_tap_mod .. cut H m f. The constructor of    *)
(*   the tap restricts f to the carrier and BEAL_PC_READ_TAP_MOD_AGREE       *)
(*   removes the restriction. It is what is needed where                     *)
(*   beal_cal_state_ask is unfolded under a reading                          *)
(*   (Beal/beal_calibration_polar_proof.ml).                                 *)
(* - BEAL_CAL_STATE_SEES_ASK_SUM: the common step of                         *)
(*   BEAL_CAL_STATE_SEES_TAPS and _SEES_RESERVE: what a world sees in the    *)
(*   reading of a sum over A, over the batch coordinates and over the        *)
(*   letters of single taps of the responses, at arbitrary depths h j i and  *)
(*   modulus m.                                                              *)
(* Inputs: Beal/beal_calibration_primed.ml (beal_cal_state_ask,              *)
(* beal_cal_state_resp, BEAL_CAL_STATE_TAPS_EQ, _RESERVE_EQ),                *)
(* Beal/beal_window_price_read.ml (the reading of a test;                    *)
(* BEAL_WP_TEST_READ_TAP, _READ_SUM), Beal/beal_sector_tap_exact.ml          *)
(* (BEAL_PC_WORLD_SEES_TAP_MOD; through it the public laws of the probe      *)
(* calculus: BEAL_PC_WORLD_SEES_FINSET_SUP).                                 *)
(* Arithmetic priority: real. Natural-number binders (q, m, n) annotated.    *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_primed.ml";;
needs "Beal/beal_window_price_read.ml";;
needs "Beal/beal_sector_tap_exact.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Single taps.                                                              *)
(* ------------------------------------------------------------------------- *)

(* The reading of a single tap is the sector tap of its signal (the          *)
(* constructor of the tap restricts the signal to the carrier;               *)
(* BEAL_PC_READ_TAP_MOD_AGREE removes the restriction)                       *)
let BEAL_CAL_STATE_READ_ASK = prove
 (`!k v kappa (Z:beal_sm_cx)
    s (q:num) A st f H (m:num).
        beal_sm_scaled_model k v kappa Z /\
        FINITE A /\ beal_cal_state k s q A st /\
        (!y. y IN beal_packet_assign (beal_cal_state_ix s A)
                                     (beal_cal_state_p st)
             ==> f y IN ring_carrier (ring_of_integers k))
        ==> beal_wp_test_read k v kappa Z
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              (beal_cal_state_ask s A st f H m) =
            beal_pc_read_tap_mod (beal_sm_series Z) k
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              (beal_angle_cut (beal_packet_angle (beal_cal_state_p st)))
              H m f`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_cal_state_ask; BEAL_WP_TEST_READ_TAP; BEAL_PACKET_TAP_MK;
    BEAL_CAL_STATE_IX_FINITE; BEAL_CAL_STATE_ENV_FINITE; beal_wp_tap_read;
    BEAL_WP_TAP_MK_CLAUSES] THEN
  MATCH_MP_TAC BEAL_PC_READ_TAP_MOD_AGREE THEN SIMP_TAC[RESTRICTION]);;

let BEAL_CAL_STATE_SEES_ASK = prove
 (`!k v kappa (Z:beal_sm_cx)
    W s (q:num) A st x f H (m:num).
        beal_sm_scaled_model k v kappa Z /\
        FINITE A /\ beal_cal_state k s q A st /\
        (!y. y IN beal_packet_assign (beal_cal_state_ix s A)
                                     (beal_cal_state_p st)
             ==> f y IN ring_carrier (ring_of_integers k)) /\
        beal_pc_val (\z. beal_packet_assign (beal_cal_state_ix s A)
                                            (beal_cal_state_p st)) x
        ==> (beal_pc_world_sees W
               (beal_wp_test_read k v kappa Z
                  (beal_packet_env (beal_cal_state_ix s A)
                                   (beal_cal_state_p st))
                  (beal_cal_state_ask s A st f H m)) x <=>
             beal_pc_world_assigns (beal_sm_series Z) W
               (\z. beal_packet_env (beal_cal_state_ix s A)
                                    (beal_cal_state_p st)) x /\
             beal_pc_world_has_tap_mod (beal_sm_series Z) k W
               (beal_angle_cut (beal_packet_angle (beal_cal_state_p st)))
               H m (\z om. f (x z om)))`,
  ASM_SIMP_TAC[BEAL_CAL_STATE_READ_ASK; BEAL_CAL_STATE_ENV_FINITE;
    BEAL_PC_WORLD_SEES_TAP_MOD; BEAL_SM_SERIES_U; BEAL_PACKET_ENV_CARRIER;
    BEAL_CAL_STATE_IX_FINITE; BEAL_ANGLE_CUT_I; BEAL_PACKET_TYPED;
    BEAL_SM_SERIES; BEAL_SM_NUMBER_FIELD; BEAL_SM_COUNTABLY_INCOMPLETE]);;

(* ------------------------------------------------------------------------- *)
(* Sums of single taps of the responses.                                     *)
(* ------------------------------------------------------------------------- *)

(* The common step of BEAL_CAL_STATE_SEES_TAPS and                           *)
(* BEAL_CAL_STATE_SEES_RESERVE; the depths h j i and the modulus m are       *)
(* arbitrary                                                                 *)
let BEAL_CAL_STATE_SEES_ASK_SUM = prove
 (`!k v kappa (Z:beal_sm_cx)
    W s (q:num) A st x a h (m:num).
        beal_sm_scaled_model k v kappa Z /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (\z. beal_packet_assign (beal_cal_state_ix s A)
                                            (beal_cal_state_p st)) x
        ==> (beal_pc_world_sees W
               (beal_wp_test_read k v kappa Z
                  (beal_packet_env (beal_cal_state_ix s A)
                                   (beal_cal_state_p st))
                  (beal_wp_test_sum k
                     (beal_packet_env (beal_cal_state_ix s A)
                                      (beal_cal_state_p st))
                     A
                     (\j. beal_wp_test_sum k
                            (beal_packet_env (beal_cal_state_ix s A)
                                             (beal_cal_state_p st))
                            {n | n < q}
                            (\n. beal_wp_test_sum k
                                   (beal_packet_env (beal_cal_state_ix s A)
                                                    (beal_cal_state_p st))
                                   (beal_cal_letter (beal_spectral_input_m s))
                                   (\i. beal_cal_state_ask s A st
                                          (\y. beal_cal_state_resp k s q A st
                                                 a j n y i)
                                          (h j i) m))))) x <=>
             beal_pc_world_assigns (beal_sm_series Z) W
               (\z. beal_packet_env (beal_cal_state_ix s A)
                                    (beal_cal_state_p st)) x /\
             !j (n:num) i.
                j IN A /\ n < q /\
                i IN beal_cal_letter (beal_spectral_input_m s)
                ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W
                      (beal_angle_cut
                         (beal_packet_angle (beal_cal_state_p st)))
                      (h j i) m
                      (\z om. beal_cal_state_resp k s q A st a j n
                                (x z om) i))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_READ_SUM; BEAL_WP_TEST_SUM; FINITE_NUMSEG_LT;
               BEAL_CAL_LETTER_FINITE; BEAL_CAL_STATE_ASK; BEAL_CAL_STATE_RESP;
               BEAL_PC_WORLD_SEES_FINSET_SUP; BEAL_PACKET_ENV_CARRIER;
               BEAL_CAL_STATE_IX_FINITE; BEAL_CAL_STATE_SEES_ASK] THEN
  ASM_SMT_TAC[]);;

let BEAL_CAL_STATE_SEES_TAPS = prove
 (`!k v kappa (Z:beal_sm_cx)
    W emb s (q:num) A st x a.
        beal_sm_scaled_model k v kappa Z /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_cal_act k (beal_spectral_input_m s) a /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (\z. beal_packet_assign (beal_cal_state_ix s A)
                                            (beal_cal_state_p st)) x
        ==> (beal_pc_world_sees W
               (beal_wp_test_read k v kappa Z
                  (beal_packet_env (beal_cal_state_ix s A)
                                   (beal_cal_state_p st))
                  (beal_cal_state_taps k s q A st a)) x <=>
             beal_pc_world_assigns (beal_sm_series Z) W
               (\z. beal_packet_env (beal_cal_state_ix s A)
                                    (beal_cal_state_p st)) x /\
             !j (n:num) i.
                j IN A /\ n < q /\
                i IN beal_cal_letter (beal_spectral_input_m s)
                ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W
                      (beal_angle_cut
                         (beal_packet_angle (beal_cal_state_p st)))
                      (beal_cal_state_d st j + beal_cal_act_h a i) 0
                      (\z om. beal_cal_state_resp k s q A st a j n
                                (x z om) i))`,
  ASM_SIMP_TAC[BEAL_CAL_STATE_TAPS_EQ; BEAL_CAL_STATE_SEES_ASK_SUM]);;

let BEAL_CAL_STATE_SEES_RESERVE = prove
 (`!k v kappa (Z:beal_sm_cx)
    W emb s (q:num) A st x a (m:num) H.
        beal_sm_scaled_model k v kappa Z /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_cal_act k (beal_spectral_input_m s) a /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (\z. beal_packet_assign (beal_cal_state_ix s A)
                                            (beal_cal_state_p st)) x
        ==> (beal_pc_world_sees W
               (beal_wp_test_read k v kappa Z
                  (beal_packet_env (beal_cal_state_ix s A)
                                   (beal_cal_state_p st))
                  (beal_cal_state_reserve k s q A st a m H)) x <=>
             beal_pc_world_assigns (beal_sm_series Z) W
               (\z. beal_packet_env (beal_cal_state_ix s A)
                                    (beal_cal_state_p st)) x /\
             !j (n:num) i.
                j IN A /\ n < q /\
                i IN beal_cal_letter (beal_spectral_input_m s)
                ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W
                      (beal_angle_cut
                         (beal_packet_angle (beal_cal_state_p st)))
                      H m
                      (\z om. beal_cal_state_resp k s q A st a j n
                                (x z om) i))`,
  ASM_SIMP_TAC[BEAL_CAL_STATE_RESERVE_EQ; BEAL_CAL_STATE_SEES_ASK_SUM]);;

type_invention_error := false;;
