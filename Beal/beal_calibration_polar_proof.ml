(* ========================================================================= *)
(* The proof of the polar estimate beal_cal_polar k s C (the constant of     *)
(* Beal/beal_calibration_polar.ml): the rows of the polar estimate           *)
(* (Beal/beal_calibration_polar_row.ml) are aggregated over the row index    *)
(* (BEAL_CAL_AGGREGATE), the aggregate inequality is renormalized            *)
(* (BEAL_CAL_NORMALIZE), and the estimate is transferred from the test       *)
(* prices of the scaled models (BEAL_CAL_POLAR_LAB) to the cold price of a   *)
(* system (BEAL_CAL_POLAR). The one definition is beal_cal_polar_lab_row,    *)
(* the row of the polar estimate at a row index of a state; the lemmas of    *)
(* the proof are BEAL_CAL_POLAR_LAB_...                                      *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - BEAL_CAL_AGGREGATE is for an arbitrary series L:beal_series, one        *)
(*   environment A:beal_env with finite nonempty carrier and readings on the *)
(*   constant family \i. A. The index set is a finite set J:M->bool of any   *)
(*   type M (BEAL_CAL_POLAR_LAB uses the row index, the pair of a code and a *)
(*   number: M = idx#num, J = A CROSS {n | n < q}); P, Q, R are families of  *)
(*   readings for j IN J, f:M->real. The costs are sequences: the inequality *)
(*   is beal_asym_le (FST L), the half of x is \i. &1 / &2 * x i, the        *)
(*   constant is sum J f. The existential reading of the hypothesis carries  *)
(*   beal_pc_read L (\i. A) S: it is the conclusion of                       *)
(*   BEAL_CAL_POLAR_AUX_ROW_POLAR.                                           *)
(* - BEAL_CAL_POLAR_LAB and BEAL_CAL_POLAR are at the type complex (an input *)
(*   s): k:complex ring, s:beal_input; a scaled model is annotated           *)
(*   Z:(complex->B)#(I)net#(I->beal_lm)#(I->real)#(I->real); the window laws *)
(*   are the hypothesis beal_sm_window_laws k v kappa Z; the system is P     *)
(*   with beal_wp_system (:B) (:I) k P.                                      *)
(* - BEAL_CAL_POLAR has no hypothesis on the window laws: every scaled model *)
(*   has them (BEAL_PROFILES_LAWS of Beal/beal_profile_existence.ml). Its    *)
(*   proof: transfer the affine inequality of beal_cal_polar from the scaled *)
(*   models at the base place and temperature 0 (BEAL_WP_SYSTEM_C_TRANSFER   *)
(*   with BEAL_WP_TRANSFER_PRICE_TAC), BEAL_CAL_POLAR_LAB at each of them    *)
(*   with BEAL_PROFILES_LAWS.                                                *)
(* Inputs: Beal/beal_calibration_polar.ml (beal_cal_polar,                   *)
(* beal_cal_state_res_net), Beal/beal_window_price_system.ml (systems, the   *)
(* transfer), Beal/beal_profile_rules.ml (beal_sm_window_laws),              *)
(* Beal/beal_window_price_standard.ml (BEAL_SM_CONST_TEST_PRICE),            *)
(* Beal/beal_calibration_primed.ml (BEAL_CAL_STATE_TAPS_EQ, _RESERVE_EQ,     *)
(* _DENOM_MUL_RES_COST, _SUM_J_CONST), Beal/beal_calibration_polar_row.ml    *)
(* (the rows, their path and endpoint readings and prices,                   *)
(* BEAL_CAL_POLAR_AUX_ROW_POLAR), Beal/beal_profile_existence.ml             *)
(* (BEAL_PROFILES_LAWS). The unfolding of beal_cal_state_ask under a reading *)
(* that the proof of BEAL_CAL_POLAR_LAB needs is BEAL_CAL_STATE_READ_ASK of  *)
(* Beal/beal_calibration_primed_eval.ml.                                     *)
(* Arithmetic priority: real. The seven variables of BEAL_CAL_NORMALIZE are  *)
(* real (also q).                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_polar.ml";;
needs "Beal/beal_window_price_system.ml";;
needs "Beal/beal_profile_rules.ml";;
needs "Beal/beal_window_price_standard.ml";;
needs "Beal/beal_calibration_primed.ml";;
needs "Beal/beal_calibration_polar_row.ml";;
needs "Beal/beal_calibration_primed_eval.ml";;
needs "Beal/beal_profile_existence.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Aggregation of interpolations and renormalization.                        *)
(* ------------------------------------------------------------------------- *)

(* Aggregating interpolations with upgrade allowances (the index set is a    *)
(* finite set J of any type M)                                               *)
let BEAL_CAL_AGGREGATE = prove
 (`!(L:beal_series) A (J:M->bool) P Q R f B.
        beal_pc_series L /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\
        (!j. j IN J
             ==> beal_pc_read L (\i. A) (P j) /\
                 beal_pc_read L (\i. A) (Q j) /\
                 beal_pc_read L (\i. A) (R j)) /\
        (!j. j IN J
             ==> ?S. beal_pc_read L (\i. A) S /\
                     beal_pc_read_interp L (\i. A) (&1 / &2) (P j) (Q j) S /\
                     beal_pc_read_ub L (\i. A) (R j) S (\i. f j)) /\
        beal_pc_read L (\i. A) B
        ==> beal_asym_le (FST L)
              (beal_pc_read_cost L (\i. A)
                 (beal_pc_read_sup B (beal_pc_read_fsup L (\i. A) J R)))
              (\ix. &1 / &2 *
                    beal_pc_read_cost L (\i. A)
                      (beal_pc_read_sup B (beal_pc_read_fsup L (\i. A) J P))
                      ix +
                    &1 / &2 *
                    beal_pc_read_cost L (\i. A)
                      (beal_pc_read_sup B (beal_pc_read_fsup L (\i. A) J Q))
                      ix +
                    sum J f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)))))) THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `S:M->beal_probe` THEN DISCH_TAC THEN
  (* the upgrade allowances: UB of the sups, then the sup with B, the cost *)
  MP_TAC(ISPECL
   [`L:beal_series`; `\i:I. (A:beal_env)`; `J:M->bool`; `R:M->beal_probe`;
    `S:M->beal_probe`; `\(j:M) (i:I). (f:M->real) j`]
   BEAL_PC_READ_UB_FINSET_SUP) THEN
  ASM_SIMP_TAC[beal_pc_envs] THEN
  DISCH_THEN(MP_TAC o SPEC `B:beal_probe` o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    (ONCE_REWRITE_RULE[TAUT `a /\ b /\ c /\ d /\ e <=> e /\ a /\ b /\ c /\ d`]
      BEAL_PC_READ_UB_SUP_LEFT))) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_FSUP; beal_pc_envs] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    (ONCE_REWRITE_RULE[TAUT `a /\ b /\ c /\ d <=> d /\ a /\ b /\ c`]
      BEAL_PC_READ_UB_COST))) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_SUP; BEAL_PC_READ_FSUP; beal_pc_envs] THEN
  DISCH_TAC THEN
  (* the interpolation of the sups and its cost *)
  MP_TAC(ISPECL
   [`L:beal_series`; `\i:I. (A:beal_env)`; `&1 / &2`; `B:beal_probe`;
    `B:beal_probe`; `B:beal_probe`;
    `beal_pc_read_fsup (L:beal_series) (\i. A) (J:M->bool) P`;
    `beal_pc_read_fsup (L:beal_series) (\i. A) (J:M->bool) Q`;
    `beal_pc_read_fsup (L:beal_series) (\i. A) (J:M->bool) S`]
   BEAL_PC_READ_INTERP_SUP) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_INTERP_REFL; BEAL_PC_READ_INTERP_FINSET_SUP;
    BEAL_PC_READ_FSUP; beal_pc_envs] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    (ONCE_REWRITE_RULE
      [TAUT `a /\ b /\ c /\ d /\ e /\ f /\ g <=>
             e /\ a /\ b /\ c /\ d /\ f /\ g`]
      BEAL_PC_READ_INTERP_COST))) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_SUP; BEAL_PC_READ_FSUP; beal_pc_envs] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

(* Renormalizing the aggregate inequality (all seven variables are real)     *)
let BEAL_CAL_NORMALIZE = prove
 (`!(x:real) (y:real) (z:real) (p:real) (q:real) (d:real) (b:real).
        &0 < d /\
        x <= &1 / &2 * y + &1 / &2 * z + (d * p - (d * q + d * b) / &2)
        ==> &2 * (x / d - p) + b <= (y / d - q) + z / d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `x / d <=
    (&1 / &2 * y + &1 / &2 * z + (d * p - (d * q + d * b) / &2)) / d`
  MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV2_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(&1 / &2 * y + &1 / &2 * z + (d * p - (d * q + d * b) / &2)) / d =
    &1 / &2 * (y / d) + &1 / &2 * (z / d) + (p - (q + b) / &2)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD; REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The polar estimate in a laboratory and for the cold price of a system.    *)
(* ------------------------------------------------------------------------- *)

(* The row of the polar estimate at the row index p = (j,n) of a state *)
let beal_cal_polar_lab_row = new_definition
 `beal_cal_polar_lab_row (k:complex ring) (s:beal_input) (q:num)
                         (A:idx->bool) (st:beal_cal_state) (U:real) (t:real)
                         (H:real) (tt:beal_cal_trans) (m:num) (M:num)
                         (p:idx#num) =
    ((beal_angle_cut (beal_packet_angle (beal_cal_state_p st)),
      beal_cal_state_primed k s q A st (FST p) (SND p),
      beal_cal_state_d st (FST p),U,t,H,tt,m,M):beal_cal_polar_aux_row)`;;

let BEAL_CAL_POLAR_LAB_ROW_CLAUSES = prove
 (`!k s q A st U t H tt (m:num) (M:num) p.
        beal_cal_polar_aux_row_c
          (beal_cal_polar_lab_row k s q A st U t H tt m M p) =
        beal_angle_cut (beal_packet_angle (beal_cal_state_p st)) /\
        beal_cal_polar_aux_row_sig
          (beal_cal_polar_lab_row k s q A st U t H tt m M p) =
        beal_cal_state_primed k s q A st (FST p) (SND p) /\
        beal_cal_polar_aux_row_d
          (beal_cal_polar_lab_row k s q A st U t H tt m M p) =
        beal_cal_state_d st (FST p) /\
        beal_cal_polar_aux_row_u
          (beal_cal_polar_lab_row k s q A st U t H tt m M p) = U /\
        beal_cal_polar_aux_row_t
          (beal_cal_polar_lab_row k s q A st U t H tt m M p) = t /\
        beal_cal_polar_aux_row_h
          (beal_cal_polar_lab_row k s q A st U t H tt m M p) = H /\
        beal_cal_polar_aux_row_tt
          (beal_cal_polar_lab_row k s q A st U t H tt m M p) = tt /\
        beal_cal_polar_aux_row_m
          (beal_cal_polar_lab_row k s q A st U t H tt m M p) = m /\
        beal_cal_polar_aux_row_mm
          (beal_cal_polar_lab_row k s q A st U t H tt m M p) = M`,
  REWRITE_TAC[beal_cal_polar_lab_row; BEAL_CAL_POLAR_AUX_ROW_CLAUSES]);;

(* It is a row on the environment of the packet                              *)
let BEAL_CAL_POLAR_LAB_ROW = prove
 (`!k s q A st U t H tt (m:num) (M:num) p.
        FINITE A /\ beal_cal_trans k s tt /\
        &0 <= t /\ t <= U /\ beal_cal_state_d st (FST p) + U <= H /\
        ~(M = 0) /\ (m * beal_cal_trans_n tt) divides M
        ==> beal_cal_polar_aux_row k s
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              (beal_cal_polar_lab_row k s q A st U t H tt m M p)`,
  ASM_SMT_TAC[beal_cal_polar_lab_row; BEAL_CAL_POLAR_AUX_ROW_TUPLE; BEAL_CAL_STATE_PRIMED;
    BEAL_ANGLE_CUT_I; BEAL_PACKET_TYPED; BEAL_CAL_STATE_IX_FINITE]);;

(* A finite sup of readings over a product of index sets (as the index set   *)
(* A CROSS {n | n < q} of the rows) is the iterated sup                      *)
let BEAL_CAL_POLAR_LAB_FSUP_CROSS = prove
 (`!(L:beal_series) E (s:X->bool) (t:Y->bool) R.
        beal_pc_read_fsup L E (s CROSS t) R =
        beal_pc_read_fsup L E s
          (\j. beal_pc_read_fsup L E t (\n. R (j,n)))`,
  REWRITE_TAC[beal_pc_read_fsup; FUN_EQ_THM; FORALL_PAIR_THM; IN_CROSS] THEN
  MESON_TAC[]);;

(* The sup of two finite sups as one finite sup, under a common reading *)
let BEAL_CAL_POLAR_LAB_SUP_FSUP = prove
 (`!(L:beal_series) E (J:M->bool) B X Y.
        beal_pc_read_sup (beal_pc_read_sup B (beal_pc_read_fsup L E J X))
                         (beal_pc_read_fsup L E J Y) =
        beal_pc_read_sup B
          (beal_pc_read_fsup L E J (\j. beal_pc_read_sup (X j) (Y j)))`,
  REWRITE_TAC[beal_pc_read_fsup; beal_pc_read_sup; FUN_EQ_THM] THEN
  MESON_TAC[]);;

(* A sum over a product of index sets is the iterated sum *)
let BEAL_CAL_POLAR_LAB_SUM_CROSS = prove
 (`!(s:X->bool) (t:Y->bool) (f:X#Y->real).
        FINITE s /\ FINITE t
        ==> sum (s CROSS t) f = sum s (\i. sum t (\j. f(i,j)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SUM_SUM_PRODUCT; CROSS] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

(* The finite sup depends on the family through its members only *)
let BEAL_CAL_POLAR_LAB_FSUP_CONGR = prove
 (`!(L:beal_series) E (d:M->bool) R R'.
        (!j. j IN d ==> R j = R' j)
        ==> beal_pc_read_fsup L E d R = beal_pc_read_fsup L E d R'`,
  ASM_SIMP_TAC[beal_pc_read_fsup]);;

(* The reading of an iterated sum of single taps of the responses is the sup *)
(* over the rows of their tap readings                                       *)
let BEAL_CAL_POLAR_LAB_READ_ASKS = prove
 (`!k v kappa (Z:beal_sm_cx)
    s q A st U t H tt (m:num) (M:num) a h (m':num).
        beal_sm_scaled_model k v kappa Z /\
        FINITE A /\ beal_cal_state k s q A st
        ==> beal_wp_test_read k v kappa Z
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              (beal_wp_test_sum k
                 (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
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
                                      (\x. beal_cal_state_resp k s q A st a j n
                                             x i)
                                      (h j i) m')))) =
            beal_pc_read_fsup (beal_sm_series Z)
              (\z. beal_packet_env (beal_cal_state_ix s A)
                                   (beal_cal_state_p st))
              (A CROSS {n | n < q})
              (\p. beal_cal_polar_aux_row_taps (beal_sm_series Z) k s
                     (beal_packet_env (beal_cal_state_ix s A)
                                      (beal_cal_state_p st))
                     (beal_cal_polar_lab_row k s q A st U t H tt m M p)
                     a (h (FST p)) m')`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `E = beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st)` THEN
  ASM_SIMP_TAC[BEAL_CAL_POLAR_LAB_FSUP_CROSS; BEAL_WP_TEST_READ_SUM; BEAL_WP_TEST_SUM;
    FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC BEAL_CAL_POLAR_LAB_FSUP_CONGR THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_CAL_POLAR_LAB_FSUP_CONGR THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `v:complex->bool`; `kappa:real`;
    `Z:beal_sm_cx`; `E:beal_env`; `beal_cal_letter (beal_spectral_input_m s)`;
    `\i. beal_cal_state_ask s A st
           (\x. beal_cal_state_resp k s q A st a j n x i) (h j i) (m':num)`]
   BEAL_WP_TEST_READ_SUM) THEN
  REWRITE_TAC[BEAL_CAL_LETTER_FINITE] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_STATE_ASK; BEAL_CAL_STATE_RESP];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[beal_cal_polar_aux_row_taps; BEAL_CAL_POLAR_LAB_ROW_CLAUSES] THEN
  MATCH_MP_TAC BEAL_CAL_POLAR_LAB_FSUP_CONGR THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  EXPAND_TAC "E" THEN
  ASM_SIMP_TAC[BEAL_CAL_STATE_READ_ASK; BEAL_CAL_STATE_RESP] THEN
  REWRITE_TAC[beal_cal_polar_aux_row_ans; BEAL_CAL_POLAR_LAB_ROW_CLAUSES; beal_cal_state_resp]);;

(* The comparison of three constants through asymptotic values               *)
(* (BEAL_ASYM_CONST_LE)                                                      *)
let BEAL_CAL_POLAR_LAB_CONST = prove
 (`!(u:(I)net) x y z c cx cy cz.
        lib_ultrafilter u /\
        beal_asym_eq u (\i. x) cx /\ beal_asym_eq u (\i. y) cy /\
        beal_asym_eq u (\i. z) cz /\
        beal_asym_le u cx (\i. &1 / &2 * cy i + &1 / &2 * cz i + c)
        ==> x <= &1 / &2 * y + &1 / &2 * z + c`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    GEN_REWRITE_TAC I [GSYM(MATCH_MP BEAL_ASYM_CONST_LE th)]) THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

(* The reading of the taps is the sup of the path readings of the rows *)
let BEAL_CAL_POLAR_LAB_PATH = prove
 (`!k emb s v kappa
    (Z:beal_sm_cx)
    q A st U t H tt (m:num) (M:num) a.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v kappa Z /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_cal_act k (beal_spectral_input_m s) a
        ==> beal_wp_test_read k v kappa Z
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              (beal_cal_state_taps k s q A st a) =
            beal_pc_read_fsup (beal_sm_series Z)
              (\z. beal_packet_env (beal_cal_state_ix s A)
                                   (beal_cal_state_p st))
              (A CROSS {n | n < q})
              (\p. beal_cal_polar_aux_row_path (beal_sm_series Z) k s
                     (beal_packet_env (beal_cal_state_ix s A)
                                      (beal_cal_state_p st))
                     (beal_cal_polar_lab_row k s q A st U t H tt m M p) a)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_CAL_STATE_TAPS_EQ] THEN
  MP_TAC(INST
   [`\(j:idx) (i:idx). beal_cal_state_d st j +
                       beal_cal_act_h (a:(idx->idx->complex)#(idx->real)) i`,
    `h:idx->idx->real`; `0`,`m':num`]
   (SPEC_ALL BEAL_CAL_POLAR_LAB_READ_ASKS)) THEN
  ASM_SIMP_TAC[beal_cal_polar_aux_row_path; BEAL_CAL_POLAR_LAB_ROW_CLAUSES]);;

(* With the old marks and the reserve: the endpoint readings of the rows *)
let BEAL_CAL_POLAR_LAB_ENDPT = prove
 (`!k emb s v kappa
    (Z:beal_sm_cx)
    q A st U t H tt (m:num) (M:num) a (m':num).
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v kappa Z /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_cal_act k (beal_spectral_input_m s) a
        ==> beal_wp_test_read k v kappa Z
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              (beal_wp_test_add
                 (beal_wp_test_add (beal_cal_state_old_marks k s q A st)
                                   (beal_cal_state_taps k s q A st a))
                 (beal_cal_state_reserve k s q A st a m' H)) =
            beal_pc_read_sup
              (beal_wp_test_read k v kappa Z
                 (beal_packet_env (beal_cal_state_ix s A)
                                  (beal_cal_state_p st))
                 (beal_cal_state_old_marks k s q A st))
              (beal_pc_read_fsup (beal_sm_series Z)
                 (\z. beal_packet_env (beal_cal_state_ix s A)
                                      (beal_cal_state_p st))
                 (A CROSS {n | n < q})
                 (\p. beal_cal_polar_aux_row_endpt (beal_sm_series Z) k s
                        (beal_packet_env (beal_cal_state_ix s A)
                                         (beal_cal_state_p st))
                        (beal_cal_polar_lab_row k s q A st U t H tt m M p)
                        a m'))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_WP_TEST_READ_ADD] THEN
  MP_TAC(SPEC_ALL BEAL_CAL_POLAR_LAB_PATH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[BEAL_CAL_STATE_RESERVE_EQ] THEN
  MP_TAC(INST [`\(j:idx) (i:idx). (H:real)`,`h:idx->idx->real`]
    (SPEC_ALL BEAL_CAL_POLAR_LAB_READ_ASKS)) THEN
  ASM_SIMP_TAC[BEAL_CAL_POLAR_LAB_SUP_FSUP; beal_cal_polar_aux_row_endpt;
    BEAL_CAL_POLAR_LAB_ROW_CLAUSES]);;

(* The comparison of three test prices of a scaled model through the costs   *)
(* of the readings of the three tests (BEAL_SM_CONST_TEST_PRICE,             *)
(* BEAL_CAL_POLAR_LAB_CONST)                                                 *)
let BEAL_CAL_POLAR_LAB_PRICE_LE = prove
 (`!k v kappa (Z:beal_sm_cx)
    E T0 T1 T2 c.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier E) /\
        ~(beal_cone_env_carrier E = {}) /\
        beal_wp_test k E T0 /\ beal_wp_test k E T1 /\ beal_wp_test k E T2 /\
        beal_asym_le (FST (beal_sm_series Z))
          (beal_pc_read_cost (beal_sm_series Z) (\i. E)
             (beal_wp_test_read k v kappa Z E T0))
          (\i. &1 / &2 *
               beal_pc_read_cost (beal_sm_series Z) (\i. E)
                 (beal_wp_test_read k v kappa Z E T1) i +
               &1 / &2 *
               beal_pc_read_cost (beal_sm_series Z) (\i. E)
                 (beal_wp_test_read k v kappa Z E T2) i +
               c)
        ==> beal_sm_test_price k v kappa Z E T0 <=
            &1 / &2 * beal_sm_test_price k v kappa Z E T1 +
            &1 / &2 * beal_sm_test_price k v kappa Z E T2 + c`,
  REWRITE_TAC[BEAL_SM_SERIES_U] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `beal_sm_uu (Z:beal_sm_cx)` BEAL_CAL_POLAR_LAB_CONST) THEN
  ASM_SMT_TAC[BEAL_SM_CONST_TEST_PRICE; BEAL_SM_UU]);;

(* The polar estimate for the test price of a scaled model with the window   *)
(* laws                                                                      *)
let BEAL_CAL_POLAR_LAB = prove
 (`!k emb s v kappa
    (Z:beal_sm_cx).
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z
        ==> beal_cal_polar k s (beal_sm_test_price k v kappa Z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[beal_cal_polar] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_COUNTABLY_INCOMPLETE) THEN
  MP_TAC(SPEC_ALL BEAL_CAL_STATE_ENV_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_STATE_DENOM_POS) THEN
  ASM_SIMP_TAC[ARITH_RULE `0 < q <=> ~(q = 0)`] THEN DISCH_TAC THEN
  REWRITE_TAC[beal_cal_state_res_net; beal_cal_state_cost] THEN
  MATCH_MP_TAC BEAL_CAL_NORMALIZE THEN ASM_REWRITE_TAC[] THEN
  (* the price identity: the constant as a sum over the rows *)
  SUBGOAL_THEN
 `beal_cal_state_denom q A st *
  beal_cal_state_res_cost k s A st (beal_cal_act_idle k) M H -
  (beal_cal_state_denom q A st *
   beal_cal_state_res_cost k s A st (beal_cal_act_pure k s U t) m H +
   beal_cal_state_denom q A st *
   (U - t) * &2 * &(extension_degree (subfield_generated k {},k) I) *
   log (&(beal_cal_trans_n tt))) / &2 =
  sum (A CROSS {n:num | n < q})
      (\p. beal_cal_polar_aux_row_price k s
             (beal_cal_polar_lab_row k s q A st U t H tt m M p)
             (beal_cal_act_idle k) M -
           (beal_cal_polar_aux_row_price k s
              (beal_cal_polar_lab_row k s q A st U t H tt m M p)
              (beal_cal_act_pure k s U t) m +
            beal_angle_omega (beal_packet_angle (beal_cal_state_p st)) *
            ((U - t) * &2 *
             &(extension_degree (subfield_generated k {},k) I) *
             log (&(beal_cal_trans_n tt)))) / &2)`
 SUBST1_TAC THENL
  [ASM_SIMP_TAC[BEAL_CAL_POLAR_LAB_SUM_CROSS; FINITE_NUMSEG_LT; BEAL_CAL_STATE_DENOM_MUL_RES_COST;
     GSYM BEAL_CAL_STATE_SUM_J_CONST; beal_cal_polar_aux_row_price;
     BEAL_CAL_POLAR_LAB_ROW_CLAUSES; BEAL_ANGLE_CUT_J; BEAL_ANGLE_MASS_MID; SUM_SUB; SUM_ADD;
     real_div; SUM_RMUL];
   ALL_TAC] THEN
  (* the three test prices are the costs of the readings, and these are the  *)
  (* sups over the rows of the endpoint and path readings                    *)
  MATCH_MP_TAC BEAL_CAL_POLAR_LAB_PRICE_LE THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_ADD; BEAL_CAL_STATE_OLD_MARKS; BEAL_CAL_STATE_TAPS;
               BEAL_CAL_STATE_RESERVE] THEN
  MP_TAC(INST
   [`beal_cal_act_idle (k:complex ring)`,`a:(idx->idx->complex)#(idx->real)`;
    `M:num`,`m':num`]
   (SPEC_ALL BEAL_CAL_POLAR_LAB_ENDPT)) THEN
  MP_TAC(INST
   [`beal_cal_act_pure (k:complex ring) s U t`,
    `a:(idx->idx->complex)#(idx->real)`; `m:num`,`m':num`]
   (SPEC_ALL BEAL_CAL_POLAR_LAB_ENDPT)) THEN
  MP_TAC(INST
   [`beal_cal_act_neg (k:complex ring) U t tt`,
    `a:(idx->idx->complex)#(idx->real)`]
   (SPEC_ALL BEAL_CAL_POLAR_LAB_PATH)) THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_READ_ADD; BEAL_CAL_ACT_IDLE; BEAL_CAL_ACT_PURE;
               BEAL_CAL_ACT_NEG] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  (* the aggregate of the rows *)
  MATCH_MP_TAC BEAL_CAL_AGGREGATE THEN
  ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; BEAL_CAL_POLAR_AUX_ROW_ENDPT;
    BEAL_CAL_POLAR_AUX_ROW_PATH; BEAL_WP_TEST_READ; BEAL_CAL_STATE_OLD_MARKS; FORALL_PAIR_THM;
    IN_CROSS; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`j:idx`; `n:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm_cx)`;
    `k:complex ring`; `emb:(complex->bool)->complex->real`; `s:beal_input`;
    `beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st)`;
    `beal_cal_polar_lab_row k s q A st U t H tt m M (j,n)`]
   BEAL_CAL_POLAR_AUX_ROW_POLAR) THEN
  ASM_SIMP_TAC[BEAL_SM_SERIES_U; BEAL_CAL_POLAR_LAB_ROW; beal_cal_polar_aux_row_fwd;
    beal_cal_polar_aux_row_bwd; BEAL_CAL_POLAR_LAB_ROW_CLAUSES; BEAL_ANGLE_CUT_J;
    BEAL_ANGLE_MASS_MID]);;

(* The polar estimate for the cold price of a system                         *)
let BEAL_CAL_POLAR = prove
 (`!k emb s P.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_wp_system (:B) (:I) k P
        ==> beal_cal_polar k s (beal_wp_system_c P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[beal_cal_polar] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_STATE_ENV_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_cal_state_res_net; beal_cal_state_cost] THEN
  FIRST_ASSUM(fun th ->
    BEAL_WP_TRANSFER_PRICE_TAC [beal_wp_test_price_at]
      (MATCH_MP BEAL_WP_SYSTEM_C_TRANSFER th)) THENL
   [X_GEN_TAC `Z:beal_sm_cx` THEN
    DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o
      PART_MATCH (lhand o rand o rand o lhand) BEAL_CAL_POLAR_LAB o concl) THEN
    ASM_SIMP_TAC[BEAL_PROFILES_LAWS] THEN
    REWRITE_TAC[beal_cal_polar; beal_cal_state_res_net;
                beal_cal_state_cost] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC; ALL_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_WP_TEST_ADD; BEAL_CAL_STATE_OLD_MARKS; BEAL_CAL_STATE_TAPS;
    BEAL_CAL_STATE_RESERVE]);;

type_invention_error := false;;
