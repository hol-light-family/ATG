(* ========================================================================= *)
(* The harvest of the taper jets: a world that sees the taper readings       *)
(* (beal_cal_taper_tint) has, in every Galois slot, the residue of the       *)
(* packet output at the slot position in the taper jet of a taper pack       *)
(* (BEAL_CAL_TAPER_OUT), hence the residue of the primed X coordinate of the *)
(* slot (BEAL_CAL_TAPER_PRIMED); with the reserve taps of the other letters  *)
(* the cipher row isolates the endpoint coefficient                          *)
(* (BEAL_CAL_TAPER_CIPHER_GAP), and the endpoint response has the residue in *)
(* the cropped probe (BEAL_CAL_TAPER_HARVEST).                               *)
(*                                                                           *)
(* Encoding (that of Beal/beal_calibration_taper_readings.ml and             *)
(* Beal/beal_calibration_taper_crop.ml).                                     *)
(* - At the type complex: k:complex ring, s:beal_input, st:beal_cal_state on *)
(*   A, the scaled model Z:(complex->B)#(I)net#(I->beal_lm)#(I->real)#       *)
(*   (I->real) with beal_sm_scaled_model k v kappa Z (it contains v IN       *)
(*   tr_arith_fin_place k and number_field k), W a world of beal_sm_series   *)
(*   Z, z the world value.                                                   *)
(* - The taper pack is the jet function J with                               *)
(*   beal_sm_taper_pack k v Z (beal_packet_angle (beal_cal_state_p st))      *)
(*   (beal_cal_state_band s st) H N J (it contains ~(N = 0)).                *)
(* - BEAL_CAL_TAPER_OUT, _PRIMED and _HARVEST have the three hypotheses      *)
(*   &0 < H, the divisibility ring_divides (ring_of_integers k) (ring_of_num *)
(*   (ring_of_integers k) (tr_arith_fin_place_res_prime k v))                *)
(*   (beal_packet_stage_delta ..) (the form of the conclusion of             *)
(*   BEAL_CAL_TAPER_AUX_RADICAL, which supplies it in                        *)
(*   Beal/beal_calibration_taper.ml) and beal_pc_world_sees W                *)
(*   (beal_cal_taper_tint k s q A st Z H) z.                                 *)
(* - THE ROW INDEX is (j:idx) (n:num), j IN A, n < q (n is the batch         *)
(*   coordinate of BEAL_CAL_TAPER_OUT); a Galois slot is ta IN group_carrier *)
(*   (galois_group (subfield_generated k {},k) I); y is a code in ixnums 2;  *)
(*   a letter is i IN beal_cal_letter (beal_spectral_input_m s); an X        *)
(*   coordinate (BEAL_CAL_TAPER_CIPHER_GAP) is l IN beal_cal_x_coord         *)
(*   (beal_spectral_input_m s).                                              *)
(* - That W has the residue of x in P is beal_pc_world_has_residue k N W P   *)
(*   x; the focus of P is beal_pc_probe_focus (series) (mid) (\z.            *)
(*   ring_additive_group (beal_stap_mod_ring k N)) P (all) (vec 0); a sector *)
(*   tap is beal_pc_world_has_tap_mod (series) k W c d m x (normalized).     *)
(* - A function f of the world value is \i w. f (z i w) (\ix w where i is a  *)
(*   letter). ARITHMETIC OF WORLD VALUES IS IN THE RING OPERATIONS OF k      *)
(*   (ring_sub k, ring_mul k), the form of the sector tap laws, of the       *)
(*   residue laws and of BEAL_CAL_TAPER_HAS_PIECE_OF_UNIT; the terms of the  *)
(*   state (beal_cal_state_x, beal_cal_state_resp, beal_cal_cipher_val)      *)
(*   compute in ring_of_integers k, whose operations are those of k          *)
(*   (RING_OF_INTEGERS).                                                     *)
(* - The coefficient of the cipher row l at y is beal_cal_mat_vec2           *)
(*   (beal_spectral_input_l_ix s l) y (the term of beal_cal_cipher_val); the *)
(*   X coordinate l is beal_cal_state_x k s q A st j n z (ixinl l), that of  *)
(*   the slot ta is beal_cal_state_x .. (ixinl (beal_spectral_input_slot_ix  *)
(*   s ta)).                                                                 *)
(* - The endpoint is beal_cal_taper_endpoint y = ixinl (ixinr y), a letter   *)
(*   for y IN ixnums 2 (BEAL_CAL_TAPER_ENDPOINT).                            *)
(* - BEAL_CAL_TAPER_CIPHER_GAP does not have the three hypotheses; it has    *)
(*   the world and the typing of z as hypotheses (the other three statements *)
(*   get them from the reading beal_cal_taper_tint).                         *)
(* - BEAL_CAL_TAPER_HARVEST has y IN ixnums 2 and the hypothesis             *)
(*   beal_cal_taper_aux k s v y (the place v is that of the scaled model).   *)
(* Inputs: Beal/beal_calibration_taper_readings.ml (beal_cal_taper_packet,   *)
(* _signal, _tint, BEAL_CAL_TAPER_REALIZES_PROFILE_SIGNAL,                   *)
(* BEAL_CAL_TAPER_OUT_SIGNAL), Beal/beal_calibration_taper_crop.ml           *)
(* (beal_cal_taper_piece, _crop, BEAL_CAL_TAPER_PIECE_STABLE, _PIECE_LE,     *)
(* _HAS_PIECE_OF_UNIT, _HAS_CROP; through it the taper pack, the ramp and    *)
(* the residue laws), Beal/beal_calibration_taper_aux_place.ml               *)
(* (beal_cal_taper_aux, BEAL_CAL_TAPER_AUX_UNIT_SLOT).                       *)
(* Lemmas of the proofs: BEAL_CAL_TAPER_HAS_RESIDUE_INT_SUM, and over        *)
(* variables BEAL_CAL_TAPER_TAP_MOD_ISOLATE (one term of a sum isolated      *)
(* under a sector tap) and BEAL_CAL_TAPER_HAS_RESIDUE_GAP (a residue from a  *)
(* residue and the tap of the difference).                                   *)
(* Tactics of the reading calculus used in the proofs: BEAL_PC_APPLY_TAC     *)
(* (Beal/beal_probe_calculus_reading_laws.ml).                               *)
(* Arithmetic priority: real. Natural-number binders (q, N, n, m) annotated. *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_taper_readings.ml";;
needs "Beal/beal_calibration_taper_crop.ml";;
needs "Beal/beal_calibration_taper_aux_place.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The harvest of the packet outputs and of the primed X coordinates.        *)
(* ------------------------------------------------------------------------- *)

(* The residue of a finite sum written in the ring of integers (the sums of  *)
(* Beal/beal_packet.ml; BEAL_PC_WORLD_HAS_RESIDUE_SUM of                     *)
(* Beal/beal_probe_calculus_residue.ml is stated in the field)               *)
let BEAL_CAL_TAPER_HAS_RESIDUE_INT_SUM = prove
 (`!(L:beal_series) (k:K ring) (N:num) W si P (s:B->bool) x.
        beal_pc_series L /\ number_field k /\ ~(N = 0) /\
        beal_pc_world L W /\
        beal_pc_probe L si
          (\i. ring_additive_group (beal_stap_mod_ring k N)) P /\
        FINITE s /\
        (!j i w. j IN s ==> x j i w IN ring_carrier (ring_of_integers k)) /\
        (!j. j IN s ==> beal_pc_world_has_residue k N W P (x j))
        ==> beal_pc_world_has_residue k N W P
              (\i w. ring_sum (ring_of_integers k) s (\j. x j i w))`,
  ASM_SIMP_TAC[RING_SUM_RING_OF_INTEGERS; BEAL_PC_WORLD_HAS_RESIDUE_SUM]);;

let BEAL_CAL_TAPER_OUT = prove
 (`!k emb v kappa
    (Z:beal_sm_cx)
    W s (q:num) A st H (N:num) J z x (n:num) ta.
        beal_sm_scaled_model k v kappa Z /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_sm_taper_pack k v Z (beal_packet_angle (beal_cal_state_p st))
          (beal_cal_state_band s st) H N J /\
        &0 < H /\
        ring_divides (ring_of_integers k)
          (ring_of_num (ring_of_integers k)
             (tr_arith_fin_place_res_prime k v))
          (beal_packet_stage_delta
             (beal_packet_stage (beal_cal_state_p st))) /\
        beal_pc_world_sees W (beal_cal_taper_tint k s q A st Z H) z /\
        x IN A /\ n < q /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_pc_world_has_residue k N W
              (beal_pc_probe_focus (beal_sm_series Z)
                 (beal_angle_mid (beal_packet_angle (beal_cal_state_p st)))
                 (\z. ring_additive_group (beal_stap_mod_ring k N))
                 (beal_cal_taper_piece q
                    (beal_packet_angle (beal_cal_state_p st)) H J n ta)
                 (beal_angle_all (beal_packet_angle (beal_cal_state_p st)))
                 (vec 0))
              (\i w. beal_packet_out k q (beal_cal_state_ix s A)
                       (beal_cal_state_p st)
                       (beal_cal_taper_packet s x ta) n (z i w))`,
  let leaf_tac b ix =
    MP_TAC(INST [`x:idx`,`j:idx`; ix,`n:num`; b,`b:bool`]
      (SPEC_ALL BEAL_CAL_TAPER_REALIZES_PROFILE_SIGNAL)) THEN
    ASM_REWRITE_TAC[BEAL_ANGLE_SIDE_FALSE; BEAL_ANGLE_SIDE_TRUE] THEN DISCH_TAC in
  let supply_tac c =
    FIRST_ASSUM(MP_TAC o SPECL [`W:beal_sm_world`; `ta:complex->complex`;
      `beal_cal_taper_top1 q (beal_packet_angle (beal_cal_state_p st)) H n`;
      `beal_cal_taper_top2 q (beal_packet_angle (beal_cal_state_p st)) H n`;
      `beal_cal_taper_ramp q H i`; `beal_cal_taper_ramp q H j`; c;
      `\z' w. beal_cal_taper_signal k s q A st x i ta F
                ((z:beal_sm_value) z' w)`;
      `\z' w. beal_cal_taper_signal k s q A st x j ta T
                ((z:beal_sm_value) z' w)`] o
     MATCH_MP BEAL_SM_TAPER_PACK_SUPPLY) THEN
    ASM_SIMP_TAC[GSYM beal_cal_taper_piece] in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_TAPER_PACK_NE_ZERO) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_PACKET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PACKET_STAGE) THEN
  MP_TAC(SPECL [`q:num`; `beal_packet_angle (beal_cal_state_p st)`; `H:real`; `n:num`]
    BEAL_CAL_TAPER_TOPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the world, from the reading tint *)
  MP_TAC(SPEC_ALL BEAL_CAL_TAPER_TINT_SEES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[BEAL_CAL_TAPER_OUT_SIGNAL; beal_packet_stage_mul] THEN
  SUBGOAL_THEN
   `!(i:num) (b:bool) z'.
        i < q
        ==> beal_cal_taper_signal k s q A st x i ta b z' IN
            ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL [SIMP_TAC[BEAL_CAL_TAPER_SIGNAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_packet_stage_delta (beal_packet_stage (beal_cal_state_p st)) IN ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PACKET_STAGE_DELTA_INTEGER]; ALL_TAC] THEN
  BEAL_PC_APPLY_TAC[BEAL_CAL_TAPER_PIECE] BEAL_CAL_TAPER_HAS_RESIDUE_INT_SUM THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_SUM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  BEAL_PC_APPLY_TAC[BEAL_CAL_TAPER_PIECE] BEAL_CAL_TAPER_HAS_RESIDUE_INT_SUM THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    REPEAT(COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_0]);
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  leaf_tac `F` `i:num` THEN leaf_tac `T` `j:num` THEN
  MP_TAC(SPEC_ALL BEAL_CAL_TAPER_RAMP_NONNEG) THEN
  MP_TAC(SPECL [`q:num`; `H:real`; `j:num`] BEAL_CAL_TAPER_RAMP_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[beal_pc_world_has_residue] THEN
  ASM_CASES_TAC `(i:num) + j = n` THENL
   [supply_tac `ring_1 (k:complex ring)` THEN
    ANTS_TAC THENL
   [ASM_SMT_TAC[RING_1; RING_OF_INTEGERS; BEAL_CAL_TAPER_TOPS_FEED];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN ASM_SMT_TAC[RING_OF_INTEGERS;
      RING_MUL_LID; RING_MUL]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `(i:num) + j = n + q` THENL
   [supply_tac `beal_packet_stage_delta (beal_packet_stage (beal_cal_state_p st))` THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS; BEAL_CAL_TAPER_TOPS_WRAP];
    REWRITE_TAC[RING_OF_INTEGERS]];
    ASM_REWRITE_TAC[RING_OF_INTEGERS; GSYM beal_pc_world_has_residue] THEN
  BEAL_PC_APPLY_TAC[BEAL_CAL_TAPER_PIECE] BEAL_PC_WORLD_HAS_RESIDUE_ZERO]);;

let BEAL_CAL_TAPER_PRIMED = prove
 (`!k emb v kappa
    (Z:beal_sm_cx)
    W s (q:num) A st H (N:num) J z j (n:num) ta.
        beal_sm_scaled_model k v kappa Z /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_sm_taper_pack k v Z (beal_packet_angle (beal_cal_state_p st))
          (beal_cal_state_band s st) H N J /\
        &0 < H /\
        ring_divides (ring_of_integers k)
          (ring_of_num (ring_of_integers k)
             (tr_arith_fin_place_res_prime k v))
          (beal_packet_stage_delta
             (beal_packet_stage (beal_cal_state_p st))) /\
        beal_pc_world_sees W (beal_cal_taper_tint k s q A st Z H) z /\
        j IN A /\ n < q /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_pc_world_has_residue k N W
              (beal_pc_probe_focus (beal_sm_series Z)
                 (beal_angle_mid (beal_packet_angle (beal_cal_state_p st)))
                 (\z. ring_additive_group (beal_stap_mod_ring k N))
                 (beal_cal_taper_piece q
                    (beal_packet_angle (beal_cal_state_p st)) H J n ta)
                 (beal_angle_all (beal_packet_angle (beal_cal_state_p st)))
                 (vec 0))
              (\i w. beal_cal_state_x k s q A st j n (z i w)
                       (ixinl (beal_spectral_input_slot_ix s ta)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_TAPER_PACK_NE_ZERO) THEN
  (* the world, from the reading tint *)
  MP_TAC(SPEC_ALL BEAL_CAL_TAPER_TINT_SEES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_cal_state_x; beal_cal_state_primed; GSYM beal_cal_taper_packet] THEN
  BEAL_PC_APPLY_TAC[BEAL_CAL_TAPER_PIECE] BEAL_CAL_TAPER_HAS_RESIDUE_INT_SUM THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MUL; BEAL_PACKET_OUT; BEAL_CAL_STATE_MAT_B_INTEGER];
    ALL_TAC] THEN
  (* the piece is a stable probe, and so is its focus *)
  X_GEN_TAC `x:idx` THEN DISCH_TAC THEN REWRITE_TAC[RING_OF_INTEGERS] THEN
  BEAL_PC_APPLY_TAC[BEAL_CAL_TAPER_PIECE] BEAL_PC_WORLD_HAS_RESIDUE_SMUL THEN
  ASM_SIMP_TAC[BEAL_PACKET_OUT; BEAL_PC_PROBE_SCALAR_STABLE_FOCUS;
    BEAL_CAL_TAPER_PIECE; BEAL_CAL_TAPER_PIECE_STABLE; BEAL_ANGLE_MID_LE;
    BEAL_CAL_TAPER_OUT; BEAL_CAL_STATE_MAT_B_INTEGER]);;

(* ------------------------------------------------------------------------- *)
(* The endpoint and the harvest of its response.                             *)
(* ------------------------------------------------------------------------- *)

(* The endpoint: the reserve row to fill in last *)
let beal_cal_taper_endpoint = new_definition
 `beal_cal_taper_endpoint (y:idx) = ixinl (ixinr y)`;;

(* The endpoint is a letter *)
let BEAL_CAL_TAPER_ENDPOINT = prove
 (`!(m:num) y.
        y IN ixnums 2 ==> beal_cal_taper_endpoint y IN beal_cal_letter m`,
  SIMP_TAC[beal_cal_taper_endpoint; beal_cal_letter; beal_cal_coord;
           TR_BASIC_IXINL_IN_IXSUM]);;

(* Isolating one term of a sum under a sector tap, over variables: a world   *)
(* that has the tap of a minus the sum of the f j over S, and the taps of    *)
(* the f j other than f y, has the tap of a - f y                            *)
(* (BEAL_PC_WORLD_HAS_TAP_MOD_SUM, _ADD, _CONGR and RING_SUM_DELETE)         *)
let BEAL_CAL_TAPER_TAP_MOD_ISOLATE = prove
 (`!(L:beal_series) (k:K ring) W c d (m:num) (S:J->bool) a f y g.
        beal_pc_series L /\ field k /\ beal_pc_world L W /\
        FINITE S /\ y IN S /\
        (!i w. a i w IN ring_carrier (ring_of_integers k)) /\
        (!j i w. f j i w IN ring_carrier (ring_of_integers k)) /\
        beal_pc_world_has_tap_mod L k W c d m
          (\i w. ring_sub k (a i w) (ring_sum k S (\j. f j i w))) /\
        (!j. j IN S /\ ~(j = y)
             ==> beal_pc_world_has_tap_mod L k W c d m (f j)) /\
        (!i w. g i w = f y i w)
        ==> beal_pc_world_has_tap_mod L k W c d m
              (\i w. ring_sub k (a i w) (g i w))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_CONGR THEN
  EXISTS_TAC
   `\(i:I) (w:beal_pc_samples).
      ring_add k (ring_sub (k:K ring) (a i w) (ring_sum k S (\j:J. f j i w)))
                 (ring_sum k (S DELETE y) (\j. f j i w))` THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_ADD THEN ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_SUM;
      FINITE_DELETE; IN_DELETE];
    ASM_SMT_TAC[RING_SUB; RING_OF_INTEGERS];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `w:beal_pc_samples` THEN
    SUBGOAL_THEN
     `(a:I->beal_pc_samples->K) i w IN ring_carrier k /\
      (f:J->I->beal_pc_samples->K) y i w IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_DELETE] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `S:J->bool`; `\j:J. (f:J->I->beal_pc_samples->K) j i w`]
     RING_SUM) THEN
    DISCH_TAC THEN RING_TAC]);;

(* Rearrange the cipher row to isolate the endpoint coefficient *)
let BEAL_CAL_TAPER_CIPHER_GAP = prove
 (`!k emb v kappa
    (Z:beal_sm_cx)
    W s (q:num) A st H (N:num) z U t j (n:num) y l.
        beal_sm_scaled_model k v kappa Z /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (\i. beal_packet_assign (beal_cal_state_ix s A)
                                            (beal_cal_state_p st)) z /\
        j IN A /\ n < q /\ y IN ixnums 2 /\
        (!i. i IN beal_cal_letter (beal_spectral_input_m s) /\
             ~(i = beal_cal_taper_endpoint y)
             ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W
                   (beal_angle_cut (beal_packet_angle (beal_cal_state_p st)))
                   H N
                   (\ix w. beal_cal_state_resp k s q A st
                             (beal_cal_act_pure k s U t) j n (z ix w) i)) /\
        l IN beal_cal_x_coord (beal_spectral_input_m s)
        ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W
              (beal_angle_cut (beal_packet_angle (beal_cal_state_p st)))
              H N
              (\ix w. ring_sub k
                        (beal_cal_state_x k s q A st j n (z ix w) (ixinl l))
                        (ring_mul k
                           (beal_cal_mat_vec2
                              (beal_spectral_input_l_ix s l) y)
                           (beal_cal_state_x k s q A st j n (z ix w)
                                             (ixinr y))))`,
  REPEAT GEN_TAC THEN INTRO_TAC "sm fld inp fin st wld val j n y res l" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  (* the responses of the pure action at the letters of X *)
  SUBGOAL_THEN
   `(!x. beal_cal_state_resp k s q A st (beal_cal_act_pure k s U t) j n x
           (ixinl (ixinl l)) =
         ring_sub k (beal_cal_state_x k s q A st j n x (ixinl l))
           (ring_sum k (ixnums 2)
              (\c. ring_mul k
                     (beal_cal_mat_vec2 (beal_spectral_input_l_ix s l) c)
                     (beal_cal_state_x k s q A st j n x (ixinr c))))) /\
    (!x c. c IN ixnums 2
           ==> beal_cal_state_resp k s q A st (beal_cal_act_pure k s U t)
                 j n x (ixinl (ixinr c)) =
               beal_cal_state_x k s q A st j n x (ixinr c))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_CAL_STATE_RESP_PURE; beal_cal_letter; beal_cal_coord;
                 TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE; beal_cal_cipher_val;
                 RING_OF_INTEGERS] THEN
    ASM_SMT_TAC[RING_SUM_RING_OF_INTEGERS; RING_MUL; RING_OF_INTEGERS; BEAL_CAL_STATE_X;
      BEAL_CAL_L_VEC2_INTEGER];
    ALL_TAC] THEN
  (* the row of the cipher at the letter l, from the reserve *)
  USE_THEN "res" (MP_TAC o SPEC `ixinl (ixinl l):idx`) THEN
  REWRITE_TAC[beal_cal_letter; beal_cal_coord; TR_BASIC_IXINL_IN_IXSUM;
              beal_cal_taper_endpoint; TR_BASIC_IXSUM_INJ] THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  (* the other coefficient of the row is a tap of the reserve too *)
  MATCH_MP_TAC(INST_TYPE [`:idx`,`:J`] BEAL_CAL_TAPER_TAP_MOD_ISOLATE) THEN
  MAP_EVERY EXISTS_TAC
   [`ixnums 2`;
    `\c ix w. ring_mul k (beal_cal_mat_vec2 (beal_spectral_input_l_ix s l) c)
                (beal_cal_state_x k s q A st j n
                   ((z:beal_sm_value)
                    ix w) (ixinr c))`;
    `y:idx`] THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXNUMS; BEAL_CAL_STATE_X] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_OF_INTEGERS; BEAL_CAL_STATE_X;
      BEAL_CAL_L_VEC2_INTEGER];
    ALL_TAC] THEN
  X_GEN_TAC `c:idx` THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_MUL_LEFT THEN
  ASM_SIMP_TAC[BEAL_CAL_L_VEC2_INTEGER] THEN
  REMOVE_THEN "res" (MP_TAC o SPEC `ixinl (ixinr c):idx`) THEN
  ASM_SIMP_TAC[beal_cal_letter; beal_cal_coord; TR_BASIC_IXINL_IN_IXSUM; beal_cal_taper_endpoint;
    TR_BASIC_IXSUM_INJ]);;

(* A residue from a residue and a sector tap of the difference, over         *)
(* variables: a world that has the residue of a in the focus of a probe P    *)
(* below the tap at H, and the tap of a - b at H modulo N, has the residue   *)
(* of b (BEAL_PC_WORLD_HAS_TAP_MOD_HAS_RESIDUE,                              *)
(* BEAL_PC_WORLD_HAS_RESIDUE_SUB and a - (a - b) = b in k)                   *)
let BEAL_CAL_TAPER_HAS_RESIDUE_GAP = prove
 (`!(L:beal_series) (k:K ring) (N:num) W c H P a b.
        beal_pc_series L /\ number_field k /\ ~(N = 0) /\
        beal_pc_probe L (beal_cut_j c)
          (\i. ring_additive_group (beal_stap_mod_ring k N)) P /\
        beal_pc_probe_le P
          (beal_pc_probe_tap L (beal_cut_j c)
             (\i. ring_additive_group (beal_stap_mod_ring k N))
             (beal_cone_up H)) /\
        (!i w. a i w IN ring_carrier (ring_of_integers k)) /\
        (!i w. b i w IN ring_carrier (ring_of_integers k)) /\
        beal_pc_world_has_residue k N W
          (beal_pc_probe_focus L (beal_cut_j c)
             (\i. ring_additive_group (beal_stap_mod_ring k N))
             P (beal_cut_i c) (vec 0)) a /\
        beal_pc_world_has_tap_mod L k W c H N
          (\i w. ring_sub k (a i w) (b i w))
        ==> beal_pc_world_has_residue k N W
              (beal_pc_probe_focus L (beal_cut_j c)
                 (\i. ring_additive_group (beal_stap_mod_ring k N))
                 P (beal_cut_i c) (vec 0)) b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:K ring`; `N:num`; `W:beal_pc_world`; `beal_cut_i c`;
    `beal_pc_probe_focus (L:beal_series) (beal_cut_j c)
       (\i. ring_additive_group (beal_stap_mod_ring (k:K ring) N))
       P (beal_cut_i c) (vec 0)`;
    `a:I->beal_pc_samples->K`;
    `\(i:I) (w:beal_pc_samples). ring_sub (k:K ring) (a i w) (b i w)`]
   BEAL_PC_WORLD_HAS_RESIDUE_SUB) THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_FOCUS] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_SUB; RING_OF_INTEGERS; BEAL_PC_WORLD_HAS_TAP_MOD_HAS_RESIDUE; DIVIDES_REFL];
      ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:I`; `w:beal_pc_samples`] THEN
  SUBGOAL_THEN
   `(a:I->beal_pc_samples->K) i w IN ring_carrier k /\
    (b:I->beal_pc_samples->K) i w IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; RING_TAC]);;

(* The endpoint response gets all taper jets *)
let BEAL_CAL_TAPER_HARVEST = prove
 (`!k emb v kappa
    (Z:beal_sm_cx)
    W s (q:num) A st H (N:num) J z U t j (n:num) y d.
        beal_sm_scaled_model k v kappa Z /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_sm_taper_pack k v Z (beal_packet_angle (beal_cal_state_p st))
          (beal_cal_state_band s st) H N J /\
        &0 < H /\
        ring_divides (ring_of_integers k)
          (ring_of_num (ring_of_integers k)
             (tr_arith_fin_place_res_prime k v))
          (beal_packet_stage_delta
             (beal_packet_stage (beal_cal_state_p st))) /\
        beal_pc_world_sees W (beal_cal_taper_tint k s q A st Z H) z /\
        j IN A /\ n < q /\ y IN ixnums 2 /\
        beal_cal_taper_aux k s v y /\
        beal_pc_world_has_tap_mod (beal_sm_series Z) k W
          (beal_angle_cut (beal_packet_angle (beal_cal_state_p st)))
          d 0
          (\ix w. beal_cal_state_resp k s q A st
                    (beal_cal_act_pure k s U t) j n (z ix w)
                    (beal_cal_taper_endpoint y)) /\
        (!i. i IN beal_cal_letter (beal_spectral_input_m s) /\
             ~(i = beal_cal_taper_endpoint y)
             ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W
                   (beal_angle_cut (beal_packet_angle (beal_cal_state_p st)))
                   H N
                   (\ix w. beal_cal_state_resp k s q A st
                             (beal_cal_act_pure k s U t) j n (z ix w) i))
        ==> beal_pc_world_has_residue k N W
              (beal_pc_probe_focus (beal_sm_series Z)
                 (beal_angle_mid (beal_packet_angle (beal_cal_state_p st)))
                 (\z. ring_additive_group (beal_stap_mod_ring k N))
                 (beal_cal_taper_crop k Z q
                    (beal_packet_angle (beal_cal_state_p st)) H N J n d)
                 (beal_angle_all (beal_packet_angle (beal_cal_state_p st)))
                 (vec 0))
              (\ix w. beal_cal_state_resp k s q A st
                        (beal_cal_act_pure k s U t) j n (z ix w)
                        (beal_cal_taper_endpoint y))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FIN_PLACE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_TAPER_PACK_NE_ZERO) THEN
  (* the world and the typing of z, from the reading tint *)
  MP_TAC(SPEC_ALL BEAL_CAL_TAPER_TINT_SEES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the endpoint response is the reserve coordinate y of X *)
  SUBGOAL_THEN
   `!x. beal_cal_state_resp k s q A st (beal_cal_act_pure k s U t) j n x
          (beal_cal_taper_endpoint y) =
        beal_cal_state_x k s q A st j n x (ixinr y)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[BEAL_CAL_STATE_RESP_PURE; BEAL_CAL_TAPER_ENDPOINT; beal_cal_taper_endpoint;
      TR_BASIC_IXCASE];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CAL_TAPER_HAS_CROP THEN
  MAP_EVERY EXISTS_TAC [`v:complex->bool`; `kappa:real`; `beal_cal_state_band s st`] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `ta:complex->complex` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_INPUT_SLOT_IX) THEN
  ASM_REWRITE_TAC[GSYM BEAL_CAL_X_COORD_ROWS] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC BEAL_CAL_TAPER_HAS_PIECE_OF_UNIT THEN
  MAP_EVERY EXISTS_TAC
   [`v:complex->bool`; `kappa:real`; `beal_cal_state_band s st`; `d:real`;
    `beal_cal_mat_vec2
       (beal_spectral_input_l_ix s (beal_spectral_input_slot_ix s ta)) y`] THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `emb:(complex->bool)->complex->real`; `s:beal_input`;
    `beal_spectral_input_slot_ix s ta`; `y:idx`] BEAL_CAL_L_VEC2_INTEGER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_CAL_TAPER_AUX_UNIT_SLOT] THEN
  (* BEAL_CAL_TAPER_PRIMED, and the tap of the cipher row at the slot *)
  REWRITE_TAC[GSYM BEAL_ANGLE_CUT_J; GSYM BEAL_ANGLE_CUT_I] THEN
  MATCH_MP_TAC BEAL_CAL_TAPER_HAS_RESIDUE_GAP THEN EXISTS_TAC `H:real` THEN
  MP_TAC(SPEC_ALL BEAL_CAL_TAPER_PRIMED) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> EXISTS_TAC(rand(concl th)) THEN ASSUME_TAC th) THEN
  MP_TAC(INST [`beal_spectral_input_slot_ix s ta`,`l:idx`]
    (SPEC_ALL BEAL_CAL_TAPER_CIPHER_GAP)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  ASM_SIMP_TAC[BEAL_ANGLE_CUT_I; BEAL_ANGLE_CUT_J; BEAL_CAL_TAPER_PIECE;
               BEAL_CAL_TAPER_PIECE_LE; BEAL_CAL_STATE_X] THEN
  ASM_SMT_TAC[RING_MUL; RING_OF_INTEGERS; BEAL_CAL_STATE_X]);;

type_invention_error := false;;
