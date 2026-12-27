(* ========================================================================= *)
(* The core of the width step in a world of a scaled model at kappa = 0: the *)
(* reserve taps supply the prefixes at the flat gradient                     *)
(* (BEAL_WIDTH_RUN_PREFIXES_ZERO), the cross terms of the expanded outputs   *)
(* are tapped by the input gradients (BEAL_WIDTH_RUN_LOADED_OUT_SUB,         *)
(* _ROW_IFF), the markers of the expanded leaves realize the same profiles   *)
(* as those of the old leaves (BEAL_WIDTH_RUN_LOADED_REALIZES_PROFILE_IFF),  *)
(* and so the core at increased width is equivalent to the old request in    *)
(* presence of the gradient digit taps (BEAL_WIDTH_RUN_LOADED_CORE_IFF).     *)
(*                                                                           *)
(* Encoding (that of Beal/beal_packet_sees.ml, Beal/beal_width_prefixes.ml). *)
(* - The scaled model is Z:beal_sm with beal_sm_scaled_model k v (&0) Z (it  *)
(*   contains number_field k and the place v); the series is                 *)
(*   beal_sm_series Z, W a world of it, and x is                             *)
(*   x:beal_sm_iota->(B,beal_sm_iota)beal_pc_samples->idx with beal_pc_val   *)
(*   (\z. beal_packet_assign A (beal_width_run_large k D P r)) x (its values *)
(*   are assignments of the large packet). The predicates                    *)
(*   beal_width_run_loaded, beal_width_run_prefixes of                       *)
(*   Beal/beal_width_prefixes.ml are taken at the series beal_sm_series Z.   *)
(* - The reading of a test t on the environment E of a packet is             *)
(*   beal_wp_test_read k v (&0) Z E t (Beal/beal_window_price_read.ml).      *)
(* - The window laws of the model are the hypothesis                         *)
(*   beal_sm_window_laws k v (&0) Z:                                         *)
(*   BEAL_WIDTH_RUN_LOADED_REALIZES_PROFILE_IFF and                          *)
(*   BEAL_WIDTH_RUN_LOADED_CORE_IFF have it, the other statements do not.    *)
(* - The tap statements are beal_pc_world_has_tap_mod (beal_sm_series Z) k W *)
(*   (beal_angle_cut (beal_width_setup_angle P)) t 0 y, the profile          *)
(*   statements beal_sm_realizes_profile k Z W c f y with a cut              *)
(*   c = beal_cut_full (..) and f = beal_band_up bn (&0) top (the band is    *)
(*   the variable bn: I is a HOL constant).                                  *)
(* - An automorphism of the field is sg in the carrier of                    *)
(*   galois_group (subfield_generated k {},k) I, and its action on y is sg y *)
(*   (as the slots of Beal/beal_packet.ml).                                  *)
(* - A coordinate is j:num with j < beal_width_setup_q P; a vector of        *)
(*   integers on A is u:idx->K, integral on A. Arithmetic of integers is     *)
(*   written in the ring ring_of_integers k, as in                           *)
(*   Beal/beal_width_algebra.ml (BEAL_WIDTH_SETUP_GATE_MIX); its operations  *)
(*   are those of k (RING_OF_INTEGERS).                                      *)
(* - Every statement about a run has the validity of the scaled model, the   *)
(*   world, the setup, the run and the typing of x as hypotheses.            *)
(* - BEAL_WIDTH_RUN_D_NE (D is not zero in the ring of integers) is stated   *)
(*   for a number field and a valid setup.                                   *)
(* Inputs: Beal/beal_width_prefixes.ml (beal_width_run_loaded,               *)
(* beal_width_run_prefixes, beal_width_run_ori, beal_width_run_pfx,          *)
(* beal_width_run_mask); Beal/beal_packet_sees.ml (BEAL_PACKET_SEES_TAPS,    *)
(* BEAL_PACKET_SEES_MARKERS); Beal/beal_scaled_model_profile_closure.ml      *)
(* (BEAL_SM_REALIZES_PROFILE_UP_OF_EXACT, _SUB, _ADD, _SMUL_IFF; through it  *)
(* Beal/beal_profile_rules.ml: beal_sm_window_laws);                         *)
(* Beal/beal_probe_calculus_tap_matrix.ml                                    *)
(* (BEAL_PC_WORLD_HAS_TAP_MOD_MUL_VEC_IFF).                                  *)
(* Used in Beal/beal_width_step.ml (BEAL_WIDTH_RUN_PREFIXES_ZERO,            *)
(* BEAL_WIDTH_RUN_LOADED_CORE_IFF, BEAL_WIDTH_RUN_SETTING).                  *)
(* Lemmas: BEAL_WIDTH_CORE_OUT (the outputs of the old and of the large      *)
(* packet at an assignment: BEAL_WIDTH_SETUP_GATE_MIX), _ARITH, _ROW_ARITH   *)
(* (ring identities), _ROW (beal_packet_row with the operations of the       *)
(* field), _SIG (the signal of the large packet is D times the old one plus  *)
(* the low signal), _GALOIS (an element of the Galois group is a ring map    *)
(* that fixes the numerals and preserves the integers), _ORI_LOCAL (the      *)
(* unexpanded part is a local map of the environments),                      *)
(* BEAL_WIDTH_RUN_SETTING (the typing facts of a run: the number field, the  *)
(* series, the finite index sets, the two packets and their environments).   *)
(* The proofs cite BEAL_WIDTH_PREFIXES_LETTER of                             *)
(* Beal/beal_width_prefixes.ml.                                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_width_prefixes.ml";;
needs "Beal/beal_packet_sees.ml";;
needs "Beal/beal_scaled_model_profile_closure.ml";;
needs "Beal/beal_probe_calculus_tap_matrix.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The setting of a run in one laboratory: the typing facts of the model,   *)
(* the setup and the two packets of the run                                 *)
let BEAL_WIDTH_RUN_SETTING = prove
 (`!(k:K ring) v (Z:beal_sm) D P A r.
        beal_sm_scaled_model k v (&0) Z /\
        beal_width_setup k D P /\ beal_width_run k P A r
        ==> number_field k /\ beal_pc_series (beal_sm_series Z) /\ FINITE A /\
            FINITE (beal_width_low_iota (beal_width_setup_l P)) /\
            beal_width_low k D (beal_width_setup_l P) /\
            beal_packet k (beal_width_setup_q P) A
                        (beal_width_run_large k D P r) /\
            FINITE (beal_cone_env_carrier
                      (beal_packet_env A (beal_width_run_large k D P r))) /\
            ~(beal_cone_env_carrier
                (beal_packet_env A (beal_width_run_large k D P r)) = {}) /\
            beal_pc_envs
              (\z:beal_sm_iota.
                  beal_packet_env A (beal_width_run_large k D P r)) /\
            beal_packet k (beal_width_setup_q P) A (beal_width_run_old k P r) /\
            FINITE (beal_cone_env_carrier
                      (beal_packet_env A (beal_width_run_old k P r))) /\
            ~(beal_cone_env_carrier
                (beal_packet_env A (beal_width_run_old k P r)) = {})`,
  ASM_SMT_TAC[BEAL_SM_NUMBER_FIELD; BEAL_WIDTH_RUN_FINITE; BEAL_WIDTH_SETUP_LOW;
    BEAL_WIDTH_RUN_LARGE; BEAL_WIDTH_RUN_OLD; beal_pc_envs; BEAL_SM_SERIES; BEAL_WIDTH_LOW_FIN;
    BEAL_PACKET_ENV_FINITE]);;

(* The reserve taps supply prefixes at the flat gradient *)
let BEAL_WIDTH_RUN_PREFIXES_ZERO = prove
 (`!(k:K ring) v (Z:beal_sm) W D P A r x.
        beal_sm_scaled_model k v (&0) Z /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_width_setup k D P /\ beal_width_run k P A r /\
        beal_pc_val
          (\z. beal_packet_assign A (beal_width_run_large k D P r)) x /\
        beal_pc_world_sees W
          (beal_wp_test_read k v (&0) Z
             (beal_packet_env A (beal_width_run_large k D P r))
             (beal_width_run_reserve k D P A r)) x
        ==> beal_width_run_prefixes (beal_sm_series Z) k D P A r W x (&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_RUN_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_POS) THEN
  FIRST_X_ASSUM(MP_TAC o check
   (free_in `beal_width_run_reserve (k:K ring) D P A r` o concl)) THEN
  ASM_SIMP_TAC[beal_width_run_reserve; BEAL_PACKET_SEES_TAPS; BEAL_WIDTH_RUN_LARGE_CLAUSES] THEN
  STRIP_TAC THEN
  REWRITE_TAC[beal_width_run_prefixes] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_width_run_mask; BEAL_WIDTH_OG_ZERO; beal_width_run_pfx] THEN
  SUBGOAL_THEN
   `beal_pc_world_has_tap_mod (beal_sm_series (Z:beal_sm)) (k:K ring)
      (W:beal_sm_world)
      (beal_angle_cut (beal_width_setup_angle P))
      (beal_width_run_hh r) (D EXP 2)
      (\z w. beal_packet_out k (beal_width_setup_q P) A
               (beal_width_run_large k D P r) a (beal_width_setup_slot P n)
               ((x:beal_sm_value) z w))` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`beal_sm_series (Z:beal_sm)`; `k:K ring`; `W:beal_sm_world`;
      `beal_angle_cut (beal_width_setup_angle (P:beal_width_setup))`;
      `beal_width_run_hh (r:beal_width_run)`; `D EXP 2`; `A:idx->bool`;
      `beal_width_run_b (r:beal_width_run)`;
      `\(z:beal_sm_iota) (w:beal_sm_samples) (a':idx).
          beal_packet_out (k:K ring) (beal_width_setup_q P) A
            (beal_width_run_large k D P r) a' (beal_width_setup_slot P n)
            ((x:beal_sm_value) z w)`] BEAL_PC_WORLD_HAS_TAP_MOD_MUL_VEC_IFF) THEN
    ASM_REWRITE_TAC[BEAL_PACKET_OUT] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[BEAL_WIDTH_RUN_B; BEAL_WIDTH_RUN_UNIT];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    X_GEN_TAC `b:idx` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`b:idx`; `beal_width_setup_slot (P:beal_width_setup) n`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[BEAL_WIDTH_SETUP_SLOT_LT];
      ALL_TAC] THEN
    REWRITE_TAC[beal_packet_row] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN MAP_EVERY X_GEN_TAC
     [`z:beal_sm_iota`; `w:beal_sm_samples`] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_RING_OF_INTEGERS o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_MUL; BEAL_PACKET_OUT; BEAL_WIDTH_RUN_B];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `k:K ring`; `W:beal_sm_world`;
    `beal_angle_cut (beal_width_setup_angle (P:beal_width_setup))`;
    `beal_width_run_hh (r:beal_width_run)`; `D EXP 2`;
    `\(z:beal_sm_iota) (w:beal_sm_samples).
        beal_packet_out (k:K ring) (beal_width_setup_q P) A
          (beal_width_run_large k D P r) a (beal_width_setup_slot P n)
          ((x:beal_sm_value) z w)`;
    `\z:beal_sm_iota. ring_additive_group
        (beal_width_low_prefix (k:K ring) (beal_width_setup_l P) i
           (n DIV beal_width_setup_q P))`;
    `\z:beal_sm_iota. beal_width_low_clip (k:K ring) (beal_width_setup_l P) i
           (n DIV beal_width_setup_q P)`]
    BEAL_PC_WORLD_HAS_TAP_MOD_SEND) THEN
  ASM_REWRITE_TAC[BEAL_ANGLE_CUT_I; BEAL_ANGLE_CUT_J] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `D:num`; `beal_width_setup_l (P:beal_width_setup)`; `i:idx`;
    `n DIV beal_width_setup_q (P:beal_width_setup)`]
    (INST_TYPE [`:beal_sm_iota`,`:I`] BEAL_WIDTH_PREFIXES_GROUPS)) THEN
  ASM_SMT_TAC[BEAL_WIDTH_LOW_CLIP; GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP;
    RING_HOMOMORPHISM_MUL; RING_OF_NUM; RING_HOMOMORPHISM_RING_OF_NUM; RING_OF_INTEGERS;
    BEAL_WIDTH_LOW_PREFIX_CHAR; RDIV_LT_EQ; beal_width_setup_n; RING_MUL_LZERO;
    BEAL_WIDTH_LOW_CLIP_IN]);;

let BEAL_WIDTH_RUN_D_NE = prove
 (`!(k:K ring) D P.
        number_field k /\ beal_width_setup k D P
        ==> ~(ring_of_num (ring_of_integers k) D =
              ring_0 (ring_of_integers k))`,
  ASM_SMT_TAC[number_field; RING_OF_INTEGERS; RING_CHAR_EQ_0; BEAL_WIDTH_SETUP_LOW;
    BEAL_WIDTH_LOW_GT]);;

(* The outputs of the old and of the large packet at the letters of an      *)
(* assignment: BEAL_WIDTH_SETUP_GATE_MIX at the two expanded leaves         *)
let BEAL_WIDTH_CORE_OUT = prove
 (`!(k:K ring) D P A r a (j:num) z.
        number_field k /\ beal_width_setup k D P /\ beal_width_run k P A r /\
        a IN A /\ j < beal_width_setup_q P /\
        z IN beal_packet_assign A (beal_width_run_large k D P r)
        ==> beal_packet_out k (beal_width_setup_q P) A
              (beal_width_run_old k P r) a j (beal_width_run_ori A z) =
            beal_packet_stage_gate k (beal_width_setup_q P)
              (beal_width_setup_stage k P)
              (beal_packet_leaf_sig (beal_width_run_l r a)
                 (ixfst (beal_packet_letter A z a F)))
              (beal_packet_leaf_sig (beal_width_run_l r a)
                 (ixfst (beal_packet_letter A z a T))) j /\
            beal_packet_out k (beal_width_setup_q P) A
              (beal_width_run_large k D P r) a j z =
            ring_add (ring_of_integers k)
              (ring_add (ring_of_integers k)
                 (ring_mul (ring_of_integers k)
                    (ring_pow (ring_of_integers k)
                              (ring_of_num (ring_of_integers k) D) 2)
                    (beal_packet_stage_gate k (beal_width_setup_q P)
                       (beal_width_setup_stage k P)
                       (beal_packet_leaf_sig (beal_width_run_l r a)
                          (ixfst (beal_packet_letter A z a F)))
                       (beal_packet_leaf_sig (beal_width_run_l r a)
                          (ixfst (beal_packet_letter A z a T))) j))
                 (ring_mul (ring_of_integers k)
                    (ring_of_num (ring_of_integers k) D)
                    (beal_packet_stage_gate k (beal_width_setup_q P)
                       (beal_width_setup_stage k P)
                       (beal_packet_leaf_sig (beal_width_run_l r a)
                          (ixfst (beal_packet_letter A z a F)))
                       (beal_width_low_signal k (beal_width_setup_l P)
                          (beal_width_setup_q P)
                          (ixsnd (beal_packet_letter A z a T))) j)))
              (beal_packet_stage_gate k (beal_width_setup_q P)
                 (beal_width_setup_stage k P)
                 (beal_width_low_signal k (beal_width_setup_l P)
                    (beal_width_setup_q P)
                    (ixsnd (beal_packet_letter A z a F)))
                 (beal_width_setup_mix k D P
                    (beal_packet_leaf_sig (beal_width_run_l r a)
                       (ixfst (beal_packet_letter A z a T)))
                    (ixsnd (beal_packet_letter A z a T))) j)`,
  ASM_SMT_TAC[BEAL_WIDTH_RUN_FINITE; beal_packet_out; BEAL_WIDTH_RUN_LARGE_CLAUSES;
    BEAL_WIDTH_RUN_OLD_CLAUSES; BEAL_WIDTH_SETUP_EXPAND_CLAUSES; BEAL_WIDTH_RUN_ORI_LETTER;
    BEAL_WIDTH_SETUP_GATE_MIX; BEAL_WIDTH_PREFIXES_LETTER]);;

(* The ring identity behind BEAL_WIDTH_RUN_LOADED_OUT_SUB *)
let BEAL_WIDTH_CORE_ARITH = prove
 (`!(k:K ring) d2 d g1 g2 g3.
        d2 IN ring_carrier (ring_of_integers k) /\
        d IN ring_carrier (ring_of_integers k) /\
        g1 IN ring_carrier (ring_of_integers k) /\
        g2 IN ring_carrier (ring_of_integers k) /\
        g3 IN ring_carrier (ring_of_integers k)
        ==> ring_sub (ring_of_integers k)
              (ring_add (ring_of_integers k)
                 (ring_add (ring_of_integers k)
                    (ring_mul (ring_of_integers k) d2 g1)
                    (ring_mul (ring_of_integers k) d g2)) g3)
              (ring_mul (ring_of_integers k) d2 g1) =
            ring_add k (ring_mul (ring_of_integers k) d g2) g3`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_OF_INTEGERS] THEN
  SUBGOAL_THEN
   `(d2:K) IN ring_carrier k /\ d IN ring_carrier k /\
    g1 IN ring_carrier k /\ g2 IN ring_carrier k /\ g3 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  RING_TAC);;

(* The cross terms are tapped by the input gradients *)
let BEAL_WIDTH_RUN_LOADED_OUT_SUB = prove
 (`!(k:K ring) v (Z:beal_sm) W D P A r x s t a (j:num).
        beal_sm_scaled_model k v (&0) Z /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_width_setup k D P /\ beal_width_run k P A r /\
        beal_pc_val
          (\z. beal_packet_assign A (beal_width_run_large k D P r)) x /\
        beal_width_run_loaded (beal_sm_series Z) k D P A r W x s /\
        t <= beal_width_run_hh r /\ a IN A /\ j < beal_width_setup_q P
        ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W
              (beal_angle_cut (beal_width_setup_angle P)) t 0
              (\z w. ring_sub (ring_of_integers k)
                       (beal_packet_out k (beal_width_setup_q P) A
                          (beal_width_run_large k D P r) a j (x z w))
                       (ring_mul (ring_of_integers k)
                          (ring_pow (ring_of_integers k)
                             (ring_of_num (ring_of_integers k) D) 2)
                          (beal_packet_out k (beal_width_setup_q P) A
                             (beal_width_run_old k P r) a j
                             (beal_width_run_ori A (x z w)))))`,
  let bot_tac b f =
    MP_TAC(ISPECL
     [`beal_sm_series (Z:beal_sm)`; `k:K ring`; `D:num`;
      `P:beal_width_setup`; `A:idx->bool`; `r:beal_width_run`; `W:beal_sm_world`;
      `x:beal_sm_value`; `s:real`;
      `a:idx`; b; f] BEAL_WIDTH_RUN_LOADED_BOTTOM) THEN
    ASM_REWRITE_TAC[] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_FINITE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_NONNEG) THEN
  SUBGOAL_THEN
   `!(z:beal_sm_iota) (w:beal_sm_samples).
        (x:beal_sm_value) z w IN
        beal_packet_assign A (beal_width_run_large (k:K ring) D P r)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pc_val];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `k:K ring`; `W:beal_sm_world`;
    `beal_width_setup_angle (P:beal_width_setup)`; `&0`;
    `&2 * beal_width_run_hh (r:beal_width_run)`; `t:real`;
    `\(z:beal_sm_iota) (w:beal_sm_samples).
        beal_packet_leaf_sig (beal_width_run_l (r:beal_width_run) a)
          (ixfst (beal_packet_letter A
            ((x:beal_sm_value) z w)
            a F)):num->K`;
    `\(z:beal_sm_iota) (w:beal_sm_samples).
        beal_width_low_signal (k:K ring) (beal_width_setup_l P)
          (beal_width_setup_q P)
          (ixsnd (beal_packet_letter A
            ((x:beal_sm_value) z w)
            a T))`;
    `\(u:num->K) (v:num->K).
        ring_mul (ring_of_integers (k:K ring))
          (ring_of_num (ring_of_integers k) D)
          (beal_packet_stage_gate k (beal_width_setup_q P)
             (beal_width_setup_stage k P) u v j)`]
    BEAL_WIDTH_SIDE_COMBINE_EXACT) THEN
  ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; BEAL_PACKET_STAGE_GATE] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [bot_tac `F`
       `\y:idx. beal_packet_leaf_sig (beal_width_run_l (r:beal_width_run) a)
                  (ixfst y):num->K`;
      ASM_SIMP_TAC[BEAL_WIDTH_RUN_LOADED_LOW];
      ASM_REAL_ARITH_TAC];
    DISCH_THEN(LABEL_TAC "first")] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `k:K ring`; `W:beal_sm_world`;
    `beal_width_setup_angle (P:beal_width_setup)`;
    `&2 * beal_width_run_hh (r:beal_width_run)`; `&0`; `t:real`;
    `\(z:beal_sm_iota) (w:beal_sm_samples).
        beal_width_low_signal (k:K ring) (beal_width_setup_l P)
          (beal_width_setup_q P)
          (ixsnd (beal_packet_letter A
            ((x:beal_sm_value) z w)
            a F))`;
    `\(z:beal_sm_iota) (w:beal_sm_samples).
        beal_width_setup_mix (k:K ring) D P
          (beal_packet_leaf_sig (beal_width_run_l (r:beal_width_run) a)
            (ixfst (beal_packet_letter A
              ((x:beal_sm_value) z w)
              a T)))
          (ixsnd (beal_packet_letter A (x z w) a T))`;
    `\(u:num->K) (v:num->K).
        beal_packet_stage_gate (k:K ring) (beal_width_setup_q P)
             (beal_width_setup_stage k P) u v j`]
    BEAL_WIDTH_SIDE_COMBINE_EXACT) THEN
  ASM_SIMP_TAC[BEAL_PACKET_STAGE_GATE] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_WIDTH_RUN_LOADED_LOW];
      bot_tac `T`
       `\y:idx. beal_width_setup_mix (k:K ring) D P
                  (beal_packet_leaf_sig (beal_width_run_l (r:beal_width_run) a)
                     (ixfst y)) (ixsnd y)`;
      ASM_REAL_ARITH_TAC];
    DISCH_THEN(LABEL_TAC "second")] THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_ADD; BEAL_WIDTH_CORE_OUT; RING_POW; RING_OF_NUM;
    BEAL_PACKET_STAGE_GATE; BEAL_WIDTH_CORE_ARITH]);;

(* The row of the large packet against the row of the old one (the sum      *)
(* identity in BEAL_WIDTH_RUN_LOADED_ROW_IFF), over any ring                *)
let BEAL_WIDTH_CORE_ROW_ARITH = prove
 (`!(R:K ring) (A:idx->bool) u ol oo d.
        FINITE A /\ d IN ring_carrier R /\
        (!a. a IN A
             ==> u a IN ring_carrier R /\ ol a IN ring_carrier R /\
                 oo a IN ring_carrier R)
        ==> ring_sum R A (\a. ring_mul R (u a) (ol a)) =
            ring_add R
              (ring_sum R A
                 (\a. ring_mul R (u a)
                        (ring_sub R (ol a) (ring_mul R d (oo a)))))
              (ring_mul R d (ring_sum R A (\a. ring_mul R (u a) (oo a))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!a:idx. a IN A
            ==> ring_mul R ((u:idx->K) a) (oo a) IN ring_carrier R /\
                ring_mul R (u a) (ring_sub R (ol a) (ring_mul R d (oo a))) IN
                ring_carrier R /\
                ring_mul R d (ring_mul R (u a) (oo a)) IN ring_carrier R`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_MUL; RING_SUB]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_SUM_LMUL; GSYM RING_SUM_ADD] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `a:idx`)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN RING_TAC);;

(* beal_packet_row with the operations of the field (the form of the laws   *)
(* of sector taps)                                                          *)
let BEAL_WIDTH_CORE_ROW = prove
 (`!(k:K ring) q A P u (j:num) z.
        (!a. a IN A ==> u a IN ring_carrier (ring_of_integers k))
        ==> beal_packet_row k q A P u j z =
            ring_sum k A
              (\a. ring_mul k (u a) (beal_packet_out k q A P a j z))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_packet_row] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_RING_OF_INTEGERS o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; BEAL_PACKET_OUT];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_OF_INTEGERS]]);;

let BEAL_WIDTH_RUN_LOADED_ROW_IFF = prove
 (`!(k:K ring) v (Z:beal_sm) W D P A r x s t u (j:num).
        beal_sm_scaled_model k v (&0) Z /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_width_setup k D P /\ beal_width_run k P A r /\
        beal_pc_val
          (\z. beal_packet_assign A (beal_width_run_large k D P r)) x /\
        beal_width_run_loaded (beal_sm_series Z) k D P A r W x s /\
        t <= beal_width_run_hh r /\
        (!a. a IN A ==> u a IN ring_carrier (ring_of_integers k)) /\
        j < beal_width_setup_q P
        ==> (beal_pc_world_has_tap_mod (beal_sm_series Z) k W
               (beal_angle_cut (beal_width_setup_angle P)) t 0
               (\z w. beal_packet_row k (beal_width_setup_q P) A
                        (beal_width_run_large k D P r) u j (x z w)) <=>
             beal_pc_world_has_tap_mod (beal_sm_series Z) k W
               (beal_angle_cut (beal_width_setup_angle P)) t 0
               (\z w. beal_packet_row k (beal_width_setup_q P) A
                        (beal_width_run_old k P r) u j
                        (beal_width_run_ori A (x z w))))`,
  let osv = `\(a:idx) (z:beal_sm_iota) (w:beal_sm_samples).
        ring_sub (k:K ring)
          (beal_packet_out k (beal_width_setup_q P) A
             (beal_width_run_large k D P r) a j
             ((x:beal_sm_value) z w))
          (ring_mul k (ring_pow k (ring_of_num k D) 2)
             (beal_packet_out k (beal_width_setup_q P) A
                (beal_width_run_old k P r) a j
                (beal_width_run_ori A (x z w))))` in
  let hsv = `\(z:beal_sm_iota) (w:beal_sm_samples).
        ring_sum (k:K ring) A
          (\a. ring_mul k (u a)
            (ring_sub k
              (beal_packet_out k (beal_width_setup_q P) A
                 (beal_width_run_large k D P r) a j
                 ((x:beal_sm_value) z w))
              (ring_mul k (ring_pow k (ring_of_num k D) 2)
                 (beal_packet_out k (beal_width_setup_q P) A
                    (beal_width_run_old k P r) a j
                    (beal_width_run_ori A (x z w))))))` in
  let serv = `beal_sm_series (Z:beal_sm)`
  and wv' = `W:beal_sm_world`
  and cutv = `beal_angle_cut (beal_width_setup_angle (P:beal_width_setup))` in
  let htm = `beal_pc_world_has_tap_mod:
     (beal_sm_iota)net#(beal_sm_iota->beal_pmb)->K ring->
     beal_sm_world->beal_cut->real->num->
     (beal_sm_iota->beal_sm_samples->K)->bool` in
  let mk_htm v = list_mk_comb(htm,[serv; `k:K ring`; wv'; cutv; `t:real`; `0`; v]) in
  let pvv = `\(z:beal_sm_iota) (w:beal_sm_samples).
        ring_sum (k:K ring) A
          (\a. ring_mul k (u a)
              (beal_packet_out k (beal_width_setup_q P) A
                 (beal_width_run_large k D P r) a j
                 ((x:beal_sm_value) z w)))` in
  let rvv = `\(z:beal_sm_iota) (w:beal_sm_samples).
        ring_sum (k:K ring) A
          (\a. ring_mul k (u a)
              (beal_packet_out k (beal_width_setup_q P) A
                 (beal_width_run_old k P r) a j
                 (beal_width_run_ori A
                   ((x:beal_sm_value) z w))))` in
  let qvv = `\(z:beal_sm_iota) (w:beal_sm_samples).
        ring_mul (k:K ring) (ring_pow k (ring_of_num k D) 2)
         (ring_sum k A
          (\a. ring_mul k (u a)
              (beal_packet_out k (beal_width_setup_q P) A
                 (beal_width_run_old k P r) a j
                 (beal_width_run_ori A
                   ((x:beal_sm_value) z w)))))` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_FINITE) THEN
  SUBGOAL_THEN
   `ring_pow (k:K ring) (ring_of_num k D) 2 IN
    ring_carrier (ring_of_integers k) /\
    ~(ring_pow k (ring_of_num k D) 2 = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POW; RING_OF_NUM; RING_OF_INTEGERS; BEAL_WIDTH_RUN_D_NE; FIELD_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_htm hsv) ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_MUL_LEFT THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `Z:beal_sm`; wv'; `D:num`;
      `P:beal_width_setup`; `A:idx->bool`; `r:beal_width_run`;
      `x:beal_sm_value`; `s:real`;
      `t:real`; `a:idx`; `j:num`] BEAL_WIDTH_RUN_LOADED_OUT_SUB) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!(z:beal_sm_iota) (w:beal_sm_samples).
        beal_packet_row (k:K ring) (beal_width_setup_q P) A
          (beal_width_run_large k D P r) u j
          ((x:beal_sm_value) z w) IN
        ring_carrier (ring_of_integers k)) /\
    (!(z:beal_sm_iota) (w:beal_sm_samples).
        beal_packet_row (k:K ring) (beal_width_setup_q P) A
          (beal_width_run_old k P r) u j
          (beal_width_run_ori A
            ((x:beal_sm_value) z w)) IN
        ring_carrier (ring_of_integers k))`
  MP_TAC THENL [REWRITE_TAC[BEAL_PACKET_ROW]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WIDTH_CORE_ROW] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   (mk_forall(`z:beal_sm_iota`,mk_forall(`w:beal_sm_samples`,
     mk_eq(list_mk_comb(pvv,[`z:beal_sm_iota`; `w:beal_sm_samples`]),
       list_mk_comb(`ring_add (k:K ring)`,
        [list_mk_comb(hsv,[`z:beal_sm_iota`; `w:beal_sm_samples`]);
         list_mk_comb(qvv,[`z:beal_sm_iota`; `w:beal_sm_samples`])])))))
  MP_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC BEAL_WIDTH_CORE_ROW_ARITH THEN ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET;
      BEAL_PACKET_OUT];
    REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (k:K ring) (ring_of_num k D) 2 IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_OF_MUL THEN
    EXISTS_TAC `ring_pow (k:K ring) (ring_of_num k D) 2` THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL
         [serv; `k:K ring`; wv'; cutv; `t:real`; `0`; pvv; hsv]
          BEAL_PC_WORLD_HAS_TAP_MOD_SUB) THEN
        ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_CONGR THEN
    FIRST_ASSUM(fun th -> EXISTS_TAC (rand(concl th)) THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC]) THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_OF_INTEGERS; RING_MUL];
        MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `z:beal_sm_iota` THEN
        REWRITE_TAC[FUN_EQ_THM] THEN
        X_GEN_TAC `w:beal_sm_samples` THEN
        RING_TAC THEN
        ASM_SIMP_TAC[RING_SUM; RING_MUL]];
    ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_MUL_LEFT; BEAL_PC_WORLD_HAS_TAP_MOD_ADD]]);;

(* The signal of the large packet at a letter: D times the old signal plus *)
(* the low signal (the mix of the expanded leaf)                            *)
let BEAL_WIDTH_CORE_SIG = prove
 (`!(k:K ring) D P A r a b (j:num) z.
        FINITE A /\ a IN A
        ==> beal_packet_sig A (beal_width_run_large k D P r) a b j z =
            ring_add k
              (ring_mul k (ring_of_num k D)
                 (beal_packet_sig A (beal_width_run_old k P r) a b j
                    (beal_width_run_ori A z)))
              (beal_width_low_signal k (beal_width_setup_l P)
                 (beal_width_setup_q P)
                 (ixsnd (beal_packet_letter A z a b)) j)`,
  ASM_SIMP_TAC[beal_packet_sig; BEAL_WIDTH_RUN_LARGE_CLAUSES; BEAL_WIDTH_RUN_OLD_CLAUSES;
    BEAL_WIDTH_SETUP_EXPAND_CLAUSES; beal_width_setup_mix; BEAL_WIDTH_RUN_ORI_LETTER;
    RING_OF_INTEGERS]);;

(* An element of the Galois group is additive, multiplicative, fixes the   *)
(* rational integers and preserves the ring of integers                    *)
let BEAL_WIDTH_CORE_GALOIS = prove
 (`!(k:K ring) sg.
        sg IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> sg (ring_add k x y) = ring_add k (sg x) (sg y) /\
                       sg (ring_mul k x y) = ring_mul k (sg x) (sg y)) /\
            (!n. sg (ring_of_num k n) = ring_of_num k n) /\
            (!x. x IN ring_carrier (ring_of_integers k)
                 ==> sg x IN ring_carrier (ring_of_integers k))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_RING_OF_INTEGERS) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[IN_GALOIS_GROUP; ring_automorphism;
    RING_ISOMORPHISM_IMP_HOMOMORPHISM; RING_HOMOMORPHISM_RING_OF_NUM; RING_HOMOMORPHISM_ADD;
    RING_HOMOMORPHISM_MUL]);;

(* The markers of the expanded leaves realize the same profiles as those of  *)
(* the old leaves (with the window laws)                                     *)
let BEAL_WIDTH_RUN_LOADED_REALIZES_PROFILE_IFF = prove
 (`!(k:K ring) v (Z:beal_sm) W D P A r x s a b (j:num) sg bn.
        beal_sm_scaled_model k v (&0) Z /\
        beal_sm_window_laws k v (&0) Z /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_width_setup k D P /\ beal_width_run k P A r /\
        beal_pc_val
          (\z. beal_packet_assign A (beal_width_run_large k D P r)) x /\
        beal_width_run_loaded (beal_sm_series Z) k D P A r W x s /\
        a IN A /\ j < beal_width_setup_q P /\
        sg IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> (beal_sm_realizes_profile k Z W
               (beal_cut_full (beal_angle_side (beal_width_setup_angle P) b))
               (beal_band_up bn (&0) (beal_width_run_top r))
               (\z w. sg (beal_packet_sig A (beal_width_run_large k D P r)
                                          a b j (x z w))) <=>
             beal_sm_realizes_profile k Z W
               (beal_cut_full (beal_angle_side (beal_width_setup_angle P) b))
               (beal_band_up bn (&0) (beal_width_run_top r))
               (\z w. sg (beal_packet_sig A (beal_width_run_old k P r)
                                          a b j
                                          (beal_width_run_ori A (x z w)))))`,
  let zv' = `z:beal_sm_iota` and wv2 = `w:beal_sm_samples` in
  let oldv = `\(z:beal_sm_iota) (w:beal_sm_samples).
        (sg:K->K) (beal_packet_sig A (beal_width_run_old (k:K ring) P r) a b j
             (beal_width_run_ori A
               ((x:beal_sm_value) z w)))` in
  let yv = `\(z:beal_sm_iota) (w:beal_sm_samples).
        ring_mul (k:K ring) (ring_of_num k D)
         ((sg:K->K) (beal_packet_sig A (beal_width_run_old k P r) a b j
             (beal_width_run_ori A
               ((x:beal_sm_value) z w))))` in
  let sv = `\(z:beal_sm_iota) (w:beal_sm_samples).
        (sg:K->K) (beal_width_low_signal (k:K ring) (beal_width_setup_l P)
              (beal_width_setup_q P)
              (ixsnd (beal_packet_letter A
                ((x:beal_sm_value) z w)
                a b)) j)` in
  let newv = `\(z:beal_sm_iota) (w:beal_sm_samples).
        (sg:K->K) (beal_packet_sig A (beal_width_run_large (k:K ring) D P r)
              a b j
              ((x:beal_sm_value) z w))` in
  let cfv = `beal_cut_full (beal_angle_side (beal_width_setup_angle (P:beal_width_setup)) b)` in
  let fpv = `beal_band_up bn (&0) (beal_width_run_top (r:beal_width_run))` in
  let rpc = `beal_sm_realizes_profile:K ring->beal_sm->
      beal_sm_world->beal_cut->(real->real)->
      (beal_sm_iota->beal_sm_samples->K)->bool` in
  let mk_rp v = list_mk_comb(rpc,[`k:K ring`; `Z:beal_sm`; `W:beal_sm_world`; cfv; fpv; v]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_FINITE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_NONNEG) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_TOP_LE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_LOW) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_WIDTH_CORE_GALOIS) THEN
  SUBGOAL_THEN
   `(!(z:beal_sm_iota) (w:beal_sm_samples).
        beal_packet_sig A (beal_width_run_old (k:K ring) P r) a b j
          (beal_width_run_ori A
            ((x:beal_sm_value) z w)) IN
        ring_carrier (ring_of_integers k)) /\
    (!(z:beal_sm_iota) (w:beal_sm_samples).
        beal_width_low_signal (k:K ring) (beal_width_setup_l P)
          (beal_width_setup_q P)
          (ixsnd (beal_packet_letter A
            ((x:beal_sm_value) z w)
            a b)) j IN ring_carrier (ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PACKET_SIG; BEAL_WIDTH_RUN_OLD; BEAL_WIDTH_RUN_ORI; BEAL_WIDTH_LOW_SIGNAL;
      beal_pc_val];
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_rp sv) ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_SM_REALIZES_PROFILE_UP_OF_EXACT THEN
    MAP_EVERY EXISTS_TAC [`v:K->bool`; `&0`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`beal_sm_series (Z:beal_sm)`; `k:K ring`; `D:num`;
      `P:beal_width_setup`; `A:idx->bool`; `r:beal_width_run`; `W:beal_sm_world`;
      `x:beal_sm_value`; `s:real`; `a:idx`; `b:bool`;
      `\g:idx. (sg:K->K) (beal_width_low_signal (k:K ring)
                  (beal_width_setup_l P) (beal_width_setup_q P) g j)`]
      BEAL_WIDTH_RUN_LOADED_LOW) THEN
    ASM_SMT_TAC[BEAL_WIDTH_SIDE_FLOOR; beal_width_side;
      BEAL_PC_WORLD_HAS_TAP_MOD_OF_AT; BEAL_CUT_FULL_I; BEAL_CONE_TEMP_UP; BEAL_WIDTH_LE_WIDEN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_forall(zv',mk_forall(wv2,
     mk_eq(list_mk_comb(newv,[zv';wv2]),
           list_mk_comb(`ring_add (k:K ring)`,
             [list_mk_comb(yv,[zv';wv2]); list_mk_comb(sv,[zv';wv2])])))))
  MP_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_CORE_SIG; RING_OF_INTEGERS_SUBSET; RING_MUL; RING_OF_NUM];
    REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `(!(z:beal_sm_iota) (w:beal_sm_samples).
        (sg:K->K) (beal_packet_sig A (beal_width_run_old (k:K ring) P r) a b j
          (beal_width_run_ori A
            ((x:beal_sm_value) z w))) IN
        ring_carrier (ring_of_integers k)) /\
    (!(z:beal_sm_iota) (w:beal_sm_samples).
        (sg:K->K) (beal_width_low_signal (k:K ring) (beal_width_setup_l P)
          (beal_width_setup_q P)
          (ixsnd (beal_packet_letter A
            ((x:beal_sm_value) z w)
            a b)) j) IN ring_carrier (ring_of_integers k)) /\
    ring_of_num (k:K ring) D IN ring_carrier (ring_of_integers k) /\
    ~(ring_of_num (k:K ring) D = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_RUN_D_NE; RING_OF_NUM; RING_OF_INTEGERS];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC (mk_rp yv) THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(fun th ->
        if is_forall(concl th) && is_eq(snd(strip_forall(concl th)))
        then REWRITE_TAC[th] else NO_TAC) THEN
      EQ_TAC THEN DISCH_TAC THENL
       [MP_TAC(ISPECL
         [`k:K ring`; `v:K->bool`; `&0`; `Z:beal_sm`;
          `W:beal_sm_world`; cfv; fpv;
          list_mk_abs([zv';wv2],list_mk_comb(`ring_add (k:K ring)`,
                 [list_mk_comb(yv,[zv';wv2]); list_mk_comb(sv,[zv';wv2])]));
          sv] BEAL_SM_REALIZES_PROFILE_SUB) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        MATCH_MP_TAC BEAL_SM_REALIZES_PROFILE_CONGR THEN
        FIRST_ASSUM(fun th ->
          MAP_EVERY EXISTS_TAC [`v:K->bool`; `&0`; rand(concl th)] THEN
          CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC]) THEN
        REWRITE_TAC[] THEN CONJ_TAC THENL
         [ASM_SMT_TAC[RING_OF_INTEGERS; RING_MUL];
          MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `z:beal_sm_iota` THEN
          REWRITE_TAC[FUN_EQ_THM] THEN
          X_GEN_TAC `w:beal_sm_samples` THEN
          RING_TAC THEN
          ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; RING_MUL]];
        ASM_SIMP_TAC[BEAL_SM_REALIZES_PROFILE_ADD]];
    MP_TAC(ISPECL
       [`k:K ring`; `v:K->bool`; `&0`; `Z:beal_sm`;
        `W:beal_sm_world`; cfv; fpv; oldv;
        `ring_of_num (k:K ring) D`] BEAL_SM_REALIZES_PROFILE_SMUL_IFF) THEN
      ASM_SIMP_TAC[BEAL_PROF_WINDOW_TO_RADIAL; BEAL_BAND_WINDOW_UP] THEN
      DISCH_THEN(K ALL_TAC) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; BEAL_BAND_UP; REAL_MUL_LZERO; real_div;
                  REAL_SUB_RZERO] THEN
      GEN_TAC THEN COND_CASES_TAC THEN REAL_ARITH_TAC]);;

(* The unexpanded part of an assignment is a local map of the environments  *)
(* (the map in the proof of BEAL_WIDTH_RUN_LOADED_CORE_IFF)                 *)
let BEAL_WIDTH_CORE_ORI_LOCAL = prove
 (`!(k:K ring) D P A r.
        FINITE A
        ==> beal_cone_env_local
              (beal_packet_env A (beal_width_run_large k D P r))
              (beal_packet_env A (beal_width_run_old k P r))
              (beal_width_run_ori A)`,
  ASM_SMT_TAC[beal_cone_env_local; BEAL_PACKET_ENV_REL; BEAL_WIDTH_RUN_LARGE_CLAUSES;
    BEAL_WIDTH_RUN_OLD_CLAUSES; BEAL_WIDTH_RUN_ORI_LETTER; BEAL_WIDTH_RUN_ORI]);;

(* The core at increased width is equivalent to the old request, in presence *)
(* of the gradient digit taps                                                *)
let BEAL_WIDTH_RUN_LOADED_CORE_IFF = prove
 (`!(k:K ring) v (Z:beal_sm) W D P A r x s.
        beal_sm_scaled_model k v (&0) Z /\
        beal_sm_window_laws k v (&0) Z /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_width_setup k D P /\ beal_width_run k P A r /\
        beal_pc_val
          (\z. beal_packet_assign A (beal_width_run_large k D P r)) x /\
        beal_width_run_loaded (beal_sm_series Z) k D P A r W x s
        ==> (beal_pc_world_sees W
               (beal_wp_test_read k v (&0) Z
                  (beal_packet_env A (beal_width_run_large k D P r))
                  (beal_width_run_core k D P A r)) x <=>
             beal_pc_world_sees W
               (beal_wp_test_read k v (&0) Z
                  (beal_packet_env A (beal_width_run_old k P r))
                  (beal_width_run_base k P A r))
               (\z w. beal_width_run_ori A (x z w)))`,
  let sees_tac th p y l =
    MP_TAC(ISPECL
     ([`k:K ring`; `v:K->bool`; `&0`; `Z:beal_sm`; `W:beal_sm_world`;
       `beal_width_setup_q (P:beal_width_setup)`; `A:idx->bool`; p; y] @ l) th)
  and large = `beal_width_run_large (k:K ring) D P r`
  and old = `beal_width_run_old (k:K ring) P r`
  and xl = `x:beal_sm_value`
  and xo = `\(z:beal_sm_iota) (w:beal_sm_samples).
              beal_width_run_ori A
                ((x:beal_sm_value) z w)`
  and mk = [`beal_width_run_s (r:beal_width_run)`;
            `beal_width_run_top (r:beal_width_run)`]
  and tp = [`beal_width_run_b (r:beal_width_run)`;
            `beal_width_run_h (r:beal_width_run)`; `0`] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_RUN_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_LOADED_AX) THEN
  SUBGOAL_THEN
   `beal_pc_val
      (\z:beal_sm_iota. beal_packet_assign A (beal_width_run_old (k:K ring) P r))
      (\(z:beal_sm_iota) (w:beal_sm_samples).
          beal_width_run_ori A
            ((x:beal_sm_value) z w))` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pc_val; BEAL_WIDTH_RUN_ORI];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_world_assigns (beal_sm_series (Z:beal_sm))
      (W:beal_sm_world)
      (\z. beal_packet_env A (beal_width_run_old (k:K ring) P r))
      (\(z:beal_sm_iota) (w:beal_sm_samples).
          beal_width_run_ori A
            ((x:beal_sm_value) z w))` ASSUME_TAC THENL
   [BEAL_PC_MAP_TAC[BEAL_WIDTH_CORE_ORI_LOCAL; EVENTUALLY_TRUE];
    ALL_TAC] THEN
  REWRITE_TAC[beal_width_run_core; beal_width_run_base;
              BEAL_WP_TEST_READ_ADD; BEAL_PC_WORLD_SEES_SUP] THEN
  BINOP_TAC THENL
   [sees_tac BEAL_PACKET_SEES_MARKERS large xl mk THEN
      sees_tac BEAL_PACKET_SEES_MARKERS old xo mk THEN
      SUBGOAL_THEN
       `!a. a IN A ==> beal_packet_slots (k:K ring) (beal_width_run_s r a)`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_WIDTH_RUN_S];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[BEAL_WIDTH_RUN_LARGE_CLAUSES; BEAL_WIDTH_RUN_OLD_CLAUSES] THEN
      REPEAT(DISCH_THEN SUBST1_TAC) THEN
      MATCH_MP_TAC(MESON[]
       `(!(a:C) (s:E). P a s ==> (Q a s <=> R a s))
        ==> ((!a s. P a s ==> Q a s) <=> (!a s. P a s ==> R a s))`) THEN
      MAP_EVERY X_GEN_TAC [`a:idx`; `sl:beal_packet_slot`] THEN STRIP_TAC THEN
      MATCH_MP_TAC(MESON[]
       `(!(b:C) (i:E). P i ==> (Q b i <=> R b i))
        ==> ((!b i. P i ==> Q b i) <=> (!b i. P i ==> R b i))`) THEN
      MAP_EVERY X_GEN_TAC [`b:bool`; `j:num`] THEN DISCH_TAC THEN
      MATCH_MP_TAC BEAL_WIDTH_RUN_LOADED_REALIZES_PROFILE_IFF THEN
      ASM_SMT_TAC[BEAL_PACKET_SLOTS_MEM; BEAL_PACKET_SLOT_SIGMA; GROUP_INV; GALOIS_GROUP];
    ASM_SIMP_TAC[BEAL_PACKET_SEES_TAPS; BEAL_WIDTH_RUN_LARGE_CLAUSES;
      BEAL_WIDTH_RUN_OLD_CLAUSES; BEAL_WIDTH_RUN_LOADED_ROW_IFF; BEAL_WIDTH_RUN_DEPTH_LE;
      BEAL_WIDTH_RUN_B]]);;

type_invention_error := false;;
