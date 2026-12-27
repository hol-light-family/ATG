(* ========================================================================= *)
(* The dither inequality of a sweep: with a tagging scheme and the noisy     *)
(* taps, the price of the markers plus the PURE taps is bounded by the leaf  *)
(* cost, the marker cost, the entropy bill of the noisy taps and the         *)
(* padding, less the reward of the tags (BEAL_CAL_SWEEP_DATA_TAGS_DITHER).   *)
(*                                                                           *)
(* The readings of the argument:                                             *)
(*   beal_cal_sweep_data_tags_initial L k q A sd n t                         *)
(*       the noisy taps together with the markers and basal taps on the      *)
(*       packet and the base tap on the noise                                *)
(*   beal_cal_sweep_data_tags_encoded L k q A J sd n t d                     *)
(*       the tags on the C-rows of the noise, for an array d of depths       *)
(*   beal_cal_sweep_data_tags_winnings L k q A J sd n t H                    *)
(*       on the individual noise letters, base taps and full tags            *)
(*   beal_cal_sweep_data_tags_padded L k q A J sd n t H                      *)
(*       the initial reading with the encoded reading at the depth H         *)
(* The theorems (prefix BEAL_CAL_SWEEP_DATA_TAGS): the typing of the four    *)
(* readings (_INITIAL, _ENCODED, _WINNINGS, _PADDED); the supplies           *)
(* (_SEES_ENCODED, _LEVEL_MEM); the comparisons of the readings (_OVERLAP,   *)
(* _DECODE, _RECOVER); the costs (_LOWER, _WINNINGS_COST, _PADDING_UB,       *)
(* _PADDED_UPPER, _INITIAL_UPPER) and the dither inequality (_DITHER); two   *)
(* lemmas over variables on tuples of readings (_SEES_PI for _DECODE,        *)
(* _PI_COST for _WINNINGS_COST).                                             *)
(*                                                                           *)
(* Encoding (that of Beal/beal_calibration_sweep_protocol.ml).               *)
(* - Generic in the field (k:K ring) and in the series L:beal_series; sd the *)
(*   sweep datum on A, J; n the noise; t the tagging scheme with             *)
(*   beal_cal_sweep_data_tags L k A J sd t. The hypothesis set of the        *)
(*   statements: beal_pc_series L /\ number_field k /\ FINITE A /\ FINITE J  *)
(*   /\ beal_cal_sweep_data k q A J sd /\ beal_cal_sweep_data_is_noise k n   *)
(*   /\ beal_cal_sweep_data_tags L k A J sd t, then, where they are needed,  *)
(*   beal_cal_sweep_data_valid k q A J sd g, beal_cal_sweep_data_tags_valid  *)
(*   L k q A J sd n t H, beal_cal_sweep_data_noise_bound L k q A sd n c e    *)
(*   and beal_rate_r g (&12000) <= H.                                        *)
(* - Readings on the packet environment PE, the noise environment NE and the *)
(*   context (their product): the product of two readings is                 *)
(*   beal_pc_read_prod L (\z. PE) (\z. NE) R S, a reading S on NE as a       *)
(*   reading on the context is beal_pc_read_right L (\z. PE) (\z. NE) S, a   *)
(*   reading R on PE is beal_pc_read_left L (\z. PE) (\z. NE) R              *)
(*   (Beal/beal_probe_calculus_tuples.ml, loaded through                     *)
(*   Beal/beal_packet_full.ml); their family of environments                 *)
(*   \i. beal_cone_env_prod PE NE is \z. context after unfolding             *)
(*   beal_cal_sweep_data_context. The tuple of readings over the letters p   *)
(*   in ixprod (ixnums q) A is beal_pc_read_pi L (ixprod (ixnums q) A)       *)
(*   (\p z. atom) R, a reading on \z. NE after unfolding                     *)
(*   beal_cal_sweep_data_noise; the second component of p is ixsnd p.        *)
(* - The product of a matrix M and a vector v, at a, is rmatrix_apply O A A  *)
(*   M v a (O = ring_of_integers k), as in the protocol; C is the matrix     *)
(*   beal_cal_rebate_mat_c of the rebate of a label; the arrays of depths    *)
(*   are d:idx->idx->real, the constant array is \a j. H, the array of the   *)
(*   levels is beal_cal_sweep_data_level sd.                                 *)
(* - Values: y on the assignments of the context, z on the noise             *)
(*   assignments, x on the packet assignments; a function f of a value z is  *)
(*   \ix om. f (z ix om).                                                    *)
(* - Costs are sequences: an inequality of costs is beal_asym_le (FST L),    *)
(*   an equation beal_asym_eq (FST L), a constant is the constant sequence;  *)
(*   the right side of BEAL_CAL_SWEEP_DATA_TAGS_DITHER is written in the     *)
(*   order leaf cost, marker cost, entropy, padding, as in the hypothesis of *)
(*   BEAL_CAL_SWEEP_DATA_DITHER_TEST_PRICE.                                  *)
(* - BEAL_CAL_SWEEP_DATA_TAGS_SEES_ENCODED has beal_pc_world L W and the     *)
(*   typing of z as hypotheses (the right side is void for q = 0 or A        *)
(*   empty).                                                                 *)
(* - _LEVEL_MEM has the typing of the datum that                             *)
(*   BEAL_CAL_SWEEP_DATA_VALID_LEVEL_LE needs (number_field k, FINITE A,     *)
(*   the datum).                                                             *)
(* Inputs: Beal/beal_calibration_sweep_protocol.ml, Beal/beal_packet_full.ml *)
(* (BEAL_PACKET_COST_TAP_ID; through it Beal/beal_probe_calculus_tuples.ml:  *)
(* beal_pc_read_prod, beal_pc_read_pi, BEAL_PC_WORLD_SEES_LEFT,              *)
(* BEAL_PC_WORLD_SEES_RIGHT, BEAL_PC_READ_PROD_COST, BEAL_PC_READ_PI_COST,   *)
(* BEAL_PC_READ_COST_TAP_ID_PI, BEAL_PC_READ_PROD_TAP_ID).                   *)
(* The proofs. The part that does not mention the four readings is in the    *)
(* support file Beal/beal_calibration_sweep_dither_a.ml: the algebra of the  *)
(* product of a matrix and a vector on a finite index set (in the            *)
(* operations of O and of k), the semantics of readings on the product of    *)
(* the packet and the noise environments, the supplies                       *)
(* (_SUPPORT_MUL_VEC, _SUPPORT_TAP_C, _SUPPORT_TAG_C) and the                *)
(* cores of _OVERLAP, _DECODE, _RECOVER at one world (_OVERLAP_SUPPLY,       *)
(* _DECODE_SUPPLY, _RECOVER_SUPPLY). BEAL_CAL_SWEEP_DATA_TAGS_STANDING       *)
(* holds the standing facts of the argument with the typing of the four      *)
(* readings.                                                                 *)
(* Tactics of the reading calculus used in the proofs: BEAL_PC_NORMAL_TAC,   *)
(* BEAL_PC_MAP_TAC, BEAL_PC_APPLY_TAC                                        *)
(* (Beal/beal_probe_calculus_reading_laws.ml).                               *)
(* Arithmetic priority: real. Natural-number binders (q, i) annotated.       *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 26 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_sweep_protocol.ml";;
needs "Beal/beal_packet_full.ml";;
needs "Beal/beal_calibration_sweep_dither_a.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The readings of the dither argument.                                      *)
(* ------------------------------------------------------------------------- *)

(* The initial reading: the noisy taps together with the markers and basal   *)
(* taps on the packet and the base tap on the noise                          *)
let beal_cal_sweep_data_tags_initial = new_definition
 `beal_cal_sweep_data_tags_initial (L:beal_series) (k:K ring) (q:num)
                                   (A:idx->bool) (sd:beal_cal_sweep_data)
                                   (n:beal_cal_sweep_data_noise)
                                   (t:beal_cal_sweep_data_tags) =
    beal_pc_read_sup
      (beal_cal_sweep_data_noisy L k q A sd n)
      (beal_pc_read_prod L
         (\z:I. beal_packet_env A (beal_cal_sweep_data_p sd))
         (\z:I. beal_cal_sweep_data_noise q A sd n)
         (beal_pc_read_sup (beal_cal_sweep_data_tags_markers t)
                           (beal_cal_sweep_data_basal L A sd))
         (beal_cal_sweep_data_noise_tap L q A sd n
            (beal_cal_sweep_data_base sd)))`;;

(* The encoded reading: read tags on C-rows of noise, for some array of      *)
(* depths                                                                    *)
let beal_cal_sweep_data_tags_encoded = new_definition
 `beal_cal_sweep_data_tags_encoded (L:beal_series) (k:K ring) (q:num)
                                   (A:idx->bool) (J:idx->bool)
                                   (sd:beal_cal_sweep_data)
                                   (n:beal_cal_sweep_data_noise)
                                   (t:beal_cal_sweep_data_tags)
                                   (d:idx->idx->real) =
    beal_pc_read_fsup L
      (\z:I. beal_cal_sweep_data_noise q A sd n) {i:num | i < q}
      (\i. beal_pc_read_fsup L
             (\z:I. beal_cal_sweep_data_noise q A sd n) A
             (\a. beal_pc_read_fsup L
                    (\z:I. beal_cal_sweep_data_noise q A sd n)
                    (beal_cal_sweep_data_labels J sd a)
                    (\j. beal_pc_probe_read L
                           (beal_angle_mid
                              (beal_packet_angle (beal_cal_sweep_data_p sd)))
                           (\z. ring_additive_group
                                  (beal_stap_mod_ring k
                                     (beal_cal_sweep_data_tags_n t)))
                           (\z. beal_cal_sweep_data_noise q A sd n)
                           (beal_cal_sweep_data_tags_probe t j (d a j))
                           (\z x. beal_stap_mod_map k
                                    (beal_cal_sweep_data_tags_n t)
                                    (rmatrix_apply (ring_of_integers k) A A
                                       (beal_cal_rebate_mat_c
                                          (beal_cal_sweep_data_reb sd j))
                                       (beal_cal_sweep_data_noise_vec q A n
                                          i x) a)))))`;;

(* The winnings: on individual noise letters, base taps and full tags *)
let beal_cal_sweep_data_tags_winnings = new_definition
 `beal_cal_sweep_data_tags_winnings (L:beal_series) (k:K ring) (q:num)
                                    (A:idx->bool) (J:idx->bool)
                                    (sd:beal_cal_sweep_data)
                                    (n:beal_cal_sweep_data_noise)
                                    (t:beal_cal_sweep_data_tags) (H:real) =
    beal_pc_read_pi L (ixprod (ixnums q) A)
      (\(p:idx) (z:I).
          beal_cone_env_atom
            (beal_angle_mid (beal_packet_angle (beal_cal_sweep_data_p sd)))
            (beal_cal_sweep_data_noise_alpha n))
      (\p. beal_pc_read_sup
             (beal_cal_sweep_data_atom_tap L sd n)
             (beal_cal_sweep_data_tags_single L k J sd n t H (ixsnd p)))`;;

(* The padded reading: the initial reading and the encoded one at depth H *)
let beal_cal_sweep_data_tags_padded = new_definition
 `beal_cal_sweep_data_tags_padded (L:beal_series) (k:K ring) (q:num)
                                  (A:idx->bool) (J:idx->bool)
                                  (sd:beal_cal_sweep_data)
                                  (n:beal_cal_sweep_data_noise)
                                  (t:beal_cal_sweep_data_tags) (H:real) =
    beal_pc_read_sup
      (beal_cal_sweep_data_tags_initial L k q A sd n t)
      (beal_pc_read_right L
         (\z:I. beal_packet_env A (beal_cal_sweep_data_p sd))
         (\z:I. beal_cal_sweep_data_noise q A sd n)
         (beal_cal_sweep_data_tags_encoded L k q A J sd n t
            (\(a:idx) (j:idx). H)))`;;

(* ------------------------------------------------------------------------- *)
(* The typing of the four readings.                                          *)
(* ------------------------------------------------------------------------- *)

(* The initial reading, on the context *)
let BEAL_CAL_SWEEP_DATA_TAGS_INITIAL = prove
 (`!(L:beal_series) (k:K ring) q A J sd n t.
        beal_pc_series L /\ number_field k /\ FINITE A /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n /\
        beal_cal_sweep_data_tags L k A J sd t
        ==> beal_pc_read L (\z. beal_cal_sweep_data_context q A sd n)
              (beal_cal_sweep_data_tags_initial L k q A sd n t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cal_sweep_data_tags_initial] THEN
  MATCH_MP_TAC BEAL_PC_READ_SUP THEN ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_NOISY;
    beal_cal_sweep_data_context; BEAL_PC_READ_PROD; BEAL_PC_READ_SUP;
    BEAL_CAL_SWEEP_DATA_TAGS_MARKERS; BEAL_CAL_SWEEP_DATA_BASAL;
    BEAL_CAL_SWEEP_DATA_NOISE_TAP]);;

(* The encoded reading, on the noise environment *)
let BEAL_CAL_SWEEP_DATA_TAGS_ENCODED = prove
 (`!(L:beal_series) (k:K ring) q A J sd n t d.
        beal_pc_series L /\ number_field k /\ FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n /\
        beal_cal_sweep_data_tags L k A J sd t
        ==> beal_pc_read L (\z. beal_cal_sweep_data_noise q A sd n)
              (beal_cal_sweep_data_tags_encoded L k q A J sd n t d)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cal_sweep_data_tags_encoded] THEN
  MATCH_MP_TAC BEAL_PC_READ_FSUP THEN
  ASM_SIMP_TAC[beal_pc_envs; FINITE_NUMSEG_LT;
    BEAL_CAL_SWEEP_DATA_NOISE_FINITE] THEN
  ASM_SMT_TAC[BEAL_PC_READ_FSUP; beal_pc_envs;
    BEAL_CAL_SWEEP_DATA_LABELS_FINITE; BEAL_PC_PROBE_READ;
      BEAL_CAL_SWEEP_DATA_TAGS_PROBE; RING_ADDITIVE_GROUP;
    BEAL_STAP_MOD_MAP_IN; RMATRIX_APPLY_COMPONENT; RING_SUM;
    BEAL_CAL_SWEEP_DATA_TAGS_NE; BEAL_CAL_SWEEP_DATA_NOISE_FINITE]);;

(* The winnings, on the noise environment *)
let BEAL_CAL_SWEEP_DATA_TAGS_WINNINGS = prove
 (`!(L:beal_series) (k:K ring) q A J sd n t H.
        beal_pc_series L /\ number_field k /\ FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n /\
        beal_cal_sweep_data_tags L k A J sd t
        ==> beal_pc_read L (\z. beal_cal_sweep_data_noise q A sd n)
              (beal_cal_sweep_data_tags_winnings L k q A J sd n t H)`,
  ASM_SIMP_TAC[beal_cal_sweep_data_tags_winnings; beal_cal_sweep_data_noise;
    BEAL_PC_READ_PI; TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS;
    BEAL_PC_READ_SUP; BEAL_CAL_SWEEP_DATA_ATOM_TAP;
    BEAL_CAL_SWEEP_DATA_TAGS_SINGLE]);;

(* The padded reading, on the context *)
let BEAL_CAL_SWEEP_DATA_TAGS_PADDED = prove
 (`!(L:beal_series) (k:K ring) q A J sd n t H.
        beal_pc_series L /\ number_field k /\ FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n /\
        beal_cal_sweep_data_tags L k A J sd t
        ==> beal_pc_read L (\z. beal_cal_sweep_data_context q A sd n)
              (beal_cal_sweep_data_tags_padded L k q A J sd n t H)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cal_sweep_data_tags_padded] THEN
  MATCH_MP_TAC BEAL_PC_READ_SUP THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_TAGS_INITIAL];
    ALL_TAC] THEN
  REWRITE_TAC[beal_cal_sweep_data_context] THEN
  ASM_SMT_TAC[BEAL_PC_READ_RIGHT; beal_pc_envs; BEAL_PACKET_ENV_FINITE;
    BEAL_CAL_SWEEP_DATA_PACKET; BEAL_CAL_SWEEP_DATA_TAGS_ENCODED]);;

(* ------------------------------------------------------------------------- *)
(* The supplies.                                                             *)
(* ------------------------------------------------------------------------- *)

(* The standing facts of the dither argument: those of the support file and  *)
(* the typing of the four readings                                           *)
let BEAL_CAL_SWEEP_DATA_TAGS_STANDING = prove
 (`!(L:beal_series) (k:K ring) q A J sd n t.
        beal_pc_series L /\ number_field k /\ FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n /\
        beal_cal_sweep_data_tags L k A J sd t
        ==> beal_packet k q A (beal_cal_sweep_data_p sd) /\
            FINITE (beal_cone_env_carrier
                      (beal_packet_env A (beal_cal_sweep_data_p sd))) /\
            ~(beal_cone_env_carrier
                (beal_packet_env A (beal_cal_sweep_data_p sd)) = {}) /\
            FINITE (beal_cone_env_carrier
                      (beal_cal_sweep_data_noise q A sd n)) /\
            ~(beal_cone_env_carrier
                (beal_cal_sweep_data_noise q A sd n) = {}) /\
            ~(beal_cal_sweep_data_tags_n t = 0) /\
            (!j d. j IN J
                   ==> beal_pc_probe L
                         (beal_angle_mid
                            (beal_packet_angle (beal_cal_sweep_data_p sd)))
                         (\z. ring_additive_group
                                (beal_stap_mod_ring k
                                   (beal_cal_sweep_data_tags_n t)))
                         (beal_cal_sweep_data_tags_probe t j d)) /\
            beal_pc_read L (\z. beal_packet_env A (beal_cal_sweep_data_p sd))
              (beal_cal_sweep_data_tags_markers t) /\
            beal_pc_read L (\z. beal_packet_env A (beal_cal_sweep_data_p sd))
              (beal_cal_sweep_data_basal L A sd) /\
            beal_pc_read L (\z. beal_packet_env A (beal_cal_sweep_data_p sd))
              (beal_cal_sweep_data_raw L k q A sd) /\
            (!d. beal_pc_read L (\z. beal_cal_sweep_data_noise q A sd n)
                   (beal_cal_sweep_data_noise_tap L q A sd n d)) /\
            (!d. beal_pc_read L (\z. beal_cal_sweep_data_noise q A sd n)
                   (beal_cal_sweep_data_tags_encoded L k q A J sd n t d)) /\
            (!H. beal_pc_read L (\z. beal_cal_sweep_data_noise q A sd n)
                   (beal_cal_sweep_data_tags_winnings L k q A J sd n t H)) /\
            beal_pc_read L (\z. beal_cal_sweep_data_context q A sd n)
              (beal_cal_sweep_data_noisy L k q A sd n) /\
            beal_pc_read L (\z. beal_cal_sweep_data_context q A sd n)
              (beal_cal_sweep_data_joint_basal L q A sd n) /\
            beal_pc_read L (\z. beal_cal_sweep_data_context q A sd n)
              (beal_cal_sweep_data_tags_initial L k q A sd n t) /\
            (!H. beal_pc_read L (\z. beal_cal_sweep_data_context q A sd n)
                   (beal_cal_sweep_data_tags_padded L k q A J sd n t H))`,
  ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_TAGS_SETUP; BEAL_CAL_SWEEP_DATA_TAGS_ENCODED;
    BEAL_CAL_SWEEP_DATA_TAGS_WINNINGS; BEAL_CAL_SWEEP_DATA_TAGS_INITIAL;
    BEAL_CAL_SWEEP_DATA_TAGS_PADDED]);;

(* The two sups of readings on the packet that the comparisons and the costs *)
(* use: the markers with the basal tap and with the raw taps                 *)
let BEAL_CAL_SWEEP_DATA_TAGS_STANDING_SUP = prove
 (`!(L:beal_series) (k:K ring) q A J sd n t.
        beal_pc_series L /\ number_field k /\ FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n /\
        beal_cal_sweep_data_tags L k A J sd t
        ==> beal_pc_read L (\z. beal_packet_env A (beal_cal_sweep_data_p sd))
              (beal_pc_read_sup (beal_cal_sweep_data_tags_markers t)
                                (beal_cal_sweep_data_basal L A sd)) /\
            beal_pc_read L (\z. beal_packet_env A (beal_cal_sweep_data_p sd))
              (beal_pc_read_sup (beal_cal_sweep_data_tags_markers t)
                                (beal_cal_sweep_data_raw L k q A sd))`,
  ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_TAGS_SETUP; BEAL_PC_READ_SUP]);;

let BEAL_CAL_SWEEP_DATA_TAGS_SEES_ENCODED = prove
 (`!(L:beal_series) (k:K ring) q A J sd n t W z d.
        beal_pc_series L /\ number_field k /\ FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n /\
        beal_cal_sweep_data_tags L k A J sd t /\
        beal_pc_world L W /\
        beal_pc_val
          (\ix. beal_cone_env_carrier (beal_cal_sweep_data_noise q A sd n))
          z /\
        beal_pc_world_assigns L W
          (\ix. beal_cal_sweep_data_noise q A sd n) z
        ==> (beal_pc_world_sees W
               (beal_cal_sweep_data_tags_encoded L k q A J sd n t d) z <=>
             !(i:num) a j.
                i < q /\ a IN A /\ j IN beal_cal_sweep_data_labels J sd a
                ==> beal_pc_world_has_residue k
                      (beal_cal_sweep_data_tags_n t) W
                      (beal_cal_sweep_data_tags_probe t j (d a j))
                      (\ix om. rmatrix_apply (ring_of_integers k) A A
                                 (beal_cal_rebate_mat_c
                                    (beal_cal_sweep_data_reb sd j))
                                 (beal_cal_sweep_data_noise_vec q A n i
                                    (z ix om)) a))`,
  ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_NOISE_FINITE;
    beal_cal_sweep_data_tags_encoded; BEAL_PC_WORLD_SEES_FINSET_SUP;
    IN_ELIM_THM; IMP_CONJ; RIGHT_FORALL_IMP_THM;
    BEAL_CAL_SWEEP_DATA_TAGS_SEES_RESIDUE_READ;
    BEAL_CAL_SWEEP_DATA_TAGS_APPLY_INTEGER; BEAL_CAL_SWEEP_DATA_NOISE_TYPED;
    BEAL_CAL_SWEEP_DATA_TAGS_NE; BEAL_CAL_SWEEP_DATA_TAGS_PROBE;
    BEAL_CAL_SWEEP_DATA_MEM_LABELS]);;

let BEAL_CAL_SWEEP_DATA_TAGS_LEVEL_MEM = prove
 (`!(k:K ring) q A J sd g H a j.
        number_field k /\ FINITE A /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_valid k q A J sd g /\
        beal_rate_r g (&12000) <= H /\
        a IN A /\ j IN beal_cal_sweep_data_labels J sd a
        ==> beal_cal_sweep_data_base sd <=
            beal_cal_sweep_data_level sd a j /\
            beal_cal_sweep_data_level sd a j <= H`,
  ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_BASE_LE_LEVEL;
    BEAL_CAL_SWEEP_DATA_VALID_LEVEL_LE]);;

(* ------------------------------------------------------------------------- *)
(* The comparisons of the readings.                                          *)
(* ------------------------------------------------------------------------- *)

(* The initial reading supplies tags on noise through the levels, by         *)
(* subtraction of the pure versions                                          *)
let BEAL_CAL_SWEEP_DATA_TAGS_OVERLAP = prove
 (`!(L:beal_series) (k:K ring) q A J sd n t g c e H.
        beal_pc_series L /\ number_field k /\ FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n /\
        beal_cal_sweep_data_tags L k A J sd t /\
        beal_cal_sweep_data_valid k q A J sd g /\
        beal_cal_sweep_data_tags_valid L k q A J sd n t H /\
        beal_cal_sweep_data_noise_bound L k q A sd n c e /\
        beal_rate_r g (&12000) <= H
        ==> beal_pc_read_le
              (beal_pc_read_right L
                 (\z. beal_packet_env A (beal_cal_sweep_data_p sd))
                 (\z. beal_cal_sweep_data_noise q A sd n)
                 (beal_cal_sweep_data_tags_encoded L k q A J sd n t
                    (beal_cal_sweep_data_level sd)))
              (beal_cal_sweep_data_tags_initial L k q A sd n t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_TAGS_STANDING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_TAGS_STANDING_SUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `y:beal_val`] THEN
  DISCH_THEN(LABEL_TAC "ini") THEN
  FIRST_ASSUM(fun rd -> USE_THEN "ini"
   (STRIP_ASSUME_TAC o REWRITE_RULE[beal_cal_sweep_data_context] o
    MATCH_MP BEAL_CAL_SWEEP_DATA_TAGS_SEES_NORMAL o CONJ rd)) THEN
  ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_TAGS_SEES_RIGHT] THEN
  REMOVE_THEN "ini" MP_TAC THEN
  ASM_SIMP_TAC[beal_cal_sweep_data_tags_initial; BEAL_PC_WORLD_SEES_SUP;
    BEAL_CAL_SWEEP_DATA_TAGS_SEES_PROD] THEN STRIP_TAC THEN
  BEAL_PC_NORMAL_TAC[] THEN
  ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_TAGS_SEES_ENCODED;
    BEAL_CAL_SWEEP_DATA_TAGS_OVERLAP_SUPPLY]);;

(* What a world sees of a tuple of readings on the letters of a constant     *)
(* family, from what it sees on each letter at the component of the value    *)
(* (BEAL_PC_WORLD_SEES_PI, BEAL_PC_WORLD_ASSIGNS_PI)                         *)
let BEAL_CAL_SWEEP_DATA_TAGS_SEES_PI = prove
 (`!(L:beal_series) W (P:idx->bool) E R z.
        beal_pc_series L /\ beal_pc_world L W /\ FINITE P /\
        (!p. p IN P ==> beal_pc_read L (\z. E) (R p)) /\
        beal_pc_val
          (\z. beal_cone_env_carrier (beal_cone_env_pi P (\p. E))) z /\
        beal_pc_world_assigns L W (\z. beal_cone_env_pi P (\p. E)) z /\
        (!p. p IN P /\
             beal_pc_val (\z. beal_cone_env_carrier E)
               (\ix om. ixapp P (z ix om) p) /\
             beal_pc_world_assigns L W (\z. E) (\ix om. ixapp P (z ix om) p)
             ==> beal_pc_world_sees W (R p) (\ix om. ixapp P (z ix om) p))
        ==> beal_pc_world_sees W (beal_pc_read_pi L P (\p z. E) R) z`,
  ASM_SMT_TAC[BEAL_CONE_ENV_PI; BEAL_PC_WORLD_SEES_PI; beal_pc_val;
    TR_BASIC_IXAPP_IN_IXPI; BEAL_PC_WORLD_ASSIGNS_PI]);;

(* Full-level encoding lets us decode all the individual tags *)
let BEAL_CAL_SWEEP_DATA_TAGS_DECODE = prove
 (`!(L:beal_series) (k:K ring) q A J sd n t g H.
        beal_pc_series L /\ number_field k /\ FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n /\
        beal_cal_sweep_data_tags L k A J sd t /\
        beal_cal_sweep_data_valid k q A J sd g /\
        beal_cal_sweep_data_tags_valid L k q A J sd n t H /\
        beal_rate_r g (&12000) <= H
        ==> beal_pc_read_le
              (beal_cal_sweep_data_tags_winnings L k q A J sd n t H)
              (beal_pc_read_sup
                 (beal_cal_sweep_data_noise_tap L q A sd n
                    (beal_cal_sweep_data_base sd))
                 (beal_cal_sweep_data_tags_encoded L k q A J sd n t
                    (\(a:idx) (j:idx). H)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_TAGS_STANDING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_NOISE_FIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_NOISE_NE) THEN
  REWRITE_TAC[BEAL_PC_READ_LE_IFF; BEAL_PC_WORLD_SEES_SUP] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `z:beal_val`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tap") (LABEL_TAC "enc")) THEN
  BEAL_PC_NORMAL_TAC[] THEN
  (* the base tap of the noise and the tags on the C-rows *)
  REMOVE_THEN "tap" MP_TAC THEN
  ASM_SIMP_TAC[beal_cal_sweep_data_noise_tap; BEAL_PC_WORLD_SEES_TAP;
    beal_pc_envs] THEN DISCH_TAC THEN
  REMOVE_THEN "enc" MP_TAC THEN
  ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_TAGS_SEES_ENCODED] THEN
  DISCH_THEN(LABEL_TAC "henc") THEN
  (* the tuple of the readings on the letters; one letter of the noise *)
  REWRITE_TAC[beal_cal_sweep_data_tags_winnings] THEN
  MATCH_MP_TAC BEAL_CAL_SWEEP_DATA_TAGS_SEES_PI THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS;
               BEAL_PC_READ_SUP; BEAL_CAL_SWEEP_DATA_ATOM_TAP;
               BEAL_CAL_SWEEP_DATA_TAGS_SINGLE;
               GSYM beal_cal_sweep_data_noise] THEN
  X_GEN_TAC `p:idx` THEN REWRITE_TAC[BEAL_CONE_ENV_ATOM] THEN STRIP_TAC THEN
  REWRITE_TAC[BEAL_PC_WORLD_SEES_SUP] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[beal_cal_sweep_data_atom_tap; BEAL_PC_WORLD_SEES_TAP;
      beal_pc_envs; BEAL_CONE_ENV_ATOM] THEN
    BEAL_PC_MAP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_cal_sweep_data_tags_single; BEAL_PC_WORLD_SEES_FINSET_SUP;
    BEAL_CONE_ENV_ATOM] THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [BEAL_CAL_SWEEP_DATA_MEM_LABELS]) THEN
  ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_TAGS_SEES_RESIDUE_READ; BEAL_CONE_ENV_ATOM;
               BEAL_CONE_ENV_TYPED_ATOM;
               BEAL_CAL_SWEEP_DATA_NOISE_PLAY_INTEGER] THEN
  (* the letter p is a pair *)
  UNDISCH_TAC `p IN ixprod (ixnums q) A` THEN
  REWRITE_TAC[TR_BASIC_IN_IXPROD; TR_BASIC_IN_IXNUMS] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:idx` (X_CHOOSE_THEN `a:idx`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_TAGS_DECODE_SUPPLY) THEN
  REWRITE_TAC[beal_cal_sweep_data_noise_vec] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXPAIR];
    ASM_REWRITE_TAC[]]);;

(* Given the noise through all relevant depths, we need not distinguish      *)
(* pure and noisy taps                                                       *)
let BEAL_CAL_SWEEP_DATA_TAGS_RECOVER = prove
 (`!(L:beal_series) (k:K ring) q A J sd n t g c e H.
        beal_pc_series L /\ number_field k /\ FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n /\
        beal_cal_sweep_data_tags L k A J sd t /\
        beal_cal_sweep_data_valid k q A J sd g /\
        beal_cal_sweep_data_noise_bound L k q A sd n c e /\
        beal_rate_r g (&12000) <= H
        ==> beal_pc_read_le
              (beal_pc_read_left L
                 (\z. beal_packet_env A (beal_cal_sweep_data_p sd))
                 (\z. beal_cal_sweep_data_noise q A sd n)
                 (beal_pc_read_sup (beal_cal_sweep_data_tags_markers t)
                                   (beal_cal_sweep_data_raw L k q A sd)))
              (beal_pc_read_sup
                 (beal_cal_sweep_data_tags_initial L k q A sd n t)
                 (beal_pc_read_right L
                    (\z. beal_packet_env A (beal_cal_sweep_data_p sd))
                    (\z. beal_cal_sweep_data_noise q A sd n)
                    (beal_cal_sweep_data_noise_tap L q A sd n H)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_TAGS_STANDING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_TAGS_STANDING_SUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[BEAL_PC_READ_LE_IFF; BEAL_PC_WORLD_SEES_SUP] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `y:beal_val`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ini") (LABEL_TAC "tap")) THEN
  FIRST_ASSUM(fun rd -> USE_THEN "ini"
   (STRIP_ASSUME_TAC o REWRITE_RULE[beal_cal_sweep_data_context] o
    MATCH_MP BEAL_CAL_SWEEP_DATA_TAGS_SEES_NORMAL o CONJ rd)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP BEAL_CAL_SWEEP_DATA_TAGS_VAL_PROD) THEN
  ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_TAGS_SEES_LEFT; BEAL_PC_WORLD_SEES_SUP] THEN
  REMOVE_THEN "ini" MP_TAC THEN
  REWRITE_TAC[beal_cal_sweep_data_tags_initial; BEAL_PC_WORLD_SEES_SUP] THEN
  ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_TAGS_SEES_PROD] THEN
  REWRITE_TAC[BEAL_PC_WORLD_SEES_SUP] THEN STRIP_TAC THEN
  REMOVE_THEN "tap" MP_TAC THEN
  ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_TAGS_SEES_RIGHT;
    beal_cal_sweep_data_noise_tap; BEAL_PC_WORLD_SEES_TAP; beal_pc_envs;
    BEAL_CAL_SWEEP_DATA_TAGS_SEES_NORMAL; beal_cal_sweep_data_raw;
    BEAL_PC_WORLD_SEES_FINSET_SUP; IN_ELIM_THM; BEAL_PC_WORLD_SEES_TAP_MOD_OF;
    BEAL_ANGLE_CUT_I; BEAL_CAL_SWEEP_DATA_TAGS_APPLY_INTEGER; BEAL_PACKET_TYPED;
    BEAL_CAL_SWEEP_DATA_TAGS_RECOVER_SUPPLY]);;

(* ------------------------------------------------------------------------- *)
(* The costs.                                                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_SWEEP_DATA_TAGS_LOWER = prove
 (`!(L:beal_series) (k:K ring) q A J sd n t g c e H.
        beal_pc_series L /\ number_field k /\ FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n /\
        beal_cal_sweep_data_tags L k A J sd t /\
        beal_cal_sweep_data_valid k q A J sd g /\
        beal_cal_sweep_data_tags_valid L k q A J sd n t H /\
        beal_cal_sweep_data_noise_bound L k q A sd n c e /\
        beal_rate_r g (&12000) <= H
        ==> beal_asym_le (FST L)
              (\ix. beal_pc_read_cost L
                      (\z. beal_packet_env A (beal_cal_sweep_data_p sd))
                      (beal_pc_read_sup (beal_cal_sweep_data_tags_markers t)
                                        (beal_cal_sweep_data_raw L k q A sd))
                      ix +
                    beal_pc_read_cost L
                      (\z. beal_cal_sweep_data_noise q A sd n)
                      (beal_cal_sweep_data_tags_winnings L k q A J sd n t H)
                      ix)
              (beal_pc_read_cost L
                 (\z. beal_cal_sweep_data_context q A sd n)
                 (beal_cal_sweep_data_tags_padded L k q A J sd n t H))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_TAGS_STANDING) THEN
  ASM_REWRITE_TAC[beal_cal_sweep_data_context] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_TAGS_STANDING_SUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_READ_COST_DECOUPLE THEN
  EXISTS_TAC
   `beal_cal_sweep_data_noise_tap (L:beal_series) q A
      (sd:beal_cal_sweep_data) n H` THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [(* the winnings on the noise are below the padded reading *)
    REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
    MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `y:beal_val`] THEN
    DISCH_THEN(LABEL_TAC "pad") THEN
    FIRST_ASSUM(fun rd -> USE_THEN "pad"
     (STRIP_ASSUME_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_TAGS_SEES_NORMAL o
      CONJ (SPEC `H:real` rd))) THEN
    ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_TAGS_SEES_RIGHT] THEN
    REMOVE_THEN "pad" MP_TAC THEN
    REWRITE_TAC[beal_cal_sweep_data_tags_padded;
                beal_cal_sweep_data_tags_initial; BEAL_PC_WORLD_SEES_SUP] THEN
    ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_TAGS_SEES_PROD;
                 BEAL_CAL_SWEEP_DATA_TAGS_SEES_RIGHT] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC BEAL_PC_WORLD_SEES_MONO THEN
    EXISTS_TAC
     `beal_pc_read_sup
        (beal_cal_sweep_data_noise_tap (L:beal_series) q A
           (sd:beal_cal_sweep_data) n (beal_cal_sweep_data_base sd))
        (beal_cal_sweep_data_tags_encoded L (k:K ring) q A J sd n t
           (\(a:idx) (j:idx). H))` THEN
    ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_SUP; BEAL_CAL_SWEEP_DATA_TAGS_DECODE];
    (* the pure taps are recovered from the padded reading and the noise *)
    TRANS_TAC BEAL_PC_READ_LE_TRANS `beal_pc_read_sup
      (beal_cal_sweep_data_tags_initial (L:beal_series) (k:K ring) q A sd n t)
      (beal_pc_read_right L (\z. beal_packet_env A (beal_cal_sweep_data_p sd))
      (\z. beal_cal_sweep_data_noise q A sd n) (beal_cal_sweep_data_noise_tap L
      q A sd n H))` THEN
    ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_TAGS_RECOVER; BEAL_PC_READ_SUP_MONO;
      BEAL_PC_READ_LE_REFL; beal_cal_sweep_data_tags_padded;
      BEAL_PC_READ_LE_SUP_LEFT]]);;

(* The cost of a tuple of readings over the letters p in P, each of which    *)
(* costs the tap on its letter and a constant c p: it is the cost of the     *)
(* tap on the tuple and the sum of the constants (BEAL_PC_READ_PI_COST,      *)
(* BEAL_ASYM_EQ_SUM, BEAL_PC_READ_COST_TAP_ID_PI)                            *)
let BEAL_CAL_SWEEP_DATA_TAGS_PI_COST = prove
 (`!(L:beal_series) (P:idx->bool) E R a (c:idx->real) r.
        beal_pc_series L /\ FINITE P /\ beal_pc_envs (\z:I. E) /\
        (!p. p IN P ==> beal_pc_read L (\z. E) (R p)) /\
        (!p. p IN P
             ==> beal_asym_eq (FST L)
                   (beal_pc_read_cost L (\z. E) (R p))
                   (\ix. beal_pc_read_cost L (\z. E)
                           (beal_pc_read_tap L (\z. E) a (\z x. x)) ix +
                         c p)) /\
        sum P c = r
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L (\z. beal_cone_env_pi P (\p. E))
                 (beal_pc_read_pi L P (\p z. E) R))
              (\ix. beal_pc_read_cost L (\z. beal_cone_env_pi P (\p. E))
                      (beal_pc_read_tap L (\z. beal_cone_env_pi P (\p. E)) a
                         (\z x. x)) ix +
                    r)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ser fin envs rd cost sum" THEN
  TRANS_TAC BEAL_ASYM_EQ_TRANS `\ix:I. sum P (\p:idx. beal_pc_read_cost
    (L:beal_series) (\z. E) (R p) ix)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_PI_COST];
    ALL_TAC] THEN
  TRANS_TAC BEAL_ASYM_EQ_TRANS `\ix:I. sum P (\p:idx. beal_pc_read_cost
    (L:beal_series) (\z. E) (beal_pc_read_tap L (\z. E) a (\z x. x)) ix + c p)`
    THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_ASYM_EQ_SUM; ETA_AX];
    ALL_TAC] THEN
  REMOVE_THEN "sum" (SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[SUM_ADD] THEN
  MATCH_MP_TAC(CONJUNCT1 BEAL_CAL_SWEEP_DATA_TAGS_ASYM_ADD_CONST) THEN
  ONCE_REWRITE_TAC[BEAL_ASYM_EQ_SYM] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `P:idx->bool`; `\(p:idx) (z:I). E:beal_env`;
    `a:real^2`] BEAL_PC_READ_COST_TAP_ID_PI) THEN
  ASM_SIMP_TAC[ETA_AX]);;

let BEAL_CAL_SWEEP_DATA_TAGS_WINNINGS_COST = prove
 (`!(L:beal_series) (k:K ring) q A J sd n t H.
        beal_pc_series L /\ number_field k /\ FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n /\
        beal_cal_sweep_data_tags L k A J sd t /\
        beal_cal_sweep_data_tags_valid L k q A J sd n t H
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L
                 (\z. beal_cal_sweep_data_noise q A sd n)
                 (beal_cal_sweep_data_tags_winnings L k q A J sd n t H))
              (\ix. beal_pc_read_cost L
                      (\z. beal_cal_sweep_data_noise q A sd n)
                      (beal_cal_sweep_data_noise_tap L q A sd n
                         (beal_cal_sweep_data_base sd)) ix +
                    beal_cal_sweep_data_reward q A J sd H)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_NOISE_FIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_NOISE_NE) THEN
  REWRITE_TAC[beal_cal_sweep_data_tags_winnings;
              beal_cal_sweep_data_noise_tap; beal_cal_sweep_data_noise] THEN
  (* on each letter: BEAL_CAL_SWEEP_DATA_TAGS_VALID_JOINT; the constants add *)
  (* up to the reward                                                        *)
  MATCH_MP_TAC BEAL_CAL_SWEEP_DATA_TAGS_PI_COST THEN
  EXISTS_TAC
   `\p. beal_angle_omega
          (beal_packet_angle (beal_cal_sweep_data_p (sd:beal_cal_sweep_data))) *
        sum (beal_cal_sweep_data_labels J sd (ixsnd p))
            (\j. &2 * beal_band_len (beal_cal_sweep_data_band sd j) *
                 (H - beal_cal_sweep_data_base sd))` THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS; beal_pc_envs;
    BEAL_CONE_ENV_ATOM; BEAL_PC_READ_SUP; BEAL_CAL_SWEEP_DATA_ATOM_TAP;
    BEAL_CAL_SWEEP_DATA_TAGS_SINGLE; GSYM beal_cal_sweep_data_atom_tap] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_TAGS_VALID_JOINT;
      TR_BASIC_IXPROD_FST_SND];
    ASM_SIMP_TAC[SUM_LMUL; BEAL_CAL_SWEEP_DATA_TAGS_SUM_IXPROD_SND;
      beal_cal_sweep_data_reward]]);;

let BEAL_CAL_SWEEP_DATA_TAGS_PADDING_UB = prove
 (`!(L:beal_series) (k:K ring) q A J sd n t g H.
        beal_pc_series L /\ number_field k /\ FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n /\
        beal_cal_sweep_data_tags L k A J sd t /\
        beal_cal_sweep_data_valid k q A J sd g /\
        beal_cal_sweep_data_tags_valid L k q A J sd n t H /\
        beal_rate_r g (&12000) <= H
        ==> beal_pc_read_ub L (\z. beal_cal_sweep_data_noise q A sd n)
              (beal_cal_sweep_data_tags_encoded L k q A J sd n t
                 (\(a:idx) (j:idx). H))
              (beal_cal_sweep_data_tags_encoded L k q A J sd n t
                 (beal_cal_sweep_data_level sd))
              (\ix. beal_cal_sweep_data_padding q A J sd H)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_TAGS_STANDING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(GEN `i:num` (ISPECL
   [`L:beal_series`; `k:K ring`; `q:num`; `A:idx->bool`; `J:idx->bool`;
    `sd:beal_cal_sweep_data`; `n:beal_cal_sweep_data_noise`;
    `t:beal_cal_sweep_data_tags`; `\(a:idx) (j:idx). (H:real)`; `i:num`]
   BEAL_CAL_SWEEP_DATA_TAGS_ENCODED_READS)) THEN
  MP_TAC(GEN `i:num` (ISPECL
   [`L:beal_series`; `k:K ring`; `q:num`; `A:idx->bool`; `J:idx->bool`;
    `sd:beal_cal_sweep_data`; `n:beal_cal_sweep_data_noise`;
    `t:beal_cal_sweep_data_tags`;
    `beal_cal_sweep_data_level (sd:beal_cal_sweep_data)`; `i:num`]
   BEAL_CAL_SWEEP_DATA_TAGS_ENCODED_READS)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  (* the padding as an iterated sum *)
  SUBGOAL_THEN
   `(\ix:I. beal_cal_sweep_data_padding q A J (sd:beal_cal_sweep_data) H) =
    (\ix. sum {i:num | i < q}
            (\i. sum A
                   (\a. sum (beal_cal_sweep_data_labels J sd a)
                          (\j. beal_angle_omega
                                 (beal_packet_angle
                                    (beal_cal_sweep_data_p sd)) *
                               (&2 *
                                beal_band_len
                                  (beal_cal_sweep_data_band sd j) *
                                (H - beal_cal_sweep_data_level sd a j))))))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[beal_cal_sweep_data_padding; SUM_LMUL; SUM_CONST;
      FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
    ALL_TAC] THEN
  REWRITE_TAC[beal_cal_sweep_data_tags_encoded] THEN
  (* over the indices i < q *)
  MATCH_MP_TAC BEAL_PC_READ_UB_FINSET_SUP THEN
  ASM_REWRITE_TAC[beal_pc_envs; FINITE_NUMSEG_LT] THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  (* over the packets a *)
  MATCH_MP_TAC BEAL_PC_READ_UB_FINSET_SUP THEN
  ASM_SIMP_TAC[beal_pc_envs] THEN
  X_GEN_TAC `a:idx` THEN DISCH_TAC THEN
  (* over the labels of a *)
  MATCH_MP_TAC BEAL_PC_READ_UB_FINSET_SUP THEN
  ASM_SIMP_TAC[beal_pc_envs; BEAL_CAL_SWEEP_DATA_LABELS_FINITE] THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [BEAL_CAL_SWEEP_DATA_MEM_LABELS]) THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_TAGS_LEVEL_MEM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* one label: BEAL_PC_PROBE_READ_UB, BEAL_CAL_SWEEP_DATA_TAGS_VALID_DEFECT *)
  MATCH_MP_TAC BEAL_PC_READ_UB_WEAKEN THEN
  ASM_SMT_TAC[BEAL_PC_PROBE_READ_UB; beal_pc_envs; RING_ADDITIVE_GROUP;
    BEAL_STAP_MOD_MAP_IN; BEAL_CAL_SWEEP_DATA_TAGS_APPLY_INTEGER;
    ALWAYS_EVENTUALLY; BEAL_CAL_SWEEP_DATA_NOISE_TYPED;
    BEAL_CAL_SWEEP_DATA_TAGS_VALID_DEFECT]);;

let BEAL_CAL_SWEEP_DATA_TAGS_PADDED_UPPER = prove
 (`!(L:beal_series) (k:K ring) q A J sd n t g c e H.
        beal_pc_series L /\ number_field k /\ FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n /\
        beal_cal_sweep_data_tags L k A J sd t /\
        beal_cal_sweep_data_valid k q A J sd g /\
        beal_cal_sweep_data_tags_valid L k q A J sd n t H /\
        beal_cal_sweep_data_noise_bound L k q A sd n c e /\
        beal_rate_r g (&12000) <= H
        ==> beal_asym_le (FST L)
              (beal_pc_read_cost L
                 (\z. beal_cal_sweep_data_context q A sd n)
                 (beal_cal_sweep_data_tags_padded L k q A J sd n t H))
              (\ix. beal_pc_read_cost L
                      (\z. beal_cal_sweep_data_context q A sd n)
                      (beal_cal_sweep_data_tags_initial L k q A sd n t) ix +
                    beal_cal_sweep_data_padding q A J sd H)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_TAGS_STANDING) THEN
  ASM_REWRITE_TAC[beal_cal_sweep_data_context;
    beal_cal_sweep_data_tags_padded] THEN
  STRIP_TAC THEN
  (* BEAL_PC_READ_UB_COST for the padding bound, pulled back along the       *)
  (* second projection and joined with the initial reading; then the cost    *)
  (* is monotone                                                             *)
  TRANS_TAC BEAL_ASYM_LE_TRANS `\ix:I. beal_pc_read_cost (L:beal_series) (\z.
    beal_cone_env_prod (beal_packet_env A (beal_cal_sweep_data_p
    (sd:beal_cal_sweep_data))) (beal_cal_sweep_data_noise q A sd n))
    (beal_pc_read_sup (beal_cal_sweep_data_tags_initial L (k:K ring) q A sd n t)
    (beal_pc_read_right L (\z. beal_packet_env A (beal_cal_sweep_data_p sd))
    (\z. beal_cal_sweep_data_noise q A sd n)
    (beal_cal_sweep_data_tags_encoded L k q A J sd n t
    (beal_cal_sweep_data_level sd)))) ix +
    beal_cal_sweep_data_padding q A J sd H` THEN
  CONJ_TAC THENL
   [BEAL_PC_APPLY_TAC[] BEAL_PC_READ_UB_COST THEN
    BEAL_PC_APPLY_TAC[] BEAL_PC_READ_UB_SUP_LEFT THEN
    ASM_SIMP_TAC[beal_pc_read_right; BEAL_PC_READ_UB_COMAP; BEAL_CONE_ENV_PROD;
      TR_BASIC_IXPROD_FST_SND; ALWAYS_EVENTUALLY; BEAL_CONE_ENV_LOCAL_SND;
      BEAL_PC_READ_ENVS; BEAL_CAL_SWEEP_DATA_TAGS_PADDING_UB];
    MATCH_MP_TAC(CONJUNCT2 BEAL_CAL_SWEEP_DATA_TAGS_ASYM_ADD_CONST) THEN
    REWRITE_TAC[ETA_AX] THEN
    BEAL_PC_APPLY_TAC[] BEAL_PC_READ_COST_MONO THEN
    ASM_SMT_TAC[BEAL_PC_READ_SUP_LE; BEAL_PC_READ_LE_REFL;
      BEAL_CAL_SWEEP_DATA_TAGS_OVERLAP]]);;

let BEAL_CAL_SWEEP_DATA_TAGS_INITIAL_UPPER = prove
 (`!(L:beal_series) (k:K ring) q A J sd n t g c e H.
        beal_pc_series L /\ number_field k /\ FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n /\
        beal_cal_sweep_data_tags L k A J sd t /\
        beal_cal_sweep_data_valid k q A J sd g /\
        beal_cal_sweep_data_tags_valid L k q A J sd n t H /\
        beal_cal_sweep_data_noise_bound L k q A sd n c e
        ==> beal_asym_le (FST L)
              (beal_pc_read_cost L
                 (\z. beal_cal_sweep_data_context q A sd n)
                 (beal_cal_sweep_data_tags_initial L k q A sd n t))
              (\ix. ((beal_cal_sweep_data_leaf_cost A sd +
                      beal_cal_sweep_data_marker_cost q A J sd) +
                     beal_pc_read_cost L
                       (\z. beal_cal_sweep_data_noise q A sd n)
                       (beal_cal_sweep_data_noise_tap L q A sd n
                          (beal_cal_sweep_data_base sd)) ix) +
                    beal_cal_sweep_data_entropy k q A sd c e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_TAGS_STANDING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_TAGS_STANDING_SUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the product reading PR of the initial reading *)
  ABBREV_TAC
   `PR = beal_pc_read_prod (L:beal_series)
           (\z. beal_packet_env A
                  (beal_cal_sweep_data_p (sd:beal_cal_sweep_data)))
           (\z. beal_cal_sweep_data_noise q A sd n)
           (beal_pc_read_sup (beal_cal_sweep_data_tags_markers t)
                             (beal_cal_sweep_data_basal L A sd))
           (beal_cal_sweep_data_noise_tap L q A sd n
              (beal_cal_sweep_data_base sd))` THEN
  POP_ASSUM(LABEL_TAC "PR") THEN
  SUBGOAL_THEN
   `beal_pc_read (L:beal_series)
      (\z. beal_cal_sweep_data_context q A (sd:beal_cal_sweep_data) n) PR`
  ASSUME_TAC THENL
   [EXPAND_TAC "PR" THEN REWRITE_TAC[beal_cal_sweep_data_context] THEN
    ASM_SMT_TAC[BEAL_PC_READ_PROD];
    ALL_TAC] THEN
  (* the joint basal tap is below the product reading *)
  SUBGOAL_THEN
   `beal_pc_read_sup
      (beal_cal_sweep_data_joint_basal (L:beal_series) q A
         (sd:beal_cal_sweep_data) n) PR = PR`
  ASSUME_TAC THENL
   [REMOVE_THEN "PR" (SUBST_ALL_TAC o SYM) THEN
    REWRITE_TAC[BEAL_PC_READ_SUP_EQ_RIGHT] THEN
    MP_TAC(ISPECL
     [`L:beal_series`;
      `\z:I. beal_packet_env A
               (beal_cal_sweep_data_p (sd:beal_cal_sweep_data))`;
      `\z:I. beal_cal_sweep_data_noise q A (sd:beal_cal_sweep_data) n`;
      `beal_cone_up (beal_cal_sweep_data_base (sd:beal_cal_sweep_data))`]
     BEAL_PC_READ_PROD_TAP_ID) THEN
    ASM_REWRITE_TAC[beal_pc_envs; GSYM beal_cal_sweep_data_context;
      GSYM beal_cal_sweep_data_basal; GSYM beal_cal_sweep_data_noise_tap;
      GSYM beal_cal_sweep_data_joint_basal] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[beal_pc_read_prod] THEN
    ASM_SMT_TAC[BEAL_PC_READ_SUP_MONO; BEAL_PC_READ_LE_REFL; beal_pc_read_left;
      BEAL_PC_READ_COMAP_MONO; BEAL_PC_READ_LE_SUP_RIGHT; beal_pc_envs;
      BEAL_CONE_ENV_PROD; TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY;
      TR_BASIC_IXPROD_FST_SND; ALWAYS_EVENTUALLY; BEAL_CONE_ENV_LOCAL_FST];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CAL_SWEEP_DATA_TAGS_INITIAL_UPPER_ARITH THEN
  MAP_EVERY EXISTS_TAC
   [`beal_pc_read_cost (L:beal_series)
       (\z. beal_cal_sweep_data_context q A (sd:beal_cal_sweep_data) n) PR`;
    `beal_pc_read_cost (L:beal_series)
       (\z. beal_packet_env A (beal_cal_sweep_data_p (sd:beal_cal_sweep_data)))
       (beal_pc_read_sup (beal_cal_sweep_data_tags_markers t)
                         (beal_cal_sweep_data_basal L A sd))`;
    `beal_pc_read_cost (L:beal_series)
       (\z. beal_packet_env A (beal_cal_sweep_data_p (sd:beal_cal_sweep_data)))
       (beal_cal_sweep_data_basal L A sd)`] THEN
  REPEAT CONJ_TAC THENL
   [(* BEAL_CAL_SWEEP_DATA_NOISE_BOUND_BOUND at the product reading *)
    FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_NOISE_BOUND_BOUND) THEN
    REWRITE_TAC[beal_pc_read_bound] THEN
    DISCH_THEN(MP_TAC o SPEC `PR:beal_probe`) THEN
    ASM_REWRITE_TAC[beal_cal_sweep_data_tags_initial];
    (* BEAL_PC_READ_PROD_COST *)
    EXPAND_TAC "PR" THEN REWRITE_TAC[beal_cal_sweep_data_context] THEN
    ASM_SMT_TAC[BEAL_PC_READ_PROD_COST];
    (* BEAL_CAL_SWEEP_DATA_TAGS_VALID_MARKERS at the basal tap *)
    FIRST_ASSUM(MP_TAC o
      MATCH_MP BEAL_CAL_SWEEP_DATA_TAGS_VALID_MARKERS) THEN
    REWRITE_TAC[beal_pc_read_bound] THEN
    DISCH_THEN(MP_TAC o SPEC
     `beal_cal_sweep_data_basal (L:beal_series) A
        (sd:beal_cal_sweep_data)`) THEN
    ASM_REWRITE_TAC[BEAL_PC_READ_SUP_IDEM];
    (* BEAL_PACKET_COST_TAP_ID *)
    ASM_SIMP_TAC[beal_cal_sweep_data_basal; beal_cal_sweep_data_leaf_cost;
      BEAL_PACKET_COST_TAP_ID; BEAL_CAL_SWEEP_DATA_VALID_BASE_NONNEG]]);;

(* The dither inequality: the price of markers plus PURE taps is bounded     *)
(* using the noisy estimate, less rebates (winnings net of padding)          *)
let BEAL_CAL_SWEEP_DATA_TAGS_DITHER = prove
 (`!(L:beal_series) (k:K ring) q A J sd n t g c e H.
        beal_pc_series L /\ number_field k /\ FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n /\
        beal_cal_sweep_data_tags L k A J sd t /\
        beal_cal_sweep_data_valid k q A J sd g /\
        beal_cal_sweep_data_tags_valid L k q A J sd n t H /\
        beal_cal_sweep_data_noise_bound L k q A sd n c e /\
        beal_rate_r g (&12000) <= H
        ==> beal_asym_le (FST L)
              (\ix. beal_pc_read_cost L
                      (\z. beal_packet_env A (beal_cal_sweep_data_p sd))
                      (beal_pc_read_sup (beal_cal_sweep_data_tags_markers t)
                                        (beal_cal_sweep_data_raw L k q A sd))
                      ix +
                    beal_cal_sweep_data_reward q A J sd H)
              (\ix. beal_cal_sweep_data_leaf_cost A sd +
                    beal_cal_sweep_data_marker_cost q A J sd +
                    beal_cal_sweep_data_entropy k q A sd c e +
                    beal_cal_sweep_data_padding q A J sd H)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_TAGS_LOWER) THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_TAGS_PADDED_UPPER) THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_TAGS_INITIAL_UPPER) THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_TAGS_WINNINGS_COST) THEN
  ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

type_invention_error := false;;
