(* ========================================================================= *)
(* Support lemmas for Beal/beal_calibration_sweep_dither.ml: the file has    *)
(* no definition; it holds the part of the proofs that does not mention the  *)
(* four readings of the dither argument (beal_cal_sweep_data_tags_initial,   *)
(* _tags_encoded, _tags_winnings, _tags_padded of the main file).            *)
(*                                                                           *)
(* Lemmas (prefix BEAL_CAL_SWEEP_DATA_TAGS).                                 *)
(* Matrices of integers on a finite set A of idx, O = ring_of_integers k     *)
(* (the product of a matrix and a vector, at one index):                     *)
(*   _APPLY_K          rmatrix_apply O A A M v a in the operations of k      *)
(*   _APPLY_INTEGER    it is an integer at the indices                       *)
(*   _APPLY_ADD        a vector that is a sum pointwise                      *)
(*   _APPLY_APPLY      the row a of C is the row a of F times B              *)
(*   _APPLY_INV        a left inverse row                                    *)
(*   _SUPPORT_MUL_VEC  a tap on the product of a matrix and a vector, at an  *)
(*                     index a, from the taps on the components of the       *)
(*                     vector where the row a of the matrix is not 0         *)
(*                     (_SUPPORT_TAP_C below needs it)                       *)
(*   _SUPPORT_RESIDUE_MUL_VEC   the same for the residue in a scalar-stable  *)
(*                     probe (for _SUPPORT_TAG_C and _DECODE_SUPPLY)         *)
(* Readings on constant families and on the product of two environments:     *)
(*   _SEES_NORMAL      a reading on a constant family is normalized          *)
(*   _SEES_RESIDUE_READ  what a world sees of the reading of a residue probe *)
(*   _VAL_PROD         the components of a value in a product                *)
(*   _SEES_LEFT, _SEES_RIGHT, _SEES_PROD   BEAL_PC_WORLD_SEES_LEFT,          *)
(*                     _SEES_RIGHT, _SEES_PROD on constant families          *)
(* The sweep with noise (constants of                                        *)
(* Beal/beal_calibration_sweep_protocol.ml):                                 *)
(*   _SETUP            the standing facts: finite nonempty environments, the *)
(*                     modulus, the tags are residue probes, the readings of *)
(*                     the protocol are readings                             *)
(*   _ENCODED_READS    the readings inside the encoded reading, level by     *)
(*                     level                                                 *)
(*   _SUPPORT_TAP_C    from noisy row taps, the C-rows of the noisy outputs  *)
(*                     are tapped through the tag levels                     *)
(*   _SUPPORT_TAG_C    markers supply tags through the levels on the C-rows  *)
(*                     of pure outputs                                       *)
(*   _OVERLAP_SUPPLY   the core of _OVERLAP: the tag of a label at its level *)
(*                     on the C-row of the noise                             *)
(*   _DECODE_SUPPLY    the core of _DECODE: D is a left inverse of C         *)
(*   _RECOVER_SUPPLY   the core of _RECOVER: the pure rows at the requested  *)
(*                     depths                                                *)
(* Sums and asymptotic values:                                               *)
(*   _SUM_IXPROD_SND   a sum over ixprod (ixnums q) A of a function of the   *)
(*                     second component                                      *)
(*   _ASYM_ADD_CONST   adding a constant to an asymptotic relation           *)
(*   _INITIAL_UPPER_ARITH   the arithmetic of _INITIAL_UPPER                 *)
(* Inputs: the needs lines of Beal/beal_calibration_sweep_dither.ml.         *)
(* Used in Beal/beal_calibration_sweep_dither.ml only.                       *)
(* Tactics of the reading calculus used in the proofs: BEAL_PC_NORMAL_TAC,   *)
(* BEAL_PC_MAP_TAC, BEAL_PC_APPLY_TAC                                        *)
(* (Beal/beal_probe_calculus_reading_laws.ml).                               *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_sweep_protocol.ml";;
needs "Beal/beal_packet_full.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Matrices of integers on a finite index set.                               *)
(* ------------------------------------------------------------------------- *)

(* The product of a matrix of integers with a vector of integers, in the     *)
(* operations of k                                                           *)
let BEAL_CAL_SWEEP_DATA_TAGS_APPLY_K = prove
 (`!(k:K ring) (A:idx->bool) M v a.
        a IN A /\
        (!b. b IN A ==> M a b IN ring_carrier (ring_of_integers k)) /\
        (!b. b IN A ==> v b IN ring_carrier (ring_of_integers k))
        ==> rmatrix_apply (ring_of_integers k) A A M v a =
            ring_sum k A (\b. ring_mul k (M a b) (v b))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT; RING_OF_INTEGERS] THEN
  ASM_SMT_TAC[RING_SUM_RING_OF_INTEGERS; RING_MUL; RING_OF_INTEGERS]);;

(* It is an integer at the indices, for all arguments *)
let BEAL_CAL_SWEEP_DATA_TAGS_APPLY_INTEGER = prove
 (`!(k:K ring) (A:idx->bool) M v a.
        a IN A
        ==> rmatrix_apply (ring_of_integers k) A A M v a IN
            ring_carrier (ring_of_integers k)`,
  SIMP_TAC[RMATRIX_APPLY_COMPONENT; RING_SUM]);;

(* The product with a pointwise sum of two vectors, at one index *)
let BEAL_CAL_SWEEP_DATA_TAGS_APPLY_ADD = prove
 (`!(k:K ring) (A:idx->bool) M u w m a.
        FINITE A /\ a IN A /\
        (!b. b IN A ==> M a b IN ring_carrier (ring_of_integers k)) /\
        (!b. b IN A ==> u b IN ring_carrier (ring_of_integers k)) /\
        (!b. b IN A ==> w b IN ring_carrier (ring_of_integers k)) /\
        (!b. b IN A ==> m b = ring_add (ring_of_integers k) (u b) (w b))
        ==> rmatrix_apply (ring_of_integers k) A A M m a =
            ring_add (ring_of_integers k)
              (rmatrix_apply (ring_of_integers k) A A M u a)
              (rmatrix_apply (ring_of_integers k) A A M w a)`,
  ASM_SMT_TAC[RMATRIX_APPLY_COMPONENT; RING_SUM_EQ;
    RING_ADD_LDISTRIB; RING_SUM_ADD; RING_MUL]);;

(* The product with a product of matrices, at one index: the row a of C is   *)
(* the row a of F times B                                                    *)
let BEAL_CAL_SWEEP_DATA_TAGS_APPLY_APPLY = prove
 (`!(k:K ring) (A:idx->bool) F' B C v a.
        FINITE A /\ a IN A /\
        (!c. c IN A ==> F' a c IN ring_carrier (ring_of_integers k)) /\
        (!c b. c IN A /\ b IN A
               ==> B c b IN ring_carrier (ring_of_integers k)) /\
        (!b. b IN A ==> v b IN ring_carrier (ring_of_integers k)) /\
        (!b. b IN A
             ==> ring_sum (ring_of_integers k) A
                   (\c. ring_mul (ring_of_integers k) (F' a c) (B c b)) =
                 C a b)
        ==> rmatrix_apply (ring_of_integers k) A A C v a =
            rmatrix_apply (ring_of_integers k) A A F'
              (rmatrix_apply (ring_of_integers k) A A B v) a`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (ring_of_integers (k:K ring)) (A:idx->bool)
      (\b. ring_sum (ring_of_integers k) A
             (\c. ring_mul (ring_of_integers k) (F' (a:idx) c)
                    (ring_mul (ring_of_integers k) (B c b) (v b))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_SUM_RMUL; RING_MUL; RING_MUL_ASSOC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ASM_SMT_TAC[RING_SUM_EQ; RMATRIX_APPLY_COMPONENT; RING_SUM_LMUL; RING_MUL]);;

(* The product with D after the product with C: a left inverse row *)
let BEAL_CAL_SWEEP_DATA_TAGS_APPLY_INV = prove
 (`!(k:K ring) (A:idx->bool) D C v a.
        FINITE A /\ a IN A /\
        (!c. c IN A ==> D a c IN ring_carrier (ring_of_integers k)) /\
        (!c b. c IN A /\ b IN A
               ==> C c b IN ring_carrier (ring_of_integers k)) /\
        (!b. b IN A ==> v b IN ring_carrier (ring_of_integers k)) /\
        (!b. b IN A
             ==> ring_sum (ring_of_integers k) A
                   (\c. ring_mul (ring_of_integers k) (D a c) (C c b)) =
                 if a = b then ring_1 (ring_of_integers k)
                 else ring_0 (ring_of_integers k))
        ==> rmatrix_apply (ring_of_integers k) A A D
              (rmatrix_apply (ring_of_integers k) A A C v) a =
            v a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `A:idx->bool`; `D:idx->idx->K`; `C:idx->idx->K`;
    `\(a:idx) (b:idx). if a = b then ring_1 (ring_of_integers (k:K ring))
                       else ring_0 (ring_of_integers k)`;
    `v:idx->K`; `a:idx`] BEAL_CAL_SWEEP_DATA_TAGS_APPLY_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (ring_of_integers (k:K ring)) (A:idx->bool)
      (\b. if b = a then (v:idx->K) a else ring_0 (ring_of_integers k))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LID; RING_MUL_LZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA]]);;

(* A tap on the product of a matrix and a vector, at a, from the taps on the *)
(* components of the vector where the row a of the matrix is not 0 (for      *)
(* every field k)                                                            *)
let BEAL_CAL_SWEEP_DATA_TAGS_SUPPORT_MUL_VEC = prove
 (`!(L:beal_series) (k:K ring) (A:idx->bool) W c d M v a.
        beal_pc_series L /\ field k /\ FINITE A /\ beal_pc_world L W /\
        a IN A /\
        (!b. b IN A ==> M a b IN ring_carrier (ring_of_integers k)) /\
        (!ix om b. b IN A
                   ==> v ix om b IN ring_carrier (ring_of_integers k)) /\
        (!b. b IN A /\ ~(M a b = ring_0 (ring_of_integers k))
             ==> beal_pc_world_has_tap_mod L k W c d 0 (\ix om. v ix om b))
        ==> beal_pc_world_has_tap_mod L k W c d 0
              (\ix om. rmatrix_apply (ring_of_integers k) A A M
                         (v ix om) a)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_TAGS_APPLY_K] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `b:idx` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(M:idx->idx->K) a b = ring_0 (ring_of_integers k)` THENL
   [SUBGOAL_THEN
     `(\(ix:I) (om:beal_pc_samples).
          ring_mul (k:K ring) ((M:idx->idx->K) a b) (v ix om b)) =
      (\ix om. ring_0 k)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS; RING_MUL_LZERO];
      MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_ZERO THEN ASM_REWRITE_TAC[]];
    ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_MUL_LEFT]]);;
(* The same for the residue in a scalar-stable probe                         *)
(* (BEAL_PC_WORLD_HAS_RESIDUE_MUL_VEC with the product in the ring of        *)
(* integers)                                                                 *)
let BEAL_CAL_SWEEP_DATA_TAGS_SUPPORT_RESIDUE_MUL_VEC = prove
 (`!(L:beal_series) (k:K ring) (N:num) (A:idx->bool) W si P M v a.
        beal_pc_series L /\ number_field k /\ ~(N = 0) /\ FINITE A /\
        beal_pc_world L W /\ a IN A /\
        beal_pc_probe L si
          (\z. ring_additive_group (beal_stap_mod_ring k N)) P /\
        beal_pc_probe_scalar_stable L si k N P /\
        (!b. b IN A ==> M a b IN ring_carrier (ring_of_integers k)) /\
        (!ix om b. b IN A
                   ==> v ix om b IN ring_carrier (ring_of_integers k)) /\
        (!b. b IN A /\ ~(M a b = ring_0 k)
             ==> beal_pc_world_has_residue k N W P (\ix om. v ix om b))
        ==> beal_pc_world_has_residue k N W P
              (\ix om. rmatrix_apply (ring_of_integers k) A A M
                         (v ix om) a)`,
  ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_TAGS_APPLY_K;
    BEAL_PC_WORLD_HAS_RESIDUE_MUL_VEC]);;


(* ------------------------------------------------------------------------- *)
(* Readings on constant families and on products.                            *)
(* ------------------------------------------------------------------------- *)

(* A reading on a constant family is normalized (with beal_pc_world_sees) *)
let BEAL_CAL_SWEEP_DATA_TAGS_SEES_NORMAL = prove
 (`!(L:beal_series) E R W x.
        beal_pc_read L (\z. E) R /\ beal_pc_world_sees W R x
        ==> beal_pc_world L W /\
            beal_pc_val (\z. beal_cone_env_carrier E) x /\
            beal_pc_world_assigns L W (\z. E) x`,
  ASM_SMT_TAC[beal_pc_world_sees; BEAL_PC_READ_NORMAL]);;

(* What a world sees of the reading of a residue probe on a constant family  *)
(* (BEAL_PC_WORLD_SEES_READ and the definition of beal_pc_world_has_residue) *)
let BEAL_CAL_SWEEP_DATA_TAGS_SEES_RESIDUE_READ = prove
 (`!(L:beal_series) (k:K ring) (N:num) E si P g W z.
        beal_pc_series L /\ number_field k /\ ~(N = 0) /\
        FINITE (beal_cone_env_carrier E) /\
        ~(beal_cone_env_carrier E = {}) /\
        beal_pc_probe L si
          (\z. ring_additive_group (beal_stap_mod_ring k N)) P /\
        (!x. x IN beal_cone_env_carrier E
             ==> g x IN ring_carrier (ring_of_integers k)) /\
        beal_cone_env_typed E si (\x. beal_stap_mod_map k N (g x)) /\
        beal_pc_val (\ix. beal_cone_env_carrier E) z /\
        beal_pc_world_assigns L W (\ix. E) z
        ==> (beal_pc_world_sees W
               (beal_pc_probe_read L si
                  (\z. ring_additive_group (beal_stap_mod_ring k N))
                  (\z. E) P (\z x. beal_stap_mod_map k N (g x))) z <=>
             beal_pc_world_has_residue k N W P (\ix om. g (z ix om)))`,
  ASM_SMT_TAC[beal_pc_world_has_residue; BEAL_PC_WORLD_SEES_READ; beal_pc_envs;
    RING_ADDITIVE_GROUP; BEAL_STAP_MOD_MAP_IN; ALWAYS_EVENTUALLY]);;

(* The components of a value in a product of two environments *)
let BEAL_CAL_SWEEP_DATA_TAGS_VAL_PROD = prove
 (`!PE NE (y:I->S->idx).
        beal_pc_val (\z. beal_cone_env_carrier (beal_cone_env_prod PE NE)) y
        ==> beal_pc_val (\z. ixprod (beal_cone_env_carrier PE)
                                    (beal_cone_env_carrier NE)) y /\
            beal_pc_val (\z. beal_cone_env_carrier PE)
                        (\i w. ixfst (y i w)) /\
            beal_pc_val (\z. beal_cone_env_carrier NE)
                        (\i w. ixsnd (y i w))`,
  ASM_SIMP_TAC[beal_pc_val; BEAL_CONE_ENV_PROD; TR_BASIC_IXPROD_FST_SND]);;

(* BEAL_PC_WORLD_SEES_LEFT, _SEES_RIGHT, _SEES_PROD on constant families *)
let BEAL_CAL_SWEEP_DATA_TAGS_SEES_LEFT = prove
 (`!(L:beal_series) PE NE R W y.
        beal_pc_series L /\ beal_pc_read L (\z. PE) R /\
        FINITE (beal_cone_env_carrier NE) /\
        ~(beal_cone_env_carrier NE = {}) /\
        beal_pc_val (\z. beal_cone_env_carrier (beal_cone_env_prod PE NE)) y
        ==> (beal_pc_world_sees W
               (beal_pc_read_left L (\z. PE) (\z. NE) R) y <=>
             beal_pc_world_assigns L W (\z. beal_cone_env_prod PE NE) y /\
             beal_pc_world_sees W R (\i w. ixfst (y i w)))`,
  ASM_SMT_TAC[BEAL_PC_WORLD_SEES_LEFT; beal_pc_envs;
    BEAL_CAL_SWEEP_DATA_TAGS_VAL_PROD]);;

let BEAL_CAL_SWEEP_DATA_TAGS_SEES_RIGHT = prove
 (`!(L:beal_series) PE NE S W y.
        beal_pc_series L /\
        FINITE (beal_cone_env_carrier PE) /\
        ~(beal_cone_env_carrier PE = {}) /\
        beal_pc_read L (\z. NE) S /\
        beal_pc_val (\z. beal_cone_env_carrier (beal_cone_env_prod PE NE)) y
        ==> (beal_pc_world_sees W
               (beal_pc_read_right L (\z. PE) (\z. NE) S) y <=>
             beal_pc_world_assigns L W (\z. beal_cone_env_prod PE NE) y /\
             beal_pc_world_sees W S (\i w. ixsnd (y i w)))`,
  ASM_SMT_TAC[BEAL_PC_WORLD_SEES_RIGHT; beal_pc_envs;
    BEAL_CAL_SWEEP_DATA_TAGS_VAL_PROD]);;

let BEAL_CAL_SWEEP_DATA_TAGS_SEES_PROD = prove
 (`!(L:beal_series) PE NE R S W y.
        beal_pc_series L /\ beal_pc_read L (\z. PE) R /\
        beal_pc_read L (\z. NE) S /\
        beal_pc_val (\z. beal_cone_env_carrier (beal_cone_env_prod PE NE)) y
        ==> (beal_pc_world_sees W
               (beal_pc_read_prod L (\z. PE) (\z. NE) R S) y <=>
             beal_pc_world_sees W R (\i w. ixfst (y i w)) /\
             beal_pc_world_sees W S (\i w. ixsnd (y i w)))`,
  ASM_SMT_TAC[BEAL_PC_WORLD_SEES_PROD; BEAL_CAL_SWEEP_DATA_TAGS_VAL_PROD]);;

(* ------------------------------------------------------------------------- *)
(* The sweep with noise: standing facts and the supplies.                    *)
(* ------------------------------------------------------------------------- *)

(* The standing facts of the dither argument that do not mention its four    *)
(* readings: the environments are finite and nonempty, the modulus of the    *)
(* tags is not 0, the tags are residue probes, the readings of the protocol  *)
(* are readings                                                              *)
let BEAL_CAL_SWEEP_DATA_TAGS_SETUP = prove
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
            beal_pc_read L (\z. beal_cal_sweep_data_context q A sd n)
              (beal_cal_sweep_data_noisy L k q A sd n) /\
            beal_pc_read L (\z. beal_cal_sweep_data_context q A sd n)
              (beal_cal_sweep_data_joint_basal L q A sd n)`,
  ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_PACKET; BEAL_PACKET_ENV_FINITE;
    BEAL_CAL_SWEEP_DATA_NOISE_FINITE; BEAL_CAL_SWEEP_DATA_TAGS_NE;
    BEAL_CAL_SWEEP_DATA_TAGS_PROBE; BEAL_CAL_SWEEP_DATA_TAGS_MARKERS;
    BEAL_CAL_SWEEP_DATA_BASAL; BEAL_CAL_SWEEP_DATA_RAW;
    BEAL_CAL_SWEEP_DATA_NOISE_TAP; BEAL_CAL_SWEEP_DATA_NOISY;
    BEAL_CAL_SWEEP_DATA_JOINT_BASAL]);;

(* The readings inside the encoded reading (main file), level by level *)
let BEAL_CAL_SWEEP_DATA_TAGS_ENCODED_READS = prove
 (`!(L:beal_series) (k:K ring) q A J sd n t (d:idx->idx->real) (i:num).
        beal_pc_series L /\ number_field k /\ FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n /\
        beal_cal_sweep_data_tags L k A J sd t
        ==> (!a j. a IN A /\ j IN beal_cal_sweep_data_labels J sd a
                   ==> beal_pc_read L (\z. beal_cal_sweep_data_noise q A sd n)
                         (beal_pc_probe_read L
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
                                           i x) a)))) /\
            (!a. a IN A
                 ==> beal_pc_read L (\z. beal_cal_sweep_data_noise q A sd n)
                       (beal_pc_read_fsup L
                          (\z. beal_cal_sweep_data_noise q A sd n)
                          (beal_cal_sweep_data_labels J sd a)
                          (\j. beal_pc_probe_read L
                                 (beal_angle_mid
                                    (beal_packet_angle
                                       (beal_cal_sweep_data_p sd)))
                                 (\z. ring_additive_group
                                        (beal_stap_mod_ring k
                                           (beal_cal_sweep_data_tags_n t)))
                                 (\z. beal_cal_sweep_data_noise q A sd n)
                                 (beal_cal_sweep_data_tags_probe t j (d a j))
                                 (\z x. beal_stap_mod_map k
                                          (beal_cal_sweep_data_tags_n t)
                                          (rmatrix_apply (ring_of_integers k)
                                             A A
                                             (beal_cal_rebate_mat_c
                                                (beal_cal_sweep_data_reb sd j))
                                             (beal_cal_sweep_data_noise_vec q
                                                A n i x) a))))) /\
            beal_pc_read L (\z. beal_cal_sweep_data_noise q A sd n)
              (beal_pc_read_fsup L
                 (\z. beal_cal_sweep_data_noise q A sd n) A
                 (\a. beal_pc_read_fsup L
                        (\z. beal_cal_sweep_data_noise q A sd n)
                        (beal_cal_sweep_data_labels J sd a)
                        (\j. beal_pc_probe_read L
                               (beal_angle_mid
                                  (beal_packet_angle
                                     (beal_cal_sweep_data_p sd)))
                               (\z. ring_additive_group
                                      (beal_stap_mod_ring k
                                         (beal_cal_sweep_data_tags_n t)))
                               (\z. beal_cal_sweep_data_noise q A sd n)
                               (beal_cal_sweep_data_tags_probe t j (d a j))
                               (\z x. beal_stap_mod_map k
                                        (beal_cal_sweep_data_tags_n t)
                                        (rmatrix_apply (ring_of_integers k)
                                           A A
                                           (beal_cal_rebate_mat_c
                                              (beal_cal_sweep_data_reb sd j))
                                           (beal_cal_sweep_data_noise_vec q
                                              A n i x) a)))))`,
  ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_NOISE_FINITE; BEAL_PC_PROBE_READ;
    beal_pc_envs; BEAL_CAL_SWEEP_DATA_TAGS_PROBE;
    RING_ADDITIVE_GROUP; BEAL_STAP_MOD_MAP_IN; RMATRIX_APPLY_COMPONENT;
    RING_SUM; BEAL_CAL_SWEEP_DATA_TAGS_NE; BEAL_PC_READ_FSUP;
    BEAL_CAL_SWEEP_DATA_LABELS_FINITE]);;

(* From noisy row taps, the C-rows of the noisy outputs are tapped through   *)
(* the tag levels (C = F * B and the depth condition)                        *)
let BEAL_CAL_SWEEP_DATA_TAGS_SUPPORT_TAP_C = prove
 (`!(L:beal_series) (k:K ring) q A J sd n g c e W y (i:num) a j.
        beal_pc_series L /\ number_field k /\ FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n /\
        beal_cal_sweep_data_valid k q A J sd g /\
        beal_cal_sweep_data_noise_bound L k q A sd n c e /\
        beal_pc_world_sees W (beal_cal_sweep_data_noisy L k q A sd n) y /\
        i < q /\ a IN A /\ j IN beal_cal_sweep_data_labels J sd a
        ==> beal_pc_world_has_tap_mod L k W
              (beal_angle_cut (beal_packet_angle (beal_cal_sweep_data_p sd)))
              (beal_cal_sweep_data_level sd a j) 0
              (\ix om. rmatrix_apply (ring_of_integers k) A A
                         (beal_cal_rebate_mat_c
                            (beal_cal_sweep_data_reb sd j))
                         (beal_cal_sweep_data_mix k q A sd n i (y ix om))
                         a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [BEAL_CAL_SWEEP_DATA_MEM_LABELS]) THEN
  SUBGOAL_THEN
   `beal_cal_rebate (k:K ring) A (beal_cal_sweep_data_reb sd j) /\
    beal_cal_rebate_valid k A (beal_cal_sweep_data_reb sd j)
      (beal_cal_sweep_data_mat_b sd) (beal_cal_sweep_data_h sd)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_REB; BEAL_CAL_SWEEP_DATA_VALID_REBATE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_REBATE_MAT_F_INTEGER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_MAT_B_INTEGER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_REBATE_VALID_FACTOR) THEN
  BEAL_PC_NORMAL_TAC[BEAL_CAL_SWEEP_DATA_NOISY] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_pc_val]) THEN
  ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_CONTEXT_CARRIER] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\(ix:I) (om:beal_pc_samples).
        rmatrix_apply (ring_of_integers (k:K ring)) A A
          (beal_cal_rebate_mat_c (beal_cal_sweep_data_reb sd j))
          (beal_cal_sweep_data_mix k q A sd n i ((y:beal_val) ix om)) a) =
    (\ix om.
        rmatrix_apply (ring_of_integers k) A A
          (beal_cal_rebate_mat_f (beal_cal_sweep_data_reb sd j))
          (rmatrix_apply (ring_of_integers k) A A
             (beal_cal_sweep_data_mat_b sd)
             (beal_cal_sweep_data_mix k q A sd n i (y ix om))) a)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_TAGS_APPLY_APPLY;
     BEAL_CAL_SWEEP_DATA_MIX];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CAL_SWEEP_DATA_TAGS_SUPPORT_MUL_VEC THEN
  ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_TAGS_APPLY_INTEGER] THEN
  X_GEN_TAC `b:idx` THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_MONO THEN
  EXISTS_TAC `beal_cal_sweep_data_depth (sd:beal_cal_sweep_data) b` THEN
  ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_NOISE_BOUND_TAPS;
    BEAL_CAL_SWEEP_DATA_VALID_LEVEL_LE_DEPTH]);;

(* Markers supply tags through the levels on the C-rows of pure outputs      *)
let BEAL_CAL_SWEEP_DATA_TAGS_SUPPORT_TAG_C = prove
 (`!(L:beal_series) (k:K ring) q A J sd n t g H W x (i:num) a j d.
        beal_pc_series L /\ number_field k /\ FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n /\
        beal_cal_sweep_data_tags L k A J sd t /\
        beal_cal_sweep_data_valid k q A J sd g /\
        beal_cal_sweep_data_tags_valid L k q A J sd n t H /\
        beal_pc_world_sees W (beal_cal_sweep_data_tags_markers t) x /\
        i < q /\ a IN A /\ j IN beal_cal_sweep_data_labels J sd a /\
        beal_cal_sweep_data_base sd <= d /\ d <= H
        ==> beal_pc_world_has_residue k (beal_cal_sweep_data_tags_n t) W
              (beal_pc_probe_focus L
                 (beal_angle_mid
                    (beal_packet_angle (beal_cal_sweep_data_p sd)))
                 (\z. ring_additive_group
                        (beal_stap_mod_ring k (beal_cal_sweep_data_tags_n t)))
                 (beal_cal_sweep_data_tags_probe t j d)
                 (beal_angle_all
                    (beal_packet_angle (beal_cal_sweep_data_p sd)))
                 (vec 0))
              (\ix om. rmatrix_apply (ring_of_integers k) A A
                         (beal_cal_rebate_mat_c
                            (beal_cal_sweep_data_reb sd j))
                         (beal_cal_sweep_data_output k q A sd i (x ix om))
                         a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [BEAL_CAL_SWEEP_DATA_MEM_LABELS]) THEN
  SUBGOAL_THEN
   `beal_cal_rebate (k:K ring) A (beal_cal_sweep_data_reb sd j) /\
    beal_cal_rebate_valid k A (beal_cal_sweep_data_reb sd j)
      (beal_cal_sweep_data_mat_b sd) (beal_cal_sweep_data_h sd)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_REB; BEAL_CAL_SWEEP_DATA_VALID_REBATE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_REBATE_MAT_C_INTEGER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_REBATE_VALID_ACTIVE_C) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_TAGS_NE) THEN
  BEAL_PC_NORMAL_TAC[BEAL_CAL_SWEEP_DATA_TAGS_MARKERS] THEN
  BEAL_PC_APPLY_TAC[BEAL_CAL_SWEEP_DATA_TAGS_PROBE]
    BEAL_CAL_SWEEP_DATA_TAGS_SUPPORT_RESIDUE_MUL_VEC THEN
  ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_OUTPUT; BEAL_PC_PROBE_SCALAR_STABLE_FOCUS;
    BEAL_ANGLE_MID_LE; BEAL_CAL_SWEEP_DATA_TAGS_VALID_SUPPLY;
    BEAL_CAL_SWEEP_DATA_MEM_LABELS; RING_OF_INTEGERS;
    BEAL_CAL_SWEEP_DATA_TAGS_PROBE; BEAL_CAL_SWEEP_DATA_TAGS_VALID_STABLE]);;

(* The core of BEAL_CAL_SWEEP_DATA_TAGS_OVERLAP of the main file: at a world *)
(* that sees the noisy taps and the markers, the tag of a label at its       *)
(* level is supplied on the C-row of the noise (the noisy version less the   *)
(* pure version)                                                             *)
let BEAL_CAL_SWEEP_DATA_TAGS_OVERLAP_SUPPLY = prove
 (`!(L:beal_series) (k:K ring) q A J sd n t g c e H W y (i:num) a j.
        beal_pc_series L /\ number_field k /\ FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n /\
        beal_cal_sweep_data_tags L k A J sd t /\
        beal_cal_sweep_data_valid k q A J sd g /\
        beal_cal_sweep_data_tags_valid L k q A J sd n t H /\
        beal_cal_sweep_data_noise_bound L k q A sd n c e /\
        beal_rate_r g (&12000) <= H /\
        beal_pc_val
          (\z. beal_cone_env_carrier
                 (beal_cone_env_prod
                    (beal_packet_env A (beal_cal_sweep_data_p sd))
                    (beal_cal_sweep_data_noise q A sd n))) y /\
        beal_pc_world_assigns L W (\z. beal_cal_sweep_data_noise q A sd n)
          (\ix om. ixsnd (y ix om)) /\
        beal_pc_world_sees W (beal_cal_sweep_data_noisy L k q A sd n) y /\
        beal_pc_world_sees W (beal_cal_sweep_data_tags_markers t)
          (\ix om. ixfst (y ix om)) /\
        i < q /\ a IN A /\ j IN beal_cal_sweep_data_labels J sd a
        ==> beal_pc_world_has_residue k (beal_cal_sweep_data_tags_n t) W
              (beal_cal_sweep_data_tags_probe t j
                 (beal_cal_sweep_data_level sd a j))
              (\ix om. rmatrix_apply (ring_of_integers k) A A
                         (beal_cal_rebate_mat_c
                            (beal_cal_sweep_data_reb sd j))
                         (beal_cal_sweep_data_noise_vec q A n i
                            (ixsnd (y ix om))) a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_TAGS_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [BEAL_CAL_SWEEP_DATA_MEM_LABELS]) THEN
  SUBGOAL_THEN
   `beal_cal_sweep_data_base (sd:beal_cal_sweep_data) <=
    beal_cal_sweep_data_level sd a j /\
    beal_cal_sweep_data_level sd a j <= H`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_BASE_LE_LEVEL;
     BEAL_CAL_SWEEP_DATA_VALID_LEVEL_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cal_rebate (k:K ring) A (beal_cal_sweep_data_reb sd j)`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_REB]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_REBATE_MAT_C_INTEGER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP BEAL_CAL_SWEEP_DATA_TAGS_VAL_PROD) THEN
  SUBGOAL_THEN
   `!(ix:I) (om:beal_pc_samples) b.
        b IN A
        ==> beal_cal_sweep_data_noise_vec q A (n:beal_cal_sweep_data_noise) i
              (ixsnd ((y:beal_val) ix om)) b IN
            ring_carrier (ring_of_integers (k:K ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_NOISE_VEC; beal_pc_val;
     BEAL_CAL_SWEEP_DATA_NOISE_CARRIER];
    ALL_TAC] THEN
  (* remove the focus on the ambient sector: the noise row is typed in the   *)
  (* middle sector                                                           *)
  MP_TAC(ISPECL
   [`L:beal_series`; `k:K ring`;
    `beal_cal_sweep_data_tags_n (t:beal_cal_sweep_data_tags)`;
    `W:beal_pc_world`;
    `beal_angle_all (beal_packet_angle
       (beal_cal_sweep_data_p (sd:beal_cal_sweep_data)))`;
    `beal_angle_mid (beal_packet_angle
       (beal_cal_sweep_data_p (sd:beal_cal_sweep_data)))`;
    `beal_cal_sweep_data_tags_probe (t:beal_cal_sweep_data_tags) j
       (beal_cal_sweep_data_level (sd:beal_cal_sweep_data) a j)`;
    `\(ix:I) (om:beal_pc_samples).
        rmatrix_apply (ring_of_integers (k:K ring)) A A
          (beal_cal_rebate_mat_c (beal_cal_sweep_data_reb sd j))
          (beal_cal_sweep_data_noise_vec q A n i
             (ixsnd ((y:beal_val) ix om))) a`]
   BEAL_PC_WORLD_HAS_RESIDUE_FOCUS) THEN
  ASM_SIMP_TAC[BEAL_ANGLE_MID_LE] THEN ANTS_TAC THENL
   [BEAL_PC_MAP_TAC[] THEN
    ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_CAL_SWEEP_DATA_NOISE_TYPED];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  (* the noise row is the noisy row less the pure row *)
  SUBGOAL_THEN
   `(\(ix:I) (om:beal_pc_samples).
        rmatrix_apply (ring_of_integers (k:K ring)) A A
          (beal_cal_rebate_mat_c (beal_cal_sweep_data_reb sd j))
          (beal_cal_sweep_data_noise_vec q A n i
             (ixsnd ((y:beal_val) ix om))) a) =
    (\ix om.
        ring_sub k
          (rmatrix_apply (ring_of_integers k) A A
             (beal_cal_rebate_mat_c (beal_cal_sweep_data_reb sd j))
             (beal_cal_sweep_data_mix k q A sd n i (y ix om)) a)
          (rmatrix_apply (ring_of_integers k) A A
             (beal_cal_rebate_mat_c (beal_cal_sweep_data_reb sd j))
             (beal_cal_sweep_data_output k q A sd i (ixfst (y ix om))) a))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN
    MAP_EVERY X_GEN_TAC [`ix:I`; `om:beal_pc_samples`] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `A:idx->bool`;
      `beal_cal_rebate_mat_c
         (beal_cal_sweep_data_reb (sd:beal_cal_sweep_data) j)`;
      `beal_cal_sweep_data_output (k:K ring) q A sd i
         (ixfst ((y:beal_val) ix om))`;
      `beal_cal_sweep_data_noise_vec q A (n:beal_cal_sweep_data_noise) i
         (ixsnd ((y:beal_val) ix om))`;
      `beal_cal_sweep_data_mix (k:K ring) q A sd n i ((y:beal_val) ix om)`;
      `a:idx`] BEAL_CAL_SWEEP_DATA_TAGS_APPLY_ADD) THEN
    ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_OUTPUT; beal_cal_sweep_data_mix] THEN
    DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[RING_OF_INTEGERS] THEN
    RING_TAC THEN
    ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET;
      BEAL_CAL_SWEEP_DATA_TAGS_APPLY_INTEGER];
    ALL_TAC] THEN
  BEAL_PC_APPLY_TAC[] BEAL_PC_WORLD_HAS_RESIDUE_SUB THEN
  ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_TAGS_APPLY_INTEGER] THEN
  CONJ_TAC THENL
     [REWRITE_TAC[GSYM BEAL_ANGLE_CUT_I; GSYM BEAL_ANGLE_CUT_J] THEN
      MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_HAS_RESIDUE_EXACT THEN
      EXISTS_TAC `beal_cal_sweep_data_level (sd:beal_cal_sweep_data) a j` THEN
      ASM_SIMP_TAC[BEAL_ANGLE_CUT_J; BEAL_CAL_SWEEP_DATA_TAGS_SUPPORT_TAP_C;
        BEAL_CAL_SWEEP_DATA_TAGS_VALID_CEIL];
      ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_TAGS_SUPPORT_TAG_C]]);;

(* The core of BEAL_CAL_SWEEP_DATA_TAGS_DECODE of the main file: the tags of *)
(* a label on the C-rows of the noise, at full depth, give its tag on one    *)
(* letter of the noise (D is a left inverse of C on the active set)          *)
let BEAL_CAL_SWEEP_DATA_TAGS_DECODE_SUPPLY = prove
 (`!(L:beal_series) (k:K ring) q A J sd n t g H W z (i:num) a j.
        beal_pc_series L /\ number_field k /\ FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n /\
        beal_cal_sweep_data_tags L k A J sd t /\
        beal_cal_sweep_data_valid k q A J sd g /\
        beal_cal_sweep_data_tags_valid L k q A J sd n t H /\
        beal_rate_r g (&12000) <= H /\
        beal_pc_world L W /\
        beal_pc_val
          (\ix. beal_cone_env_carrier (beal_cal_sweep_data_noise q A sd n))
          z /\
        (!b. b IN A /\ j IN beal_cal_sweep_data_labels J sd b
             ==> beal_pc_world_has_residue k
                   (beal_cal_sweep_data_tags_n t) W
                   (beal_cal_sweep_data_tags_probe t j H)
                   (\ix om. rmatrix_apply (ring_of_integers k) A A
                              (beal_cal_rebate_mat_c
                                 (beal_cal_sweep_data_reb sd j))
                              (beal_cal_sweep_data_noise_vec q A n i
                                 (z ix om)) b)) /\
        i < q /\ a IN A /\ j IN beal_cal_sweep_data_labels J sd a
        ==> beal_pc_world_has_residue k (beal_cal_sweep_data_tags_n t) W
              (beal_cal_sweep_data_tags_probe t j H)
              (\ix om. beal_cal_sweep_data_noise_vec q A n i (z ix om) a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_TAGS_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [BEAL_CAL_SWEEP_DATA_MEM_LABELS]) THEN
  SUBGOAL_THEN
   `beal_cal_rebate (k:K ring) A (beal_cal_sweep_data_reb sd j) /\
    beal_cal_rebate_valid k A (beal_cal_sweep_data_reb sd j)
      (beal_cal_sweep_data_mat_b sd) (beal_cal_sweep_data_h sd)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_REB; BEAL_CAL_SWEEP_DATA_VALID_REBATE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_REBATE_MAT_C_INTEGER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_REBATE_MAT_D_INTEGER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_REBATE_VALID_INV) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_REBATE_VALID_ACTIVE_D) THEN
  SUBGOAL_THEN
   `!(ix:I) (om:beal_pc_samples) b.
        b IN A
        ==> beal_cal_sweep_data_noise_vec q A (n:beal_cal_sweep_data_noise) i
              ((z:beal_val) ix om) b IN
            ring_carrier (ring_of_integers (k:K ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_NOISE_VEC; beal_pc_val;
     BEAL_CAL_SWEEP_DATA_NOISE_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_probe_scalar_stable (L:beal_series)
      (beal_angle_mid (beal_packet_angle
         (beal_cal_sweep_data_p (sd:beal_cal_sweep_data))))
      (k:K ring) (beal_cal_sweep_data_tags_n t)
      (beal_cal_sweep_data_tags_probe t j H)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`j:idx`; `H:real`] o
      MATCH_MP BEAL_CAL_SWEEP_DATA_TAGS_VALID_STABLE) THEN
    ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_VALID_BASE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\(ix:I) (om:beal_pc_samples).
        beal_cal_sweep_data_noise_vec q A (n:beal_cal_sweep_data_noise) i
          ((z:beal_val) ix om) a) =
    (\ix om.
        rmatrix_apply (ring_of_integers (k:K ring)) A A
          (beal_cal_rebate_mat_d (beal_cal_sweep_data_reb sd j))
          (rmatrix_apply (ring_of_integers k) A A
             (beal_cal_rebate_mat_c (beal_cal_sweep_data_reb sd j))
             (beal_cal_sweep_data_noise_vec q A n i (z ix om))) a)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_TAGS_APPLY_INV];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CAL_SWEEP_DATA_TAGS_SUPPORT_RESIDUE_MUL_VEC THEN
  ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_TAGS_APPLY_INTEGER;
    BEAL_CAL_SWEEP_DATA_MEM_LABELS; RING_OF_INTEGERS]);;

(* The core of BEAL_CAL_SWEEP_DATA_TAGS_RECOVER of the main file: at a world *)
(* that sees the noisy taps and knows the noise through the depth H, the     *)
(* pure rows are supplied at the requested depths (the noisy row less the    *)
(* row of the noise)                                                         *)
let BEAL_CAL_SWEEP_DATA_TAGS_RECOVER_SUPPLY = prove
 (`!(L:beal_series) (k:K ring) q A J sd n g c e H W y (i:num) a.
        beal_pc_series L /\ number_field k /\ FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n /\
        beal_cal_sweep_data_valid k q A J sd g /\
        beal_cal_sweep_data_noise_bound L k q A sd n c e /\
        beal_rate_r g (&12000) <= H /\
        beal_pc_val
          (\z. beal_cone_env_carrier
                 (beal_cone_env_prod
                    (beal_packet_env A (beal_cal_sweep_data_p sd))
                    (beal_cal_sweep_data_noise q A sd n))) y /\
        beal_pc_world_assigns L W (\z. beal_cal_sweep_data_noise q A sd n)
          (\ix om. ixsnd (y ix om)) /\
        beal_pc_world_sees W (beal_cal_sweep_data_noisy L k q A sd n) y /\
        beal_pc_world_at L W (beal_cone_up H) (\ix om. ixsnd (y ix om)) /\
        i < q /\ a IN A
        ==> beal_pc_world_has_tap_mod L k W
              (beal_angle_cut (beal_packet_angle (beal_cal_sweep_data_p sd)))
              (beal_cal_sweep_data_h sd a) 0
              (\ix om. rmatrix_apply (ring_of_integers k) A A
                         (beal_cal_sweep_data_mat_b sd)
                         (beal_cal_sweep_data_output k q A sd i
                            (ixfst (y ix om))) a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  BEAL_PC_NORMAL_TAC[BEAL_CAL_SWEEP_DATA_NOISY] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_MAT_B_INTEGER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP BEAL_CAL_SWEEP_DATA_TAGS_VAL_PROD) THEN
  SUBGOAL_THEN
   `!(ix:I) (om:beal_pc_samples) b.
        b IN A
        ==> beal_cal_sweep_data_noise_vec q A (n:beal_cal_sweep_data_noise) i
              (ixsnd ((y:beal_val) ix om)) b IN
            ring_carrier (ring_of_integers (k:K ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_NOISE_VEC; beal_pc_val;
     BEAL_CAL_SWEEP_DATA_NOISE_CARRIER];
    ALL_TAC] THEN
  (* the pure row is the noisy row less the row of the noise *)
  SUBGOAL_THEN
   `(\(ix:I) (om:beal_pc_samples).
        rmatrix_apply (ring_of_integers (k:K ring)) A A
          (beal_cal_sweep_data_mat_b sd)
          (beal_cal_sweep_data_output k q A sd i
             (ixfst ((y:beal_val) ix om))) a) =
    (\ix om.
        ring_sub k
          (rmatrix_apply (ring_of_integers k) A A
             (beal_cal_sweep_data_mat_b sd)
             (beal_cal_sweep_data_mix k q A sd n i (y ix om)) a)
          (rmatrix_apply (ring_of_integers k) A A
             (beal_cal_sweep_data_mat_b sd)
             (beal_cal_sweep_data_noise_vec q A n i (ixsnd (y ix om))) a))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN
    MAP_EVERY X_GEN_TAC [`ix:I`; `om:beal_pc_samples`] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `A:idx->bool`;
      `beal_cal_sweep_data_mat_b (sd:beal_cal_sweep_data)`;
      `beal_cal_sweep_data_output (k:K ring) q A sd i
         (ixfst ((y:beal_val) ix om))`;
      `beal_cal_sweep_data_noise_vec q A (n:beal_cal_sweep_data_noise) i
         (ixsnd ((y:beal_val) ix om))`;
      `beal_cal_sweep_data_mix (k:K ring) q A sd n i ((y:beal_val) ix om)`;
      `a:idx`] BEAL_CAL_SWEEP_DATA_TAGS_APPLY_ADD) THEN
    ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_OUTPUT; beal_cal_sweep_data_mix] THEN
    DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[RING_OF_INTEGERS] THEN
    RING_TAC THEN
    ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET;
      BEAL_CAL_SWEEP_DATA_TAGS_APPLY_INTEGER];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_SUB THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_MONO THEN
    EXISTS_TAC `beal_cal_sweep_data_depth (sd:beal_cal_sweep_data) a` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_NOISE_BOUND_TAPS];
      REWRITE_TAC[beal_cal_sweep_data_depth] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_OF_AT THEN
  EXISTS_TAC `beal_cone_up H` THEN
  ASM_SIMP_TAC[BEAL_ANGLE_CUT_I; BEAL_ANGLE_CUT_J; BEAL_CONE_TEMP_UP;
    BEAL_CAL_SWEEP_DATA_TAGS_APPLY_INTEGER] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`L:beal_series`; `W:beal_pc_world`;
      `\z:I. beal_cal_sweep_data_noise q A (sd:beal_cal_sweep_data) n`;
      `beal_angle_all (beal_packet_angle
         (beal_cal_sweep_data_p (sd:beal_cal_sweep_data)))`;
      `\(ix:I) (om:beal_pc_samples). ixsnd ((y:beal_val) ix om)`;
      `\(z:I) (x:idx).
          rmatrix_apply (ring_of_integers (k:K ring)) A A
            (beal_cal_sweep_data_mat_b sd)
            (beal_cal_sweep_data_noise_vec q A n i x) (a:idx)`]
     BEAL_PC_WORLD_ASSIGNS_TYPED) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_CONE_ENV_TYPED_MONO;
      BEAL_CAL_SWEEP_DATA_NOISE_TYPED; BEAL_ANGLE_MID_LE];
    BEAL_PC_MAP_TAC[];
    BEAL_PC_MAP_TAC[];
    ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_VALID_DEPTH]]);;

(* ------------------------------------------------------------------------- *)
(* Sums and asymptotic values.                                               *)
(* ------------------------------------------------------------------------- *)

(* A sum over ixprod (ixnums q) A of a function of the second component *)
let BEAL_CAL_SWEEP_DATA_TAGS_SUM_IXPROD_SND = prove
 (`!(q:num) A (f:idx->real).
        FINITE A
        ==> sum (ixprod (ixnums q) A) (\p. f (ixsnd p)) = &q * sum A f`,
  ASM_SIMP_TAC[RH_PRICE_ARCH_SUM_IXPROD_LEMMA; TR_BASIC_FINITE_IXNUMS;
    TR_BASIC_IXPAIR; SUM_CONST; TR_BASIC_CARD_IXNUMS]);;

(* Adding a constant to both sides of an asymptotic relation *)
let BEAL_CAL_SWEEP_DATA_TAGS_ASYM_ADD_CONST = prove
 (`(!(u:(I)net) x y c.
        beal_asym_eq u x y
        ==> beal_asym_eq u (\i. x i + c) (\i. y i + c)) /\
   (!(u:(I)net) x y c.
        beal_asym_le u x y
        ==> beal_asym_le u (\i. x i + c) (\i. y i + c))`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

(* The arithmetic of _INITIAL_UPPER of the main file, on representatives *)
let BEAL_CAL_SWEEP_DATA_TAGS_INITIAL_UPPER_ARITH = prove
 (`!(u:(I)net) cin cpr csmb cnt cbas (ent:real) (mk:real) (lf:real).
        beal_asym_le u cin (\i. cpr i + ent) /\
        beal_asym_eq u cpr (\i. csmb i + cnt i) /\
        beal_asym_le u csmb (\i. cbas i + mk) /\
        beal_asym_eq u cbas (\i. lf)
        ==> beal_asym_le u cin (\i. ((lf + mk) + cnt i) + ent)`,
  REPEAT STRIP_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

type_invention_error := false;;
