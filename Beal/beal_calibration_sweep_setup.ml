(* ========================================================================= *)
(* The bookkeeping quantities of a sweep: the labels active at a packet, the *)
(* clipped depths of the tested rows and of the rebates, the volume of a     *)
(* row, the band of a label; the leaf cost, the entropy bill, the marker     *)
(* cost, the reward and the padding; and the first consequences of           *)
(* beal_cal_sweep_data_valid.                                                *)
(*                                                                           *)
(*   beal_cal_sweep_data_labels J sd a         the labels active at the      *)
(*                                             index a                       *)
(*   beal_cal_sweep_data_depth sd a            the clipped depth of a tested *)
(*                                             row                           *)
(*   beal_cal_sweep_data_level sd a j          the clipped depth of a rebate *)
(*   beal_cal_sweep_data_vol k sd a            the volume of a row           *)
(*   beal_cal_sweep_data_band sd j             the band of a label           *)
(*   beal_cal_sweep_data_leaf_cost A sd        the leaf cost                 *)
(*   beal_cal_sweep_data_entropy k q A sd c e  the entropy bill              *)
(*   beal_cal_sweep_data_marker_cost q A J sd  the marker cost               *)
(*   beal_cal_sweep_data_reward q A J sd H     the reward                    *)
(*   beal_cal_sweep_data_padding q A J sd H    the padding                   *)
(* Theorems: BEAL_CAL_SWEEP_DATA_MEM_LABELS, _BASE_LE_DEPTH, _BASE_LE_LEVEL; *)
(* the consequences of validity BEAL_CAL_SWEEP_DATA_VALID_BASE_NONNEG,       *)
(* _DEPTH_LE, _SLOTS_EQ, _MARKERS_EQ, _LEVEL_LE_DEPTH, _LEVEL_LE.            *)
(*                                                                           *)
(* Encoding (see Beal/beal_calibration_sweep_definitions.ml).                *)
(* - Generic in the field: k:K ring. A, J are index sets of idx codes;       *)
(*   beal_cal_sweep_data_labels J sd a is the set {j | j IN J /\ a IN        *)
(*   active (reb j)} (finite for finite J:                                   *)
(*   BEAL_CAL_SWEEP_DATA_LABELS_FINITE); a sum over the labels of a is the   *)
(*   sum over this set.                                                      *)
(* - The operations take, after k, only the index sets and the batch length  *)
(*   their definitions need: beal_cal_sweep_data_labels J; _vol k;           *)
(*   _leaf_cost A; _entropy k q A; _marker_cost, _reward, _padding q A J.    *)
(* - Multisets of slots are multiplicity functions:                          *)
(*   BEAL_CAL_SWEEP_DATA_VALID_SLOTS_EQ is the equation of the               *)
(*   multiplicities, slots a z = nsum (labels a) (\j. if z = slot j then 1   *)
(*   else 0). Sums of tests (BEAL_CAL_SWEEP_DATA_VALID_MARKERS_EQ) are       *)
(*   beal_wp_test_sum k E over A and over the labels (Beal/beal_packet.ml).  *)
(* - The logarithm in beal_cal_sweep_data_leaf_cost is log of the cardinal   *)
(*   of the alphabet, at least 1 for the leaves of a valid packet (as in     *)
(*   beal_packet_leaf_width of Beal/beal_packet.ml); statements about the    *)
(*   leaf cost have the validity of the sweep data.                          *)
(* - An entry of F is not 0: ~(F a b = ring_0 (ring_of_integers k)).         *)
(* Inputs: Beal/beal_calibration_sweep_definitions.ml;                       *)
(* Beal/beal_calibration_support_matrix.ml (BEAL_CAL_MAT_NORMALIZE).         *)
(* Lemmas: BEAL_CAL_MULTISET_BIND_NSUM_SING (the sum of a multiset that is   *)
(* a finite sum of singletons), BEAL_CAL_MAT_LEFT_INVERSE_COMM (a left       *)
(* inverse of a square matrix on a finite index set is a right inverse, and  *)
(* both determinants are units; from RMATRIX_LINV_UNIQUE, RMATRIX_MUL_RINV   *)
(* after normalization by BEAL_CAL_MAT_NORMALIZE).                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_sweep_definitions.ml";;
needs "Beal/beal_calibration_support_matrix.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Labels, clipped depths, volumes, bands.                                   *)
(* ------------------------------------------------------------------------- *)

(* The labels active at the index a *)
let beal_cal_sweep_data_labels = new_definition
 `beal_cal_sweep_data_labels (J:idx->bool) (sd:beal_cal_sweep_data) (a:idx) =
    {j | j IN J /\
         a IN beal_cal_rebate_active (beal_cal_sweep_data_reb sd j)}`;;

let BEAL_CAL_SWEEP_DATA_MEM_LABELS = prove
 (`!J (sd:beal_cal_sweep_data) a j.
        j IN beal_cal_sweep_data_labels J sd a <=>
        j IN J /\ a IN beal_cal_rebate_active (beal_cal_sweep_data_reb sd j)`,
  REWRITE_TAC[beal_cal_sweep_data_labels; IN_ELIM_THM]);;

(* The labels form a finite subset of J *)
let BEAL_CAL_SWEEP_DATA_LABELS_FINITE = prove
 (`!J (sd:beal_cal_sweep_data) a.
        FINITE J
        ==> FINITE (beal_cal_sweep_data_labels J sd a) /\
            beal_cal_sweep_data_labels J sd a SUBSET J`,
  SIMP_TAC[beal_cal_sweep_data_labels; FINITE_RESTRICT; SUBSET_RESTRICT]);;

(* Clipped depths for tested rows *)
let beal_cal_sweep_data_depth = new_definition
 `beal_cal_sweep_data_depth (sd:beal_cal_sweep_data) (a:idx) =
    max (beal_cal_sweep_data_base sd) (beal_cal_sweep_data_h sd a)`;;

(* Clipped depths for each rebate, i.e., through which the slot should       *)
(* count as overlap                                                          *)
let beal_cal_sweep_data_level = new_definition
 `beal_cal_sweep_data_level (sd:beal_cal_sweep_data) (a:idx) (j:idx) =
    max (beal_cal_sweep_data_base sd)
        (beal_cal_rebate_f (beal_cal_sweep_data_reb sd j) a)`;;

let beal_cal_sweep_data_vol = new_definition
 `beal_cal_sweep_data_vol (k:K ring) (sd:beal_cal_sweep_data) (a:idx) =
    sum (complex_embeddings k) (\sg. beal_cal_sweep_data_len sd sg a)`;;

let beal_cal_sweep_data_band = new_definition
 `beal_cal_sweep_data_band (sd:beal_cal_sweep_data) (j:idx) =
    beal_packet_slot_band
      (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j))`;;

let BEAL_CAL_SWEEP_DATA_BASE_LE_DEPTH = prove
 (`!(sd:beal_cal_sweep_data) a.
        beal_cal_sweep_data_base sd <= beal_cal_sweep_data_depth sd a`,
  REWRITE_TAC[beal_cal_sweep_data_depth] THEN REAL_ARITH_TAC);;

let BEAL_CAL_SWEEP_DATA_BASE_LE_LEVEL = prove
 (`!(sd:beal_cal_sweep_data) a j.
        beal_cal_sweep_data_base sd <= beal_cal_sweep_data_level sd a j`,
  REWRITE_TAC[beal_cal_sweep_data_level] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The bills of a sweep.                                                     *)
(* ------------------------------------------------------------------------- *)

let beal_cal_sweep_data_leaf_cost = new_definition
 `beal_cal_sweep_data_leaf_cost (A:idx->bool) (sd:beal_cal_sweep_data) =
    &2 * beal_cal_sweep_data_base sd *
    beal_angle_omega (beal_packet_angle (beal_cal_sweep_data_p sd)) *
    sum A (\a. log (&(CARD (beal_packet_leaf_alpha
                              (beal_packet_leaf (beal_cal_sweep_data_p sd) a)))))`;;

(* Upper price entropy bill with c the per-depth error, e a further          *)
(* per-coordinate error                                                      *)
let beal_cal_sweep_data_entropy = new_definition
 `beal_cal_sweep_data_entropy (k:K ring) (q:num) (A:idx->bool)
                              (sd:beal_cal_sweep_data) (c:real) (e:real) =
    &q * (beal_angle_omega (beal_packet_angle (beal_cal_sweep_data_p sd)) *
          sum A (\a. (beal_cal_sweep_data_depth sd a -
                      beal_cal_sweep_data_base sd) *
                     (beal_cal_sweep_data_vol k sd a + c))) +
    &q * &(CARD A) * e`;;

let beal_cal_sweep_data_marker_cost = new_definition
 `beal_cal_sweep_data_marker_cost (q:num) (A:idx->bool) (J:idx->bool)
                                  (sd:beal_cal_sweep_data) =
    &2 * &q *
    beal_angle_omega (beal_packet_angle (beal_cal_sweep_data_p sd)) *
    sum A (\a. sum (beal_cal_sweep_data_labels J sd a)
                   (\j. beal_band_len
                          (beal_angle_leaf
                             (beal_packet_angle (beal_cal_sweep_data_p sd))
                             (beal_cal_sweep_data_band sd j)) *
                        (beal_cal_sweep_data_top sd -
                         beal_cal_sweep_data_base sd)))`;;

(* Reward by supplying fresh jets jointly through H                          *)
let beal_cal_sweep_data_reward = new_definition
 `beal_cal_sweep_data_reward (q:num) (A:idx->bool) (J:idx->bool)
                             (sd:beal_cal_sweep_data) (H:real) =
    &q * beal_angle_omega (beal_packet_angle (beal_cal_sweep_data_p sd)) *
    sum A (\a. sum (beal_cal_sweep_data_labels J sd a)
                   (\j. &2 * beal_band_len (beal_cal_sweep_data_band sd j) *
                        (H - beal_cal_sweep_data_base sd)))`;;

(* Cost to raise all fresh jets from rebated to full depth                   *)
let beal_cal_sweep_data_padding = new_definition
 `beal_cal_sweep_data_padding (q:num) (A:idx->bool) (J:idx->bool)
                              (sd:beal_cal_sweep_data) (H:real) =
    &q * beal_angle_omega (beal_packet_angle (beal_cal_sweep_data_p sd)) *
    sum A (\a. sum (beal_cal_sweep_data_labels J sd a)
                   (\j. &2 * beal_band_len (beal_cal_sweep_data_band sd j) *
                        (H - beal_cal_sweep_data_level sd a j)))`;;

(* ------------------------------------------------------------------------- *)
(* First consequences of the requirements beal_cal_sweep_data_valid.         *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_SWEEP_DATA_VALID_BASE_NONNEG = prove
 (`!(k:K ring) q A J sd g.
        beal_cal_sweep_data_valid k q A J sd g
        ==> &0 <= beal_cal_sweep_data_base sd`,
  MESON_TAC[BEAL_CAL_SWEEP_DATA_VALID_BASE]);;

let BEAL_CAL_SWEEP_DATA_VALID_DEPTH_LE = prove
 (`!(k:K ring) q A J sd g a.
        beal_cal_sweep_data_valid k q A J sd g /\ a IN A
        ==> beal_cal_sweep_data_depth sd a <= beal_rate_r g (&12000)`,
  REWRITE_TAC[beal_cal_sweep_data_depth; REAL_MAX_LE] THEN
  MESON_TAC[BEAL_CAL_SWEEP_DATA_VALID_BASE; BEAL_CAL_SWEEP_DATA_VALID_DEPTH]);;

let BEAL_CAL_SWEEP_DATA_VALID_SLOTS_EQ = prove
 (`!(k:K ring) q A J sd g a z.
        beal_cal_sweep_data_valid k q A J sd g /\ a IN A
        ==> beal_cal_sweep_data_slots sd a z =
            nsum (beal_cal_sweep_data_labels J sd a)
                 (\j. if z = beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j)
                      then 1 else 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_VALID_SLOTS) THEN
  DISCH_THEN(MP_TAC o SPECL [`a:idx`; `z:beal_packet_slot`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[beal_cal_sweep_data_labels; NSUM_RESTRICT_SET] THEN
  ASM_SMT_TAC[NSUM_EQ]);;

(* The sum of a multiset that is a finite sum of singletons                  *)
let BEAL_CAL_MULTISET_BIND_NSUM_SING = prove
 (`!(sa:I->bool) (sl:I->Z) (ff:Z->P->num).
        FINITE sa
        ==> beal_wp_multiset_bind
              (\z. nsum sa (\j. if z = sl j then 1 else 0)) ff =
            (\p. nsum sa (\j. ff (sl j) p))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_multiset_bind; FUN_EQ_THM] THEN
  X_GEN_TAC `p:P` THEN REWRITE_TAC[GSYM NSUM_RMUL] THEN
  TRANS_TAC EQ_TRANS
   `nsum (IMAGE (sl:I->Z) sa)
      (\z. nsum sa (\j. (if z = sl j then 1 else 0) *
                        (ff:Z->P->num) z p))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[NSUM_SUPERSET; IN_IMAGE; NSUM_EQ_0];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NSUM_SWAP o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `j:I` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!z. (if z = (sl:I->Z) j then 1 else 0) * (ff:Z->P->num) z p =
        (if z = sl j then ff (sl j) p else 0)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES];
    REWRITE_TAC[NSUM_DELTA; IN_IMAGE] THEN ASM_MESON_TAC[]]);;

let BEAL_CAL_SWEEP_DATA_VALID_MARKERS_EQ = prove
 (`!(k:K ring) q A J sd g t.
        number_field k /\ FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_valid k q A J sd g
        ==> beal_packet_markers k q A (beal_cal_sweep_data_p sd)
              (beal_cal_sweep_data_slots sd) t =
            beal_wp_test_sum k
              (beal_packet_env A (beal_cal_sweep_data_p sd)) A
              (\a. beal_wp_test_sum k
                     (beal_packet_env A (beal_cal_sweep_data_p sd))
                     (beal_cal_sweep_data_labels J sd a)
                     (\j. beal_packet_marker k q A (beal_cal_sweep_data_p sd) a
                            (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j))
                            t))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_packet_markers] THEN
  MATCH_MP_TAC BEAL_WP_TEST_SUM_EQ THEN X_GEN_TAC `a:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `beal_cal_sweep_data_slots (sd:beal_cal_sweep_data) a =
    (\z. nsum (beal_cal_sweep_data_labels J sd a)
              (\j. if z = beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j)
                   then 1 else 0))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_VALID_SLOTS_EQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CAL_MULTISET_BIND_NSUM_SING; BEAL_CAL_SWEEP_DATA_LABELS_FINITE;
    BEAL_WP_TEST_SUM_APPLY; BEAL_PACKET_MARKER]);;

let BEAL_CAL_SWEEP_DATA_VALID_LEVEL_LE_DEPTH = prove
 (`!(k:K ring) q A J sd g a b j.
        beal_cal_sweep_data_valid k q A J sd g /\ a IN A /\ b IN A /\
        j IN beal_cal_sweep_data_labels J sd a /\
        ~(beal_cal_rebate_mat_f (beal_cal_sweep_data_reb sd j) a b =
          ring_0 (ring_of_integers k))
        ==> beal_cal_sweep_data_level sd a j <= beal_cal_sweep_data_depth sd b`,
  ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_MEM_LABELS; BEAL_CAL_SWEEP_DATA_VALID_REBATE;
    BEAL_CAL_REBATE_VALID_TRI; beal_cal_sweep_data_level;
    beal_cal_sweep_data_depth]);;

(* A left inverse of a square matrix over a commutative ring is a right      *)
(* inverse, and the determinant is a unit (matrices as functions on the      *)
(* index set, not normalized)                                                *)
let BEAL_CAL_MAT_LEFT_INVERSE_COMM = prove
 (`!(r:R ring) (X:idx->bool) c d.
        FINITE X /\
        (!i j. i IN X /\ j IN X ==> c i j IN ring_carrier r) /\
        (!i j. i IN X /\ j IN X ==> d i j IN ring_carrier r) /\
        (!i j. i IN X /\ j IN X
               ==> ring_sum r X (\l. ring_mul r (d i l) (c l j)) =
                   if i = j then ring_1 r else ring_0 r)
        ==> ring_unit r (ring_det r X c) /\
            ring_unit r (ring_det r X d) /\
            (!i j. i IN X /\ j IN X
                   ==> ring_sum r X (\l. ring_mul r (c i l) (d l j)) =
                       if i = j then ring_1 r else ring_0 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `X:idx->bool`; `d:idx->idx->R`]
    BEAL_CAL_MAT_NORMALIZE) THEN
  MP_TAC(ISPECL [`r:R ring`; `X:idx->bool`; `c:idx->idx->R`]
    BEAL_CAL_MAT_NORMALIZE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c':idx->idx->R` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `d':idx->idx->R` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `rmatrix_mul (r:R ring) X X X (d':idx->idx->R) c' = rmatrix_1 r X`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RMATRIX_EQ THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `X:idx->bool`; `X:idx->bool`] THEN
    SIMP_TAC[RMATRIX_MUL; RMATRIX_1; RMATRIX_MUL_COMPONENT; RMATRIX_1_COMPONENT] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (r:R ring) X
        (\l. ring_mul r ((d:idx->idx->R) i l) ((c:idx->idx->R) l j))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `X:idx->bool`; `c':idx->idx->R`;
                 `d':idx->idx->R`] RMATRIX_LINV_UNIQUE) THEN
  MP_TAC(ISPECL [`r:R ring`; `X:idx->bool`; `d':idx->idx->R`;
                 `c':idx->idx->R`] RMATRIX_RINV_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:R ring`; `X:idx->bool`; `c':idx->idx->R`]
    RMATRIX_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `j:idx` o C AP_THM `i:idx`) THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; RMATRIX_1_COMPONENT] THEN
  ASM_SMT_TAC[RING_SUM_EQ]);;

let BEAL_CAL_SWEEP_DATA_VALID_LEVEL_LE = prove
 (`!(k:K ring) q A J sd g a j.
        number_field k /\ FINITE A /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_valid k q A J sd g /\ a IN A /\
        j IN beal_cal_sweep_data_labels J sd a
        ==> beal_cal_sweep_data_level sd a j <= beal_rate_r g (&12000)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [BEAL_CAL_SWEEP_DATA_MEM_LABELS]) THEN
  SUBGOAL_THEN
   `?b. b IN A /\
        ~(beal_cal_rebate_mat_f (beal_cal_sweep_data_reb sd j) a b =
          ring_0 (ring_of_integers (k:K ring)))`
  STRIP_ASSUME_TAC THENL
   [ALL_TAC;
    TRANS_TAC REAL_LE_TRANS
     `beal_cal_sweep_data_depth (sd:beal_cal_sweep_data) b` THEN
    ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_VALID_LEVEL_LE_DEPTH;
      BEAL_CAL_SWEEP_DATA_VALID_DEPTH_LE]] THEN
  ABBREV_TAC `rb = beal_cal_sweep_data_reb (sd:beal_cal_sweep_data) j` THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_REB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `j:idx`) THEN
  ASM_REWRITE_TAC[beal_cal_rebate] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `j:idx` o
    MATCH_MP BEAL_CAL_SWEEP_DATA_VALID_REBATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_REBATE_VALID_FACTOR) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_REBATE_VALID_INV) THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:K ring)`; `A:idx->bool`;
    `beal_cal_rebate_mat_c (rb:beal_cal_rebate)`;
    `beal_cal_rebate_mat_d (rb:beal_cal_rebate)`]
   BEAL_CAL_MAT_LEFT_INVERSE_COMM) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:idx`; `a:idx`] o CONJUNCT2 o CONJUNCT2) THEN
  ASM_SIMP_TAC[] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!c. c IN A
        ==> beal_cal_rebate_mat_c (rb:beal_cal_rebate) a c =
            ring_0 (ring_of_integers (k:K ring))`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:idx` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:idx`; `c:idx`] o check
     (fun th -> can (find_term (fun t -> is_const t &&
         fst(dest_const t) = "beal_cal_rebate_mat_f")) (concl th) &&
       can (find_term (fun t -> is_const t &&
         fst(dest_const t) = "ring_sum")) (concl th))) THEN
    ASM_SIMP_TAC[RING_SUM_EQ_0; RING_MUL_LZERO; BEAL_CAL_SWEEP_DATA_MAT_B_INTEGER];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_SUM_EQ_0; RING_MUL_LZERO; RING_OF_INTEGERS; FIELD_NONTRIVIAL;
    NUMBER_FIELD_IMP_FIELD]);;

type_invention_error := false;;
