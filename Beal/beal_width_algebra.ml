(* ========================================================================= *)
(* The algebra of the gate on expanded leaves: the twist coefficients of the *)
(* twisted convolution, the gate of two mixed inputs, the launch identity    *)
(* (modulo the auxiliary prime the gate of two shape signals is the pure     *)
(* convolution), the carry expansion of the pre-gate inputs into terms (one  *)
(* per low digit and a remainder per coordinate), and the carry theorem: the *)
(* gate read through the output digit of degree r is the pure convolution of *)
(* the low digits plus contributions whose input weights strictly exceed the *)
(* output threshold.                                                         *)
(*                                                                           *)
(*   beal_width_twist k q S n i j    the twist coefficients                  *)
(*   beal_width_setup_slot P a       a MOD q                                 *)
(*   beal_width_setup_n P i          the length of the low input at the      *)
(*                                   prime i (N i below)                     *)
(*   beal_width_setup_idx P i        the indices of the terms at i           *)
(*   beal_width_setup_deg P i a      the degree of the index a               *)
(*   beal_width_setup_term k D P i x z a                                     *)
(*                                   the terms of the carry expansion        *)
(*   beal_width_setup_contrib k D P i x y z w r a b                          *)
(*                                   the summand contributed by the indices  *)
(*                                   a, b                                    *)
(*   beal_width_wi n a, beal_width_wo n r                                    *)
(*                                   the gradient weights of the inputs and  *)
(*                                   of the outputs                          *)
(*   BEAL_WIDTH_MUL_SUM              the twisted convolution as a double sum *)
(*                                   with the twist coefficients             *)
(*   BEAL_WIDTH_SETUP_GATE_MIX       the gate of two mixed inputs            *)
(*   BEAL_WIDTH_SETUP_LAUNCH_RED     the launch identity                     *)
(*   BEAL_WIDTH_SETUP_TWIST_SLOT     the twist coefficients at slots         *)
(*   BEAL_WIDTH_SETUP_TERM_MEM       a term lies in a power of the prime     *)
(*   BEAL_WIDTH_SETUP_SUM_TERM       the terms of a slot add up to the       *)
(*                                   coordinate of the pre-gate input        *)
(*   BEAL_WIDTH_SETUP_GATE_CONTRIB   the gate as the double sum of the       *)
(*                                   contributions                           *)
(*   BEAL_WIDTH_SETUP_CONTRIB_HIGH   a contribution whose degrees add to     *)
(*                                   more than r is clipped to 0             *)
(*   BEAL_WIDTH_SETUP_CONTRIB_HEAD   the clipped contribution of two low     *)
(*                                   digits with a + b = r                   *)
(*   BEAL_WIDTH_SETUP_CARRY          the carry theorem                       *)
(*                                                                           *)
(* Encoding (see Beal/beal_width_setup.ml and the files it needs).           *)
(* - A coordinate is a number below q; the output coordinate of              *)
(*   beal_width_twist, BEAL_WIDTH_MUL_SUM, BEAL_WIDTH_SETUP_GATE_MIX,        *)
(*   _LAUNCH_RED is n:num. beal_width_setup_slot P a is a MOD q.             *)
(* - The indices of the terms at i are the set beal_width_setup_idx P i of   *)
(*   the elements INL a, a < N i, and INR j, j < q, of the sum type num+num; *)
(*   beal_width_setup_deg and beal_width_setup_term are defined by two       *)
(*   clauses, one for each kind of index. Sums over the indices are ring_sum *)
(*   over that set (in the ring of integers, or in a prefix ring).           *)
(* - In BEAL_WIDTH_SETUP_CARRY the two vectors and the two digit strings are *)
(*   x:bool->num->K and z:bool->idx; the argument of beal_segre_coeff is     *)
(*   \u. beal_width_low_digit L q (z (FST u)) i (SND u) : bool#num->idx, in  *)
(*   the residue field at i (beal_segre_coeff r n x k of                     *)
(*   Beal/beal_segre_coefficients.ml takes the ring first).                  *)
(* - In BEAL_WIDTH_SETUP_LAUNCH_RED, x:bool#num->idx has values in the       *)
(*   residue field at the auxiliary prime for i < d, and the two words are   *)
(*   the codes beal_width_word_mk d (\i. x (b,i)).                           *)
(* - The product of the two digits in BEAL_WIDTH_SETUP_CONTRIB_HEAD is that  *)
(*   of the residue field beal_width_res k (v i); + and the sums on the      *)
(*   right of BEAL_WIDTH_SETUP_CARRY are those of the prefix ring            *)
(*   beal_width_low_prefix k L i (r DIV q).                                  *)
(* - beal_width_wi and beal_width_wo are natural numbers with truncated      *)
(*   subtraction.                                                            *)
(* - D in the ring of integers O is ring_of_num O D, and its square is       *)
(*   ring_pow O (..) 2.                                                      *)
(* - The statements have typing hypotheses for the vectors (integral for     *)
(*   coordinates below q), the digit strings (codes in                       *)
(*   beal_width_low_digits k L q), the indices (i IN beal_width_low_iota L,  *)
(*   n < q, a IN beal_width_setup_idx P i).                                  *)
(* - In BEAL_WIDTH_SETUP_CONTRIB_HEAD a, b are numbers below N i and the     *)
(*   indices are INL a, INL b.                                               *)
(* Typing lemmas: BEAL_WIDTH_TWIST (an integer), BEAL_WIDTH_SETUP_SLOT_LT,   *)
(* BEAL_WIDTH_SETUP_IDX_FINITE, BEAL_WIDTH_SETUP_IDX_CASES (an index is      *)
(* INL a or INR j), BEAL_WIDTH_SETUP_TERM (an integer),                      *)
(* BEAL_WIDTH_SETUP_CONTRIB (an integer).                                    *)
(* Other lemmas: BEAL_WIDTH_STAGE_MUL_CONGR, _STAGE_MUL_LLINEAR,             *)
(* _STAGE_MUL_RLINEAR (the bilinearity of beal_packet_stage_mul),            *)
(* BEAL_WIDTH_SETUP_TERM_MEM_INR, BEAL_WIDTH_WEIGHT_HEAD, _WEIGHT_HIGH (the  *)
(* arithmetic of beal_width_wi and beal_width_wo); and 14 general lemmas on  *)
(* ring sums and bilinear forms in Beal/beal_width_algebra_a.ml (its head    *)
(* lists them).                                                              *)
(* Inputs: Beal/beal_width_setup.ml (and the files it needs);                *)
(* Beal/beal_segre_coefficients.ml (beal_segre_coeff);                       *)
(* Beal/beal_width_algebra_a.ml (support lemmas of the proofs).              *)
(* Proofs. BEAL_WIDTH_SETUP_GATE_MIX by the bilinearity lemmas;              *)
(* BEAL_WIDTH_SETUP_LAUNCH_RED by BEAL_WIDTH_BILIN_TRUNC;                    *)
(* BEAL_WIDTH_SETUP_GATE_CONTRIB by BEAL_WIDTH_BILIN_FIBER;                  *)
(* BEAL_WIDTH_SETUP_CARRY by BEAL_WIDTH_CARRY_CORE, after the double sum is  *)
(* split by the weight condition (BEAL_WIDTH_SUM2_SPLIT).                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_width_setup.ml";;
needs "Beal/beal_segre_coefficients.ml";;
needs "Beal/beal_width_algebra_a.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The twist coefficients of the twisted cyclic convolution.                 *)
(* ------------------------------------------------------------------------- *)

(* The twist coefficients (n is the output coordinate) *)
let beal_width_twist = new_definition
 `beal_width_twist (k:K ring) (q:num) (S:beal_packet_stage)
                   (n:num) (i:num) (j:num) =
    if i + j = n then ring_1 (ring_of_integers k)
    else if i + j = n + q then beal_packet_stage_delta S
    else ring_0 (ring_of_integers k)`;;

(* A twist coefficient is an integer *)
let BEAL_WIDTH_TWIST = prove
 (`!(k:K ring) q S n i j.
        beal_packet_is_stage k q S
        ==> beal_width_twist k q S n i j IN ring_carrier (ring_of_integers k)`,
  ASM_SMT_TAC[beal_packet_is_stage; beal_width_twist; RING_1; RING_0]);;

let BEAL_WIDTH_MUL_SUM = prove
 (`!(k:K ring) (q:num) S x y (n:num).
        beal_packet_is_stage k q S /\
        (!i. i < q
             ==> x i IN ring_carrier (ring_of_integers k) /\
                 y i IN ring_carrier (ring_of_integers k))
        ==> beal_packet_stage_mul k q S x y n =
            ring_sum (ring_of_integers k) {i | i < q}
              (\i. ring_sum (ring_of_integers k) {j | j < q}
                     (\j. ring_mul (ring_of_integers k)
                            (beal_width_twist k q S n i j)
                            (ring_mul (ring_of_integers k) (x i) (y j))))`,
  ASM_SMT_TAC[beal_packet_stage_mul; beal_width_twist; RING_SUM_EQ; RING_MUL;
    RING_MUL_LID; RING_MUL_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* The gate on mixed inputs, the launch identity.                            *)
(* ------------------------------------------------------------------------- *)

(* beal_packet_stage_mul depends on the coordinates below q only *)
let BEAL_WIDTH_STAGE_MUL_CONGR = prove
 (`!(k:K ring) (q:num) S u u' w w' (n:num).
        (!i. i < q ==> u i = u' i) /\ (!i. i < q ==> w i = w' i)
        ==> beal_packet_stage_mul k q S u w n =
            beal_packet_stage_mul k q S u' w' n`,
  ASM_SMT_TAC[beal_packet_stage_mul; RING_SUM_EQ]);;

(* beal_packet_stage_mul is linear in its first vector *)
let BEAL_WIDTH_STAGE_MUL_LLINEAR = prove
 (`!(k:K ring) (q:num) S c a b w (n:num).
        beal_packet_is_stage k q S /\
        c IN ring_carrier (ring_of_integers k) /\
        (!i. i < q
             ==> a i IN ring_carrier (ring_of_integers k) /\
                 b i IN ring_carrier (ring_of_integers k) /\
                 w i IN ring_carrier (ring_of_integers k))
        ==> beal_packet_stage_mul k q S
              (\i. ring_add (ring_of_integers k)
                     (ring_mul (ring_of_integers k) c (a i)) (b i)) w n =
            ring_add (ring_of_integers k)
              (ring_mul (ring_of_integers k) c
                 (beal_packet_stage_mul k q S a w n))
              (beal_packet_stage_mul k q S b w n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i < q
        ==> ring_add (ring_of_integers k)
              (ring_mul (ring_of_integers k) c ((a:num->K) i)) (b i) IN
            ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WIDTH_MUL_SUM; BEAL_WIDTH_BILIN_LLINEAR; FINITE_NUMSEG_LT;
    IN_ELIM_THM; BEAL_WIDTH_TWIST]);;

(* beal_packet_stage_mul is linear in its second vector *)
let BEAL_WIDTH_STAGE_MUL_RLINEAR = prove
 (`!(k:K ring) (q:num) S c u a b (n:num).
        beal_packet_is_stage k q S /\
        c IN ring_carrier (ring_of_integers k) /\
        (!i. i < q
             ==> a i IN ring_carrier (ring_of_integers k) /\
                 b i IN ring_carrier (ring_of_integers k) /\
                 u i IN ring_carrier (ring_of_integers k))
        ==> beal_packet_stage_mul k q S u
              (\i. ring_add (ring_of_integers k)
                     (ring_mul (ring_of_integers k) c (a i)) (b i)) n =
            ring_add (ring_of_integers k)
              (ring_mul (ring_of_integers k) c
                 (beal_packet_stage_mul k q S u a n))
              (beal_packet_stage_mul k q S u b n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i < q
        ==> ring_add (ring_of_integers k)
              (ring_mul (ring_of_integers k) c ((a:num->K) i)) (b i) IN
            ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WIDTH_MUL_SUM; BEAL_WIDTH_BILIN_RLINEAR; FINITE_NUMSEG_LT;
    IN_ELIM_THM; BEAL_WIDTH_TWIST]);;

let BEAL_WIDTH_SETUP_GATE_MIX = prove
 (`!(k:K ring) D P x y z w (n:num).
        number_field k /\ beal_width_setup k D P /\
        (!i. i < beal_width_setup_q P
             ==> x i IN ring_carrier (ring_of_integers k) /\
                 y i IN ring_carrier (ring_of_integers k)) /\
        z IN beal_width_low_digits k (beal_width_setup_l P)
                                   (beal_width_setup_q P) /\
        w IN beal_width_low_digits k (beal_width_setup_l P)
                                   (beal_width_setup_q P) /\
        n < beal_width_setup_q P
        ==> beal_packet_stage_gate k (beal_width_setup_q P)
              (beal_width_setup_stage k P)
              (beal_width_setup_mix k D P x z)
              (beal_width_setup_mix k D P y w) n =
            ring_add (ring_of_integers k)
              (ring_add (ring_of_integers k)
                 (ring_mul (ring_of_integers k)
                    (ring_pow (ring_of_integers k)
                              (ring_of_num (ring_of_integers k) D) 2)
                    (beal_packet_stage_gate k (beal_width_setup_q P)
                       (beal_width_setup_stage k P) x y n))
                 (ring_mul (ring_of_integers k)
                    (ring_of_num (ring_of_integers k) D)
                    (beal_packet_stage_gate k (beal_width_setup_q P)
                       (beal_width_setup_stage k P) x
                       (beal_width_low_signal k (beal_width_setup_l P)
                                              (beal_width_setup_q P) w) n)))
              (beal_packet_stage_gate k (beal_width_setup_q P)
                 (beal_width_setup_stage k P)
                 (beal_width_low_signal k (beal_width_setup_l P)
                                        (beal_width_setup_q P) z)
                 (beal_width_setup_mix k D P y w) n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_SETUP_STAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_LOW) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_packet_is_stage]) THEN
  REWRITE_TAC[beal_packet_stage_gate] THEN
  ABBREV_TAC `q = beal_width_setup_q (P:beal_width_setup)` THEN
  ABBREV_TAC `S = beal_width_setup_stage (k:K ring) P` THEN
  ABBREV_TAC `dd = ring_of_num (ring_of_integers (k:K ring)) D` THEN
  ABBREV_TAC
   `U = rmatrix_apply (ring_of_integers (k:K ring))
          {i:num | i < q} {j:num | j < q}
          (beal_packet_stage_m (S:beal_packet_stage))` THEN
  SUBGOAL_THEN `(dd:K) IN ring_carrier (ring_of_integers k)` ASSUME_TAC THENL
   [EXPAND_TAC "dd" THEN REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(xx:num->K) (i:num).
        i < q
        ==> (U:(num->K)->num->K) xx i IN ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN
    SIMP_TAC[RMATRIX_APPLY_COMPONENT; IN_ELIM_THM; RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(xx:num->K) zz (i:num).
        (!j. j < q ==> xx j IN ring_carrier (ring_of_integers k)) /\ i < q
        ==> (U:(num->K)->num->K) (beal_width_setup_mix k D P xx zz) i =
            ring_add (ring_of_integers k)
              (ring_mul (ring_of_integers k) dd (U xx i))
              (U (beal_width_low_signal k (beal_width_setup_l P) q zz) i)`
  (LABEL_TAC "lin") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `beal_width_setup_mix (k:K ring) D P xx zz =
      (\j. ring_add (ring_of_integers k)
             (ring_mul (ring_of_integers k) dd (xx j))
             (beal_width_low_signal k (beal_width_setup_l P) q zz j))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[FUN_EQ_THM; beal_width_setup_mix];
      ALL_TAC] THEN
    EXPAND_TAC "U" THEN
    MATCH_MP_TAC BEAL_WIDTH_APPLY_LINEAR THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; BEAL_WIDTH_LOW_SIGNAL];
    ALL_TAC] THEN
  ABBREV_TAC `mz = beal_width_setup_mix (k:K ring) D P x z` THEN
  ABBREV_TAC `mw = beal_width_setup_mix (k:K ring) D P y w` THEN
  ABBREV_TAC
   `sz = beal_width_low_signal (k:K ring) (beal_width_setup_l P) q z` THEN
  ABBREV_TAC
   `sw = beal_width_low_signal (k:K ring) (beal_width_setup_l P) q w` THEN
  SUBGOAL_THEN
   `beal_packet_stage_mul (k:K ring) q S
      ((U:(num->K)->num->K) mz) (U mw) n =
    ring_add (ring_of_integers k)
      (ring_mul (ring_of_integers k) dd
         (beal_packet_stage_mul k q S (U x) (U mw) n))
      (beal_packet_stage_mul k q S (U sz) (U mw) n)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_STAGE_MUL_CONGR;
     BEAL_WIDTH_STAGE_MUL_LLINEAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_packet_stage_mul (k:K ring) q S
      ((U:(num->K)->num->K) x) (U mw) n =
    ring_add (ring_of_integers k)
      (ring_mul (ring_of_integers k) dd
         (beal_packet_stage_mul k q S (U x) (U y) n))
      (beal_packet_stage_mul k q S (U x) (U sw) n)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_STAGE_MUL_CONGR;
     BEAL_WIDTH_STAGE_MUL_RLINEAR];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_2] THEN
  MATCH_MP_TAC(RING_RULE
   `!r d a b c:A.
        d IN ring_carrier r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r
        ==> ring_add r (ring_mul r d (ring_add r (ring_mul r d a) b)) c =
            ring_add r (ring_add r (ring_mul r (ring_mul r d d) a)
                                   (ring_mul r d b)) c`) THEN
  ASM_SIMP_TAC[BEAL_PACKET_STAGE_MUL]);;

(* The launch identity: exact ordinary convolution at launch *)
let BEAL_WIDTH_SETUP_LAUNCH_RED = prove
 (`!(k:K ring) D P (x:bool#num->idx) (n:num).
        number_field k /\ beal_width_setup k D P /\
        (!b (i:num).
            i < beal_width_shape_d (beal_width_setup_s P)
            ==> x (b,i) IN
                ring_carrier (beal_width_res k (beal_width_setup_aux P))) /\
        n < beal_width_setup_q P
        ==> beal_width_res_red k (beal_width_setup_aux P)
              (beal_packet_stage_gate k (beal_width_setup_q P)
                 (beal_width_setup_stage k P)
                 (beal_width_shape_sig (beal_width_setup_s P)
                    (beal_width_word_mk
                       (beal_width_shape_d (beal_width_setup_s P))
                       (\i. x (F,i))))
                 (beal_width_shape_sig (beal_width_setup_s P)
                    (beal_width_word_mk
                       (beal_width_shape_d (beal_width_setup_s P))
                       (\i. x (T,i)))) n) =
            beal_segre_coeff (beal_width_res k (beal_width_setup_aux P))
              (beal_width_shape_d (beal_width_setup_s P)) x n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_AUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_SHAPE) THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_SETUP_STAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[beal_packet_stage_gate; BEAL_WIDTH_SETUP_STAGE_CLAUSES] THEN
  ABBREV_TAC `q = beal_width_setup_q (P:beal_width_setup)` THEN
  ABBREV_TAC `aux = beal_width_setup_aux (P:beal_width_setup)` THEN
  ABBREV_TAC `sh = beal_width_setup_s (P:beal_width_setup)` THEN
  ABBREV_TAC `S = beal_width_setup_stage (k:K ring) P` THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_WIDTH_SHAPE_LEN) THEN
  ABBREV_TAC `d = beal_width_shape_d (sh:beal_width_shape)` THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:K ring`; `aux:K->bool`] BEAL_WIDTH_RES_RED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!bb:bool.
        (!i:num. i < q
                 ==> rmatrix_apply (ring_of_integers (k:K ring))
                       {i:num | i < q} {j:num | j < q}
                       (beal_width_shape_m sh)
                       (beal_width_shape_sig sh
                          (beal_width_word_mk d (\i. x (bb,i)))) i IN
                     ring_carrier (ring_of_integers k)) /\
        (!i:num. i < q
                 ==> beal_width_res_red k aux
                       (rmatrix_apply (ring_of_integers (k:K ring))
                          {i:num | i < q} {j:num | j < q}
                          (beal_width_shape_m sh)
                          (beal_width_shape_sig sh
                             (beal_width_word_mk d (\i. x (bb,i)))) i) =
                     if i < d then (x:bool#num->idx) (bb,i)
                     else ring_0 (beal_width_res k aux))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT; IN_ELIM_THM; RING_SUM;
      BEAL_WIDTH_SHAPE_TARGET; BEAL_WIDTH_WORD_MK; BEAL_WIDTH_WORD_WORD_MK];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WIDTH_MUL_SUM] THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:K ring)`; `beal_width_res (k:K ring) aux`;
    `beal_width_res_red (k:K ring) aux`; `{i:num | i < q}`;
    `beal_width_twist (k:K ring) q S n`;
    `rmatrix_apply (ring_of_integers (k:K ring))
       {i:num | i < q} {j:num | j < q} (beal_width_shape_m sh)
       (beal_width_shape_sig sh
          (beal_width_word_mk d (\i:num. (x:bool#num->idx) (F,i))))`;
    `rmatrix_apply (ring_of_integers (k:K ring))
       {i:num | i < q} {j:num | j < q} (beal_width_shape_m sh)
       (beal_width_shape_sig sh
          (beal_width_word_mk d (\i:num. (x:bool#num->idx) (T,i))))`]
   BEAL_WIDTH_HOM_BILIN) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; BEAL_WIDTH_TWIST] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`beal_width_res (k:K ring) aux`; `q:num`; `d:num`;
    `\(i:num) (j:num). beal_width_res_red (k:K ring) aux
                         (beal_width_twist k q S n i j)`;
    `\i:num. beal_width_res_red (k:K ring) aux
       (rmatrix_apply (ring_of_integers (k:K ring))
          {i:num | i < q} {j:num | j < q} (beal_width_shape_m sh)
          (beal_width_shape_sig sh
             (beal_width_word_mk d (\i:num. (x:bool#num->idx) (F,i)))) i)`;
    `\i:num. beal_width_res_red (k:K ring) aux
       (rmatrix_apply (ring_of_integers (k:K ring))
          {i:num | i < q} {j:num | j < q} (beal_width_shape_m sh)
          (beal_width_shape_sig sh
             (beal_width_word_mk d (\i:num. (x:bool#num->idx) (T,i)))) i)`]
   BEAL_WIDTH_BILIN_TRUNC) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_RES_RED_IN; BEAL_WIDTH_TWIST];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[beal_segre_coeff] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[RING_SUM_EQ;
    beal_width_twist; RING_MUL; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0;
    RING_MUL_LID; RING_MUL_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* Carry expansion of pre-gate inputs.                                       *)
(* ------------------------------------------------------------------------- *)

let beal_width_setup_slot = new_definition
 `beal_width_setup_slot (P:beal_width_setup) (a:num) =
    a MOD beal_width_setup_q P`;;

(* A slot is a coordinate below q *)
let BEAL_WIDTH_SETUP_SLOT_LT = prove
 (`!(k:K ring) D P (a:num).
        beal_width_setup k D P
        ==> beal_width_setup_slot P a < beal_width_setup_q P`,
  ASM_SMT_TAC[BEAL_WIDTH_SETUP_POS; beal_width_setup_slot]);;

let BEAL_WIDTH_SETUP_TWIST_SLOT = prove
 (`!(k:K ring) D P (r:num) (a:num) (b:num).
        number_field k /\ beal_width_setup k D P
        ==> ?c:num.
              (a + b) DIV beal_width_setup_q P =
              a DIV beal_width_setup_q P + b DIV beal_width_setup_q P + c /\
              beal_width_twist k (beal_width_setup_q P)
                (beal_width_setup_stage k P)
                (beal_width_setup_slot P r) (beal_width_setup_slot P a)
                (beal_width_setup_slot P b) =
              if (a + b) MOD beal_width_setup_q P =
                 r MOD beal_width_setup_q P
              then ring_pow (ring_of_integers k)
                     (beal_width_low_delta k (beal_width_setup_l P)) c
              else ring_0 (ring_of_integers k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_LOW) THEN
  MP_TAC(ISPECL [`k:K ring`; `D:num`; `beal_width_setup_l (P:beal_width_setup)`]
    BEAL_WIDTH_LOW_DELTA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[beal_width_twist; beal_width_setup_slot;
              BEAL_WIDTH_SETUP_STAGE_CLAUSES] THEN
  ABBREV_TAC `q = beal_width_setup_q (P:beal_width_setup)` THEN
  ABBREV_TAC `dl = beal_width_low_delta (k:K ring) (beal_width_setup_l P)` THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `(a MOD q + b MOD q) DIV q` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[DIV_MULT_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a + b) MOD q = (a MOD q + b MOD q) MOD q` SUBST1_TAC THENL
   [REWRITE_TAC[MOD_ADD_MOD]; ALL_TAC] THEN
  SUBGOAL_THEN `a MOD q < q /\ b MOD q < q /\ r MOD q < q` MP_TAC THENL
   [ASM_REWRITE_TAC[MOD_LT_EQ]; ALL_TAC] THEN
  SPEC_TAC(`r MOD q`,`rho:num`) THEN SPEC_TAC(`b MOD q`,`w:num`) THEN
  SPEC_TAC(`a MOD q`,`u:num`) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `u + w:num < q` THENL
   [ASM_SMT_TAC[DIV_LT; RING_POW_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`u + w:num`; `q:num`; `1`; `(u + w) - q:num`] DIV_UNIQ) THEN
  ASM_SMT_TAC[RING_POW_1]);;

(* The length of the low input at the prime i *)
let beal_width_setup_n = new_definition
 `beal_width_setup_n (P:beal_width_setup) (i:idx) =
    beal_width_low_m (beal_width_setup_l P) i * beal_width_setup_q P`;;

(* The indices of the terms at i, as a set of num+num *)
let beal_width_setup_idx = new_definition
 `beal_width_setup_idx (P:beal_width_setup) (i:idx) =
    IMAGE (INL:num->num+num) {a | a < beal_width_setup_n P i} UNION
    IMAGE (INR:num->num+num) {j | j < beal_width_setup_q P}`;;

let BEAL_WIDTH_SETUP_IDX_FINITE = prove
 (`!(P:beal_width_setup) i. FINITE (beal_width_setup_idx P i)`,
  SIMP_TAC[beal_width_setup_idx; FINITE_UNION; FINITE_IMAGE; FINITE_NUMSEG_LT]);;

(* An index is INL c, c < N i, or INR j, j < q *)
let BEAL_WIDTH_SETUP_IDX_CASES = prove
 (`!(P:beal_width_setup) i a.
        a IN beal_width_setup_idx P i <=>
        (?c. c < beal_width_setup_n P i /\ a = INL c) \/
        (?j. j < beal_width_setup_q P /\ a = INR j)`,
  REWRITE_TAC[beal_width_setup_idx; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let beal_width_setup_deg = define
 `(!(P:beal_width_setup) (i:idx) (a:num).
        beal_width_setup_deg P i (INL a) = a) /\
  (!(P:beal_width_setup) (i:idx) (j:num).
        beal_width_setup_deg P i (INR j) = beal_width_setup_n P i + j)`;;

(* The terms: one per low digit, plus a remainder per coordinate *)
let beal_width_setup_term = define
 `(!(k:K ring) (D:num) (P:beal_width_setup) (i:idx) (x:num->K) (z:idx)
    (a:num).
     beal_width_setup_term k D P i x z (INL a) =
     ring_mul (ring_of_integers k)
       (ring_pow (ring_of_integers k)
          (beal_width_low_delta k (beal_width_setup_l P))
          (a DIV beal_width_setup_q P))
       (beal_width_low_rep k (beal_width_setup_l P) i
          (beal_width_low_digit (beal_width_setup_l P)
                                (beal_width_setup_q P) z i a))) /\
  (!(k:K ring) (D:num) (P:beal_width_setup) (i:idx) (x:num->K) (z:idx)
    (j:num).
     beal_width_setup_term k D P i x z (INR j) =
     ring_sub (ring_of_integers k)
       (rmatrix_apply (ring_of_integers k)
          {r | r < beal_width_setup_q P} {c | c < beal_width_setup_q P}
          (beal_packet_stage_m (beal_width_setup_stage k P))
          (beal_width_setup_mix k D P x z) j)
       (ring_sum (ring_of_integers k)
          {n | n < beal_width_low_m (beal_width_setup_l P) i}
          (\n. ring_mul (ring_of_integers k)
                 (ring_pow (ring_of_integers k)
                    (beal_width_low_delta k (beal_width_setup_l P)) n)
                 (beal_width_low_rep k (beal_width_setup_l P) i
                    (beal_width_low_digit (beal_width_setup_l P)
                       (beal_width_setup_q P) z i
                       (j + beal_width_setup_q P * n))))))`;;

(* A term is an integer *)
let BEAL_WIDTH_SETUP_TERM = prove
 (`!(k:K ring) D P i x z a.
        number_field k /\ beal_width_setup k D P /\
        i IN beal_width_low_iota (beal_width_setup_l P) /\
        (!r. r < beal_width_setup_q P
             ==> x r IN ring_carrier (ring_of_integers k)) /\
        z IN beal_width_low_digits k (beal_width_setup_l P)
                                   (beal_width_setup_q P) /\
        a IN beal_width_setup_idx P i
        ==> beal_width_setup_term k D P i x z a IN
            ring_carrier (ring_of_integers k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_WIDTH_SETUP_IDX_CASES] THEN
  ASM_SMT_TAC[BEAL_WIDTH_SETUP_LOW; beal_width_setup_term; RING_MUL; RING_POW;
    BEAL_WIDTH_LOW_DELTA; BEAL_WIDTH_LOW_REP; BEAL_WIDTH_LOW_DIGIT;
    beal_width_setup_n; BEAL_WIDTH_LOW_FIN; RING_SUB; RING_SUM;
    RMATRIX_APPLY_COMPONENT]);;

(* The remainder term lies in the m-th power of the prime (the second case   *)
(* of BEAL_WIDTH_SETUP_TERM_MEM)                                             *)
let BEAL_WIDTH_SETUP_TERM_MEM_INR = prove
 (`!(k:K ring) D P i x z (j:num).
        number_field k /\ beal_width_setup k D P /\
        i IN beal_width_low_iota (beal_width_setup_l P) /\
        (!r. r < beal_width_setup_q P
             ==> x r IN ring_carrier (ring_of_integers k)) /\
        z IN beal_width_low_digits k (beal_width_setup_l P)
                                   (beal_width_setup_q P) /\
        j < beal_width_setup_q P
        ==> beal_width_setup_term k D P i x z (INR j) IN
            ideal_pow (ring_of_integers k)
              (beal_width_low_v (beal_width_setup_l P) i)
              (beal_width_low_m (beal_width_setup_l P) i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_LOW) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_POS) THEN
  REWRITE_TAC[beal_width_setup_term] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_SHAPE) THEN
  REWRITE_TAC[BEAL_WIDTH_SETUP_STAGE_CLAUSES] THEN
  ABBREV_TAC `q = beal_width_setup_q (P:beal_width_setup)` THEN
  ABBREV_TAC `L = beal_width_setup_l (P:beal_width_setup)` THEN
  ABBREV_TAC `dd = ring_of_num (ring_of_integers (k:K ring)) D` THEN
  SUBGOAL_THEN
   `(dd:K) IN ring_carrier (ring_of_integers k) /\
    rmatrix_apply (ring_of_integers (k:K ring))
      {r:num | r < q} {c:num | c < q}
      (beal_width_shape_m (beal_width_setup_s P))
      (beal_width_setup_mix k D P x z) j IN
    ring_carrier (ring_of_integers k) /\
    beal_width_low_signal (k:K ring) L q z j IN
    ring_carrier (ring_of_integers k) /\
    beal_width_setup_mix (k:K ring) D P x z j IN
    ring_carrier (ring_of_integers k) /\
    (x:num->K) j IN ring_carrier (ring_of_integers k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_NUM; RING_SUM; RMATRIX_APPLY_COMPONENT;
     BEAL_WIDTH_LOW_SIGNAL; BEAL_WIDTH_SETUP_MIX];
    ALL_TAC] THEN
  ABBREV_TAC
   `A = rmatrix_apply (ring_of_integers (k:K ring))
          {r:num | r < q} {c:num | c < q}
          (beal_width_shape_m (beal_width_setup_s P))
          (beal_width_setup_mix k D P x z) j` THEN
  ABBREV_TAC `sg = beal_width_low_signal (k:K ring) L q z j` THEN
  ABBREV_TAC `mj = beal_width_setup_mix (k:K ring) D P x z j` THEN
  ABBREV_TAC
   `sm = ring_sum (ring_of_integers (k:K ring))
           {n:num | n < beal_width_low_m L i}
           (\n. ring_mul (ring_of_integers k)
                  (ring_pow (ring_of_integers k)
                            (beal_width_low_delta k L) n)
                  (beal_width_low_rep k L i
                     (beal_width_low_digit L q z i (j + q * n))))` THEN
  SUBGOAL_THEN `(sm:K) IN ring_carrier (ring_of_integers k)` ASSUME_TAC THENL
   [EXPAND_TAC "sm" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (ring_of_integers (k:K ring)) A sm =
    ring_add (ring_of_integers k)
      (ring_sub (ring_of_integers k) A sg)
      (ring_sub (ring_of_integers k) sg sm)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!r a b c:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_sub r a c = ring_add r (ring_sub r a b) (ring_sub r b c)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY EXPAND_TAC ["sg"; "sm"] THEN
    ASM_SIMP_TAC[BEAL_WIDTH_LOW_SIGNAL_LEAD]] THEN
  SUBGOAL_THEN
   `ring_divides (ring_of_integers (k:K ring)) dd
      (ring_sub (ring_of_integers k) A sg)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_divides (ring_of_integers (k:K ring)) dd
        (ring_sub (ring_of_integers k) A mj) /\
      ring_divides (ring_of_integers k) dd
        (ring_sub (ring_of_integers k) mj sg)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_DIVIDES_TRANS THEN
        EXISTS_TAC `ring_pow (ring_of_integers (k:K ring)) dd 2` THEN
        CONJ_TAC THENL
         [ASM_SMT_TAC[RING_POW_2; RING_DIVIDES_RMUL; RING_DIVIDES_REFL];
          MAP_EVERY EXPAND_TAC ["A"; "mj"; "dd"] THEN
          ASM_SIMP_TAC[BEAL_WIDTH_SHAPE_SUB_DVD; BEAL_WIDTH_SETUP_MIX]];
        SUBGOAL_THEN
         `ring_sub (ring_of_integers (k:K ring)) mj sg =
          ring_mul (ring_of_integers k) dd ((x:num->K) j)`
        SUBST1_TAC THENL
         [MAP_EVERY EXPAND_TAC ["mj"; "sg"] THEN
          REWRITE_TAC[beal_width_setup_mix] THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC(RING_RULE
           `!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r
                      ==> ring_sub r (ring_add r a b) b = a`) THEN
          ASM_SIMP_TAC[RING_MUL];
          ASM_SIMP_TAC[RING_DIVIDES_RMUL; RING_DIVIDES_REFL]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub (ring_of_integers (k:K ring)) A sg =
      ring_add (ring_of_integers k)
        (ring_sub (ring_of_integers k) A mj)
        (ring_sub (ring_of_integers k) mj sg)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r a b c:A.
          a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
          ==> ring_sub r a c = ring_add r (ring_sub r a b) (ring_sub r b c)`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_DIVIDES_ADD THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `D:num`; `L:beal_width_low`;
    `ring_sub (ring_of_integers (k:K ring)) A sg`] BEAL_WIDTH_LOW_DVD_IFF) THEN
  ASM_SMT_TAC[RING_SUB]);;

let BEAL_WIDTH_SETUP_TERM_MEM = prove
 (`!(k:K ring) D P i x z a.
        number_field k /\ beal_width_setup k D P /\
        i IN beal_width_low_iota (beal_width_setup_l P) /\
        (!r. r < beal_width_setup_q P
             ==> x r IN ring_carrier (ring_of_integers k)) /\
        z IN beal_width_low_digits k (beal_width_setup_l P)
                                   (beal_width_setup_q P) /\
        a IN beal_width_setup_idx P i
        ==> beal_width_setup_term k D P i x z a IN
            ideal_pow (ring_of_integers k)
              (beal_width_low_v (beal_width_setup_l P) i)
              (beal_width_setup_deg P i a DIV beal_width_setup_q P)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_WIDTH_SETUP_IDX_CASES] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_LOW) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_POS) THEN
  ASM_REWRITE_TAC[beal_width_setup_deg] THENL
   [ASM_SMT_TAC[beal_width_setup_term; IN_RING_IDEAL_RMUL; RING_IDEAL_IDEAL_POW;
      BEAL_WIDTH_LOW_DELTA_POW_MEM; BEAL_WIDTH_LOW_REP; BEAL_WIDTH_LOW_DIGIT;
      beal_width_setup_n; BEAL_WIDTH_LOW_FIN];
    ASM_SMT_TAC[beal_width_setup_n; DIV_MULT_ADD; DIV_LT;
      BEAL_WIDTH_SETUP_TERM_MEM_INR]]);;

let BEAL_WIDTH_SETUP_SUM_TERM = prove
 (`!(k:K ring) D P i x z (j:num).
        number_field k /\ beal_width_setup k D P /\
        i IN beal_width_low_iota (beal_width_setup_l P) /\
        (!r. r < beal_width_setup_q P
             ==> x r IN ring_carrier (ring_of_integers k)) /\
        z IN beal_width_low_digits k (beal_width_setup_l P)
                                   (beal_width_setup_q P) /\
        j < beal_width_setup_q P
        ==> ring_sum (ring_of_integers k) (beal_width_setup_idx P i)
              (\a. if beal_width_setup_slot P (beal_width_setup_deg P i a) = j
                   then beal_width_setup_term k D P i x z a
                   else ring_0 (ring_of_integers k)) =
            rmatrix_apply (ring_of_integers k)
              {r | r < beal_width_setup_q P} {c | c < beal_width_setup_q P}
              (beal_packet_stage_m (beal_width_setup_stage k P))
              (beal_width_setup_mix k D P x z) j`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_POS) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `D:num`; `P:beal_width_setup`; `i:idx`; `x:num->K`; `z:idx`;
    `(INR j):num+num`] BEAL_WIDTH_SETUP_TERM) THEN
  ASM_REWRITE_TAC[BEAL_WIDTH_SETUP_IDX_CASES] THEN ANTS_TAC THENL
   [DISJ2_TAC THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  REWRITE_TAC[beal_width_setup_idx] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    ASM_SMT_TAC[DISJOINT; IN_IMAGE];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:K ring)`; `INL:num->num+num`;
    `\a:num+num.
        if beal_width_setup_slot P (beal_width_setup_deg P i a) = j
        then beal_width_setup_term (k:K ring) D P i x z a
        else ring_0 (ring_of_integers k)`;
    `{a:num | a < beal_width_setup_n (P:beal_width_setup) i}`] RING_SUM_IMAGE) THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:K ring)`; `INR:num->num+num`;
    `\a:num+num.
        if beal_width_setup_slot P (beal_width_setup_deg P i a) = j
        then beal_width_setup_term (k:K ring) D P i x z a
        else ring_0 (ring_of_integers k)`;
    `{c:num | c < beal_width_setup_q (P:beal_width_setup)}`] RING_SUM_IMAGE) THEN
  SIMP_TAC[injectivity "sum"] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[o_DEF; beal_width_setup_deg; beal_width_setup_slot] THEN
  SUBGOAL_THEN
   `ring_sum (ring_of_integers (k:K ring))
      {c:num | c < beal_width_setup_q P}
      (\c. if (beal_width_setup_n P i + c) MOD beal_width_setup_q P = j
           then beal_width_setup_term k D P i x z (INR c)
           else ring_0 (ring_of_integers k)) =
    beal_width_setup_term k D P i x z (INR j)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum (ring_of_integers (k:K ring))
        {c:num | c < beal_width_setup_q P}
        (\c. if c = j then beal_width_setup_term k D P i x z (INR j)
             else ring_0 (ring_of_integers k))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ; beal_width_setup_n; MOD_MULT_ADD;
       MOD_LT];
      ASM_REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum (ring_of_integers (k:K ring))
      {a:num | a < beal_width_setup_n P i}
      (\a. if a MOD beal_width_setup_q P = j
           then beal_width_setup_term k D P i x z (INL a)
           else ring_0 (ring_of_integers k)) =
    ring_sum (ring_of_integers k)
      {n:num | n < beal_width_low_m (beal_width_setup_l P) i}
      (\n. ring_mul (ring_of_integers k)
             (ring_pow (ring_of_integers k)
                (beal_width_low_delta k (beal_width_setup_l P)) n)
             (beal_width_low_rep k (beal_width_setup_l P) i
                (beal_width_low_digit (beal_width_setup_l P)
                   (beal_width_setup_q P) z i
                   (j + beal_width_setup_q P * n))))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`\a:num. a MOD beal_width_setup_q (P:beal_width_setup) = j`;
      `ring_of_integers (k:K ring)`;
      `{a:num | a < beal_width_setup_n (P:beal_width_setup) i}`;
      `\a:num. beal_width_setup_term (k:K ring) D P i x z (INL a)`]
     RING_SUM_RESTRICT_SET) THEN
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
    EXISTS_TAC `\a:num. a DIV beal_width_setup_q (P:beal_width_setup)` THEN
    EXISTS_TAC `\n:num. j + beal_width_setup_q (P:beal_width_setup) * n` THEN
    ASM_SMT_TAC[beal_width_setup_n; beal_width_setup_term;
      DIV_MULT_ADD; DIV_LT; RDIV_LT_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[beal_width_setup_term] THEN
  MATCH_MP_TAC(RING_RULE
   `!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r
              ==> ring_add r b (ring_sub r a b) = a`) THEN
  ASM_SIMP_TAC[RING_SUM; RMATRIX_APPLY_COMPONENT; IN_ELIM_THM]);;

(* The single summand contributed by the indices a, b, before clipping *)
let beal_width_setup_contrib = new_definition
 `beal_width_setup_contrib (k:K ring) (D:num) (P:beal_width_setup) (i:idx)
                           (x:num->K) (y:num->K) (z:idx) (w:idx) (r:num)
                           (a:num+num) (b:num+num) =
    ring_mul (ring_of_integers k)
      (beal_width_twist k (beal_width_setup_q P) (beal_width_setup_stage k P)
         (beal_width_setup_slot P r)
         (beal_width_setup_slot P (beal_width_setup_deg P i a))
         (beal_width_setup_slot P (beal_width_setup_deg P i b)))
      (ring_mul (ring_of_integers k)
         (beal_width_setup_term k D P i x z a)
         (beal_width_setup_term k D P i y w b))`;;

(* A contribution is an integer *)
let BEAL_WIDTH_SETUP_CONTRIB = prove
 (`!(k:K ring) D P i x y z w (r:num) a b.
        number_field k /\ beal_width_setup k D P /\
        i IN beal_width_low_iota (beal_width_setup_l P) /\
        (!c. c < beal_width_setup_q P
             ==> x c IN ring_carrier (ring_of_integers k) /\
                 y c IN ring_carrier (ring_of_integers k)) /\
        z IN beal_width_low_digits k (beal_width_setup_l P)
                                   (beal_width_setup_q P) /\
        w IN beal_width_low_digits k (beal_width_setup_l P)
                                   (beal_width_setup_q P) /\
        a IN beal_width_setup_idx P i /\ b IN beal_width_setup_idx P i
        ==> beal_width_setup_contrib k D P i x y z w r a b IN
            ring_carrier (ring_of_integers k)`,
  ASM_SMT_TAC[beal_width_setup_contrib; RING_MUL; BEAL_WIDTH_TWIST;
    BEAL_WIDTH_SETUP_STAGE; BEAL_WIDTH_SETUP_TERM]);;

let BEAL_WIDTH_SETUP_GATE_CONTRIB = prove
 (`!(k:K ring) D P i x y z w (r:num).
        number_field k /\ beal_width_setup k D P /\
        i IN beal_width_low_iota (beal_width_setup_l P) /\
        (!c. c < beal_width_setup_q P
             ==> x c IN ring_carrier (ring_of_integers k) /\
                 y c IN ring_carrier (ring_of_integers k)) /\
        z IN beal_width_low_digits k (beal_width_setup_l P)
                                   (beal_width_setup_q P) /\
        w IN beal_width_low_digits k (beal_width_setup_l P)
                                   (beal_width_setup_q P)
        ==> beal_packet_stage_gate k (beal_width_setup_q P)
              (beal_width_setup_stage k P)
              (beal_width_setup_mix k D P x z)
              (beal_width_setup_mix k D P y w)
              (beal_width_setup_slot P r) =
            ring_sum (ring_of_integers k) (beal_width_setup_idx P i)
              (\a. ring_sum (ring_of_integers k) (beal_width_setup_idx P i)
                     (\b. beal_width_setup_contrib k D P i x y z w r a b))`,
  let um m =
    mk_comb(`rmatrix_apply (ring_of_integers (k:K ring))
       {i:num | i < beal_width_setup_q P} {j:num | j < beal_width_setup_q P}
       (beal_packet_stage_m (beal_width_setup_stage k P))`,m) in
  let ux = um `beal_width_setup_mix (k:K ring) D P x z`
  and uy = um `beal_width_setup_mix (k:K ring) D P y w` in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_SETUP_STAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_POS) THEN
  REWRITE_TAC[beal_packet_stage_gate; beal_width_setup_contrib] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `beal_width_setup_q (P:beal_width_setup)`;
    `beal_width_setup_stage (k:K ring) P`;
    ux; uy;
    `beal_width_setup_slot (P:beal_width_setup) r`] BEAL_WIDTH_MUL_SUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT; IN_ELIM_THM; RING_SUM];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:K ring)`;
    `beal_width_setup_idx (P:beal_width_setup) i`;
    `beal_width_setup_q (P:beal_width_setup)`;
    `\a:num+num. beal_width_setup_slot (P:beal_width_setup)
                   (beal_width_setup_deg P i a)`;
    `beal_width_setup_term (k:K ring) D P i x z`;
    `beal_width_setup_term (k:K ring) D P i y w`;
    `beal_width_twist (k:K ring) (beal_width_setup_q P)
       (beal_width_setup_stage k P) (beal_width_setup_slot P r)`;
    ux; uy]
   BEAL_WIDTH_BILIN_FIBER) THEN
  ASM_SIMP_TAC[BEAL_WIDTH_SETUP_IDX_FINITE; BEAL_WIDTH_TWIST;
    BEAL_WIDTH_SETUP_TERM; BEAL_WIDTH_SETUP_SLOT_LT; BEAL_WIDTH_SETUP_SUM_TERM]);;

let BEAL_WIDTH_SETUP_CONTRIB_HIGH = prove
 (`!(k:K ring) D P i x y z w (r:num) a b.
        number_field k /\ beal_width_setup k D P /\
        i IN beal_width_low_iota (beal_width_setup_l P) /\
        (!c. c < beal_width_setup_q P
             ==> x c IN ring_carrier (ring_of_integers k) /\
                 y c IN ring_carrier (ring_of_integers k)) /\
        z IN beal_width_low_digits k (beal_width_setup_l P)
                                   (beal_width_setup_q P) /\
        w IN beal_width_low_digits k (beal_width_setup_l P)
                                   (beal_width_setup_q P) /\
        a IN beal_width_setup_idx P i /\ b IN beal_width_setup_idx P i /\
        r < beal_width_setup_deg P i a + beal_width_setup_deg P i b
        ==> beal_width_low_clip k (beal_width_setup_l P) i
              (r DIV beal_width_setup_q P)
              (beal_width_setup_contrib k D P i x y z w r a b) =
            ring_0 (beal_width_low_prefix k (beal_width_setup_l P) i
                      (r DIV beal_width_setup_q P))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_LOW) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_POS) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `D:num`; `beal_width_setup_l (P:beal_width_setup)`; `i:idx`;
    `r DIV beal_width_setup_q (P:beal_width_setup)`;
    `beal_width_setup_contrib (k:K ring) D P i x y z w r a b`]
   BEAL_WIDTH_LOW_CLIP_ZERO) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC BEAL_WIDTH_SETUP_CONTRIB THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `beal_width_setup_term (k:K ring) D P i x z a IN
    ring_carrier (ring_of_integers k) /\
    beal_width_setup_term (k:K ring) D P i y w b IN
    ring_carrier (ring_of_integers k) /\
    beal_width_setup_term (k:K ring) D P i x z a IN
    ideal_pow (ring_of_integers k)
      (beal_width_low_v (beal_width_setup_l P) i)
      (beal_width_setup_deg P i a DIV beal_width_setup_q P) /\
    beal_width_setup_term (k:K ring) D P i y w b IN
    ideal_pow (ring_of_integers k)
      (beal_width_low_v (beal_width_setup_l P) i)
      (beal_width_setup_deg P i b DIV beal_width_setup_q P)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_SETUP_TERM; BEAL_WIDTH_SETUP_TERM_MEM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_width_low_v (beal_width_setup_l (P:beal_width_setup)) i SUBSET
    ring_carrier (ring_of_integers (k:K ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_IDEAL_IMP_SUBSET THEN
    MP_TAC(ISPECL
     [`k:K ring`; `D:num`; `beal_width_setup_l (P:beal_width_setup)`;
      `i:idx`] BEAL_WIDTH_LOW_V) THEN
    ASM_SIMP_TAC[tr_arith_fin_place; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `D:num`; `P:beal_width_setup`; `r:num`;
    `beal_width_setup_deg (P:beal_width_setup) i a`;
    `beal_width_setup_deg (P:beal_width_setup) i b`]
   BEAL_WIDTH_SETUP_TWIST_SLOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[beal_width_setup_contrib] THEN COND_CASES_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL] THEN
    MATCH_MP_TAC IN_RING_IDEAL_0 THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW]] THEN
  MATCH_MP_TAC(SET_RULE
   `!s:A->bool. x IN s /\ s SUBSET t ==> x IN t`) THEN
  EXISTS_TAC
   `ideal_pow (ring_of_integers (k:K ring))
      (beal_width_low_v (beal_width_setup_l P) i)
      (c + (beal_width_setup_deg P i a DIV beal_width_setup_q P +
            beal_width_setup_deg P i b DIV beal_width_setup_q P))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MUL_IN_IDEAL_POW; BEAL_WIDTH_LOW_DELTA_POW_MEM];
    MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL
     [`beal_width_setup_q (P:beal_width_setup)`; `r:num`;
      `beal_width_setup_deg (P:beal_width_setup) i a +
       beal_width_setup_deg P i b`] BEAL_WIDTH_DIV_LT_OF_MOD_EQ) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let BEAL_WIDTH_SETUP_CONTRIB_HEAD = prove
 (`!(k:K ring) D P i x y z w (r:num) (a:num) (b:num).
        number_field k /\ beal_width_setup k D P /\
        i IN beal_width_low_iota (beal_width_setup_l P) /\
        (!c. c < beal_width_setup_q P
             ==> x c IN ring_carrier (ring_of_integers k) /\
                 y c IN ring_carrier (ring_of_integers k)) /\
        z IN beal_width_low_digits k (beal_width_setup_l P)
                                   (beal_width_setup_q P) /\
        w IN beal_width_low_digits k (beal_width_setup_l P)
                                   (beal_width_setup_q P) /\
        a < beal_width_setup_n P i /\ b < beal_width_setup_n P i /\
        a + b = r
        ==> beal_width_low_clip k (beal_width_setup_l P) i
              (r DIV beal_width_setup_q P)
              (beal_width_setup_contrib k D P i x y z w r (INL a) (INL b)) =
            beal_width_low_insert_last k (beal_width_setup_l P) i
              (r DIV beal_width_setup_q P)
              (ring_mul
                 (beal_width_res k
                    (beal_width_low_v (beal_width_setup_l P) i))
                 (beal_width_low_digit (beal_width_setup_l P)
                    (beal_width_setup_q P) z i a)
                 (beal_width_low_digit (beal_width_setup_l P)
                    (beal_width_setup_q P) w i b))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_LOW) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `D:num`; `P:beal_width_setup`; `a + b:num`; `a:num`; `b:num`]
   BEAL_WIDTH_SETUP_TWIST_SLOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[beal_width_setup_contrib; beal_width_setup_deg;
                  beal_width_setup_term] THEN
  ABBREV_TAC `q = beal_width_setup_q (P:beal_width_setup)` THEN
  ABBREV_TAC `L = beal_width_setup_l (P:beal_width_setup)` THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_LOW_DELTA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_LOW_FIN) THEN
  SUBGOAL_THEN
   `beal_width_low_digit L q z i a IN
    ring_carrier (beal_width_res (k:K ring) (beal_width_low_v L i)) /\
    beal_width_low_digit L q w i b IN
    ring_carrier (beal_width_res (k:K ring) (beal_width_low_v L i))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_LOW_DIGIT; beal_width_setup_n];
    ALL_TAC] THEN
  ABBREV_TAC `ya = beal_width_low_digit (L:beal_width_low) q z i a` THEN
  ABBREV_TAC `yb = beal_width_low_digit (L:beal_width_low) q w i b` THEN
  MP_TAC(ISPECL [`k:K ring`; `D:num`; `L:beal_width_low`; `i:idx`; `ya:idx`]
    BEAL_WIDTH_LOW_RED_REP) THEN
  MP_TAC(ISPECL [`k:K ring`; `D:num`; `L:beal_width_low`; `i:idx`; `yb:idx`]
    BEAL_WIDTH_LOW_RED_REP) THEN
  MP_TAC(ISPECL [`k:K ring`; `D:num`; `L:beal_width_low`; `i:idx`; `ya:idx`]
    BEAL_WIDTH_LOW_REP) THEN
  MP_TAC(ISPECL [`k:K ring`; `D:num`; `L:beal_width_low`; `i:idx`; `yb:idx`]
    BEAL_WIDTH_LOW_REP) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC `ua = beal_width_low_rep (k:K ring) L i ya` THEN
  ABBREV_TAC `ub = beal_width_low_rep (k:K ring) L i yb` THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `beal_width_low_v (L:beal_width_low) i`]
    BEAL_WIDTH_RES_RED) THEN
  ASM_SIMP_TAC[BEAL_WIDTH_LOW_V] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul (beal_width_res (k:K ring) (beal_width_low_v L i)) ya yb =
    beal_width_res_red k (beal_width_low_v L i)
      (ring_mul (ring_of_integers k) ua ub)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]);
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WIDTH_LOW_INSERT_LAST_OF_RED; RING_MUL] THEN
  AP_TERM_TAC THEN
  ABBREV_TAC `dl = beal_width_low_delta (k:K ring) L` THEN
  ASM_SIMP_TAC[RING_POW_ADD] THEN
  MATCH_MP_TAC(RING_RULE
   `!r pa pb pc u v:A.
        pa IN ring_carrier r /\ pb IN ring_carrier r /\
        pc IN ring_carrier r /\ u IN ring_carrier r /\ v IN ring_carrier r
        ==> ring_mul r pc (ring_mul r (ring_mul r pa u) (ring_mul r pb v)) =
            ring_mul r (ring_mul r pa (ring_mul r pb pc))
                       (ring_mul r u v)`) THEN
  ASM_SIMP_TAC[RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* The gradient weights and the carry theorem.                               *)
(* ------------------------------------------------------------------------- *)

(* Gradient weights for the inputs to a length-n convolution *)
let beal_width_wi = new_definition
 `beal_width_wi (n:num) (a:num) = 2 * n - 1 - 2 * a`;;

(* Gradient weights for the outputs *)
let beal_width_wo = new_definition
 `beal_width_wo (n:num) (r:num) = 2 * n - 1 - r`;;

(* The gradient weights: on two low digits the threshold is a + b < r *)
let BEAL_WIDTH_WEIGHT_HEAD = prove
 (`!(n:num) (r:num) (a:num) (b:num).
        r < 2 * n - 1 /\ a < n /\ b < n
        ==> (2 * beal_width_wo n r < beal_width_wi n a + beal_width_wi n b <=>
             a + b < r)`,
  REWRITE_TAC[beal_width_wi; beal_width_wo] THEN ARITH_TAC);;

(* ... and a pair with a remainder index below the threshold has degree     *)
(* above r                                                                   *)
let BEAL_WIDTH_WEIGHT_HIGH = prove
 (`!(n:num) (r:num) (d:num) (d':num).
        r < 2 * n - 1 /\ (n <= d \/ n <= d') /\
        ~(2 * beal_width_wo n r < beal_width_wi n d + beal_width_wi n d')
        ==> r < d + d'`,
  REWRITE_TAC[beal_width_wi; beal_width_wo] THEN ARITH_TAC);;

(* The carry theorem: reading a gate through the output digit of degree r *)
let BEAL_WIDTH_SETUP_CARRY = prove
 (`!(k:K ring) D P i (x:bool->num->K) (z:bool->idx) (r:num).
        number_field k /\ beal_width_setup k D P /\
        i IN beal_width_low_iota (beal_width_setup_l P) /\
        (!b c. c < beal_width_setup_q P
               ==> x b c IN ring_carrier (ring_of_integers k)) /\
        (!b. z b IN beal_width_low_digits k (beal_width_setup_l P)
                                          (beal_width_setup_q P)) /\
        r < 2 * beal_width_setup_n P i - 1
        ==> beal_width_low_clip k (beal_width_setup_l P) i
              (r DIV beal_width_setup_q P)
              (beal_packet_stage_gate k (beal_width_setup_q P)
                 (beal_width_setup_stage k P)
                 (beal_width_setup_mix k D P (x F) (z F))
                 (beal_width_setup_mix k D P (x T) (z T))
                 (beal_width_setup_slot P r)) =
            ring_add
              (beal_width_low_prefix k (beal_width_setup_l P) i
                 (r DIV beal_width_setup_q P))
              (beal_width_low_insert_last k (beal_width_setup_l P) i
                 (r DIV beal_width_setup_q P)
                 (beal_segre_coeff
                    (beal_width_res k
                       (beal_width_low_v (beal_width_setup_l P) i))
                    (beal_width_setup_n P i)
                    (\u. beal_width_low_digit (beal_width_setup_l P)
                           (beal_width_setup_q P) (z (FST u)) i (SND u))
                    r))
              (ring_sum
                 (beal_width_low_prefix k (beal_width_setup_l P) i
                    (r DIV beal_width_setup_q P))
                 (beal_width_setup_idx P i)
                 (\a. ring_sum
                        (beal_width_low_prefix k (beal_width_setup_l P) i
                           (r DIV beal_width_setup_q P))
                        (beal_width_setup_idx P i)
                        (\b. if 2 * beal_width_wo (beal_width_setup_n P i) r <
                                beal_width_wi (beal_width_setup_n P i)
                                              (beal_width_setup_deg P i a) +
                                beal_width_wi (beal_width_setup_n P i)
                                              (beal_width_setup_deg P i b)
                             then beal_width_low_clip k
                                    (beal_width_setup_l P) i
                                    (r DIV beal_width_setup_q P)
                                    (beal_width_setup_contrib k D P i
                                       (x F) (x T) (z F) (z T) r a b)
                             else ring_0
                                    (beal_width_low_prefix k
                                       (beal_width_setup_l P) i
                                       (r DIV beal_width_setup_q P)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_LOW) THEN
  ASM_SIMP_TAC[BEAL_WIDTH_SETUP_GATE_CONTRIB] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `D:num`; `beal_width_setup_l (P:beal_width_setup)`; `i:idx`;
    `r DIV beal_width_setup_q (P:beal_width_setup)`]
   BEAL_WIDTH_LOW_INSERT_LAST) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:K ring)`;
    `beal_width_low_prefix (k:K ring) (beal_width_setup_l P) i
       (r DIV beal_width_setup_q P)`;
    `beal_width_low_clip (k:K ring) (beal_width_setup_l P) i
       (r DIV beal_width_setup_q P)`;
    `beal_width_setup_idx (P:beal_width_setup) i`;
    `\(a:num+num) (b:num+num).
        beal_width_setup_contrib (k:K ring) D P i
          (x F) (x T) (z F) (z T) r a b`] BEAL_WIDTH_HOM_SUM2) THEN
  ASM_SIMP_TAC[BEAL_WIDTH_SETUP_IDX_FINITE; BEAL_WIDTH_SETUP_CONTRIB;
    BEAL_WIDTH_LOW_CLIP] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`beal_width_low_prefix (k:K ring) (beal_width_setup_l P) i
       (r DIV beal_width_setup_q P)`;
    `beal_width_setup_idx (P:beal_width_setup) i`;
    `\(a:num+num) (b:num+num).
        2 * beal_width_wo (beal_width_setup_n (P:beal_width_setup) i) r <
        beal_width_wi (beal_width_setup_n P i) (beal_width_setup_deg P i a) +
        beal_width_wi (beal_width_setup_n P i) (beal_width_setup_deg P i b)`;
    `\(a:num+num) (b:num+num).
        beal_width_low_clip (k:K ring) (beal_width_setup_l P) i
          (r DIV beal_width_setup_q P)
          (beal_width_setup_contrib k D P i
             (x F) (x T) (z F) (z T) r a b)`] BEAL_WIDTH_SUM2_SPLIT) THEN
  REWRITE_TAC[BEAL_WIDTH_SETUP_IDX_FINITE] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_WIDTH_LOW_CLIP_IN; BEAL_WIDTH_SETUP_CONTRIB];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[beal_width_setup_idx; beal_segre_coeff] THEN
  MATCH_MP_TAC BEAL_WIDTH_CARRY_CORE THEN
  ASM_SIMP_TAC[GSYM beal_width_setup_idx] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_LOW_FIN) THEN
  ASM_SMT_TAC[group_homomorphism; RING_ADDITIVE_GROUP; BEAL_WIDTH_LOW_DIGIT;
    beal_width_setup_n; RING_MUL; RING_0; BEAL_WIDTH_WEIGHT_HEAD;
    beal_width_setup_deg; BEAL_WIDTH_SETUP_CONTRIB_HEAD;
    BEAL_WIDTH_SETUP_CONTRIB_HIGH; BEAL_WIDTH_SETUP_IDX_CASES;
    BEAL_WIDTH_WEIGHT_HIGH]);;

type_invention_error := false;;
