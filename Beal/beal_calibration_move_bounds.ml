(* ========================================================================= *)
(* The transmission matrices of the negative move, the interface             *)
(* beal_cal_moves_api for the archimedean costs of the non-idle moves, the   *)
(* determinants of the cipher matrices and of the actions, and the           *)
(* elementary bounds for the depth increments of the pure, mixed and         *)
(* negative actions.                                                         *)
(*                                                                           *)
(* The constants and theorems (prefix beal_cal_).                            *)
(*   :beal_cal_trans = num#(idx->idx->complex)#(idx->idx->complex)           *)
(*                                 a transmission, the triple (N,A,mat);     *)
(*                                 validity beal_cal_trans k s tt            *)
(*   beal_cal_trans_n tt, beal_cal_trans_a tt, beal_cal_trans_mat tt         *)
(*                                 the three components of a transmission    *)
(*                                 (BEAL_CAL_TRANS_CLAUSES)                  *)
(*   BEAL_CAL_TRANS_POS, _TRANS_UNIT, _TRANS_ROW, _TRANS_A_INTEGER,          *)
(*     _TRANS_MAT_INTEGER          the conditions of its validity            *)
(*   beal_cal_act_neg k U t tt     the negative action                       *)
(*                                 (BEAL_CAL_ACT_NEG_CLAUSES, _ACT_NEG)      *)
(*   beal_cal_moves_api k s        the interface: archimedean costs of the   *)
(*                                 pure, mixed and negative moves            *)
(*   BEAL_CAL_MOVES_API_PURE, _MIX, _NEG                                     *)
(*                                 its three parts                           *)
(*   BEAL_CAL_CIPHER_DET, _CIPHER_FLAG_DET                                   *)
(*                                 the cipher matrices have determinant 1    *)
(*   BEAL_CAL_CIPHER_UNIT, _CIPHER_FLAG_UNIT                                 *)
(*                                 their determinants are units              *)
(*   BEAL_CAL_ACT_IDLE_UNIT, _ACT_X_ONLY_UNIT, _ACT_PURE_UNIT,               *)
(*     _ACT_NEG_UNIT, _ACT_MIX_UNIT                                          *)
(*                                 the determinants of the matrices of the   *)
(*                                 actions are units                         *)
(*   BEAL_CAL_ACT_PURE_H_SUM, _ACT_MIX_H_SUM                                 *)
(*                                 the sum of the depth increments           *)
(*   BEAL_CAL_ACT_NEG_H            the depth increments of the negative      *)
(*                                 action are the opposite of those of the   *)
(*                                 pure action                               *)
(*   BEAL_CAL_ACT_PURE_H_MEM, _ACT_MIX_H_MEM                                 *)
(*                                 bounds for the depth increments           *)
(*   beal_cal_act_idle_vol w       the certificate of the idle action        *)
(*                                 (BEAL_CAL_ACT_IDLE_VOL)                   *)
(*   BEAL_CAL_ACT_IDLE_PRED        its beal_cal_act_vol_pred is 0            *)
(*                                                                           *)
(* Encoding (see Beal/beal_calibration_move.ml).                             *)
(* - A transmission of an input s is the TRIPLE tt = (N,A,mat) at the type   *)
(*   complex (the variable is tt: T is the truth constant) with the validity *)
(*   predicate beal_cal_trans k s tt: the three conditions                   *)
(*   BEAL_CAL_TRANS_POS, _TRANS_UNIT, _TRANS_ROW, and the entries of A (rows *)
(*   in ixnums 2, columns in beal_cal_x_coord) and of mat (on                *)
(*   beal_cal_coord) are integers of k. The condition _TRANS_ROW, an         *)
(*   equation between rows, is stated entry by entry on beal_cal_coord, in   *)
(*   the ring ring_of_integers k; N is taken into that ring by ring_of_num.  *)
(* - That a matrix M over the integers on the index set X is invertible is   *)
(*   written ring_unit O (ring_det O X M), O = ring_of_integers k (as in     *)
(*   Beal/beal_width_laws.ml).                                               *)
(* - beal_cal_moves_api k s is a predicate on the input s, the conjunction   *)
(*   of three statements, with one theorem per conjunct. It is proved in     *)
(*   Beal/beal_calibration_move_costs_b.ml (BEAL_CAL_MOVES_API) and is a     *)
(*   hypothesis in Beal/beal_calibration_tree_close.ml and                   *)
(*   Beal/beal_calibration_tree_select.ml. That there is a certificate is    *)
(*   ?V. beal_cal_act_vol k m a w V /\ ..; for all sufficiently large D is   *)
(*   ?D0. !D. D0 <= D ==> ..; the logarithm of D there is log (&D) (the      *)
(*   statement is about large D).                                            *)
(* - The certificate beal_cal_act_idle_vol w is the explicit triple          *)
(*   (beal_cal_act_log_scale w for every embedding, the complex unit matrix, *)
(*   rank 0).                                                                *)
(* - beal_cal_act_neg does not take s (its definition needs                  *)
(*   beal_cal_trans_mat tt only).                                            *)
(* - BEAL_CAL_ACT_NEG_H and the two theorems _H_MEM are proved for every     *)
(*   code i: that i is a letter is not a hypothesis. Likewise                *)
(*   BEAL_CAL_CIPHER_FLAG_DET, _CIPHER_FLAG_UNIT and _ACT_MIX_UNIT are       *)
(*   proved for every v (flags are a type), and BEAL_CAL_ACT_IDLE_VOL for    *)
(*   every ring k.                                                           *)
(* Inputs: Beal/beal_calibration_move.ml.                                    *)
(* Lemmas used in the proofs: BEAL_CAL_MAT_FROM_BLOCKS_DET, RING_DET_I,      *)
(* RING_DET_REINDEX and RING_DET_NUMSEG_LT_2 (the 2 by 2 flag matrix),       *)
(* BEAL_SPECTRAL_FLAG_DET, BEAL_SPECTRAL_FLAG_W_NONNEG.                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 34 of the 35 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_move.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Transmissions of an input s: the last two rows transmit a multiple of y   *)
(* plus a linear combination of the ciphers; the other rows allow completion *)
(* to a unimodular matrix. The triple (N,A,mat).                             *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_cal_trans",
 `:num#(idx->idx->complex)#(idx->idx->complex)`);;

let beal_cal_trans_n = new_definition
 `beal_cal_trans_n (tt:beal_cal_trans) = FST tt`;;

let beal_cal_trans_a = new_definition
 `beal_cal_trans_a (tt:beal_cal_trans) = FST(SND tt)`;;

let beal_cal_trans_mat = new_definition
 `beal_cal_trans_mat (tt:beal_cal_trans) = SND(SND tt)`;;

(* The components of an explicit transmission *)
let BEAL_CAL_TRANS_CLAUSES = prove
 (`!(N:num) (A:idx->idx->complex) (M:idx->idx->complex).
        beal_cal_trans_n (N,A,M) = N /\
        beal_cal_trans_a (N,A,M) = A /\
        beal_cal_trans_mat (N,A,M) = M`,
  REWRITE_TAC[beal_cal_trans_n; beal_cal_trans_a; beal_cal_trans_mat]);;

(* The validity of a transmission: integer entries and three conditions *)
let beal_cal_trans = new_definition
 `beal_cal_trans (k:complex ring) (s:beal_input) (tt:beal_cal_trans) <=>
    0 < beal_cal_trans_n tt /\
    (!i j. i IN ixnums 2 /\ j IN beal_cal_x_coord (beal_spectral_input_m s)
           ==> beal_cal_trans_a tt i j IN ring_carrier (ring_of_integers k)) /\
    (!i j. i IN beal_cal_coord (beal_spectral_input_m s) /\
           j IN beal_cal_coord (beal_spectral_input_m s)
           ==> beal_cal_trans_mat tt i j IN ring_carrier (ring_of_integers k)) /\
    ring_unit (ring_of_integers k)
      (ring_det (ring_of_integers k) (beal_cal_coord (beal_spectral_input_m s))
                (beal_cal_trans_mat tt)) /\
    (!i l. i IN ixnums 2 /\ l IN beal_cal_coord (beal_spectral_input_m s)
           ==> beal_cal_trans_mat tt (ixinr i) l =
               ring_add (ring_of_integers k)
                 (ring_mul (ring_of_integers k)
                    (ring_of_num (ring_of_integers k) (beal_cal_trans_n tt))
                    (beal_cal_cipher k s (ixinr i) l))
                 (ring_sum (ring_of_integers k)
                    (beal_cal_x_coord (beal_spectral_input_m s))
                    (\j. ring_mul (ring_of_integers k)
                           (beal_cal_trans_a tt i j)
                           (beal_cal_cipher k s (ixinl j) l))))`;;

let BEAL_CAL_TRANS_POS = prove
 (`!k s tt.
        beal_cal_trans k s tt
        ==> 0 < beal_cal_trans_n tt`,
  ASM_SMT_TAC[beal_cal_trans]);;

(* The entries of A are integers of k *)
let BEAL_CAL_TRANS_A_INTEGER = prove
 (`!k s tt.
        beal_cal_trans k s tt
        ==> (!i j. i IN ixnums 2 /\ j IN beal_cal_x_coord (beal_spectral_input_m s)
                   ==> beal_cal_trans_a tt i j IN ring_carrier (ring_of_integers k))`,
  ASM_SMT_TAC[beal_cal_trans]);;

(* The entries of mat are integers of k *)
let BEAL_CAL_TRANS_MAT_INTEGER = prove
 (`!k s tt.
        beal_cal_trans k s tt
        ==> (!i j. i IN beal_cal_coord (beal_spectral_input_m s) /\
                   j IN beal_cal_coord (beal_spectral_input_m s)
                   ==> beal_cal_trans_mat tt i j IN ring_carrier (ring_of_integers k))`,
  ASM_SMT_TAC[beal_cal_trans]);;

let BEAL_CAL_TRANS_UNIT = prove
 (`!k s tt.
        beal_cal_trans k s tt
        ==> ring_unit (ring_of_integers k)
              (ring_det (ring_of_integers k) (beal_cal_coord (beal_spectral_input_m s))
                        (beal_cal_trans_mat tt))`,
  ASM_SMT_TAC[beal_cal_trans]);;

let BEAL_CAL_TRANS_ROW = prove
 (`!k s tt.
        beal_cal_trans k s tt
        ==> (!i l. i IN ixnums 2 /\ l IN beal_cal_coord (beal_spectral_input_m s)
                   ==> beal_cal_trans_mat tt (ixinr i) l =
                       ring_add (ring_of_integers k)
                         (ring_mul (ring_of_integers k)
                            (ring_of_num (ring_of_integers k) (beal_cal_trans_n tt))
                            (beal_cal_cipher k s (ixinr i) l))
                         (ring_sum (ring_of_integers k)
                            (beal_cal_x_coord (beal_spectral_input_m s))
                            (\j. ring_mul (ring_of_integers k)
                                   (beal_cal_trans_a tt i j)
                                   (beal_cal_cipher k s (ixinl j) l))))`,
  ASM_SMT_TAC[beal_cal_trans]);;

(* The negative action: the opposite of the pure action, through mat of tt *)
let beal_cal_act_neg = new_definition
 `beal_cal_act_neg (k:complex ring) (U:real) (t:real) (tt:beal_cal_trans) =
    beal_cal_act_x_only k (beal_cal_trans_mat tt)
                        (beal_cal_pure_h (--U) (--t))`;;

(* The components of beal_cal_act_neg k U t tt *)
let BEAL_CAL_ACT_NEG_CLAUSES = prove
 (`!k U t tt.
        beal_cal_act_mat (beal_cal_act_neg k U t tt) =
        beal_cal_mat_from_blocks (beal_cal_trans_mat tt)
          (\i j. ring_0 (ring_of_integers k))
          (\i j. ring_0 (ring_of_integers k))
          (\i j. if i = j then ring_1 (ring_of_integers k)
                 else ring_0 (ring_of_integers k)) /\
        beal_cal_act_h (beal_cal_act_neg k U t tt) =
        ixcase (beal_cal_pure_h (--U) (--t)) (\i. &0)`,
  REWRITE_TAC[beal_cal_act_neg; BEAL_CAL_ACT_X_ONLY_CLAUSES]);;

(* beal_cal_act_neg k U t tt is a valid action *)
let BEAL_CAL_ACT_NEG = prove
 (`!k s U t tt.
        beal_cal_trans k s tt
        ==> beal_cal_act k (beal_spectral_input_m s)
                         (beal_cal_act_neg k U t tt)`,
  ASM_SMT_TAC[beal_cal_act_neg; BEAL_CAL_ACT_X_ONLY; BEAL_CAL_TRANS_MAT_INTEGER]);;

(* ------------------------------------------------------------------------- *)
(* The interface beal_cal_moves_api k s: archimedean costs of the non-idle   *)
(* moves (a predicate on the input s, the conjunction of three statements).  *)
(* ------------------------------------------------------------------------- *)

let beal_cal_moves_api = new_definition
 `beal_cal_moves_api (k:complex ring) (s:beal_input) <=>
    (!U t. &0 <= t /\ t <= U
           ==> !w. ?V. beal_cal_act_vol k (beal_spectral_input_m s)
                         (beal_cal_act_pure k s U t) w V /\
                       beal_cal_act_vol_pred k (beal_spectral_input_m s)
                         (beal_cal_act_pure k s U t) V =
                       (U - t) *
                       &(extension_degree (subfield_generated k {},k) I) *
                       beal_spectral_input_j k s) /\
    (!U t v e.
         v IN tr_arith_fin_place k /\
         &0 <= t - beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 /\
         t + beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 <= U /\
         &0 < e
         ==> ?D0:num. !D:num. D0 <= D
               ==> ?V. beal_cal_act_vol k (beal_spectral_input_m s)
                         (beal_cal_act_mix k s U t v) (-- &2 * log (&D)) V /\
                       beal_cal_act_vol_pred k (beal_spectral_input_m s)
                         (beal_cal_act_mix k s U t v) V <=
                       (U - t) *
                       &(extension_degree (subfield_generated k {},k) I) *
                       beal_spectral_input_j k s +
                       &(extension_degree (subfield_generated k {},k) I) *
                       beal_spectral_flag_w (beal_spectral_input_flag s v) *
                       beal_spectral_input_s k s v + e) /\
    (!U t e. &0 <= t /\ t <= U /\ &0 < e
             ==> ?tt. beal_cal_trans k s tt /\
                      !w. ?V. beal_cal_act_vol k (beal_spectral_input_m s)
                                (beal_cal_act_neg k U t tt) w V /\
                              beal_cal_act_vol_pred k (beal_spectral_input_m s)
                                (beal_cal_act_neg k U t tt) V <=
                              (U - t) *
                              &(extension_degree (subfield_generated k {},k) I) *
                              (&2 * log (&(beal_cal_trans_n tt)) -
                               beal_spectral_input_j k s) + e)`;;

let BEAL_CAL_MOVES_API_PURE = prove
 (`!k s.
        beal_cal_moves_api k s
        ==> (!U t. &0 <= t /\ t <= U
                   ==> !w. ?V. beal_cal_act_vol k (beal_spectral_input_m s)
                                 (beal_cal_act_pure k s U t) w V /\
                               beal_cal_act_vol_pred k (beal_spectral_input_m s)
                                 (beal_cal_act_pure k s U t) V =
                               (U - t) *
                               &(extension_degree (subfield_generated k {},k) I) *
                               beal_spectral_input_j k s)`,
  ASM_SMT_TAC[beal_cal_moves_api]);;

let BEAL_CAL_MOVES_API_MIX = prove
 (`!k s.
        beal_cal_moves_api k s
        ==> (!U t v e.
                 v IN tr_arith_fin_place k /\
                 &0 <= t - beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 /\
                 t + beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 <= U /\
                 &0 < e
                 ==> ?D0:num. !D:num. D0 <= D
                       ==> ?V. beal_cal_act_vol k (beal_spectral_input_m s)
                                 (beal_cal_act_mix k s U t v) (-- &2 * log (&D)) V /\
                               beal_cal_act_vol_pred k (beal_spectral_input_m s)
                                 (beal_cal_act_mix k s U t v) V <=
                               (U - t) *
                               &(extension_degree (subfield_generated k {},k) I) *
                               beal_spectral_input_j k s +
                               &(extension_degree (subfield_generated k {},k) I) *
                               beal_spectral_flag_w (beal_spectral_input_flag s v) *
                               beal_spectral_input_s k s v + e)`,
  ASM_SMT_TAC[beal_cal_moves_api]);;

let BEAL_CAL_MOVES_API_NEG = prove
 (`!k s.
        beal_cal_moves_api k s
        ==> (!U t e. &0 <= t /\ t <= U /\ &0 < e
                     ==> ?tt. beal_cal_trans k s tt /\
                              !w. ?V. beal_cal_act_vol k (beal_spectral_input_m s)
                                        (beal_cal_act_neg k U t tt) w V /\
                                      beal_cal_act_vol_pred k (beal_spectral_input_m s)
                                        (beal_cal_act_neg k U t tt) V <=
                                      (U - t) *
                                      &(extension_degree (subfield_generated k {},k) I) *
                                      (&2 * log (&(beal_cal_trans_n tt)) -
                                       beal_spectral_input_j k s) + e)`,
  ASM_SMT_TAC[beal_cal_moves_api]);;

(* ------------------------------------------------------------------------- *)
(* The determinants of the cipher matrices and of the actions.               *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_CIPHER_DET = prove
 (`!k emb s.
        beal_spectral_field k /\ beal_spectral_input k emb s
        ==> ring_det (ring_of_integers k)
                     (beal_cal_coord (beal_spectral_input_m s))
                     (beal_cal_cipher k s) =
            ring_1 (ring_of_integers k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cal_coord; beal_cal_cipher] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_CAL_MAT_FROM_BLOCKS_DET o
    lhand o snd) THEN
  REWRITE_TAC[BEAL_CAL_X_COORD_FINITE; TR_BASIC_FINITE_IXNUMS] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_0; RING_1; RING_NEG; beal_cal_mat_vec2;
     BEAL_SPECTRAL_INPUT_L_IX_INT; BEAL_CAL_X_COORD_ROWS];
    ASM_SMT_TAC[RING_DET_I; BEAL_CAL_X_COORD_FINITE; TR_BASIC_FINITE_IXNUMS;
      RING_MUL_LID; RING_1]]);;

(* For every v: the determinant of a flag is 1 *)
let BEAL_CAL_CIPHER_FLAG_DET = prove
 (`!k emb s v.
        beal_spectral_field k /\ beal_spectral_input k emb s
        ==> ring_det (ring_of_integers k)
                     (beal_cal_coord (beal_spectral_input_m s))
                     (beal_cal_cipher_flag k s v) =
            ring_1 (ring_of_integers k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cal_coord; beal_cal_cipher_flag] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_CAL_MAT_FROM_BLOCKS_DET o
    lhand o snd) THEN
  REWRITE_TAC[BEAL_CAL_X_COORD_FINITE; TR_BASIC_FINITE_IXNUMS] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_0; RING_1; RING_OF_INT; RING_NEG; beal_cal_mat_vec2;
     BEAL_SPECTRAL_INPUT_L_IX_INT; BEAL_CAL_X_COORD_ROWS];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[RING_DET_I; BEAL_CAL_X_COORD_FINITE; RING_MUL_LID; RING_DET; ixnums;
    RING_DET_REINDEX; FINITE_NUMSEG_LT; TR_BASIC_IDX_INJ] THEN
  SIMP_TAC[RING_DET_NUMSEG_LT_2; RING_OF_INT] THEN
  REWRITE_TAC[beal_cal_mat_vec2; TR_BASIC_IDX_INJ] THEN
  ASM_SMT_TAC[RING_OF_INT_MUL; RING_OF_INT_SUB; BEAL_SPECTRAL_FLAG_DET; RING_OF_INT_1]);;

let BEAL_CAL_CIPHER_UNIT = prove
 (`!k emb s.
        beal_spectral_field k /\ beal_spectral_input k emb s
        ==> ring_unit (ring_of_integers k)
              (ring_det (ring_of_integers k)
                        (beal_cal_coord (beal_spectral_input_m s))
                        (beal_cal_cipher k s))`,
  ASM_SMT_TAC[BEAL_CAL_CIPHER_DET; RING_UNIT_1]);;

let BEAL_CAL_CIPHER_FLAG_UNIT = prove
 (`!k emb s v.
        beal_spectral_field k /\ beal_spectral_input k emb s
        ==> ring_unit (ring_of_integers k)
              (ring_det (ring_of_integers k)
                        (beal_cal_coord (beal_spectral_input_m s))
                        (beal_cal_cipher_flag k s v))`,
  ASM_SMT_TAC[BEAL_CAL_CIPHER_FLAG_DET; RING_UNIT_1]);;

let BEAL_CAL_ACT_IDLE_UNIT = prove
 (`!(k:K ring) (m:num).
        ring_unit (ring_of_integers k)
          (ring_det (ring_of_integers k) (beal_cal_letter m)
                    (beal_cal_act_mat (beal_cal_act_idle k)))`,
  ASM_SMT_TAC[BEAL_CAL_ACT_IDLE_CLAUSES; RING_DET_I; BEAL_CAL_LETTER_FINITE;
    RING_UNIT_1]);;

let BEAL_CAL_ACT_X_ONLY_UNIT = prove
 (`!(k:K ring) (m:num) M h.
        (!i j. i IN beal_cal_coord m /\ j IN beal_cal_coord m
               ==> M i j IN ring_carrier (ring_of_integers k)) /\
        ring_unit (ring_of_integers k)
          (ring_det (ring_of_integers k) (beal_cal_coord m) M)
        ==> ring_unit (ring_of_integers k)
              (ring_det (ring_of_integers k) (beal_cal_letter m)
                        (beal_cal_act_mat (beal_cal_act_x_only k M h)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BEAL_CAL_ACT_X_ONLY_CLAUSES; beal_cal_letter] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_CAL_MAT_FROM_BLOCKS_DET o
    rand o snd) THEN
  ASM_SMT_TAC[BEAL_CAL_COORD_FINITE; RING_0; RING_DET_I; RING_MUL_RID; RING_DET]);;

let BEAL_CAL_ACT_PURE_UNIT = prove
 (`!k emb s U t.
        beal_spectral_field k /\ beal_spectral_input k emb s
        ==> ring_unit (ring_of_integers k)
              (ring_det (ring_of_integers k)
                        (beal_cal_letter (beal_spectral_input_m s))
                        (beal_cal_act_mat (beal_cal_act_pure k s U t)))`,
  ASM_SMT_TAC[beal_cal_act_pure; BEAL_CAL_ACT_X_ONLY_UNIT; BEAL_CAL_CIPHER;
    BEAL_CAL_CIPHER_UNIT]);;

let BEAL_CAL_ACT_NEG_UNIT = prove
 (`!k s U t tt.
        beal_cal_trans k s tt
        ==> ring_unit (ring_of_integers k)
              (ring_det (ring_of_integers k)
                        (beal_cal_letter (beal_spectral_input_m s))
                        (beal_cal_act_mat (beal_cal_act_neg k U t tt)))`,
  ASM_SMT_TAC[beal_cal_act_neg; BEAL_CAL_ACT_X_ONLY_UNIT; BEAL_CAL_TRANS_MAT_INTEGER;
    BEAL_CAL_TRANS_UNIT]);;

let BEAL_CAL_ACT_MIX_UNIT = prove
 (`!k emb s U t v.
        beal_spectral_field k /\ beal_spectral_input k emb s
        ==> ring_unit (ring_of_integers k)
              (ring_det (ring_of_integers k)
                        (beal_cal_letter (beal_spectral_input_m s))
                        (beal_cal_act_mat (beal_cal_act_mix k s U t v)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BEAL_CAL_ACT_MIX_CLAUSES; beal_cal_letter] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_CAL_MAT_FROM_BLOCKS_DET o
    rand o snd) THEN
  ASM_SMT_TAC[BEAL_CAL_COORD_FINITE; RING_0; RING_1; BEAL_CAL_CIPHER_FLAG;
    BEAL_CAL_CIPHER_FLAG_DET; RING_DET_I; RING_MUL_LID; RING_UNIT_1]);;

(* ------------------------------------------------------------------------- *)
(* The depth increments of the pure, mixed and negative actions.             *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_ACT_PURE_H_SUM = prove
 (`!k s U t.
        sum (beal_cal_letter (beal_spectral_input_m s))
            (\i. beal_cal_act_h (beal_cal_act_pure k s U t) i) =
        &(CARD (beal_cal_x_coord (beal_spectral_input_m s))) * U + &2 * t`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[BEAL_CAL_ACT_PURE_CLAUSES; beal_cal_letter; beal_cal_coord;
    CONJUNCT1 TR_TENSOR_SUM_IXSUM_LEMMA; TR_BASIC_FINITE_IXSUM; BEAL_CAL_X_COORD_FINITE;
    TR_BASIC_FINITE_IXNUMS; TR_BASIC_IXCASE; BEAL_CAL_PURE_H; SUM_CONST; SUM_0;
    TR_BASIC_CARD_IXNUMS] THEN
  REAL_ARITH_TAC);;

let BEAL_CAL_ACT_MIX_H_SUM = prove
 (`!k s U t v.
        sum (beal_cal_letter (beal_spectral_input_m s))
            (\i. beal_cal_act_h (beal_cal_act_mix k s U t v) i) =
        &(CARD (beal_cal_x_coord (beal_spectral_input_m s))) * U + &2 * t`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[BEAL_CAL_ACT_MIX_CLAUSES; beal_cal_letter; beal_cal_coord;
    CONJUNCT1 TR_TENSOR_SUM_IXSUM_LEMMA; TR_BASIC_FINITE_IXSUM; BEAL_CAL_X_COORD_FINITE;
    TR_BASIC_FINITE_IXNUMS; TR_BASIC_IXCASE; BEAL_CAL_FLAG_H; SUM_CONST; SUM_0] THEN
  REWRITE_TAC[ixnums] THEN
  SIMP_TAC[SUM_IMAGE; TR_BASIC_IDX_INJ; o_DEF] THEN
  REWRITE_TAC[NUMSEG_LT; ARITH_RULE `~(2 = 0) /\ 2 - 1 = 1`] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUMSEG_CONV) THEN
  ASM_SMT_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; BEAL_CAL_FLAG_H]);;

(* For every code i *)
let BEAL_CAL_ACT_NEG_H = prove
 (`!k s U t tt i.
        beal_cal_act_h (beal_cal_act_neg k U t tt) i =
        --(beal_cal_act_h (beal_cal_act_pure k s U t) i)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BEAL_CAL_ACT_NEG_CLAUSES; BEAL_CAL_ACT_PURE_CLAUSES;
              beal_cal_pure_h; ixcase] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN REAL_ARITH_TAC);;

(* For every code i *)
let BEAL_CAL_ACT_PURE_H_MEM = prove
 (`!k s U t i.
        &0 <= t /\ t <= U
        ==> &0 <= beal_cal_act_h (beal_cal_act_pure k s U t) i /\
            beal_cal_act_h (beal_cal_act_pure k s U t) i <= U`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BEAL_CAL_ACT_PURE_CLAUSES; beal_cal_pure_h; ixcase] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN REAL_ARITH_TAC);;

(* For every code i; the flag weight is nonnegative *)
let BEAL_CAL_ACT_MIX_H_MEM = prove
 (`!k s U t v i.
        &0 <= t - beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 /\
        t + beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 <= U
        ==> &0 <= beal_cal_act_h (beal_cal_act_mix k s U t v) i /\
            beal_cal_act_h (beal_cal_act_mix k s U t v) i <= U`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `beal_spectral_input_flag s v` BEAL_SPECTRAL_FLAG_W_NONNEG) THEN
  REWRITE_TAC[BEAL_CAL_ACT_MIX_CLAUSES; beal_cal_flag_h; ixcase;
              beal_cal_mat_vec2] THEN
  REPEAT(COND_CASES_TAC) THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The certificate of the idle action.                                       *)
(* ------------------------------------------------------------------------- *)

(* The certificate of the idle action: the data (len,lo,rank) *)
let beal_cal_act_idle_vol = new_definition
 `beal_cal_act_idle_vol (w:real) =
    ((\sg:K->complex. beal_cal_act_log_scale w),
     (\(sg:K->complex) (i:idx) (j:idx). if i = j then Cx(&1) else Cx(&0)),
     (\i:idx. 0))`;;

(* beal_cal_act_idle_vol w is a certificate of the idle action, for every    *)
(* ring k (only the homomorphism laws of the embeddings are used)            *)
let BEAL_CAL_ACT_IDLE_VOL = prove
 (`!(k:K ring) (m:num) w.
        beal_cal_act_vol k m (beal_cal_act_idle k) w
                         (beal_cal_act_idle_vol w)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cal_act_vol; beal_cal_act_idle_vol;
              BEAL_CAL_ACT_VOL_CLAUSES; BEAL_CAL_ACT_IDLE_CLAUSES] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(sg:K->complex) (ring_1 (ring_of_integers k)) = Cx(&1) /\
    sg (ring_0 (ring_of_integers k)) = Cx(&0)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(sg:K->complex) IN complex_embeddings k` THEN
    ASM_SIMP_TAC[complex_embeddings; IN_ELIM_THM; ring_of_integers; SUBRING_GENERATED;
      ring_homomorphism; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. vsum (beal_cal_letter m)
          (\l. (if i = l then Cx(&1) else Cx(&0)) *
               (sg:K->complex)
                 (if l = j then ring_1 (ring_of_integers k)
                  else ring_0 (ring_of_integers k))) =
        if i = j then Cx(&1) else Cx(&0)`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `(\l:idx. (if i = l then Cx(&1) else Cx(&0)) *
               (sg:K->complex)
                 (if l = j then ring_1 (ring_of_integers k)
                  else ring_0 (ring_of_integers k))) =
      (\l. if l = i then (if i = (j:idx) then Cx(&1) else Cx(&0))
           else vec 0)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO;
       COMPLEX_VEC_0];
      ASM_REWRITE_TAC[VSUM_DELTA]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\j:idx. norm(if i = j then Cx(&1) else Cx(&0)) pow 2 *
             exp(&2 * beal_cal_act_log_scale w j)) =
    (\j. if j = i then exp(&2 * beal_cal_act_log_scale w i) else &0)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[COMPLEX_NORM_CX];
    ASM_REWRITE_TAC[SUM_DELTA; REAL_LE_REFL]]);;

let BEAL_CAL_ACT_IDLE_PRED = prove
 (`!(k:K ring) (m:num) w.
        beal_cal_act_vol_pred k m (beal_cal_act_idle k)
                              (beal_cal_act_idle_vol w) = &0`,
  REWRITE_TAC[beal_cal_act_vol_pred; BEAL_CAL_ACT_IDLE_CLAUSES;
              REAL_MUL_LZERO; SUM_0]);;

type_invention_error := false;;
