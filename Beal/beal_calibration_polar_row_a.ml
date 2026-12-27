(* ========================================================================= *)
(* Support lemmas for Beal/beal_calibration_polar_row.ml: the part of the    *)
(* proofs of BEAL_CAL_POLAR_AUX_ROW_HAS_TRANS, _BASIS_CHANGE, _RECOVER and   *)
(* _UB_LETTER that does not mention a row: the answers of the actions to an  *)
(* arbitrary vector, and of the supplies of sector taps to an arbitrary      *)
(* vector-valued world value.                                                *)
(*                                                                           *)
(* One definition:                                                           *)
(*   beal_cal_polar_aux_apply k m a v   the answer of the action a to the    *)
(*                                      vector v on the letters:             *)
(*                                      rmatrix_apply O letters letters      *)
(*                                      (beal_cal_act_mat a) v, O =          *)
(*                                      ring_of_integers k; in the row file  *)
(*                                      beal_cal_polar_aux_row_ans is the    *)
(*                                      case v = sig r x                     *)
(* Lemmas (prefix BEAL_CAL_POLAR_AUX):                                       *)
(*   _RING_SUM_IXSUM            a ring sum over a sum of index sets          *)
(*   _RING_SUM_ROW_COMBINATION  a row that is a multiple of one row plus a   *)
(*                              combination of other rows, against a vector  *)
(*   _APPLY_INTEGER             the answers are integers at the letters      *)
(*   _X_ONLY_APPLY              the answer of an action on the X letters at  *)
(*                              an X letter                                  *)
(*   _NEG_APPLY, _NEG_APPLY_K   the answer of the negative action at a       *)
(*                              transverse letter through the answers of the *)
(*                              pure action, in the operations of O and of k *)
(*   _APPLY_SUM                 the answer of an action in the operations    *)
(*                              of k                                         *)
(*   _APPLY_BASIS_CHANGE        BEAL_CAL_POLAR_AUX_ROW_BASIS_CHANGE for a    *)
(*                              vector-valued world value                    *)
(*   _APPLY_HAS_TRANS           BEAL_CAL_POLAR_AUX_ROW_HAS_TRANS for a       *)
(*                              vector-valued value                          *)
(*   _APPLY_RECOVER             BEAL_CAL_POLAR_AUX_ROW_RECOVER for a         *)
(*                              vector-valued value, the hypothesis on the   *)
(*                              hybrid split by the three kinds of letters   *)
(*   _TAP_MOD_RAISE3            a residue tap raised from a baseline in      *)
(*                              three intervals (the body of the proof of    *)
(*                              BEAL_CAL_POLAR_AUX_ROW_UB_LETTER; for every  *)
(*                              number field)                                *)
(*   _SEES_NORMAL               a reading on a constant family is            *)
(*                              normalized, in terms of beal_pc_world_sees   *)
(*   _LETTER_CASES              the three kinds of letters                   *)
(* The vector-valued world value is v:I->beal_pc_samples->idx->K with        *)
(* v n om l an integer of k at the letters l; the row file instantiates      *)
(* v = \n om. beal_cal_polar_aux_row_sig r (x n om).                         *)
(* Inputs: the needs lines of Beal/beal_calibration_polar_row.ml without the *)
(* two sector tap files Beal/beal_sector_tap_exact.ml and                    *)
(* Beal/beal_sector_tap_interpolation.ml.                                    *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_move_bounds.ml";;
needs "Beal/beal_sector_tap_definitions.ml";;
needs "Beal/beal_probe_calculus_reading_laws.ml";;
needs "Beal/beal_probe_calculus_tap_matrix.ml";;
needs "Beal/beal_probe_calculus_residue_bound.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Ring sums.                                                                *)
(* ------------------------------------------------------------------------- *)

(* A ring sum over a sum of index sets splits into the two blocks *)
let BEAL_CAL_POLAR_AUX_RING_SUM_IXSUM = prove
 (`!(r:R ring) X Y (f:idx->R).
        FINITE X /\ FINITE Y
        ==> ring_sum r (ixsum X Y) f =
            ring_add r (ring_sum r X (\x. f (ixinl x)))
                       (ring_sum r Y (\y. f (ixinr y)))`,
  MATCH_ACCEPT_TAC BEAL_CAL_RING_SUM_IXSUM);;

(* A row that is a multiple of one row plus a combination of other rows,     *)
(* against a vector (the algebra of BEAL_CAL_POLAR_AUX_NEG_APPLY)            *)
let BEAL_CAL_POLAR_AUX_RING_SUM_ROW_COMBINATION = prove
 (`!(r:R ring) (X:B->bool) (C:D->bool) n a p q w.
        FINITE X /\ FINITE C /\
        n IN ring_carrier r /\
        (!j. j IN X ==> a j IN ring_carrier r) /\
        (!c. c IN C ==> p c IN ring_carrier r /\ w c IN ring_carrier r) /\
        (!j c. j IN X /\ c IN C ==> q j c IN ring_carrier r)
        ==> ring_sum r C
              (\c. ring_mul r
                     (ring_add r (ring_mul r n (p c))
                        (ring_sum r X (\j. ring_mul r (a j) (q j c))))
                     (w c)) =
            ring_add r
              (ring_mul r n (ring_sum r C (\c. ring_mul r (p c) (w c))))
              (ring_sum r X
                 (\j. ring_mul r (a j)
                        (ring_sum r C (\c. ring_mul r (q j c) (w c)))))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:R ring) (C:D->bool)
      (\c. ring_add r (ring_mul r n (ring_mul r (p c) (w c)))
               (ring_sum r (X:B->bool)
                  (\j. ring_mul r (a j) (ring_mul r (q j c) (w c)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:D` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_ADD_RDISTRIB; RING_MUL; RING_SUM;
      GSYM RING_MUL_ASSOC] THEN
    AP_TERM_TAC THEN
    ASM_SMT_TAC[RING_SUM_RMUL; RING_MUL; RING_SUM_EQ; RING_MUL_ASSOC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_ADD o lhand o snd) THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUM] THEN DISCH_THEN SUBST1_TAC THEN
  BINOP_TAC THENL
   [MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[RING_MUL];
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ASM_SMT_TAC[RING_MUL; RING_SUM_EQ; RING_SUM_LMUL]]);;

(* ------------------------------------------------------------------------- *)
(* The answer of an action to a vector on the letters.                       *)
(* ------------------------------------------------------------------------- *)

(* The matrix of the action a applied to the vector v on the letters *)
let beal_cal_polar_aux_apply = new_definition
 `beal_cal_polar_aux_apply (k:K ring) (m:num) (a:beal_cal_act) (v:idx->K) =
    rmatrix_apply (ring_of_integers k) (beal_cal_letter m) (beal_cal_letter m)
      (beal_cal_act_mat a) v`;;

(* The answers are integers at the letters, for all arguments *)
let BEAL_CAL_POLAR_AUX_APPLY_INTEGER = prove
 (`!(k:K ring) (m:num) a v j.
        j IN beal_cal_letter m
        ==> beal_cal_polar_aux_apply k m a v j IN
            ring_carrier (ring_of_integers k)`,
  SIMP_TAC[beal_cal_polar_aux_apply; RMATRIX_APPLY_COMPONENT; RING_SUM]);;

(* The answer of an action on the X letters at an X letter: the sum over     *)
(* the X letters                                                             *)
let BEAL_CAL_POLAR_AUX_X_ONLY_APPLY = prove
 (`!(k:K ring) (m:num) M h v a.
        a IN beal_cal_coord m /\
        (!l. l IN beal_cal_letter m
             ==> v l IN ring_carrier (ring_of_integers k))
        ==> beal_cal_polar_aux_apply k m (beal_cal_act_x_only k M h) v
              (ixinl a) =
            ring_sum (ring_of_integers k) (beal_cal_coord m)
              (\c. ring_mul (ring_of_integers k) (M a c) (v (ixinl c)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_cal_polar_aux_apply; RMATRIX_APPLY_COMPONENT;
               BEAL_CAL_IN_LETTER] THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [beal_cal_letter] THEN
  ASM_SIMP_TAC[BEAL_CAL_POLAR_AUX_RING_SUM_IXSUM; BEAL_CAL_COORD_FINITE;
    BEAL_CAL_ACT_X_ONLY_CLAUSES; BEAL_CAL_MAT_FROM_BLOCKS; RING_SUM_EQ_0;
    RING_MUL_LZERO; BEAL_CAL_IN_LETTER; RING_ADD_RZERO; RING_SUM]);;

(* The answer of the negative action at a transverse letter through the      *)
(* answers of the pure action                                                *)
let BEAL_CAL_POLAR_AUX_NEG_APPLY = prove
 (`!k emb s tt (U:real) (t:real) v i.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_trans k s tt /\
        (!l. l IN beal_cal_letter (beal_spectral_input_m s)
             ==> v l IN ring_carrier (ring_of_integers k)) /\
        i IN ixnums 2
        ==> beal_cal_polar_aux_apply k (beal_spectral_input_m s)
              (beal_cal_act_neg k U t tt) v (ixinl (ixinr i)) =
            ring_add (ring_of_integers k)
              (ring_mul (ring_of_integers k)
                 (ring_of_num (ring_of_integers k) (beal_cal_trans_n tt))
                 (beal_cal_polar_aux_apply k (beal_spectral_input_m s)
                    (beal_cal_act_pure k s U t) v (ixinl (ixinr i))))
              (ring_sum (ring_of_integers k)
                 (beal_cal_x_coord (beal_spectral_input_m s))
                 (\j. ring_mul (ring_of_integers k) (beal_cal_trans_a tt i j)
                        (beal_cal_polar_aux_apply k (beal_spectral_input_m s)
                           (beal_cal_act_pure k s U t) v
                           (ixinl (ixinl j)))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_cal_act_neg; beal_cal_act_pure;
    BEAL_CAL_POLAR_AUX_X_ONLY_APPLY; BEAL_CAL_IN_COORD] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (ring_of_integers (k:complex ring))
      (beal_cal_coord (beal_spectral_input_m s))
      (\c. ring_mul (ring_of_integers k)
             (ring_add (ring_of_integers k)
                (ring_mul (ring_of_integers k)
                   (ring_of_num (ring_of_integers k) (beal_cal_trans_n tt))
                   (beal_cal_cipher k s (ixinr i) c))
                (ring_sum (ring_of_integers k)
                   (beal_cal_x_coord (beal_spectral_input_m s))
                   (\j. ring_mul (ring_of_integers k)
                          (beal_cal_trans_a tt i j)
                          (beal_cal_cipher k s (ixinl j) c))))
             (v (ixinl c)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; BEAL_CAL_TRANS_ROW];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CAL_POLAR_AUX_RING_SUM_ROW_COMBINATION THEN
  ASM_SMT_TAC[BEAL_CAL_X_COORD_FINITE; BEAL_CAL_COORD_FINITE; RING_OF_NUM;
    BEAL_CAL_TRANS_A_INTEGER; BEAL_CAL_CIPHER; BEAL_CAL_IN_LETTER;
    BEAL_CAL_IN_COORD]);;

(* The same in the operations of k *)
let BEAL_CAL_POLAR_AUX_NEG_APPLY_K = prove
 (`!k emb s tt (U:real) (t:real) v i.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_trans k s tt /\
        (!l. l IN beal_cal_letter (beal_spectral_input_m s)
             ==> v l IN ring_carrier (ring_of_integers k)) /\
        i IN ixnums 2
        ==> beal_cal_polar_aux_apply k (beal_spectral_input_m s)
              (beal_cal_act_neg k U t tt) v (ixinl (ixinr i)) =
            ring_add k
              (ring_mul k (ring_of_num k (beal_cal_trans_n tt))
                 (beal_cal_polar_aux_apply k (beal_spectral_input_m s)
                    (beal_cal_act_pure k s U t) v (ixinl (ixinr i))))
              (ring_sum k (beal_cal_x_coord (beal_spectral_input_m s))
                 (\j. ring_mul k (beal_cal_trans_a tt i j)
                        (beal_cal_polar_aux_apply k (beal_spectral_input_m s)
                           (beal_cal_act_pure k s U t) v
                           (ixinl (ixinl j)))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_CAL_POLAR_AUX_NEG_APPLY] THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN ASM_SMT_TAC[RING_SUM_RING_OF_INTEGERS;
    RING_MUL; RING_OF_INTEGERS; BEAL_CAL_TRANS_A_INTEGER;
    BEAL_CAL_POLAR_AUX_APPLY_INTEGER; BEAL_CAL_IN_LETTER; BEAL_CAL_IN_COORD]);;

(* The answer of an action in the operations of k *)
let BEAL_CAL_POLAR_AUX_APPLY_SUM = prove
 (`!(k:K ring) (m:num) a v j.
        beal_cal_act k m a /\
        (!l. l IN beal_cal_letter m
             ==> v l IN ring_carrier (ring_of_integers k)) /\
        j IN beal_cal_letter m
        ==> beal_cal_polar_aux_apply k m a v j =
            ring_sum k (beal_cal_letter m)
              (\l. ring_mul k (beal_cal_act_mat a j l) (v l))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_cal_polar_aux_apply; RMATRIX_APPLY_COMPONENT] THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN
  ASM_SMT_TAC[RING_SUM_RING_OF_INTEGERS; RING_MUL; RING_OF_INTEGERS;
    BEAL_CAL_ACT_MAT_INTEGER]);;

(* ------------------------------------------------------------------------- *)
(* Supplies at a world, for a vector-valued world value v.                   *)
(* ------------------------------------------------------------------------- *)

(* BEAL_CAL_POLAR_AUX_ROW_BASIS_CHANGE for a vector-valued world value *)
let BEAL_CAL_POLAR_AUX_APPLY_BASIS_CHANGE = prove
 (`!(L:beal_series) (k:K ring) (m:num) W c (t:real) (q:num)
    (v:I->beal_pc_samples->idx->K) a b i.
        beal_pc_series L /\ number_field k /\
        (!n om l. l IN beal_cal_letter m
                  ==> v n om l IN ring_carrier (ring_of_integers k)) /\
        beal_cal_act k m a /\
        ring_unit (ring_of_integers k)
          (ring_det (ring_of_integers k) (beal_cal_letter m)
                    (beal_cal_act_mat a)) /\
        (!j. j IN beal_cal_letter m
             ==> beal_pc_world_has_tap_mod L k W c t q
                   (\n om. beal_cal_polar_aux_apply k m a (v n om) j)) /\
        beal_cal_act k m b /\ i IN beal_cal_letter m
        ==> beal_pc_world_has_tap_mod L k W c t q
              (\n om. beal_cal_polar_aux_apply k m b (v n om) i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `!(c:beal_cal_act) j.
        beal_cal_act (k:K ring) m c /\ j IN beal_cal_letter m
        ==> (\(n:I) (om:beal_pc_samples).
                beal_cal_polar_aux_apply k m c
                  ((v:I->beal_pc_samples->idx->K) n om) j) =
            (\n om. ring_sum k (beal_cal_letter m)
                      (\l. ring_mul k (beal_cal_act_mat c j l) (v n om l)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_POLAR_AUX_APPLY_SUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_MUL_VEC THEN
  ASM_SMT_TAC[BEAL_CAL_LETTER_FINITE; BEAL_CAL_ACT_MAT_INTEGER;
    BEAL_PC_WORLD_HAS_TAP_MOD_MUL_VEC_IFF; BEAL_PC_WORLD_HAS_TAP_MOD_WORLD]);;

(* BEAL_CAL_POLAR_AUX_ROW_HAS_TRANS for a vector-valued world value *)
let BEAL_CAL_POLAR_AUX_APPLY_HAS_TRANS = prove
 (`!(L:beal_series) k emb s tt (U:real) (t:real) W c (d:real) (q:num)
    (v:I->beal_pc_samples->idx->complex) i.
        beal_pc_series L /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_trans k s tt /\
        (!n om l. l IN beal_cal_letter (beal_spectral_input_m s)
                  ==> v n om l IN ring_carrier (ring_of_integers k)) /\
        i IN ixnums 2 /\
        beal_pc_world_has_tap_mod L k W c d q
          (\n om. beal_cal_polar_aux_apply k (beal_spectral_input_m s)
                    (beal_cal_act_pure k s U t) (v n om)
                    (ixinl (ixinr i))) /\
        (!j. j IN beal_cal_x_coord (beal_spectral_input_m s)
             ==> beal_pc_world_has_tap_mod L k W c d 0
                   (\n om. beal_cal_polar_aux_apply k
                             (beal_spectral_input_m s)
                             (beal_cal_act_pure k s U t) (v n om)
                             (ixinl (ixinl j))))
        ==> beal_pc_world_has_tap_mod L k W c d (q * beal_cal_trans_n tt)
              (\n om. beal_cal_polar_aux_apply k (beal_spectral_input_m s)
                        (beal_cal_act_neg k U t tt) (v n om)
                        (ixinl (ixinr i)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[BEAL_CAL_POLAR_AUX_NEG_APPLY_K] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_ADD THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_NAT_CAST_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_SUM THEN
  ASM_REWRITE_TAC[BEAL_CAL_X_COORD_FINITE] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_WORLD]; ALL_TAC] THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_MUL_LEFT THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_DVD; DIVIDES_0;
    BEAL_CAL_TRANS_A_INTEGER]);;

(* BEAL_CAL_POLAR_AUX_ROW_RECOVER for a vector-valued world value: the       *)
(* supply of the hybrid (cipher rows forward, transverse rows backward, Z    *)
(* rows forward) at an exact depth gives the supply of every action          *)
let BEAL_CAL_POLAR_AUX_APPLY_RECOVER = prove
 (`!(L:beal_series) k emb s tt (U:real) (t:real) W c (d:real)
    (v:I->beal_pc_samples->idx->complex) a i.
        beal_pc_series L /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_trans k s tt /\
        (!n om l. l IN beal_cal_letter (beal_spectral_input_m s)
                  ==> v n om l IN ring_carrier (ring_of_integers k)) /\
        (!j. j IN beal_cal_x_coord (beal_spectral_input_m s)
             ==> beal_pc_world_has_tap_mod L k W c d 0
                   (\n om. beal_cal_polar_aux_apply k
                             (beal_spectral_input_m s)
                             (beal_cal_act_pure k s U t) (v n om)
                             (ixinl (ixinl j)))) /\
        (!j. j IN ixnums 2
             ==> beal_pc_world_has_tap_mod L k W c d 0
                   (\n om. beal_cal_polar_aux_apply k
                             (beal_spectral_input_m s)
                             (beal_cal_act_neg k U t tt) (v n om)
                             (ixinl (ixinr j)))) /\
        (!j. j IN beal_cal_coord (beal_spectral_input_m s)
             ==> beal_pc_world_has_tap_mod L k W c d 0
                   (\n om. beal_cal_polar_aux_apply k
                             (beal_spectral_input_m s)
                             (beal_cal_act_pure k s U t) (v n om)
                             (ixinr j))) /\
        beal_cal_act k (beal_spectral_input_m s) a /\
        i IN beal_cal_letter (beal_spectral_input_m s)
        ==> beal_pc_world_has_tap_mod L k W c d 0
              (\n om. beal_cal_polar_aux_apply k (beal_spectral_input_m s)
                        a (v n om) i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `beal_pc_world (L:beal_series) W` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IN_IXNUMS; BEAL_PC_WORLD_HAS_TAP_MOD_WORLD];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CAL_POLAR_AUX_APPLY_BASIS_CHANGE THEN
  EXISTS_TAC `beal_cal_act_pure k s U t` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CAL_ACT_PURE];
    ASM_SIMP_TAC[BEAL_CAL_ACT_PURE_UNIT];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [BEAL_CAL_FORALL_IN_LETTER] THEN
  GEN_REWRITE_TAC LAND_CONV [BEAL_CAL_FORALL_IN_COORD] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_OF_MUL THEN
  EXISTS_TAC `ring_of_num (k:complex ring) (beal_cal_trans_n tt)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_OF_NUM; RING_OF_INTEGERS];
    ASM_SMT_TAC[NUMBER_FIELD_RING_OF_NUM_EQ_0; BEAL_CAL_TRANS_POS];
    REPEAT GEN_TAC THEN MATCH_MP_TAC BEAL_CAL_POLAR_AUX_APPLY_INTEGER THEN
    ASM_REWRITE_TAC[BEAL_CAL_IN_LETTER; BEAL_CAL_IN_COORD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\(n:I) (om:beal_pc_samples).
        ring_mul k (ring_of_num k (beal_cal_trans_n tt))
          (beal_cal_polar_aux_apply k (beal_spectral_input_m s)
             (beal_cal_act_pure k s U t)
             ((v:I->beal_pc_samples->idx->complex) n om)
             (ixinl (ixinr j)))) =
    (\n om.
        ring_sub k
          (beal_cal_polar_aux_apply k (beal_spectral_input_m s)
             (beal_cal_act_neg k U t tt) (v n om) (ixinl (ixinr j)))
          (ring_sum k (beal_cal_x_coord (beal_spectral_input_m s))
             (\l. ring_mul k (beal_cal_trans_a tt j l)
                    (beal_cal_polar_aux_apply k (beal_spectral_input_m s)
                       (beal_cal_act_pure k s U t) (v n om)
                       (ixinl (ixinl l))))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN
    MAP_EVERY X_GEN_TAC [`n:I`; `om:beal_pc_samples`] THEN
    ASM_SIMP_TAC[BEAL_CAL_POLAR_AUX_NEG_APPLY_K] THEN
    MATCH_MP_TAC(RING_RULE
     `u:A = ring_sub r (ring_add r u v) v`) THEN
    ASM_SMT_TAC[RING_SUM; RING_MUL; RING_OF_NUM; RING_OF_INTEGERS_SUBSET;
      BEAL_CAL_POLAR_AUX_APPLY_INTEGER;
      BEAL_CAL_IN_LETTER; BEAL_CAL_IN_COORD];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_SUB THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_SUM THEN
  ASM_SMT_TAC[BEAL_CAL_X_COORD_FINITE; BEAL_PC_WORLD_HAS_TAP_MOD_MUL_LEFT;
    BEAL_CAL_TRANS_A_INTEGER]);;

(* ------------------------------------------------------------------------- *)
(* Residue taps on a constant family, and the letters.                       *)
(* ------------------------------------------------------------------------- *)

(* Raising a residue tap from a baseline in three intervals: with the side   *)
(* precision q up to lo, with the side precision m up to hi, and without     *)
(* side precision up to H (the body of the proof of                          *)
(* BEAL_CAL_POLAR_AUX_ROW_UB_LETTER)                                         *)
let BEAL_CAL_POLAR_AUX_TAP_MOD_RAISE3 = prove
 (`!(L:beal_series) (k:K ring) A c g (d:real) (lo:real) (hi:real) (H:real)
    (M:num) (m:num) (q:num).
        beal_pc_series L /\ number_field k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        (!z. z IN beal_cone_env_carrier A
             ==> g z IN ring_carrier (ring_of_integers k)) /\
        beal_cone_env_typed A (beal_cut_i c) g /\
        d <= lo /\ lo <= hi /\ hi <= H /\
        ~(M = 0) /\ q divides M /\ m divides M
        ==> beal_pc_read_ub L (\n. A)
              (beal_pc_read_tap_mod L k A c H M g)
              (beal_pc_read_sup
                 (beal_pc_read_sup
                    (beal_pc_read_tap_mod L k A c d M g)
                    (beal_pc_read_tap_mod L k A c lo q g))
                 (beal_pc_read_tap_mod L k A c hi m g))
              (\n. beal_cone_sector_mass (beal_cut_j c) * (H - hi) *
                   (&(extension_degree (subfield_generated k {},k) I) *
                    lib_rlog (&M)) +
                   (beal_cone_sector_mass (beal_cut_j c) * (hi - lo) *
                    (&(extension_degree (subfield_generated k {},k) I) *
                     (lib_rlog (&M) - lib_rlog (&m))) +
                    beal_cone_sector_mass (beal_cut_j c) * (lo - d) *
                    (&(extension_degree (subfield_generated k {},k) I) *
                     (lib_rlog (&M) - lib_rlog (&q)))))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_TRANS THEN
  EXISTS_TAC `beal_pc_read_tap_mod (L:beal_series) (k:K ring) A c hi M g` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_READ_TAP_MOD_GROW];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_TRANS THEN
  EXISTS_TAC
   `beal_pc_read_sup
      (beal_pc_read_tap_mod (L:beal_series) (k:K ring) A c lo M g)
      (beal_pc_read_tap_mod L k A c hi m g)` THEN
  ASM_SMT_TAC[BEAL_PC_READ_TAP_MOD_UPGRADE; BEAL_PC_READ_UB_SUP_RIGHT;
    BEAL_PC_READ_SUP; BEAL_PC_READ_TAP_MOD]);;

(* A reading on the constant family is normalized (beal_pc_world_sees) *)
let BEAL_CAL_POLAR_AUX_SEES_NORMAL = prove
 (`!(L:beal_series) A R W x.
        beal_pc_read L (\n. A) R /\ beal_pc_world_sees W R x
        ==> beal_pc_world L W /\
            beal_pc_val (\n. beal_cone_env_carrier A) x /\
            beal_pc_world_assigns L W (\n. A) x`,
  ASM_SMT_TAC[beal_pc_world_sees; BEAL_PC_READ_NORMAL]);;

(* The three kinds of letters *)
let BEAL_CAL_POLAR_AUX_LETTER_CASES = prove
 (`!(m:num) i.
        i IN beal_cal_letter m
        ==> (?j. j IN beal_cal_x_coord m /\ i = ixinl (ixinl j)) \/
            (?j. j IN ixnums 2 /\ i = ixinl (ixinr j)) \/
            (?c. c IN beal_cal_coord m /\ i = ixinr c)`,
  REWRITE_TAC[beal_cal_letter; beal_cal_coord; TR_BASIC_IN_IXSUM] THEN
  MESON_TAC[]);;

type_invention_error := false;;
