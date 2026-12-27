(* ========================================================================= *)
(* One-letter frames: how an action with its volume certificate              *)
(* (beal_cal_act_vol) becomes a frame, with optional markers. The width      *)
(* increments of the letters; moves (an action, a certificate, a marker      *)
(* flag and a rebate floor, with a unit matrix and the cover condition);     *)
(* the frame of a move and its soundness, slots, counts and sums; the size   *)
(* invariant beal_cal_tree_move_small; the idle, negative, pure and mixed    *)
(* moves.                                                                    *)
(*                                                                           *)
(* The constants and the main theorems:                                      *)
(*   the width increment           beal_cal_tree_inc i                       *)
(*   the increment of the output   beal_cal_tree_shift D i                   *)
(*     scale                       BEAL_CAL_TREE_SHIFT_EQ                    *)
(*   a move                        :beal_cal_tree_move, the tuple            *)
(*                                 (act,vol,mark,t); validity                *)
(*                                 beal_cal_tree_move k s D a                *)
(*   its components                beal_cal_tree_move_act a, _move_vol a,    *)
(*                                 _move_mark a, _move_t a                   *)
(*   unit matrix, cover condition  BEAL_CAL_TREE_MOVE_UNIT, _MOVE_COVER      *)
(*   the active set of a rebate    beal_cal_tree_move_active s a ta          *)
(*   the frame of a move           beal_cal_tree_move_frame k s D a b        *)
(*                                 BEAL_CAL_TREE_MOVE_SOUND, _MOVE_SLOTS,    *)
(*                                 _MOVE_COUNT, _MOVE_SUM_ROW,               *)
(*                                 _MOVE_SUM_SLOPE                           *)
(*   the size invariant            beal_cal_tree_move_small k s D a g        *)
(*                                 BEAL_CAL_TREE_MOVE_SMALL_EVENTUALLY       *)
(*   the idle move                 beal_cal_tree_move_idle k D               *)
(*   the negative move             beal_cal_tree_move_neg k U t tt V         *)
(*   the pure move                 beal_cal_tree_move_pure k s U t V         *)
(*   the mixed move                beal_cal_tree_move_mix k s U t v V        *)
(*   the Galois group as an index  beal_cal_tree_gal k (a set of idx codes), *)
(*     set                         with beal_cal_tree_gal_code k ta and      *)
(*                                 beal_cal_tree_gal_decode k j              *)
(*                                                                           *)
(* Encoding (see Beal/beal_calibration_move.ml, _state.ml, _tree_frame.ml).  *)
(* - THE FIELD. A move depends on an input s of the spectral inequality, so  *)
(*   everything about moves is at the type complex (k:complex ring,          *)
(*   s:beal_input, as Beal/beal_calibration_state.ml); beal_cal_tree_inc     *)
(*   and beal_cal_tree_shift have no field; the coding of the Galois group   *)
(*   is generic (k:K ring). The abbreviation beal_cal_tree_move has no type  *)
(*   variable and can annotate a variable.                                   *)
(* - A move is a TUPLE a = (act,vol,mark,t) with the validity predicate      *)
(*   beal_cal_tree_move k s D a: act is an action on the letters of s, vol   *)
(*   is a certificate of act at the log-scale -2 log D, the determinant of   *)
(*   the matrix of act is a unit, and the cover condition holds. mark is a   *)
(*   boolean. The action of a move a is beal_cal_tree_move_act a.            *)
(* - The logarithm of a natural number D is lib_rlog (&D)                    *)
(*   (Tensor/lib_real_log.ml): 0 at D = 0, log (&D) for ~(D = 0) by          *)
(*   LIB_RLOG_NUM. This is the form of BEAL_WIDTH_FAMILY_GOOD_WIDTH_EQ and   *)
(*   BEAL_WIDTH_FAMILY_GOOD_STEP in Beal/beal_width_laws.ml;                 *)
(*   BEAL_CAL_MOVES_API_MIX of Beal/beal_calibration_move_bounds.ml has      *)
(*   log (&D) for all large D: a use with 1 < D rewrites with LIB_RLOG_NUM.  *)
(* - The inverse of the matrix of the action (in the cover condition and in  *)
(*   the rebates of the frame) is rmatrix_inv O (letters) mat,               *)
(*   O = ring_of_integers k, as in beal_cal_tree_frame_passive.              *)
(* - THE INDEX SET of the rebates of beal_cal_tree_move_frame, the Galois    *)
(*   group, is the set of idx codes                                          *)
(*   beal_cal_tree_gal k = IMAGE (beal_ix_code G) G, G the carrier of        *)
(*   galois_group (subfield_generated k {},k) I, with the code               *)
(*   beal_cal_tree_gal_code k ta of ta IN G and the inverse                  *)
(*   beal_cal_tree_gal_decode k j of a code (chosen by @, with               *)
(*   BEAL_CAL_TREE_GAL_DECODE, _GAL_CODE). For a number field the set is     *)
(*   ixnums (CARD G) (BEAL_IX_CODE of Beal/beal_lib_ix.ml). The rebate of    *)
(*   the frame at the code j has the slot (decode j, b); a sum of naturals   *)
(*   over the Galois group is a sum over the codes (BEAL_CAL_TREE_GAL_NSUM). *)
(*   In Beal/beal_calibration_tree_definitions.ml the labels of a child are  *)
(*   ixsum J (beal_cal_tree_gal k).                                          *)
(* - beal_cal_tree_move_small is a conjunction; eventually in g is           *)
(*   ?g0. !g. beal_rate_le g0 g ==> ..                                       *)
(* - That the four moves are moves is BEAL_CAL_TREE_MOVE_IDLE, _MOVE_NEG,    *)
(*   _MOVE_PURE, _MOVE_MIX; among the hypotheses are the inequalities        *)
(*   between t and U (pure and mixed move) and the validity of the           *)
(*   certificate.                                                            *)
(* - BEAL_CAL_TREE_SHIFT_EQ holds for every code i (no hypothesis that i is  *)
(*   a letter).                                                              *)
(* Further theorems: BEAL_CAL_TREE_INC (the two values); the coding of the   *)
(* Galois group (BEAL_CAL_TREE_GAL_FINITE, _GAL_DECODE, _GAL_CODE,           *)
(* _GAL_NSUM); the tuple and its conjuncts (BEAL_CAL_TREE_MOVE_CLAUSES,      *)
(* _MOVE_ACT, _MOVE_VOL, _MOVE_UNIT, _MOVE_COVER); the components and the    *)
(* validity of the frame (_MOVE_FRAME_CLAUSES, _MOVE_FRAME); the components  *)
(* and the validity of the four moves (_MOVE_IDLE_CLAUSES, _MOVE_IDLE, ..).  *)
(* Lemmas: BEAL_CAL_TREE_MOVE_SUM_ACTIVE, BEAL_CAL_TREE_MOVE_RING_SUM_IXSUM, *)
(* BEAL_CAL_TREE_MOVE_INV_BLOCK (the X rows of the inverse of a block matrix *)
(* (M, 0; 0, 1) vanish on the Z letters; used for BEAL_CAL_TREE_MOVE_PURE).  *)
(* The proofs of BEAL_CAL_TREE_MOVE_SOUND and BEAL_CAL_TREE_MOVE_INV_BLOCK   *)
(* use BEAL_CAL_TREE_FRAME_MAT_INV and BEAL_CAL_TREE_FRAME_SUM_UNIT_ROW of   *)
(* Beal/beal_calibration_tree_frame.ml.                                      *)
(* Inputs: Beal/beal_calibration_tree_frame.ml,                              *)
(* Beal/beal_calibration_move_bounds.ml, Beal/beal_calibration_state.ml;     *)
(* Beal/beal_lib_ix.ml (beal_ix_code: the codes of a finite set, for the     *)
(* index set of the Galois group).                                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 47 of the 52 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_tree_frame.ml";;
needs "Beal/beal_calibration_move_bounds.ml";;
needs "Beal/beal_calibration_state.ml";;
needs "Beal/beal_lib_ix.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The width increment of a letter and the corresponding increment of the    *)
(* output scale.                                                             *)
(* ------------------------------------------------------------------------- *)

(* Width increment: X packets expand twice, Z packets once *)
let beal_cal_tree_inc = new_definition
 `beal_cal_tree_inc = ixcase (\i:idx. 2) (\i:idx. 1)`;;

(* Corresponding increment of output scale *)
let beal_cal_tree_shift = new_definition
 `beal_cal_tree_shift (D:num) (i:idx) =
    &2 * (&(beal_cal_tree_inc i) * lib_rlog (&D))`;;

(* The values of beal_cal_tree_inc *)
let BEAL_CAL_TREE_INC = prove
 (`(!i. beal_cal_tree_inc (ixinl i) = 2) /\
   (!i. beal_cal_tree_inc (ixinr i) = 1)`,
  REWRITE_TAC[beal_cal_tree_inc; TR_BASIC_IXCASE]);;

(* The shift in terms of beal_cal_act_log_scale (for every code i) *)
let BEAL_CAL_TREE_SHIFT_EQ = prove
 (`!(D:num) i.
        beal_cal_tree_shift D i =
        &4 * lib_rlog (&D) +
        beal_cal_act_log_scale (-- &2 * lib_rlog (&D)) i`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cal_tree_shift; beal_cal_tree_inc; beal_cal_act_log_scale;
              ixcase] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Galois group as an index set: a set of idx codes.                     *)
(* ------------------------------------------------------------------------- *)

(* The codes of the elements of the Galois group *)
let beal_cal_tree_gal = new_definition
 `beal_cal_tree_gal (k:K ring) =
    IMAGE (beal_ix_code
             (group_carrier (galois_group (subfield_generated k {},k) I)))
          (group_carrier (galois_group (subfield_generated k {},k) I))`;;

(* The code of an element of the Galois group *)
let beal_cal_tree_gal_code = new_definition
 `beal_cal_tree_gal_code (k:K ring) (ta:K->K) =
    beal_ix_code
      (group_carrier (galois_group (subfield_generated k {},k) I)) ta`;;

(* The element of the Galois group with a given code *)
let beal_cal_tree_gal_decode = new_definition
 `beal_cal_tree_gal_decode (k:K ring) (j:idx) =
    @ta. ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
         beal_cal_tree_gal_code k ta = j`;;

(* The set of the codes is finite, with the cardinality of the group *)
let BEAL_CAL_TREE_GAL_FINITE = prove
 (`!k:K ring.
        number_field k
        ==> FINITE (beal_cal_tree_gal k) /\
            CARD (beal_cal_tree_gal k) =
            CARD (group_carrier (galois_group (subfield_generated k {},k) I))`,
  ASM_SMT_TAC[FINITE_GALOIS_GROUP; number_field; beal_cal_tree_gal; FINITE_IMAGE;
    CARD_IMAGE_INJ; BEAL_IX_CODE_INJ]);;

(* The existence theorem of the choice in the decoding *)
let BEAL_CAL_TREE_GAL_DECODE = prove
 (`!(k:K ring) j.
        j IN beal_cal_tree_gal k
        ==> beal_cal_tree_gal_decode k j IN
            group_carrier (galois_group (subfield_generated k {},k) I) /\
            beal_cal_tree_gal_code k (beal_cal_tree_gal_decode k j) = j`,
  ASM_SMT_TAC[beal_cal_tree_gal; IN_IMAGE; beal_cal_tree_gal_decode; beal_cal_tree_gal_code]);;

(* The code of an element is a code, and decodes to the element *)
let BEAL_CAL_TREE_GAL_CODE = prove
 (`!(k:K ring) ta.
        number_field k /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_cal_tree_gal_code k ta IN beal_cal_tree_gal k /\
            beal_cal_tree_gal_decode k (beal_cal_tree_gal_code k ta) = ta`,
  ASM_SMT_TAC[FINITE_GALOIS_GROUP; number_field; beal_cal_tree_gal; beal_cal_tree_gal_code;
    IN_IMAGE; BEAL_CAL_TREE_GAL_DECODE; BEAL_IX_CODE_INJ]);;

(* A sum of naturals over the Galois group is the sum over the codes *)
let BEAL_CAL_TREE_GAL_NSUM = prove
 (`!(k:K ring) (f:(K->K)->num).
        number_field k
        ==> nsum (beal_cal_tree_gal k) (\j. f (beal_cal_tree_gal_decode k j)) =
            nsum (group_carrier (galois_group (subfield_generated k {},k) I)) f`,
  ASM_SMT_TAC[beal_cal_tree_gal; NSUM_IMAGE;
    NSUM_EQ; o_THM; BEAL_CAL_TREE_GAL_CODE; beal_cal_tree_gal_code]);;

(* ------------------------------------------------------------------------- *)
(* A move producing a sound frame. One may ask for marker credit at          *)
(* increment t if the X rows of the inverse matrix only involve rows tapped  *)
(* to at least that increment. The tuple (act,vol,mark,t).                   *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_cal_tree_move",
 `:((idx->idx->complex)#(idx->real))#
   (((complex->complex)->idx->real)#
    ((complex->complex)->idx->idx->complex)#(idx->num))#
   bool#real`);;

let beal_cal_tree_move_act = new_definition
 `beal_cal_tree_move_act (a:beal_cal_tree_move) = FST a`;;

let beal_cal_tree_move_vol = new_definition
 `beal_cal_tree_move_vol (a:beal_cal_tree_move) = FST(SND a)`;;

let beal_cal_tree_move_mark = new_definition
 `beal_cal_tree_move_mark (a:beal_cal_tree_move) = FST(SND(SND a))`;;

let beal_cal_tree_move_t = new_definition
 `beal_cal_tree_move_t (a:beal_cal_tree_move) = SND(SND(SND a))`;;

(* The components of an explicit move *)
let BEAL_CAL_TREE_MOVE_CLAUSES = prove
 (`!(ac:(idx->idx->complex)#(idx->real))
    (V:((complex->complex)->idx->real)#
       ((complex->complex)->idx->idx->complex)#(idx->num))
    (mk:bool) (t:real).
        beal_cal_tree_move_act (ac,V,mk,t) = ac /\
        beal_cal_tree_move_vol (ac,V,mk,t) = V /\
        (beal_cal_tree_move_mark (ac,V,mk,t) <=> mk) /\
        beal_cal_tree_move_t (ac,V,mk,t) = t`,
  REWRITE_TAC[beal_cal_tree_move_act; beal_cal_tree_move_vol;
              beal_cal_tree_move_mark; beal_cal_tree_move_t]);;

(* The validity of a move: act, vol, the unit matrix, the cover condition    *)
let beal_cal_tree_move = new_definition
 `beal_cal_tree_move (k:complex ring) (s:beal_input) (D:num)
                     (a:beal_cal_tree_move) <=>
    beal_cal_act k (beal_spectral_input_m s) (beal_cal_tree_move_act a) /\
    beal_cal_act_vol k (beal_spectral_input_m s) (beal_cal_tree_move_act a)
                     (-- &2 * lib_rlog (&D)) (beal_cal_tree_move_vol a) /\
    ring_unit (ring_of_integers k)
      (ring_det (ring_of_integers k)
                (beal_cal_letter (beal_spectral_input_m s))
                (beal_cal_act_mat (beal_cal_tree_move_act a))) /\
    (beal_cal_tree_move_mark a
     ==> !i j. i IN beal_cal_coord (beal_spectral_input_m s) /\
               j IN beal_cal_letter (beal_spectral_input_m s) /\
               ~(rmatrix_inv (ring_of_integers k)
                             (beal_cal_letter (beal_spectral_input_m s))
                             (beal_cal_act_mat (beal_cal_tree_move_act a))
                             (ixinl i) j =
                 ring_0 (ring_of_integers k))
               ==> beal_cal_tree_move_t a <=
                   beal_cal_act_h (beal_cal_tree_move_act a) j)`;;

(* The action of a move is an action *)
let BEAL_CAL_TREE_MOVE_ACT = prove
 (`!k s (D:num) a.
        beal_cal_tree_move k s D a
        ==> beal_cal_act k (beal_spectral_input_m s) (beal_cal_tree_move_act a)`,
  ASM_SMT_TAC[beal_cal_tree_move]);;

(* The certificate of a move is a certificate of its action *)
let BEAL_CAL_TREE_MOVE_VOL = prove
 (`!k s (D:num) a.
        beal_cal_tree_move k s D a
        ==> beal_cal_act_vol k (beal_spectral_input_m s)
              (beal_cal_tree_move_act a) (-- &2 * lib_rlog (&D))
              (beal_cal_tree_move_vol a)`,
  ASM_SMT_TAC[beal_cal_tree_move]);;

let BEAL_CAL_TREE_MOVE_UNIT = prove
 (`!k s (D:num) a.
        beal_cal_tree_move k s D a
        ==> ring_unit (ring_of_integers k)
              (ring_det (ring_of_integers k)
                        (beal_cal_letter (beal_spectral_input_m s))
                        (beal_cal_act_mat (beal_cal_tree_move_act a)))`,
  ASM_SMT_TAC[beal_cal_tree_move]);;

let BEAL_CAL_TREE_MOVE_COVER = prove
 (`!k s (D:num) a.
        beal_cal_tree_move k s D a
        ==> (beal_cal_tree_move_mark a
             ==> !i j. i IN beal_cal_coord (beal_spectral_input_m s) /\
                       j IN beal_cal_letter (beal_spectral_input_m s) /\
                       ~(rmatrix_inv (ring_of_integers k)
                           (beal_cal_letter (beal_spectral_input_m s))
                           (beal_cal_act_mat (beal_cal_tree_move_act a))
                           (ixinl i) j =
                         ring_0 (ring_of_integers k))
                       ==> beal_cal_tree_move_t a <=
                           beal_cal_act_h (beal_cal_tree_move_act a) j)`,
  ASM_SMT_TAC[beal_cal_tree_move]);;

(* ------------------------------------------------------------------------- *)
(* The one-letter frame. Each rebate uses just one active position (and      *)
(* none, if markers are off).                                                *)
(* ------------------------------------------------------------------------- *)

(* The active set of the rebate at ta *)
let beal_cal_tree_move_active = new_definition
 `beal_cal_tree_move_active (s:beal_input) (a:beal_cal_tree_move)
                            (ta:complex->complex) =
    if beal_cal_tree_move_mark a
    then {ixinl (ixinl (beal_spectral_input_slot_ix s ta))}
    else {}`;;

(* The frame of a move *)
let beal_cal_tree_move_frame = new_definition
 `beal_cal_tree_move_frame (k:complex ring) (s:beal_input) (D:num)
                           (a:beal_cal_tree_move) (b:beal_band) =
    (beal_cal_act_mat (beal_cal_tree_move_act a),
     beal_cal_act_h (beal_cal_tree_move_act a),
     beal_cal_tree_shift D,
     (\sg i. &4 * lib_rlog (&D) +
             beal_cal_act_vol_len (beal_cal_tree_move_vol a) sg i),
     beal_cal_act_vol_lo (beal_cal_tree_move_vol a),
     beal_cal_act_vol_rank (beal_cal_tree_move_vol a),
     (\j. ((beal_cal_tree_gal_decode k j,b),
           beal_cal_tree_move_active s a (beal_cal_tree_gal_decode k j),
           (\i:idx. beal_cal_tree_move_t a),
           rmatrix_inv (ring_of_integers k)
                       (beal_cal_letter (beal_spectral_input_m s))
                       (beal_cal_act_mat (beal_cal_tree_move_act a)),
           (\(i:idx) (i':idx). if i = i' then ring_1 (ring_of_integers k)
                               else ring_0 (ring_of_integers k)),
           (\(i:idx) (i':idx). if i = i' then ring_1 (ring_of_integers k)
                               else ring_0 (ring_of_integers k)))))`;;

(* The components of the frame of a move *)
let BEAL_CAL_TREE_MOVE_FRAME_CLAUSES = prove
 (`!k s (D:num) a b.
        beal_cal_tree_frame_mat (beal_cal_tree_move_frame k s D a b) =
        beal_cal_act_mat (beal_cal_tree_move_act a) /\
        beal_cal_tree_frame_h (beal_cal_tree_move_frame k s D a b) =
        beal_cal_act_h (beal_cal_tree_move_act a) /\
        beal_cal_tree_frame_scale (beal_cal_tree_move_frame k s D a b) =
        beal_cal_tree_shift D /\
        beal_cal_tree_frame_len (beal_cal_tree_move_frame k s D a b) =
        (\sg i. &4 * lib_rlog (&D) +
                beal_cal_act_vol_len (beal_cal_tree_move_vol a) sg i) /\
        beal_cal_tree_frame_lo (beal_cal_tree_move_frame k s D a b) =
        beal_cal_act_vol_lo (beal_cal_tree_move_vol a) /\
        beal_cal_tree_frame_rank (beal_cal_tree_move_frame k s D a b) =
        beal_cal_act_vol_rank (beal_cal_tree_move_vol a) /\
        (!j. beal_cal_rebate_slot
               (beal_cal_tree_frame_reb (beal_cal_tree_move_frame k s D a b) j) =
             (beal_cal_tree_gal_decode k j,b)) /\
        (!j. beal_cal_rebate_active
               (beal_cal_tree_frame_reb (beal_cal_tree_move_frame k s D a b) j) =
             beal_cal_tree_move_active s a (beal_cal_tree_gal_decode k j)) /\
        (!j. beal_cal_rebate_f
               (beal_cal_tree_frame_reb (beal_cal_tree_move_frame k s D a b) j) =
             (\i. beal_cal_tree_move_t a)) /\
        (!j. beal_cal_rebate_mat_f
               (beal_cal_tree_frame_reb (beal_cal_tree_move_frame k s D a b) j) =
             rmatrix_inv (ring_of_integers k)
                         (beal_cal_letter (beal_spectral_input_m s))
                         (beal_cal_act_mat (beal_cal_tree_move_act a))) /\
        (!j. beal_cal_rebate_mat_c
               (beal_cal_tree_frame_reb (beal_cal_tree_move_frame k s D a b) j) =
             (\i i'. if i = i' then ring_1 (ring_of_integers k)
                     else ring_0 (ring_of_integers k))) /\
        (!j. beal_cal_rebate_mat_d
               (beal_cal_tree_frame_reb (beal_cal_tree_move_frame k s D a b) j) =
             (\i i'. if i = i' then ring_1 (ring_of_integers k)
                     else ring_0 (ring_of_integers k)))`,
  REWRITE_TAC[beal_cal_tree_move_frame; BEAL_CAL_TREE_FRAME_CLAUSES;
              BEAL_CAL_REBATE_CLAUSES]);;

(* The frame of a move is a frame on the letters and the Galois group *)
let BEAL_CAL_TREE_MOVE_FRAME = prove
 (`!k emb s (D:num) a b.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_tree_move k s D a
        ==> beal_cal_tree_frame k
              (beal_cal_letter (beal_spectral_input_m s))
              (beal_cal_tree_gal k)
              (beal_cal_tree_move_frame k s D a b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cal_tree_frame; BEAL_CAL_TREE_MOVE_FRAME_CLAUSES] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_ACT_MAT_INTEGER; BEAL_CAL_TREE_MOVE_ACT];
    ALL_TAC] THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_GAL_DECODE) THEN
  ASM_SIMP_TAC[beal_cal_rebate; BEAL_CAL_TREE_MOVE_FRAME_CLAUSES; beal_packet_slot;
    BEAL_PACKET_SLOT_CLAUSES; RMATRIX_INV_COMPONENT; RING_MUL; RING_INV; RING_DET;
    RING_COFACTOR] THEN
  ASM_SMT_TAC[beal_cal_tree_move_active; FINITE_SING; FINITE_EMPTY; BEAL_CAL_IN_LETTER;
    BEAL_CAL_IN_COORD; BEAL_CAL_X_COORD_ROWS; BEAL_SPECTRAL_INPUT_SLOT_IX;
    RING_0; RING_1]);;

let BEAL_CAL_TREE_MOVE_SOUND = prove
 (`!k emb s (D:num) a b.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_tree_move k s D a
        ==> beal_cal_tree_frame_sound k
              (beal_cal_letter (beal_spectral_input_m s))
              (beal_cal_tree_gal k)
              (beal_cal_tree_move_frame k s D a b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_MOVE_UNIT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_MOVE_COVER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[beal_cal_act_vol] o
    MATCH_MP BEAL_CAL_TREE_MOVE_VOL) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[beal_cal_act] o
    MATCH_MP BEAL_CAL_TREE_MOVE_ACT) THEN
  ABBREV_TAC `L = beal_cal_letter (beal_spectral_input_m (s:beal_input))` THEN
  SUBGOAL_THEN `FINITE (L:idx->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[BEAL_CAL_LETTER_FINITE]; ALL_TAC] THEN
  ABBREV_TAC
   `M = beal_cal_act_mat (beal_cal_tree_move_act (a:beal_cal_tree_move))` THEN
  ASM_SIMP_TAC[beal_cal_tree_frame_sound; beal_cal_rebate_valid;
    BEAL_CAL_TREE_MOVE_FRAME_CLAUSES; BEAL_CAL_TREE_FRAME_MAT_INV] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`sg:complex->complex`; `i:idx`] THEN STRIP_TAC THEN
    REWRITE_TAC[BEAL_CAL_TREE_SHIFT_EQ; REAL_ADD_LDISTRIB; REAL_EXP_ADD;
      REAL_ARITH `x * (e * y) = e * (x * y):real`; SUM_LMUL] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_EXP_POS_LE];
    ASM_SIMP_TAC[BEAL_CAL_TREE_SHIFT_EQ; SUM_ADD];
    X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_GAL_DECODE) THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:idx`; `i':idx`] THEN STRIP_TAC THEN
      MATCH_MP_TAC BEAL_CAL_TREE_FRAME_SUM_UNIT_ROW THEN
      ASM_SMT_TAC[RING_0; RING_1];
      ASM_SMT_TAC[];
      ASM_SMT_TAC[];
      ASM_SMT_TAC[beal_cal_tree_move_active; BEAL_CAL_IN_COORD;
        BEAL_CAL_X_COORD_ROWS; BEAL_SPECTRAL_INPUT_SLOT_IX]]]);;

let BEAL_CAL_TREE_MOVE_SLOTS = prove
 (`!k emb s (D:num) a b i.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_tree_move k s D a /\
        i IN beal_cal_letter (beal_spectral_input_m s)
        ==> beal_cal_tree_frame_slots (beal_cal_tree_gal k)
              (beal_cal_tree_move_frame k s D a b) i =
            if beal_cal_tree_move_mark a
            then beal_cal_current_slots k s b i
            else (\z. 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  REWRITE_TAC[beal_cal_tree_frame_slots; BEAL_CAL_TREE_MOVE_FRAME_CLAUSES;
              beal_cal_tree_move_active] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[NOT_IN_EMPTY; NSUM_0; FUN_EQ_THM; IN_SING;
    beal_cal_current_slots; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`ta0:complex->complex`; `b0:beal_band`] THEN
  MP_TAC(ISPECL
   [`k:complex ring`;
    `\ta:complex->complex.
        if i = ixinl (ixinl (beal_spectral_input_slot_ix s ta)) /\
           (ta0,b0:beal_band) = (ta,b)
        then 1 else 0`] BEAL_CAL_TREE_GAL_NSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[PAIR_EQ; beal_packet_slot_sigma; beal_packet_slot_band] THEN
  SUBGOAL_THEN
   `!ta:complex->complex.
        (if i = ixinl (ixinl (beal_spectral_input_slot_ix s ta)) /\
            ta0 = ta /\ b0:beal_band = b
         then 1 else 0) =
        (if ta = ta0
         then (if i = ixinl (ixinl (beal_spectral_input_slot_ix s ta0)) /\
                  b0 = b
               then 1 else 0)
         else 0)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[NSUM_DELTA]);;

let BEAL_CAL_TREE_MOVE_COUNT = prove
 (`!k emb s (D:num) a b.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_cal_tree_move k s D a
        ==> nsum (beal_cal_letter (beal_spectral_input_m s))
                 (\i. nsum (:(complex->complex)#beal_band)
                           (beal_cal_tree_frame_slots (beal_cal_tree_gal k)
                              (beal_cal_tree_move_frame k s D a b) i)) =
            if beal_cal_tree_move_mark a
            then extension_degree (subfield_generated k {},k) I
            else 0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_GAL_FINITE) THEN
  ASM_SIMP_TAC[BEAL_CAL_TREE_FRAME_CARD_SLOTS] THEN
  REWRITE_TAC[BEAL_CAL_TREE_MOVE_FRAME_CLAUSES; beal_cal_tree_move_active] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[NOT_IN_EMPTY; NSUM_0; IN_SING] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NSUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[BEAL_CAL_LETTER_FINITE] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NSUM_DELTA] THEN
  TRANS_TAC EQ_TRANS `nsum (beal_cal_tree_gal (k:complex ring)) (\j. 1)` THEN
  ASM_SMT_TAC[NSUM_EQ; BEAL_CAL_IN_LETTER; BEAL_CAL_IN_COORD; BEAL_CAL_X_COORD_ROWS;
    BEAL_SPECTRAL_INPUT_SLOT_IX; BEAL_CAL_TREE_GAL_DECODE; NSUM_CONST; GALOIS_EXTENSION_EQ_CARD;
      number_field]);;

(* The double sum of the active labels of the frame of a move against a      *)
(* constant                                                                  *)
let BEAL_CAL_TREE_MOVE_SUM_ACTIVE = prove
 (`!k emb s (D:num) a b c.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_cal_tree_move k s D a
        ==> sum (beal_cal_letter (beal_spectral_input_m s))
              (\i. sum (beal_cal_tree_gal k)
                     (\j. if i IN beal_cal_rebate_active
                                    (beal_cal_tree_frame_reb
                                       (beal_cal_tree_move_frame k s D a b) j)
                          then c else &0)) =
            if beal_cal_tree_move_mark a
            then c * &(extension_degree (subfield_generated k {},k) I)
            else &0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_GAL_FINITE) THEN
  ASM_SIMP_TAC[BEAL_CAL_TREE_FRAME_ACTIVE_CONST; SUM_LMUL] THEN
  ASM_SMT_TAC[REAL_OF_NUM_SUM; BEAL_CAL_LETTER_FINITE; BEAL_CAL_TREE_MOVE_COUNT]);;

let BEAL_CAL_TREE_MOVE_SUM_ROW = prove
 (`!k emb s (D:num) a b top.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_cal_tree_move k s D a
        ==> sum (beal_cal_letter (beal_spectral_input_m s))
              (\i. beal_cal_tree_frame_row k (beal_cal_tree_gal k)
                     (beal_cal_tree_move_frame k s D a b) top i) =
            &(extension_degree (subfield_generated k {},k) I) *
            (&4 * lib_rlog (&D)) *
            sum (beal_cal_letter (beal_spectral_input_m s))
                (\i. beal_cal_act_h (beal_cal_tree_move_act a) i) +
            beal_cal_act_vol_pred k (beal_spectral_input_m s)
              (beal_cal_tree_move_act a) (beal_cal_tree_move_vol a) +
            (if beal_cal_tree_move_mark a
             then &2 * beal_band_len b * (top - beal_cal_tree_move_t a) *
                  &(extension_degree (subfield_generated k {},k) I)
             else &0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  REWRITE_TAC[HAS_SIZE] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  REWRITE_TAC[beal_cal_tree_frame_row] THEN
  SIMP_TAC[SUM_ADD; BEAL_CAL_LETTER_FINITE] THEN
  REWRITE_TAC[el 6 (CONJUNCTS(SPEC_ALL BEAL_CAL_TREE_MOVE_FRAME_CLAUSES));
              el 8 (CONJUNCTS(SPEC_ALL BEAL_CAL_TREE_MOVE_FRAME_CLAUSES));
              BEAL_PACKET_SLOT_CLAUSES] THEN
  ASM_SIMP_TAC[BEAL_CAL_TREE_MOVE_SUM_ACTIVE] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `s1 = x + p ==> s1 + cc = x + p + cc`) THEN
  REWRITE_TAC[BEAL_CAL_TREE_MOVE_FRAME_CLAUSES; beal_cal_act_vol_pred] THEN
  ASM_SIMP_TAC[SUM_ADD; SUM_CONST; REAL_ADD_LDISTRIB;
               BEAL_CAL_LETTER_FINITE] THEN
  ASM_SMT_TAC[SUM_RMUL]);;

let BEAL_CAL_TREE_MOVE_SUM_SLOPE = prove
 (`!k emb s (D:num) a b.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_cal_tree_move k s D a
        ==> sum (beal_cal_letter (beal_spectral_input_m s))
              (\i. beal_cal_tree_frame_slope k (beal_cal_tree_gal k)
                     (beal_cal_tree_move_frame k s D a b) i) =
            &(extension_degree (subfield_generated k {},k) I) *
            sum (beal_cal_letter (beal_spectral_input_m s))
                (\i. beal_cal_tree_shift D i) -
            (if beal_cal_tree_move_mark a
             then &2 * beal_band_len b *
                  &(extension_degree (subfield_generated k {},k) I)
             else &0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  REWRITE_TAC[HAS_SIZE] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[beal_cal_act_vol] o
    MATCH_MP BEAL_CAL_TREE_MOVE_VOL) THEN
  REWRITE_TAC[beal_cal_tree_frame_slope] THEN
  SIMP_TAC[SUM_SUB; BEAL_CAL_LETTER_FINITE] THEN
  REWRITE_TAC[el 6 (CONJUNCTS(SPEC_ALL BEAL_CAL_TREE_MOVE_FRAME_CLAUSES));
              BEAL_PACKET_SLOT_CLAUSES] THEN
  ASM_SIMP_TAC[BEAL_CAL_TREE_MOVE_SUM_ACTIVE] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC(REAL_ARITH `s1 = x ==> s1 - cc = x - cc`) THEN
  REWRITE_TAC[BEAL_CAL_TREE_MOVE_FRAME_CLAUSES] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[BEAL_CAL_LETTER_FINITE] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `sum (complex_embeddings (k:complex ring))
      (\sg. sum (beal_cal_letter (beal_spectral_input_m s))
              (\i. beal_cal_tree_shift D i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[BEAL_CAL_TREE_SHIFT_EQ; SUM_ADD;
      BEAL_CAL_LETTER_FINITE];
    ASM_SIMP_TAC[SUM_CONST]]);;

(* ------------------------------------------------------------------------- *)
(* Size invariant for appending a move.                                      *)
(* ------------------------------------------------------------------------- *)

let beal_cal_tree_move_small = new_definition
 `beal_cal_tree_move_small (k:complex ring) (s:beal_input) (D:num)
                           (a:beal_cal_tree_move) (g:beal_rate) <=>
    (!i. i IN beal_cal_letter (beal_spectral_input_m s)
         ==> abs(beal_cal_act_h (beal_cal_tree_move_act a) i) <=
             beal_rate_r g (&1)) /\
    (!sg i. sg IN complex_embeddings k /\
            i IN beal_cal_letter (beal_spectral_input_m s)
            ==> abs(&4 * lib_rlog (&D) +
                    beal_cal_act_vol_len (beal_cal_tree_move_vol a) sg i) <=
                beal_rate_r g (&1)) /\
    abs(beal_cal_tree_move_t a) <= beal_rate_r g (&1)`;;

let BEAL_CAL_TREE_MOVE_SMALL_EVENTUALLY = prove
 (`!k emb s (D:num) a.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_tree_move k s D a
        ==> ?g0. !g. beal_rate_le g0 g
                     ==> beal_cal_tree_move_small k s D a g`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  ABBREV_TAC `L = beal_cal_letter (beal_spectral_input_m (s:beal_input))` THEN
  ABBREV_TAC
   `f1 = \i:idx. abs(beal_cal_act_h (beal_cal_tree_move_act
                       (a:beal_cal_tree_move)) i)` THEN
  ABBREV_TAC
   `f2 = \(sg:complex->complex) (i:idx).
            abs(&4 * lib_rlog (&D) +
                beal_cal_act_vol_len (beal_cal_tree_move_vol
                  (a:beal_cal_tree_move)) sg i)` THEN
  X_CHOOSE_TAC `g0:beal_rate` (SPEC
   `sum (L:idx->bool) f1 +
    sum (complex_embeddings (k:complex ring))
        (\sg. sum (L:idx->bool) (\i. (f2:(complex->complex)->idx->real) sg i)) +
    abs(beal_cal_tree_move_t (a:beal_cal_tree_move))` BEAL_RATE_BIG_R) THEN
  EXISTS_TAC `g0:beal_rate` THEN X_GEN_TAC `g:beal_rate` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:beal_rate`) THEN ASM_SIMP_TAC[] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[beal_cal_tree_move_small] THEN
  SUBGOAL_THEN
   `(!i. i IN L ==> &0 <= (f1:idx->real) i) /\
    (!sg i. &0 <= (f2:(complex->complex)->idx->real) sg i)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "f1" THEN EXPAND_TAC "f2" THEN REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= sum (L:idx->bool) f1 /\
    &0 <= sum (complex_embeddings (k:complex ring))
            (\sg. sum (L:idx->bool)
                    (\i. (f2:(complex->complex)->idx->real) sg i))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_POS_LE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`{i:idx}`; `L:idx->bool`; `f1:idx->real`]
      SUM_SUBSET_SIMPLE) THEN
    ASM_SMT_TAC[SUM_SING; BEAL_CAL_LETTER_FINITE];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`{sg:complex->complex}`; `complex_embeddings (k:complex ring)`;
      `\sg. sum (L:idx->bool)
              (\i. (f2:(complex->complex)->idx->real) sg i)`]
      SUM_SUBSET_SIMPLE) THEN
    ASM_SIMP_TAC[SING_SUBSET; SUM_SING; SUM_POS_LE] THEN
    MP_TAC(ISPECL
     [`{i:idx}`; `L:idx->bool`;
      `\i. (f2:(complex->complex)->idx->real) sg i`]
      SUM_SUBSET_SIMPLE) THEN
    ASM_SMT_TAC[SUM_SING; BEAL_CAL_LETTER_FINITE];
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The four moves.                                                           *)
(* ------------------------------------------------------------------------- *)

(* Idle move *)
let beal_cal_tree_move_idle = new_definition
 `beal_cal_tree_move_idle (k:complex ring) (D:num) =
    (beal_cal_act_idle k,
     (beal_cal_act_idle_vol (-- &2 * lib_rlog (&D))
      :((complex->complex)->idx->real)#
       ((complex->complex)->idx->idx->complex)#(idx->num)),
     F,
     &0)`;;

(* Negative (opposite) move *)
let beal_cal_tree_move_neg = new_definition
 `beal_cal_tree_move_neg (k:complex ring) (U:real) (t:real)
                         (tt:beal_cal_trans)
                         (V:((complex->complex)->idx->real)#
                            ((complex->complex)->idx->idx->complex)#
                            (idx->num)) =
    (beal_cal_act_neg k U t tt,V,F,&0)`;;

(* Pure move, including markers *)
let beal_cal_tree_move_pure = new_definition
 `beal_cal_tree_move_pure (k:complex ring) (s:beal_input) (U:real) (t:real)
                          (V:((complex->complex)->idx->real)#
                             ((complex->complex)->idx->idx->complex)#
                             (idx->num)) =
    (beal_cal_act_pure k s U t,V,T,t)`;;

(* Mixed move; uses the coarse rebate floor 0 *)
let beal_cal_tree_move_mix = new_definition
 `beal_cal_tree_move_mix (k:complex ring) (s:beal_input) (U:real) (t:real)
                         (v:complex->bool)
                         (V:((complex->complex)->idx->real)#
                            ((complex->complex)->idx->idx->complex)#
                            (idx->num)) =
    (beal_cal_act_mix k s U t v,V,T,&0)`;;

(* The components of the idle move *)
let BEAL_CAL_TREE_MOVE_IDLE_CLAUSES = prove
 (`!k (D:num).
        beal_cal_tree_move_act (beal_cal_tree_move_idle k D) =
        beal_cal_act_idle k /\
        beal_cal_tree_move_vol (beal_cal_tree_move_idle k D) =
        beal_cal_act_idle_vol (-- &2 * lib_rlog (&D)) /\
        (beal_cal_tree_move_mark (beal_cal_tree_move_idle k D) <=> F) /\
        beal_cal_tree_move_t (beal_cal_tree_move_idle k D) = &0`,
  REWRITE_TAC[beal_cal_tree_move_idle; BEAL_CAL_TREE_MOVE_CLAUSES]);;

(* The components of the negative move *)
let BEAL_CAL_TREE_MOVE_NEG_CLAUSES = prove
 (`!k U t tt V.
        beal_cal_tree_move_act (beal_cal_tree_move_neg k U t tt V) =
        beal_cal_act_neg k U t tt /\
        beal_cal_tree_move_vol (beal_cal_tree_move_neg k U t tt V) = V /\
        (beal_cal_tree_move_mark (beal_cal_tree_move_neg k U t tt V) <=> F) /\
        beal_cal_tree_move_t (beal_cal_tree_move_neg k U t tt V) = &0`,
  REWRITE_TAC[beal_cal_tree_move_neg; BEAL_CAL_TREE_MOVE_CLAUSES]);;

(* The components of the pure move *)
let BEAL_CAL_TREE_MOVE_PURE_CLAUSES = prove
 (`!k s U t V.
        beal_cal_tree_move_act (beal_cal_tree_move_pure k s U t V) =
        beal_cal_act_pure k s U t /\
        beal_cal_tree_move_vol (beal_cal_tree_move_pure k s U t V) = V /\
        (beal_cal_tree_move_mark (beal_cal_tree_move_pure k s U t V) <=> T) /\
        beal_cal_tree_move_t (beal_cal_tree_move_pure k s U t V) = t`,
  REWRITE_TAC[beal_cal_tree_move_pure; BEAL_CAL_TREE_MOVE_CLAUSES]);;

(* The components of the mixed move *)
let BEAL_CAL_TREE_MOVE_MIX_CLAUSES = prove
 (`!k s U t v V.
        beal_cal_tree_move_act (beal_cal_tree_move_mix k s U t v V) =
        beal_cal_act_mix k s U t v /\
        beal_cal_tree_move_vol (beal_cal_tree_move_mix k s U t v V) = V /\
        (beal_cal_tree_move_mark (beal_cal_tree_move_mix k s U t v V) <=> T) /\
        beal_cal_tree_move_t (beal_cal_tree_move_mix k s U t v V) = &0`,
  REWRITE_TAC[beal_cal_tree_move_mix; BEAL_CAL_TREE_MOVE_CLAUSES]);;

(* The idle move is a move *)
let BEAL_CAL_TREE_MOVE_IDLE = prove
 (`!k s (D:num).
        number_field k
        ==> beal_cal_tree_move k s D (beal_cal_tree_move_idle k D)`,
  ASM_SMT_TAC[beal_cal_tree_move; BEAL_CAL_TREE_MOVE_IDLE_CLAUSES; BEAL_CAL_ACT_IDLE;
    BEAL_CAL_ACT_IDLE_VOL; BEAL_CAL_ACT_IDLE_UNIT]);;

(* The negative move is a move *)
let BEAL_CAL_TREE_MOVE_NEG = prove
 (`!k s (D:num) U t tt V.
        beal_cal_trans k s tt /\
        beal_cal_act_vol k (beal_spectral_input_m s)
          (beal_cal_act_neg k U t tt) (-- &2 * lib_rlog (&D)) V
        ==> beal_cal_tree_move k s D (beal_cal_tree_move_neg k U t tt V)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[beal_cal_tree_move; BEAL_CAL_TREE_MOVE_NEG_CLAUSES] THEN
  ASM_MESON_TAC[BEAL_CAL_ACT_NEG; BEAL_CAL_ACT_NEG_UNIT]);;

(* A ring sum over a sum of index sets splits into the two blocks *)
let BEAL_CAL_TREE_MOVE_RING_SUM_IXSUM = prove
 (`!(r:R ring) X Y (f:idx->R).
        FINITE X /\ FINITE Y
        ==> ring_sum r (ixsum X Y) f =
            ring_add r (ring_sum r X (\x. f (ixinl x)))
                       (ring_sum r Y (\y. f (ixinr y)))`,
  MATCH_ACCEPT_TAC BEAL_CAL_RING_SUM_IXSUM);;

(* The X rows of the inverse of a block matrix (M, 0; 0, 1) vanish on the Z  *)
(* letters                                                                   *)
let BEAL_CAL_TREE_MOVE_INV_BLOCK = prove
 (`!(r:R ring) X (M:idx->idx->R) i c.
        FINITE X /\
        (!a b. a IN X /\ b IN X ==> M a b IN ring_carrier r) /\
        ring_unit r
          (ring_det r (ixsum X X)
             (beal_cal_mat_from_blocks M
                (\(i:idx) (j:idx). ring_0 r) (\(i:idx) (j:idx). ring_0 r)
                (\(i:idx) (j:idx). if i = j then ring_1 r else ring_0 r))) /\
        i IN X /\ c IN X
        ==> rmatrix_inv r (ixsum X X)
              (beal_cal_mat_from_blocks M
                 (\(i:idx) (j:idx). ring_0 r) (\(i:idx) (j:idx). ring_0 r)
                 (\(i:idx) (j:idx). if i = j then ring_1 r else ring_0 r))
              (ixinl i) (ixinr c) = ring_0 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`; `ixsum (X:idx->bool) X`;
    `beal_cal_mat_from_blocks (M:idx->idx->R)
       (\(i:idx) (j:idx). ring_0 r) (\(i:idx) (j:idx). ring_0 r)
       (\(i:idx) (j:idx). if i = j then ring_1 r else ring_0 r)`]
    BEAL_CAL_TREE_FRAME_MAT_INV) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IN_IXSUM; BEAL_CAL_MAT_FROM_BLOCKS; RING_0; RING_1];
    ALL_TAC] THEN
  ABBREV_TAC
   `N = rmatrix_inv (r:R ring) (ixsum X X)
          (beal_cal_mat_from_blocks (M:idx->idx->R)
             (\(i:idx) (j:idx). ring_0 r) (\(i:idx) (j:idx). ring_0 r)
             (\(i:idx) (j:idx). if i = j then ring_1 r else ring_0 r))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPECL [`ixinl (i:idx)`; `ixinr (c:idx)`] o CONJUNCT1)) THEN
  ASM_SIMP_TAC[TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXSUM_INJ; BEAL_CAL_TREE_MOVE_RING_SUM_IXSUM;
    BEAL_CAL_MAT_FROM_BLOCKS] THEN
  SUBGOAL_THEN
   `ring_sum (r:R ring) X
      (\x. ring_mul r ((N:idx->idx->R) (ixinl i) (ixinl x)) (ring_0 r)) =
    ring_0 r /\
    ring_sum r X
      (\y. ring_mul r (N (ixinl i) (ixinr y))
             (if y = c then ring_1 r else ring_0 r)) =
    N (ixinl i) (ixinr c)`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS `ring_sum (r:R ring) X (\x:idx. ring_0 r)` THEN
      ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RZERO; TR_BASIC_IXINL_IN_IXSUM; RING_SUM_0];
      TRANS_TAC EQ_TRANS
       `ring_sum (r:R ring) X
          (\y:idx. if y = c then (N:idx->idx->R) (ixinl i) (ixinr c)
                   else ring_0 r)` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RID; RING_MUL_RZERO; TR_BASIC_IXINL_IN_IXSUM];
        ASM_SIMP_TAC[RING_SUM_DELTA; TR_BASIC_IXINL_IN_IXSUM]]];
    ASM_SIMP_TAC[RING_ADD_LZERO; TR_BASIC_IXINL_IN_IXSUM]]);;

(* The pure move is a move (the X rows of the inverse of the pure matrix do  *)
(* not meet the Z letters)                                                   *)
let BEAL_CAL_TREE_MOVE_PURE = prove
 (`!k emb s (D:num) U t V.
        beal_spectral_field k /\ beal_spectral_input k emb s /\ t <= U /\
        beal_cal_act_vol k (beal_spectral_input_m s)
          (beal_cal_act_pure k s U t) (-- &2 * lib_rlog (&D)) V
        ==> beal_cal_tree_move k s D (beal_cal_tree_move_pure k s U t V)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_cal_tree_move; BEAL_CAL_TREE_MOVE_PURE_CLAUSES] THEN
  MP_TAC(SPEC_ALL BEAL_CAL_ACT_PURE_UNIT) THEN
  MP_TAC(SPEC_ALL BEAL_CAL_ACT_PURE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[BEAL_CAL_ACT_PURE_CLAUSES; beal_cal_letter] THEN
  X_GEN_TAC `i:idx` THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN X_GEN_TAC `j:idx` THEN
  DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `c:idx` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[TR_BASIC_IXCASE] THENL
   [DISCH_THEN(K ALL_TAC) THEN
    UNDISCH_TAC `c IN beal_cal_coord (beal_spectral_input_m s)` THEN
    REWRITE_TAC[beal_cal_coord; beal_cal_pure_h; TR_BASIC_IN_IXSUM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[TR_BASIC_IXCASE; REAL_LE_REFL];
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    MATCH_MP_TAC BEAL_CAL_TREE_MOVE_INV_BLOCK THEN
    ASM_SMT_TAC[BEAL_CAL_COORD_FINITE; BEAL_CAL_CIPHER; BEAL_CAL_ACT_PURE_CLAUSES;
      beal_cal_letter]]);;

(* The mixed move is a move *)
let BEAL_CAL_TREE_MOVE_MIX = prove
 (`!k emb s (D:num) U t v V.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        v IN tr_arith_fin_place k /\
        &0 <= t - beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 /\
        t + beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 <= U /\
        beal_cal_act_vol k (beal_spectral_input_m s)
          (beal_cal_act_mix k s U t v) (-- &2 * lib_rlog (&D)) V
        ==> beal_cal_tree_move k s D (beal_cal_tree_move_mix k s U t v V)`,
  ASM_SMT_TAC[beal_cal_tree_move; BEAL_CAL_TREE_MOVE_MIX_CLAUSES; BEAL_CAL_ACT_MIX;
    BEAL_CAL_ACT_MIX_UNIT; BEAL_CAL_ACT_MIX_H_MEM]);;

type_invention_error := false;;
