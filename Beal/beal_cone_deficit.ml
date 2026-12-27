(* ========================================================================= *)
(* The deficit.                                                              *)
(* For full taps with backs, restricting the assignments to a subset drops   *)
(* the ordinary price by at least the width times the loss of log size; with *)
(* the backs at scale r this gives the coefficient r, and by comparison with *)
(* the standard body (the tap of the assignment at the origin) the same      *)
(* holds for every separated body up to a constant; on powers: the loss of   *)
(* log size of a batch translates to a loss of price with coefficient r, up  *)
(* to an error n * K uniform in r.                                           *)
(*                                                                           *)
(* The file has no definition. No statement of this file uses a law of the   *)
(* costs (the theorems BEAL_CONE_COSTS_... of Beal/beal_cone.ml): from       *)
(* Beal/beal_cone_costs.ml, which stands below that file, it takes           *)
(* BEAL_CONE_BODY_FRAME_LE_STAGE only.                                       *)
(*                                                                           *)
(* Encoding (that of Beal/beal_cone_back.ml and                              *)
(* Beal/beal_cone_projection.ml).                                            *)
(* - Rows R of X are given by beal_cone_rows R /\                            *)
(*   beal_cone_rows_carrier R = X; the sum over the rows is over             *)
(*   beal_cone_rows_index R; the size of the alphabet of the row i is        *)
(*   CARD (beal_cone_rows_alpha R i); the logarithm is lib_rlog; the width   *)
(*   is tr_tensor_flat_width.                                                *)
(* - An injective map e from Y to X is e:idx->idx with                       *)
(*   !y. y IN Y ==> e y IN X, injective on Y; the identity is \x:idx. x; the *)
(*   plane origin is vec 0.                                                  *)
(* - In BEAL_CONE_PROOF_DEFICIT the set s of the batch is a nonempty subset  *)
(*   of the power of X: s SUBSET ixpow X n /\ ~(s = {}); its size is CARD s; *)
(*   the batch is beal_cone_body_batch L X (..) n s.                         *)
(* The proofs: BEAL_CONE_PROOF_LOG_ROWS is the cardinality of a finite       *)
(* product (TR_BASIC_CARD_IXPI through the bijection of the rows) and the    *)
(* logarithm of a product of positive naturals;                              *)
(* BEAL_CONE_PROOF_DEFICIT_FULL is BEAL_CONE_PROOF_PRICE_ADD_SUM_BODY over   *)
(* the index set of the rows, with BEAL_CONE_PROOF_ORD_TAPS_LE for the       *)
(* alphabet beal_cone_rows_alpha R i and the coordinates                     *)
(* beal_cone_proof_coord R i o e, against the exact value                    *)
(* BEAL_CONE_PROOF_ORD_BACKED_TAPS; BEAL_CONE_PROOF_DEFICIT_STD is the case  *)
(* S = {vec 0, beal_cone_up (--r)} with BEAL_CONE_PROOF_HOLDS_COMMON and     *)
(* TR_TENSOR_FLAT_CAP_WIDTH_PAIR; BEAL_CONE_PROOF_DEFICIT_FRAME uses the     *)
(* definition of beal_cone_body_frame_le in the context (backs pulled back   *)
(* along e) and BEAL_CONE_BODY_FRAME_LE_STAGE; BEAL_CONE_PROOF_DEFICIT is    *)
(* BEAL_CONE_PROOF_DEFICIT_FRAME on the words presentation                   *)
(* (BEAL_CONE_PROOF_FRAME_POWER, _POWER_TAP, _POWER_BACKED, _ORD_POWER,      *)
(* _BATCH_POWER, TR_BASIC_CARD_IXPOW) with the constants of                  *)
(* BEAL_CONE_PROOF_EXISTS_FRAME.                                             *)
(* Inputs: Beal/beal_cone_projection.ml (power, words and their lemmas;      *)
(* through it Beal/beal_cone_limit.ml, Beal/beal_cone_back.ml,               *)
(* Beal/beal_cone_mix.ml, Beal/beal_cone_frame.ml,                           *)
(* Beal/beal_cone_ordinary.ml); Beal/beal_cone_costs.ml                      *)
(* (BEAL_CONE_BODY_FRAME_LE_STAGE); Tensor/tr_tensor_flat_geometry.ml        *)
(* through Beal/beal_prelude.ml.                                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_projection.ml";;
needs "Beal/beal_cone_costs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_CONE_PROOF_LOG_ROWS = prove
 (`!X R. FINITE X /\ ~(X = {}) /\
         beal_cone_rows R /\ beal_cone_rows_carrier R = X
         ==> lib_rlog(&(CARD X)) =
             sum (beal_cone_rows_index R)
                 (\i. lib_rlog(&(CARD(beal_cone_rows_alpha R i))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_cone_rows]) THEN
  SUBGOAL_THEN
   `CARD (X:idx->bool) =
    nproduct (beal_cone_rows_index R)
             (\i. CARD (beal_cone_rows_alpha R i))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`beal_cone_rows_index R`; `beal_cone_rows_alpha R`]
      TR_BASIC_CARD_IXPI) THEN
    ASM_SIMP_TAC[BEAL_CONE_ROWS_ALPHA_FINITE] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [BIJ]) THEN
    ASM_SIMP_TAC[INJ; SURJ] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ixpi (beal_cone_rows_index R) (beal_cone_rows_alpha R) =
      IMAGE (beal_cone_rows_equiv R) X`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[CARD_IMAGE_INJ];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_OF_NUM_NPRODUCT; PRODUCT_POS_LT; LIB_RLOG_POS; LOG_PRODUCT;
    SUM_EQ; BEAL_CONE_ROWS_ALPHA_FINITE; BEAL_CONE_ROWS_ALPHA_NONEMPTY;
      CARD_EQ_0]);;

(* For full taps, restricting assignments drops a known amount of price.     *)
(* This guaranteed drop persists when adding backs, since for each row the   *)
(* tap upper bound (on the cost of adding the back copies) is sharp with the *)
(* unrestricted assignments                                                  *)
let BEAL_CONE_PROOF_DEFICIT_FULL = prove
 (`!(L:beal_pm) X Y R S r e.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        FINITE Y /\ ~(Y = {}) /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        FINITE S /\ ~(S = {}) /\
        (!y. y IN Y ==> e y IN X) /\
        (!y y'. y IN Y /\ y' IN Y /\ e y = e y' ==> y = y')
        ==> tr_tensor_flat_width S *
            (lib_rlog(&(CARD X)) - lib_rlog(&(CARD Y))) <=
            beal_cone_body_ord L X
              (beal_cone_body_backed L X
                 (beal_cone_body_taps L X S (\x:idx. x)) R r) -
            beal_cone_body_ord L Y
              (beal_cone_body_comap L X Y
                 (beal_cone_body_backed L X
                    (beal_cone_body_taps L X S (\x:idx. x)) R r) e)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_cone_rows]) THEN
  ASM_SIMP_TAC[BEAL_CONE_PROOF_ORD_BACKED_TAPS; beal_cone_body_backed;
    BEAL_CONE_PROOF_BACK_SUM; BEAL_CONE_BODY_COMAP_ADD; BEAL_CONE_BODY_TAPS;
    BEAL_CONE_BODY_SUM; BEAL_CONE_BODY_COMAP_SUM; BEAL_CONE_BODY_COMAP_TAPS;
    BEAL_CONE_PROOF_TAIL_FINITE] THEN
  SUBGOAL_THEN
   `beal_cone_body_taps (L:beal_pm) Y S (\z:idx. (e:idx->idx) z) =
    beal_cone_body_taps L Y S (\x:idx. x)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_PROOF_TAPS_CONGR THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `Y:idx->bool`; `beal_cone_body_ord (L:beal_pm) Y`;
    `beal_cone_body_taps (L:beal_pm) Y S (\x:idx. x)`;
    `beal_cone_rows_index R`;
    `\j:idx. beal_cone_body_taps (L:beal_pm) Y
               (beal_cone_proof_tail (beal_cone_rows_tag R j) r)
               (\y:idx. beal_cone_proof_coord R j ((e:idx->idx) y))`;
    `\i:idx. (tr_tensor_flat_width
               (S UNION beal_cone_proof_tail (beal_cone_rows_tag R i) r) -
              tr_tensor_flat_width S) *
             lib_rlog(&(CARD(beal_cone_rows_alpha R i)))`]
   BEAL_CONE_PROOF_PRICE_ADD_SUM_BODY) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_TAPS; BEAL_CONE_PROOF_TAIL_FINITE] THEN
  ANTS_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC BEAL_CONE_PROOF_ORD_TAPS_LE THEN
    ASM_SIMP_TAC[BEAL_CONE_PROOF_TAIL_FINITE; BEAL_CONE_BODY_ADD;
                 BEAL_CONE_BODY_TAPS; BEAL_CONE_BODY_SEP_ADD_RIGHT;
                 BEAL_CONE_BODY_SEP_TAPS] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_CONE_ROWS_ALPHA_FINITE THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[BEAL_CONE_PROOF_COORD_IN];
      MATCH_MP_TAC BEAL_CONE_PROOF_HOLDS_RIGHT THEN
      ASM_SIMP_TAC[BEAL_CONE_BODY_TAPS] THEN
      MATCH_MP_TAC BEAL_CONE_PROOF_HOLDS_MONO THEN
      EXISTS_TAC `beal_cone_body_taps (L:beal_pm) Y S (\x:idx. x)` THEN
      ASM_SMT_TAC[BEAL_CONE_BODY_TAPS; BEAL_CONE_PROOF_HOLDS_TAPS;
        BEAL_CONE_BODY_TAPS_MONO]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CONE_PROOF_ORD_TAPS; BEAL_CONE_PROOF_LOG_ROWS;
    REAL_SUB_RDISTRIB; SUM_SUB; SUM_LMUL] THEN
  ASM_SMT_TAC[]);;

let BEAL_CONE_PROOF_DEFICIT_STD = prove
 (`!(L:beal_pm) X Y R r e.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        FINITE Y /\ ~(Y = {}) /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\ &0 <= r /\
        (!y. y IN Y ==> e y IN X) /\
        (!y y'. y IN Y /\ y' IN Y /\ e y = e y' ==> y = y')
        ==> r * (lib_rlog(&(CARD X)) - lib_rlog(&(CARD Y))) <=
            beal_cone_body_ord L X
              (beal_cone_body_backed L X
                 (beal_cone_body_tap L X (vec 0) (\x:idx. x)) R r) -
            beal_cone_body_ord L Y
              (beal_cone_body_comap L X Y
                 (beal_cone_body_backed L X
                    (beal_cone_body_tap L X (vec 0) (\x:idx. x)) R r) e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST [`{vec 0:real^2, beal_cone_up (--r)}`,`S:real^2->bool`]
    (SPEC_ALL BEAL_CONE_PROOF_DEFICIT_FULL)) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY;
                  TR_TENSOR_FLAT_CAP_WIDTH_PAIR] THEN
  SUBGOAL_THEN `dist(vec 0:real^2,beal_cone_up (--r)) = r` SUBST1_TAC THENL
   [REWRITE_TAC[DIST_0; beal_cone_up; vector_norm; DOT_2; VECTOR_2;
      REAL_ARITH `&0 * &0 + --r * --r = r pow 2`; POW_2_SQRT_ABS] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_CONE_PROOF_TAPS_INSERT; FINITE_SING;
    BEAL_CONE_BODY_TAPS_SINGLETON; beal_cone_body_backed; BEAL_CONE_BODY_TAP;
    BEAL_CONE_BODY_VIEW; BEAL_CONE_ROWS_BACKS; BEAL_CONE_PROOF_HOLDS_COMMON;
    BEAL_CONE_PROOF_HOLDS_EQ; BEAL_CONE_BODY_ADD_ASSOC;
      BEAL_CONE_BODY_ADD_SYM]);;

(* Conversion to and from the standard body *)
let BEAL_CONE_PROOF_DEFICIT_FRAME = prove
 (`!(L:beal_pm) X Y R b u v r e.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        FINITE Y /\ ~(Y = {}) /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        beal_cone_body L X b /\
        beal_cone_body_frame_le L X b
          (beal_cone_body_tap L X (vec 0) (\x:idx. x)) u /\
        beal_cone_body_frame_le L X
          (beal_cone_body_tap L X (vec 0) (\x:idx. x)) b v /\
        &0 <= r /\
        (!y. y IN Y ==> e y IN X) /\
        (!y y'. y IN Y /\ y' IN Y /\ e y = e y' ==> y = y')
        ==> r * (lib_rlog(&(CARD X)) - lib_rlog(&(CARD Y))) <=
            beal_cone_body_ord L X (beal_cone_body_backed L X b R r) -
            beal_cone_body_ord L Y
              (beal_cone_body_comap L X Y
                 (beal_cone_body_backed L X b R r) e) +
            (u + v)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `t0 = beal_cone_body_tap (L:beal_pm) X (vec 0) (\x:idx. x)` THEN
  ABBREV_TAC
   `V = beal_cone_body_view (L:beal_pm) X (beal_cone_rows_backs R r)` THEN
  MP_TAC(SPEC_ALL BEAL_CONE_PROOF_DEFICIT_STD) THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`; `t0:beal_body`; `b:beal_body`; `v:real`;
    `R:beal_rows`; `r:real`] BEAL_CONE_BODY_FRAME_LE_STAGE) THEN
  ASM_SMT_TAC[beal_cone_body_frame_le; BEAL_CONE_BODY_COMAP;
    BEAL_CONE_BODY_SEP_COMAP; beal_cone_body_backed; BEAL_CONE_BODY_COMAP_ADD;
    BEAL_CONE_BODY_ADD_SYM; BEAL_CONE_BODY_TAP; BEAL_CONE_BODY_VIEW;
      BEAL_CONE_ROWS_BACKS; BEAL_CONE_BODY_SEP_VIEW;
      BEAL_CONE_ROWS_BACKS_SEPARATES]);;

(* Log-size loss on power batches translates to price loss with coefficient  *)
(* r, up to an O(n) error uniform in r                                       *)
let BEAL_CONE_PROOF_DEFICIT = prove
 (`!(L:beal_pm) X b R.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        beal_cone_body_sep L X b
        ==> ?K. !r n s.
                &0 <= r /\ s SUBSET ixpow X n /\ ~(s = {})
                ==> r * (&n * lib_rlog(&(CARD X)) - lib_rlog(&(CARD s))) <=
                    &n * beal_cone_body_ord L X
                           (beal_cone_body_backed L X b R r) -
                    beal_cone_body_ord L s
                      (beal_cone_body_batch L X
                         (beal_cone_body_backed L X b R r) n s) +
                    &n * K`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `t0 = beal_cone_body_tap (L:beal_pm) X (vec 0) (\x:idx. x)` THEN
  SUBGOAL_THEN `beal_cone_body (L:beal_pm) X t0 /\ beal_cone_body_sep L X t0`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t0" THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_TAP; BEAL_CONE_BODY_SEP_TAP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`; `t0:beal_body`; `b:beal_body`]
    BEAL_CONE_PROOF_EXISTS_FRAME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `u:real`) THEN
  MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`; `b:beal_body`; `t0:beal_body`]
    BEAL_CONE_PROOF_EXISTS_FRAME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `v:real`) THEN
  EXISTS_TAC `u + v:real` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `ixpow X n`; `s:idx->bool`; `beal_cone_proof_words R n`;
    `beal_cone_proof_power (L:beal_pm) X b n`; `&n * u`; `&n * v`; `r:real`;
    `\x:idx. x`] BEAL_CONE_PROOF_DEFICIT_FRAME) THEN
  ASM_SMT_TAC[BEAL_CONE_PROOF_POWER; BEAL_CONE_PROOF_FRAME_POWER;
    BEAL_CONE_PROOF_POWER_TAP; TR_BASIC_CARD_IXPOW; REAL_OF_NUM_POW;
    LIB_RLOG_POW; BEAL_CONE_PROOF_POWER_BACKED; BEAL_CONE_PROOF_ORD_POWER;
    BEAL_CONE_BODY_BACKED; BEAL_CONE_BODY_SEP_BACKED;
    BEAL_CONE_PROOF_BATCH_POWER; TR_BASIC_FINITE_IXPOW; FINITE_SUBSET;
      BEAL_CONE_PROOF_WORDS]);;

type_invention_error := false;;
