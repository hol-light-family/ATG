(* ========================================================================= *)
(* Powers of a body on words, projection of a power to a set of words. With  *)
(* a tap of the whole assignment a body can be restricted to any subset of   *)
(* the assignments without raising the ordinary price                        *)
(* (BEAL_CONE_PROOF_ORD_INJECTION); hence the batch of a backed body costs   *)
(* at most n times the body (BEAL_CONE_PROOF_ORD_BATCH_LE). Conversely, when *)
(* the words of each length are coloured with boundedly many colours, some   *)
(* monochromatic batch keeps the full price up to eps per letter             *)
(* (BEAL_CONE_PROOF_MONOCHROMATIC).                                          *)
(*                                                                           *)
(*   beal_cone_proof_power L X b n     the n-th power of b (a body on        *)
(*                                     ixpow X n)                            *)
(*   beal_cone_proof_word f n          the word of the values of f on the    *)
(*                                     letters (a function idx->num->B)      *)
(*   beal_cone_proof_words R n         the presentation of the words (rows   *)
(*                                     on ixpow X n)                         *)
(*   BEAL_CONE_PROOF_POWER_ADD, _BATCH_POWER, _FRAME_POWER, _HOLDS_POWER,    *)
(*   _POWER_TAPS, _POWER_TAP, _POWER_BACKED, _ORD_POWER                      *)
(*                                     the rules for powers                  *)
(*   BEAL_CONE_PROOF_HOLDS_COMMON, _FULL_GEN, _FULL_TOTAL                    *)
(*                                     the tap of the whole assignment       *)
(*   BEAL_CONE_PROOF_PARTITION         some colour class keeps the price up  *)
(*                                     to a term in the number of colours    *)
(* BEAL_CONE_PROOF_ORD_BATCH_LE is stated in exactly the form of the law     *)
(* BEAL_CONE_COSTS_ORD_BATCH_LE of Beal/beal_cone.ml (same variables, same   *)
(* hypotheses in the same order, same conclusion), and the law is proved     *)
(* there by MATCH_ACCEPT_TAC. This file does not need Beal/beal_cone.ml and  *)
(* uses no cost law.                                                         *)
(*                                                                           *)
(* Encoding (that of Beal/beal_cone_price.ml for words and batches).         *)
(* - Words are the codes ixpow X n = ixpi {i | i < n} (\i. X)                *)
(*   (Tensor/tr_basic.ml) with letters ixapp {i | i < n} w i, as in          *)
(*   beal_cone_body_batch; a set s of words is s SUBSET ixpow X n, and its   *)
(*   inclusion into the words is \x:idx. x. The power is the batch on all    *)
(*   words: beal_cone_proof_power L X b n =                                  *)
(*   beal_cone_body_batch L X b n (ixpow X n) (BEAL_CONE_PROOF_POWER_BATCH). *)
(* - beal_cone_proof_word f n. The tapped function is f:idx->B for any type  *)
(*   B, so the word of the values cannot be a code: it is the HOL function   *)
(*   i |-> f (letter i of x), normalized outside i < n:                      *)
(*   beal_cone_proof_word f n x =                                            *)
(*     RESTRICTION {i | i < n} (\i. f (ixapp {i | i < n} x i)).              *)
(*   Two words of values are equal iff their letters are                     *)
(*   (BEAL_CONE_PROOF_WORD_EQ), which is all that a tap, a typing or the     *)
(*   size of an image sees.                                                  *)
(* - beal_cone_proof_words R n. The product of rows beal_cone_rows_pi K R    *)
(*   needs a set of idx as index set (K:idx->bool): the positions i < n are  *)
(*   coded as ixnums n and                                                   *)
(*   beal_cone_proof_words R n = beal_cone_rows_pi (ixnums n) (\k. R).       *)
(*   Its carrier ixpi (ixnums n) (\k. X) is the set ixpow X n                *)
(*   (BEAL_CONE_PROOF_IXPI_IXNUMS: both are the codes of the lists of length *)
(*   n over X), but the coordinate ixapp (ixnums n) x (Ixn i) need not be    *)
(*   the letter ixapp {i | i < n} x i: the two index sets are enumerated     *)
(*   independently. The reindexing lemma, stated once, here:                 *)
(*     BEAL_CONE_PROOF_IXAPP_IXNUMS   there is a bijection p from            *)
(*        {i | i < n} onto ixnums n with                                     *)
(*        ixapp (ixnums n) x (p i) = ixapp {i | i < n} x i on all words;     *)
(*     BEAL_CONE_PROOF_POWER_IXNUMS   hence the sum over k in ixnums n of    *)
(*        the pullbacks of b along the coordinates ixapp (ixnums n) x k is   *)
(*        the power of b (the sum over i < n along the letters).             *)
(*   With it every statement about products over K:idx->bool                 *)
(*   (BEAL_CONE_PROOF_ORD_PI, _BACKED_PI, _COST_PI, BEAL_CONE_ROWS_ENV_PI)   *)
(*   applies to powers at K = ixnums n; BEAL_CONE_PROOF_POWER_BACKED is      *)
(*   proved here in this way.                                                *)
(* - BEAL_CONE_PROOF_PARTITION, _MONOCHROMATIC: the colours are a finite set *)
(*   J of any type C; a colouring is c:idx->C with c x IN J on X             *)
(*   (_MONOCHROMATIC: c:num->idx->C with c n w IN J on ixpow X n), and the   *)
(*   colour j of the conclusion is in J; the support of the layout of t is   *)
(*   tr_tensor_layout_supp (beal_cone_fam_lay t).                            *)
(* - The logarithm is lib_rlog; the width is tr_tensor_flat_width; e is      *)
(*   injective on the carrier Y. In BEAL_CONE_PROOF_FULL_GEN, _FULL_TOTAL    *)
(*   the generator of the tap is                                             *)
(*   beal_cone_fam_basis (ring) (tr_tensor_layout_atom a X) (\x. x); in      *)
(*   _FULL_TOTAL the typing of t (beal_cone_fam) and the memberships x IN X, *)
(*   j in the format are explicit.                                           *)
(* - BEAL_CONE_PROOF_POWER_ADD, _BATCH_POWER, _FRAME_POWER and _HOLDS_POWER  *)
(*   have no finiteness of X, and _BATCH_POWER has no FINITE s.              *)
(* Typing and auxiliary theorems: BEAL_CONE_PROOF_POWER (the power is a      *)
(* body), _POWER_BATCH (the power as a batch); _WORD, _WORD_EQ (letters and  *)
(* equality of words of values); _WORDS (the words presentation is rows on   *)
(* ixpow X n); _IXPI_IXNUMS, _IXAPP_IXNUMS, _POWER_IXNUMS (the reindexing    *)
(* lemma) and the three facts on lists and codes that prove it,              *)
(* BEAL_CONE_PROOF_MAP_ASSOC_ZIP, _PAIRWISE_LIST_OF_SET, _IXPI_CONST_LISTS   *)
(* (a power ixpi J (\i. X) over any finite index set J is the set of the     *)
(* codes of the lists of length CARD J over X); _WORDS_TYPED (a typed        *)
(* function gives a typed word function for the words presentation, by       *)
(* BEAL_CONE_ROWS_ENV_PI).                                                   *)
(* On the proofs.                                                            *)
(* - BEAL_CONE_PROOF_ORD_INJECTION: b = tap + b (BEAL_CONE_PROOF_HOLDS_EQ),  *)
(*   the pullback of the tap of the assignment along the injection e is the  *)
(*   tap of the assignment (BEAL_CONE_BODY_TAP_CONGR),                       *)
(*   BEAL_CONE_PROOF_VAL_ORD for the two generators (that of                 *)
(*   BEAL_CONE_PROOF_FULL_GEN, tmul the chosen generator of b; this is the   *)
(*   lemma BEAL_CONE_PROJECTION_FULL_VAL), and                               *)
(*   RH_FLEX_PRICE_VAL_LE_OF_PULL (Tensor/rh_price_basic.ml) along           *)
(*   p |-> ixpair (e (ixfst p)) (ixsnd p) with BEAL_CONE_PROOF_FULL_TOTAL.   *)
(* - BEAL_CONE_PROOF_PARTITION: RH_PRICE_EXISTS_TERM_REAL                    *)
(*   (Tensor/rh_price_sum.ml) for the totals over the colour classes of c in *)
(*   X, whose sum over J is the total (RING_SUM_IMAGE_GEN and                *)
(*   RING_SUM_SUPERSET: BEAL_CONE_PROJECTION_SUM_FIBRES),                    *)
(*   BEAL_CONE_PROOF_TOTAL_NE_ZERO, BEAL_CONE_PROOF_ORD_EQ twice.            *)
(* - BEAL_CONE_PROOF_MONOCHROMATIC uses TR_TENSOR_LAYOUT_SUPP_PI for the     *)
(*   support of a power layout and the archimedean property.                 *)
(* Inputs: Beal/beal_cone_limit.ml (BEAL_CONE_PROOF_BACKED_PI; through it    *)
(* Beal/beal_cone_frame.ml: BEAL_CONE_PROOF_FRAME_SUM,                       *)
(* Beal/beal_cone_ordinary.ml: BEAL_CONE_PROOF_ORD_PI, _VAL_ORD, _ORD_EQ,    *)
(* _TOTAL_NE_ZERO, Beal/beal_cone_hold.ml, Beal/beal_cone_batch.ml:          *)
(* BEAL_CONE_BODY_GEN_SUM, Beal/beal_cone_separation.ml:                     *)
(* BEAL_CONE_BODY_SEP_PI, Beal/beal_cone_price.ml: beal_cone_body_batch);    *)
(* Tensor/rh_price_sum.ml, Tensor/rh_price_basic.ml, Tensor/tr_basic.ml      *)
(* through Beal/beal_prelude.ml.                                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_limit.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Powers of a body (X any set).                                             *)
(* ------------------------------------------------------------------------- *)

(* The power: a body on words *)
let beal_cone_proof_power = new_definition
 `beal_cone_proof_power (L:beal_pm) (X:idx->bool) (b:beal_body) (n:num) =
    beal_cone_body_sum L (ixpow X n) {i:num | i < n}
      (\i. beal_cone_body_comap L X (ixpow X n) b
             (\x. ixapp {i:num | i < n} x i))`;;

(* The power is the batch on all words (the two definitions unfolded)        *)
let BEAL_CONE_PROOF_POWER_BATCH = prove
 (`!(L:beal_pm) X b n.
        beal_cone_proof_power L X b n =
        beal_cone_body_batch L X b n (ixpow X n)`,
  REWRITE_TAC[beal_cone_proof_power; beal_cone_body_batch]);;

(* The power is a body on the words                                          *)
let BEAL_CONE_PROOF_POWER = prove
 (`!(L:beal_pm) X b n.
        beal_cone_price_model L /\ beal_cone_body L X b
        ==> beal_cone_body L (ixpow X n) (beal_cone_proof_power L X b n)`,
  ASM_SMT_TAC[BEAL_CONE_PROOF_POWER_BATCH; BEAL_CONE_BODY_BATCH]);;

let BEAL_CONE_PROOF_POWER_ADD = prove
 (`!(L:beal_pm) X b c n.
        beal_cone_price_model L /\ beal_cone_body L X b /\ beal_cone_body L X c
        ==> beal_cone_proof_power L X (beal_cone_body_add L X b c) n =
            beal_cone_body_add L (ixpow X n)
              (beal_cone_proof_power L X b n) (beal_cone_proof_power L X c n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cone_proof_power; beal_cone_body_sum] THEN
  FIRST_ASSUM(MP_TAC o SPEC `ixpow X n` o MATCH_MP BEAL_CONE_BODY_MONOID) THEN
  REWRITE_TAC[beal_cone_body_monoid] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`X:idx->bool`; `n:num`] TR_TENSOR_PRICE_POWER_IXPOW_APP) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`{b | beal_cone_body (L:beal_pm) (ixpow X n) b}`;
    `beal_cone_body_add (L:beal_pm) (ixpow X n)`;
    `beal_cone_body_zero (L:beal_pm) (ixpow X n)`;
    `\i:num. beal_cone_body_comap (L:beal_pm) X (ixpow X n) b
               (\x. ixapp {i:num | i < n} x i)`;
    `\i:num. beal_cone_body_comap (L:beal_pm) X (ixpow X n) c
               (\x. ixapp {i:num | i < n} x i)`;
    `{i:num | i < n}`] BEAL_CONE_CSUM_ADD) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_COMAP; BEAL_CONE_CSUM_EQ; BEAL_CONE_BODY_COMAP_ADD]);;

let BEAL_CONE_PROOF_BATCH_POWER = prove
 (`!(L:beal_pm) X b n s.
        beal_cone_price_model L /\ beal_cone_body L X b /\ s SUBSET ixpow X n
        ==> beal_cone_body_batch L X b n s =
            beal_cone_body_comap L (ixpow X n) s
              (beal_cone_proof_power L X b n) (\x:idx. x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cone_proof_power; beal_cone_body_batch] THEN
  MP_TAC(SPECL [`X:idx->bool`; `n:num`] TR_TENSOR_PRICE_POWER_IXPOW_APP) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `ixpow X n`; `s:idx->bool`; `{i:num | i < n}`;
    `\i:num. beal_cone_body_comap (L:beal_pm) X (ixpow X n) b
               (\x. ixapp {i:num | i < n} x i)`; `\x:idx. x`]
   BEAL_CONE_BODY_COMAP_SUM) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_COMAP; beal_cone_body_sum; BEAL_CONE_BODY_MONOID;
    beal_cone_body_monoid; BEAL_CONE_CSUM_EQ; BEAL_CONE_BODY_COMAP_COMAP]);;

let BEAL_CONE_PROOF_FRAME_POWER = prove
 (`!(L:beal_pm) X b c d n.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body L X c /\ beal_cone_body_frame_le L X b c d
        ==> beal_cone_body_frame_le L (ixpow X n)
              (beal_cone_proof_power L X b n) (beal_cone_proof_power L X c n)
              (&n * d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cone_proof_power] THEN
  MP_TAC(SPECL [`X:idx->bool`; `n:num`] TR_TENSOR_PRICE_POWER_IXPOW_APP) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `ixpow X n`; `{i:num | i < n}`;
    `\i:num. beal_cone_body_comap (L:beal_pm) X (ixpow X n) b
               (\x. ixapp {i:num | i < n} x i)`;
    `\i:num. beal_cone_body_comap (L:beal_pm) X (ixpow X n) c
               (\x. ixapp {i:num | i < n} x i)`;
    `\i:num. (d:real)`] BEAL_CONE_PROOF_FRAME_SUM) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; SUM_CONST; CARD_NUMSEG_LT;
    BEAL_CONE_BODY_COMAP; BEAL_CONE_BODY_FRAME_LE_COMAP]);;

let BEAL_CONE_PROOF_HOLDS_POWER = prove
 (`!(L:beal_pm) X b c n.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body L X c /\ beal_cone_proof_holds L X b c
        ==> beal_cone_proof_holds L (ixpow X n)
              (beal_cone_proof_power L X b n) (beal_cone_proof_power L X c n)`,
  ASM_SMT_TAC[beal_cone_proof_holds; BEAL_CONE_PROOF_POWER_ADD;
    BEAL_CONE_PROOF_HOLDS_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Words of values and the words presentation.                               *)
(* ------------------------------------------------------------------------- *)

(* The word of the values of f on the letters *)
let beal_cone_proof_word = new_definition
 `beal_cone_proof_word (f:idx->B) (n:num) (x:idx) =
    RESTRICTION {i:num | i < n} (\i. f (ixapp {i:num | i < n} x i))`;;

(* The letters of a word of values, and equality of two such words           *)
let BEAL_CONE_PROOF_WORD = prove
 (`!(f:idx->B) n x i.
        i < n
        ==> beal_cone_proof_word f n x i = f (ixapp {i:num | i < n} x i)`,
  SIMP_TAC[beal_cone_proof_word; RESTRICTION; IN_ELIM_THM]);;

let BEAL_CONE_PROOF_WORD_EQ = prove
 (`!(f:idx->B) n x y.
        beal_cone_proof_word f n x = beal_cone_proof_word f n y <=>
        !i. i < n
            ==> f (ixapp {i:num | i < n} x i) = f (ixapp {i:num | i < n} y i)`,
  REWRITE_TAC[beal_cone_proof_word; FUN_EQ_THM; RESTRICTION; IN_ELIM_THM] THEN
  MESON_TAC[]);;

(* The presentation of the words, the positions i < n coded as ixnums n      *)
let beal_cone_proof_words = new_definition
 `beal_cone_proof_words (R:beal_rows) (n:num) =
    beal_cone_rows_pi (ixnums n) (\k:idx. R)`;;

(* Three auxiliary facts on the codes of Tensor/tr_basic.ml (they prove the  *)
(* reindexing lemma): a list is recovered from a list of distinct keys of    *)
(* the same length by ASSOC; the enumeration of a finite set has distinct    *)
(* entries; a power ixpi J (\i. X) is the set of the codes of the lists of   *)
(* length CARD J over X, whatever the index set J is                         *)
let BEAL_CONE_PROOF_MAP_ASSOC_ZIP = prove
 (`!lJ:(B)list.
        PAIRWISE (\x y. ~(x = y)) lJ
        ==> !l:(C)list. LENGTH l = LENGTH lJ
                        ==> MAP (\i. ASSOC i (ZIP lJ l)) lJ = l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[PAIRWISE; LENGTH; LENGTH_EQ_NIL; MAP] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[LENGTH; NOT_SUC; SUC_INJ; ZIP; ASSOC; CONS_11] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `PAIRWISE (\x y:B. ~(x = y)) t
      ==> (!l:(C)list.
               LENGTH l = LENGTH t ==> MAP (\i. ASSOC i (ZIP t l)) t = l)` THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `t':(C)list`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  MATCH_MP_TAC MAP_EQ THEN
  ASM_SMT_TAC[ALL_IMP]);;

let BEAL_CONE_PROOF_PAIRWISE_LIST_OF_SET = prove
 (`!J:B->bool. FINITE J ==> PAIRWISE (\x y. ~(x = y)) (list_of_set J)`,
  ASM_SMT_TAC[HAS_SIZE_SET_OF_LIST; SET_OF_LIST_OF_SET; LENGTH_LIST_OF_SET;
    HAS_SIZE]);;

let BEAL_CONE_PROOF_IXPI_CONST_LISTS = prove
 (`!(J:B->bool) X.
        FINITE J
        ==> ixpi J (\i:B. X) =
            {Ixl l | LENGTH l = CARD J /\ ALL (\x. x IN X) l}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; TR_BASIC_IN_IXPI; IN_ELIM_THM] THEN
  X_GEN_TAC `x:idx` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `g:B->idx` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `MAP (g:B->idx) (list_of_set J)` THEN
    ASM_SIMP_TAC[ixfun; LENGTH_MAP; LENGTH_LIST_OF_SET; ALL_MAP; o_DEF; GSYM ALL_MEM;
      MEM_LIST_OF_SET];
    DISCH_THEN(X_CHOOSE_THEN `l:idx list` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\i:B. ASSOC i (ZIP (list_of_set J) (l:idx list))` THEN
    MP_TAC(ISPEC `list_of_set (J:B->bool)`
     (INST_TYPE [`:idx`,`:C`] BEAL_CONE_PROOF_MAP_ASSOC_ZIP)) THEN
    ASM_SMT_TAC[BEAL_CONE_PROOF_PAIRWISE_LIST_OF_SET; LENGTH_LIST_OF_SET; ixfun;
      ALL_MEM; MEM_MAP; MEM_LIST_OF_SET]]);;

(* The reindexing lemma, first part: the product over the index set          *)
(* ixnums n is the set of words                                              *)
let BEAL_CONE_PROOF_IXPI_IXNUMS = prove
 (`!X n. ixpi (ixnums n) (\k:idx. X) = ixpow X n`,
  ASM_SIMP_TAC[ixpow; BEAL_CONE_PROOF_IXPI_CONST_LISTS; TR_BASIC_FINITE_IXNUMS;
    FINITE_NUMSEG_LT; TR_BASIC_CARD_IXNUMS; CARD_NUMSEG_LT]);;

(* The reindexing lemma, second part: the coordinates over ixnums n are the  *)
(* letters, up to one bijection of the index sets                            *)
let BEAL_CONE_PROOF_IXAPP_IXNUMS = prove
 (`!n. ?p. BIJ p {i:num | i < n} (ixnums n) /\
           !X x i. x IN ixpow X n /\ i < n
                   ==> ixapp (ixnums n) x (p i) = ixapp {i:num | i < n} x i`,
  GEN_TAC THEN
  ABBREV_TAC `J = {i:num | i < n}` THEN
  ABBREV_TAC `K = ixnums n` THEN
  SUBGOAL_THEN `FINITE (J:num->bool) /\ FINITE (K:idx->bool) /\
                CARD J = n /\ CARD K = n` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; TR_BASIC_FINITE_IXNUMS;
     TR_BASIC_CARD_IXNUMS];
    ALL_TAC] THEN
  ABBREV_TAC
   `p = \i:num. ASSOC i (ZIP (list_of_set J) (list_of_set (K:idx->bool)))` THEN
  EXISTS_TAC `p:num->idx` THEN
  SUBGOAL_THEN `MAP (p:num->idx) (list_of_set J) = list_of_set (K:idx->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
      BEAL_CONE_PROOF_MAP_ASSOC_ZIP) THEN
    ASM_SIMP_TAC[BEAL_CONE_PROOF_PAIRWISE_LIST_OF_SET; LENGTH_LIST_OF_SET];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (p:num->idx) J = K` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o AP_TERM `set_of_list:idx list->idx->bool`) THEN
    ASM_SIMP_TAC[SET_OF_LIST_MAP; SET_OF_LIST_OF_SET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i j. i IN J /\ j IN J /\ (p:num->idx) i = p j ==> i = j`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num->idx`; `J:num->bool`] CARD_IMAGE_EQ_INJ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[BIJ; INJ; SURJ] THEN ASM SET_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[ixpow; TR_BASIC_IN_IXPI] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `g:num->idx` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  SUBGOAL_THEN `(i:num) IN J` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC
   `g' = \k:idx. (g:num->idx) (@j. j IN J /\ (p:num->idx) j = k)` THEN
  SUBGOAL_THEN `!j. j IN J ==> (g':idx->idx) ((p:num->idx) j) = g j`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `x = ixfun (K:idx->bool) (g':idx->idx)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ixfun; TR_BASIC_IDX_INJ] THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[GSYM MAP_o] THEN MATCH_MP_TAC MAP_EQ THEN
    ASM_SIMP_TAC[GSYM ALL_MEM; o_THM; MEM_LIST_OF_SET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:num->idx) i IN K` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN]);;

(* The reindexing lemma, third part: the power over the code ixnums n is the *)
(* power                                                                     *)
let BEAL_CONE_PROOF_POWER_IXNUMS = prove
 (`!(L:beal_pm) X b n.
        beal_cone_price_model L /\ beal_cone_body L X b
        ==> beal_cone_body_sum L (ixpi (ixnums n) (\k:idx. X)) (ixnums n)
              (\k. beal_cone_body_comap L X (ixpi (ixnums n) (\k:idx. X)) b
                     (\x. ixapp (ixnums n) x k)) =
            beal_cone_proof_power L X b n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BEAL_CONE_PROOF_IXPI_IXNUMS; beal_cone_proof_power;
              beal_cone_body_sum] THEN
  X_CHOOSE_THEN `p:num->idx` STRIP_ASSUME_TAC
   (SPEC `n:num` BEAL_CONE_PROOF_IXAPP_IXNUMS) THEN
  FIRST_ASSUM(MP_TAC o SPEC `ixpow X n` o MATCH_MP BEAL_CONE_BODY_MONOID) THEN
  REWRITE_TAC[beal_cone_body_monoid] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BIJ]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INJ; SURJ]) THEN
  SUBGOAL_THEN `ixnums n = IMAGE (p:num->idx) {i | i < n}` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_CONE_CSUM_IMAGE; BEAL_CONE_CSUM_EQ; BEAL_CONE_BODY_COMAP_CONGR]);;

(* The words presentation is a presentation of the words                     *)
let BEAL_CONE_PROOF_WORDS = prove
 (`!R n. beal_cone_rows R
         ==> beal_cone_rows (beal_cone_proof_words R n) /\
             beal_cone_rows_carrier (beal_cone_proof_words R n) =
             ixpow (beal_cone_rows_carrier R) n`,
  ASM_SMT_TAC[beal_cone_proof_words; BEAL_CONE_ROWS_PI; TR_BASIC_FINITE_IXNUMS;
    BEAL_CONE_PROOF_IXPI_IXNUMS]);;

(* A function typed for R gives a word function typed for the words          *)
(* presentation (by BEAL_CONE_ROWS_ENV_PI)                                   *)
let BEAL_CONE_PROOF_WORDS_TYPED = prove
 (`!R n si (f:idx->B).
        beal_cone_rows R /\ beal_cone_env_typed (beal_cone_rows_env R) si f
        ==> beal_cone_env_typed
              (beal_cone_rows_env (beal_cone_proof_words R n)) si
              (beal_cone_proof_word f n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_env_typed] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[beal_cone_proof_words; BEAL_CONE_ROWS_ENV_PI;
    TR_BASIC_FINITE_IXNUMS] THEN
  ASM_SMT_TAC[BEAL_CONE_ENV_PI; TR_BASIC_FINITE_IXNUMS; BEAL_CONE_ROWS_ENV;
    BEAL_CONE_PROOF_IXPI_IXNUMS; BEAL_CONE_PROOF_WORD_EQ;
    BEAL_CONE_PROOF_IXAPP_IXNUMS; BIJ; INJ]);;

(* ------------------------------------------------------------------------- *)
(* Powers of taps and of backed bodies (X finite from here on).              *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_PROOF_POWER_TAPS = prove
 (`!(L:beal_pm) X S (f:idx->B) n.
        beal_cone_price_model L /\ FINITE X /\ FINITE S
        ==> beal_cone_proof_power L X (beal_cone_body_taps L X S f) n =
            beal_cone_body_taps L (ixpow X n) S (beal_cone_proof_word f n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `ixpow X n`; `S:real^2->bool`;
    `beal_cone_proof_word (f:idx->B) n`; `{i:num | i < n}`;
    `\(i:num) (x:idx). (f:idx->B) (ixapp {i:num | i < n} x i)`]
   BEAL_CONE_PROOF_TAPS_SPLIT) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW; FINITE_NUMSEG_LT; IN_ELIM_THM;
               BEAL_CONE_PROOF_WORD_EQ] THEN
  ASM_SMT_TAC[beal_cone_proof_power; beal_cone_body_sum; BEAL_CONE_BODY_MONOID;
    beal_cone_body_monoid; BEAL_CONE_CSUM_EQ; BEAL_CONE_BODY_COMAP_TAPS;
    TR_BASIC_FINITE_IXPOW; TR_TENSOR_PRICE_POWER_IXPOW_APP]);;

let BEAL_CONE_PROOF_POWER_TAP = prove
 (`!(L:beal_pm) X p n.
        beal_cone_price_model L /\ FINITE X
        ==> beal_cone_proof_power L X
              (beal_cone_body_tap L X p (\x:idx. x)) n =
            beal_cone_body_tap L (ixpow X n) p (\x:idx. x)`,
  ASM_SMT_TAC[BEAL_CONE_BODY_TAPS_SINGLETON; BEAL_CONE_PROOF_POWER_TAPS; FINITE_SING;
    BEAL_CONE_PROOF_TAPS_CONGR; BEAL_CONE_PROOF_WORD_EQ; ixpow; TR_BASIC_IXPI_EXT;
    FINITE_NUMSEG_LT]);;

let BEAL_CONE_PROOF_POWER_BACKED = prove
 (`!(L:beal_pm) X b R r n.
        beal_cone_price_model L /\ FINITE X /\ beal_cone_body L X b /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X
        ==> beal_cone_proof_power L X (beal_cone_body_backed L X b R r) n =
            beal_cone_body_backed L (ixpow X n)
              (beal_cone_proof_power L X b n) (beal_cone_proof_words R n) r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `ixnums n`; `\k:idx. (X:idx->bool)`; `\k:idx. (R:beal_rows)`;
    `\k:idx. (b:beal_body)`; `r:real`] BEAL_CONE_PROOF_BACKED_PI) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXNUMS; BEAL_CONE_PROOF_POWER_IXNUMS;
    BEAL_CONE_BODY_BACKED] THEN
  REWRITE_TAC[BEAL_CONE_PROOF_IXPI_IXNUMS; beal_cone_proof_words] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]);;

let BEAL_CONE_PROOF_HOLDS_COMMON = prove
 (`!(L:beal_pm) X R r.
        beal_cone_price_model L /\ FINITE X /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X
        ==> beal_cone_proof_holds L X
              (beal_cone_body_view L X (beal_cone_rows_backs R r))
              (beal_cone_body_tap L X (beal_cone_up (--r)) (\x:idx. x))`,
  ASM_SMT_TAC[BEAL_CONE_ROWS_BACKS; BEAL_CONE_PROOF_HOLDS_MONO; BEAL_CONE_BODY_VIEW;
    BEAL_CONE_PROOF_HOLDS_VIEW; beal_cone_body_tap; BEAL_CONE_BODY_VIEW_MONO;
    RH_VIEW_REL_COPY; RH_VIEW_HAS_COPY_LE; BEAL_CONE_ROWS_BACKS_HAS]);;

let BEAL_CONE_PROOF_FULL_GEN = prove
 (`!(L:beal_pm) X a.
        beal_cone_price_model L /\ FINITE X
        ==> beal_cone_body_gen L X (beal_cone_body_tap L X a (\x:idx. x))
              (beal_cone_fam_basis (beal_cone_pm_ring L)
                 (tr_tensor_layout_atom a X) (\x:idx. x))`,
  ASM_SMT_TAC[beal_cone_body_tap; BEAL_CONE_BODY_VIEW_GEN_BASIS;
    TR_TENSOR_LAYOUT_REL_ATOM; RH_VIEW_EXT; RH_VIEW_REL_COMAP;
    TR_TENSOR_LAYOUT_REL_VIEW; RH_VIEW_REL_COPY]);;

let BEAL_CONE_PROOF_FULL_TOTAL = prove
 (`!(L:beal_pm) X a t x j.
        beal_cone_price_model L /\ FINITE X /\
        beal_cone_fam (beal_cone_pm_ring L) X t /\
        x IN X /\ j IN beal_cone_fam_idx t
        ==> beal_cone_fam_total (beal_cone_pm_ring L) X
              (beal_cone_fam_tmul (beal_cone_pm_ring L)
                 (beal_cone_fam_basis (beal_cone_pm_ring L)
                    (tr_tensor_layout_atom a X) (\x:idx. x)) t)
              (ixpair x j) =
            beal_cone_fam_coeff t x j`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cone_fam_total; beal_cone_fam_tmul; beal_cone_fam_basis;
              beal_cone_fam_coeff; TR_BASIC_IXPAIR] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_cone_fam; beal_cone_fam_coeff]) THEN
  ASM_SIMP_TAC[COND_RAND; COND_RATOR; RING_MUL_LID; RING_MUL_LZERO;
    RING_SUM_DELTA_GEN]);;

(* ------------------------------------------------------------------------- *)
(* Ordinary prices of powers and projections (X finite and nonempty).        *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_PROOF_ORD_POWER = prove
 (`!(L:beal_pm) X b n.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\ beal_cone_body_sep L X b
        ==> beal_cone_body_ord L (ixpow X n) (beal_cone_proof_power L X b n) =
            &n * beal_cone_body_ord L X b`,
  ASM_SIMP_TAC[BEAL_CONE_PROOF_ORD_PI; FINITE_NUMSEG_LT; ixpow; beal_cone_proof_power;
    SUM_CONST; CARD_NUMSEG_LT]);;

(* The price of the generator of the tap of the full assignment plus c       *)
let BEAL_CONE_PROJECTION_FULL_VAL = prove
 (`!(L:beal_pm) X a c t.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X c /\ beal_cone_body_gen L X c t
        ==> SOME(beal_cone_body_ord L X
                   (beal_cone_body_add L X
                      (beal_cone_body_tap L X a (\x:idx. x)) c)) =
            beal_cone_pm_price L
              (beal_cone_fam_lay
                 (beal_cone_fam_tmul (beal_cone_pm_ring L)
                    (beal_cone_fam_basis (beal_cone_pm_ring L)
                       (tr_tensor_layout_atom a X) (\x:idx. x)) t))
              (beal_cone_fam_total (beal_cone_pm_ring L) X
                 (beal_cone_fam_tmul (beal_cone_pm_ring L)
                    (beal_cone_fam_basis (beal_cone_pm_ring L)
                       (tr_tensor_layout_atom a X) (\x:idx. x)) t))`,
  ASM_SMT_TAC[BEAL_CONE_PROOF_VAL_ORD; BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_TAP;
    BEAL_CONE_BODY_GEN_ADD; BEAL_CONE_BODY_SEP_ADD_RIGHT; BEAL_CONE_BODY_SEP_TAP;
    BEAL_CONE_PROOF_FULL_GEN]);;

(* With a tap of the full assignment, one can locally project to any subset  *)
let BEAL_CONE_PROOF_ORD_INJECTION = prove
 (`!(L:beal_pm) X Y b a e.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        FINITE Y /\ ~(Y = {}) /\ beal_cone_body L X b /\
        beal_cone_proof_holds L X b (beal_cone_body_tap L X a (\x:idx. x)) /\
        (!y. y IN Y ==> e y IN X) /\
        (!y y'. y IN Y /\ y' IN Y /\ e y = e y' ==> y = y')
        ==> beal_cone_body_ord L Y (beal_cone_body_comap L X Y b e) <=
            beal_cone_body_ord L X b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `b = beal_cone_body_add (L:beal_pm) X
          (beal_cone_body_tap L X a (\x:idx. x)) b`
   (fun th -> GEN_REWRITE_TAC (BINOP_CONV o RAND_CONV o ONCE_DEPTH_CONV) [th])
  THENL
   [ASM_SMT_TAC[BEAL_CONE_PROOF_HOLDS_EQ; BEAL_CONE_BODY_ADD_SYM;
                BEAL_CONE_BODY_TAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_body_comap (L:beal_pm) X Y
      (beal_cone_body_tap L X a (\x:idx. x)) e =
    beal_cone_body_tap L Y a (\x:idx. x)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_COMAP_TAP; BEAL_CONE_BODY_TAP_CONGR];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP_ADD; BEAL_CONE_BODY_TAP] THEN
  ABBREV_TAC `t = beal_cone_body_out (L:beal_pm) X b` THEN
  SUBGOAL_THEN
   `beal_cone_body_gen (L:beal_pm) X b t /\
    beal_cone_body_gen L Y (beal_cone_body_comap L X Y b e)
      (beal_cone_fam_comap t e)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_CONE_BODY_OUT_GEN; BEAL_CONE_BODY_GEN_COMAP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RH_BOT_LE; BEAL_CONE_PROJECTION_FULL_VAL;
               BEAL_CONE_BODY_COMAP] THEN
  MATCH_MP_TAC RH_FLEX_PRICE_VAL_LE_OF_PULL THEN
  MAP_EVERY EXISTS_TAC
   [`beal_cone_pm_ring (L:beal_pm)`; `beal_cone_pm_av (L:beal_pm)`;
    `\p:idx. ixpair ((e:idx->idx) (ixfst p)) (ixsnd p)`] THEN
  ASM_SIMP_TAC[BEAL_CONE_ORDINARY_FLEX] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[beal_cone_fam_total; RING_SUM];
    ASM_SMT_TAC[tr_tensor_layout_local; beal_cone_fam_lay; beal_cone_fam_tmul;
      beal_cone_fam_basis; beal_cone_fam_comap; TR_TENSOR_LAYOUT_REL_PROD;
      TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD;
      TR_BASIC_IXPROD_FST_SND];
    ASM_SMT_TAC[beal_cone_fam_lay; beal_cone_fam_tmul; beal_cone_fam_basis;
      beal_cone_fam_comap; beal_cone_fam_idx; TR_TENSOR_LAYOUT_REL_PROD;
      TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR;
      BEAL_CONE_PROOF_FULL_TOTAL; BEAL_CONE_BODY_GENS_FAM; beal_cone_fam_coeff]]);;

(* In the form of the law BEAL_CONE_COSTS_ORD_BATCH_LE *)
let BEAL_CONE_PROOF_ORD_BATCH_LE = prove
 (`!(L:beal_pm) X b R r n s.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        s SUBSET ixpow X n /\ ~(s = {})
        ==> beal_cone_body_ord L s
              (beal_cone_body_batch L X (beal_cone_body_backed L X b R r) n s) <=
            &n * beal_cone_body_ord L X (beal_cone_body_backed L X b R r)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_CONE_PROOF_BATCH_POWER; GSYM BEAL_CONE_PROOF_ORD_POWER;
    BEAL_CONE_BODY_BACKED; BEAL_CONE_BODY_SEP_BACKED] THEN
  ASM_SMT_TAC[BEAL_CONE_PROOF_ORD_INJECTION; TR_BASIC_FINITE_IXPOW; FINITE_SUBSET;
    BEAL_CONE_PROOF_POWER; BEAL_CONE_PROOF_POWER_BACKED; beal_cone_body_backed;
    BEAL_CONE_PROOF_WORDS; BEAL_CONE_PROOF_HOLDS_LEFT; BEAL_CONE_BODY_TAP;
    BEAL_CONE_PROOF_HOLDS_COMMON; BEAL_CONE_BODY_VIEW; BEAL_CONE_ROWS_BACKS;
      BEAL_CONE_BODY_BACKED]);;

(* A ring sum over X is the sum over J of the sums over the fibres of c, for *)
(* a set J containing the colours                                            *)
let BEAL_CONE_PROJECTION_SUM_FIBRES = prove
 (`!(k:A ring) (X:idx->bool) (J:C->bool) c g.
        FINITE X /\ (!x. x IN X ==> c x IN J)
        ==> ring_sum k J (\j. ring_sum k {x | x IN X /\ c x = j} g) =
            ring_sum k X g`,
  MATCH_ACCEPT_TAC RH_VIEW_PUSH_GROUP_LEMMA);;

(* Some colour class keeps the price up to the width of the sites times the  *)
(* log of the number of colours                                              *)
let BEAL_CONE_PROOF_PARTITION = prove
 (`!(L:beal_pm) X b t U (J:C->bool) c.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\
        beal_cone_body_sep L X b /\ beal_cone_body_gen L X b t /\
        FINITE U /\ ~(U = {}) /\
        tr_tensor_layout_supp (beal_cone_fam_lay t) SUBSET U /\
        FINITE J /\ (!x. x IN X ==> c x IN J)
        ==> ?j s. j IN J /\ s SUBSET X /\ ~(s = {}) /\
                  (!x. x IN s ==> c x = j) /\
                  beal_cone_body_ord L X b <=
                  beal_cone_body_ord L s
                    (beal_cone_body_comap L X s b (\x:idx. x)) +
                  tr_tensor_flat_width U * lib_rlog(&(CARD J))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(J:C->bool = {})` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_cone_pm_ring (L:beal_pm)`; `tr_tensor_flat_width`;
    `beal_cone_pm_av (L:beal_pm)`; `beal_cone_pm_price (L:beal_pm)`;
    `J:C->bool`; `U:real^2->bool`; `beal_cone_fam_lay (t:beal_fam)`;
    `\(j:C) (i:idx). ring_sum (beal_cone_pm_ring (L:beal_pm))
                        {x | x IN X /\ (c:idx->C) x = j}
                        (\x. beal_cone_fam_coeff (t:beal_fam) x i)`]
   RH_PRICE_EXISTS_TERM_REAL) THEN
  ASM_SIMP_TAC[RING_SUM; BEAL_CONE_PROJECTION_SUM_FIBRES] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_PM_PLANE_PRICE; rh_plane_price;
     BEAL_CONE_PROOF_TOTAL_NE_ZERO; beal_cone_fam_total; beal_cone_fam_idx;
     beal_cone_fam_lay];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:C` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`j:C`; `{x | x IN X /\ (c:idx->C) x = j}`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [SET_TAC[];
    ASM_SMT_TAC[RING_SUM_CLAUSES];
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {x | x IN X /\ (c:idx->C) x = j}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CONE_PROOF_ORD_EQ] THEN
  MP_TAC(ISPECL [`L:beal_pm`; `{x | x IN X /\ (c:idx->C) x = j}`;
     `beal_cone_body_comap (L:beal_pm) X {x | x IN X /\ (c:idx->C) x = j} b
        (\x:idx. x)`;
     `beal_cone_fam_comap (t:beal_fam) (\x:idx. x)`]
    BEAL_CONE_PROOF_ORD_EQ) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_COMAP; BEAL_CONE_BODY_GEN_COMAP];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RH_PRICE_SUM_RLOG_CARD_LEMMA] THEN
  FIRST_X_ASSUM(MP_TAC o check (free_in `tr_tensor_flat_width` o concl)) THEN
  REWRITE_TAC[beal_cone_fam_total; beal_cone_fam_comap; beal_cone_fam_lay;
              beal_cone_fam_coeff]);;

(* With boundedly many colours on words of each length, some nonempty        *)
(* monochromatic projection retains essentially full price                   *)
let BEAL_CONE_PROOF_MONOCHROMATIC = prove
 (`!(L:beal_pm) X b (J:C->bool) c eps.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\ FINITE J /\
        (!n w. w IN ixpow X n ==> c n w IN J) /\
        beal_cone_body_sep L X b /\ &0 < eps
        ==> ?n s j. 0 < n /\ s SUBSET ixpow X n /\ ~(s = {}) /\ j IN J /\
                    (!w. w IN s ==> c n w = j) /\
                    &n * (beal_cone_body_ord L X b - eps) <=
                    beal_cone_body_ord L s (beal_cone_body_batch L X b n s)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `t = beal_cone_body_out (L:beal_pm) X b` THEN
  MP_TAC(SPEC_ALL BEAL_CONE_BODY_OUT_GEN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `U = (vec 0:real^2) INSERT
        tr_tensor_layout_supp (beal_cone_fam_lay (t:beal_fam))` THEN
  SUBGOAL_THEN `FINITE (U:real^2->bool) /\ ~(U = {})` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN
    REWRITE_TAC[FINITE_INSERT; TR_TENSOR_LAYOUT_FINITE_SUPP; NOT_INSERT_EMPTY];
    ALL_TAC] THEN
  X_CHOOSE_TAC `n:num`
   (SPEC `max (&0)
            ((tr_tensor_flat_width U * lib_rlog(&(CARD(J:C->bool)))) / eps)`
      REAL_ARCH_LT) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (REAL_ARITH
   `max a b < c ==> a < c /\ b < c`)) THEN
  EXISTS_TAC `n:num` THEN
  MP_TAC(SPECL [`X:idx->bool`; `n:num`] TR_TENSOR_PRICE_POWER_IXPOW_APP) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `ixpow X n`; `beal_cone_proof_power (L:beal_pm) X b n`;
    `beal_cone_fam_tpi (beal_cone_pm_ring (L:beal_pm)) {i:num | i < n}
       (\i. beal_cone_fam_comap (t:beal_fam) (\x. ixapp {i:num | i < n} x i))`;
    `U:real^2->bool`; `J:C->bool`; `(c:num->idx->C) n`]
   BEAL_CONE_PROOF_PARTITION) THEN
  ASM_SIMP_TAC[BEAL_CONE_PROOF_POWER; TR_BASIC_FINITE_IXPOW; ixpow;
    TR_BASIC_IXPI_EQ_EMPTY] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_CONE_BODY_SEP_PI; FINITE_NUMSEG_LT; ixpow;
        beal_cone_proof_power];
      ASM_SIMP_TAC[beal_cone_proof_power; BEAL_CONE_BODY_GEN_SUM; FINITE_NUMSEG_LT;
        IN_ELIM_THM; BEAL_CONE_BODY_COMAP; BEAL_CONE_BODY_GEN_COMAP;
          ixpow];
      REWRITE_TAC[beal_cone_fam_tpi; beal_cone_fam_lay; beal_cone_fam_comap] THEN
      TRANS_TAC SUBSET_TRANS
       `UNIONS {tr_tensor_layout_supp ((\i:num. FST (t:beal_fam)) i) |
                i IN {i:num | i < n}}` THEN
      SIMP_TAC[TR_TENSOR_LAYOUT_SUPP_PI; FINITE_NUMSEG_LT] THEN
      EXPAND_TAC "U" THEN REWRITE_TAC[beal_cone_fam_lay] THEN SET_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_CONE_PROOF_ORD_POWER; BEAL_CONE_PROOF_BATCH_POWER;
    REAL_LT_LDIV_EQ; ixpow]);;

type_invention_error := false;;
