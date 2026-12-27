(* ========================================================================= *)
(* Empirical concentration. A Kraft inequality for sets of words (a set of   *)
(* words of cost at most B per word has log size at most B plus n times the  *)
(* log of the one-letter Kraft sum); words are coloured by one letter that   *)
(* occurs too often, if any; a colour class of a too frequent letter is      *)
(* exponentially small, so by the deficit its batch loses price at large     *)
(* scale, and the monochromatic batch that keeps the price is the class      *)
(* without violation (the law of concentration).                             *)
(*                                                                           *)
(*   beal_cone_proof_ind x y           1 if y = x, 0 otherwise               *)
(*   beal_cone_proof_bad X n eps w x   the letter x occurs too often in the  *)
(*                                     word w                                *)
(*   beal_cone_proof_color X eps n w   the colour of the word w (an idx      *)
(*                                     option): one letter that occurs too   *)
(*                                     often, if any                         *)
(*   BEAL_CONE_PROOF_KRAFT             the Kraft inequality                  *)
(*   BEAL_CONE_PROOF_COLOR_BAD         a word of colour SOME x has x too     *)
(*                                     often                                 *)
(*   BEAL_CONE_PROOF_COLOR_GOOD        the payoffs on a word of colour NONE  *)
(*   BEAL_CONE_PROOF_SMALL_BAD         the colour class of a too frequent    *)
(*                                     letter is exponentially small         *)
(*   BEAL_CONE_PROOF_CONCENTRATION     concentration                         *)
(* BEAL_CONE_PROOF_CONCENTRATION is stated in exactly the form of the law    *)
(* BEAL_CONE_COSTS_CONCENTRATION of Beal/beal_cone.ml (same variables, same  *)
(* hypotheses in the same order, same conclusion), and the law is proved     *)
(* there by MATCH_ACCEPT_TAC. This file does not need Beal/beal_cone.ml and  *)
(* uses none of the cost laws.                                               *)
(*                                                                           *)
(* Encoding (that of Beal/beal_cone_projection.ml for words).                *)
(* - BEAL_CONE_PROOF_KRAFT is about words over any alphabet, because         *)
(*   Beal/beal_cone_entropy.ml applies it to words of values of a tapped     *)
(*   function f:idx->B: the alphabet is a finite set X of any type D, the    *)
(*   words are the e z for z in a finite nonempty set Z of any type C, with  *)
(*   e:C->num->D and e z i IN X for i < n, and two elements of Z with the    *)
(*   same letters e z i, i < n, are equal. Sums over the positions are sums  *)
(*   over {i | i < n}. (Instances: Z a set of codes in ixpow X n and         *)
(*   e z i = ixapp {i | i < n} z i; Z a set of words of values               *)
(*   IMAGE (beal_cone_proof_word f n) s and e z = z.)                        *)
(* - beal_cone_proof_ind is polymorphic; beal_cone_proof_bad and             *)
(*   beal_cone_proof_color are for words that are codes in ixpow X n with    *)
(*   letters ixapp {i | i < n} w i; the carrier X (for CARD X and for the    *)
(*   range of the letter x) and the length n are arguments. The colour is an *)
(*   idx option; its letter is chosen by @.                                  *)
(* - The logarithm is lib_rlog; a nonempty set s of words of length n is     *)
(*   s SUBSET ixpow X n /\ ~(s = {}).                                        *)
(* - BEAL_CONE_PROOF_COLOR_BAD concludes x IN X as well;                     *)
(*   BEAL_CONE_PROOF_COLOR_GOOD has w IN ixpow X n and needs no nonemptiness *)
(*   of X.                                                                   *)
(* - BEAL_CONE_PROOF_COLOR_IN: the colour is NONE or SOME x with x in X; it  *)
(*   is the hypothesis of BEAL_CONE_PROOF_MONOCHROMATIC on the colouring.    *)
(* On the proofs.                                                            *)
(* - BEAL_CONE_PROOF_KRAFT: the product of sums over all words is not        *)
(*   expanded. The sum over Z of exp(-(the cost of the word)) is bounded by  *)
(*   the n-th power of the one-letter Kraft sum by induction on n, splitting *)
(*   Z by the last letter (BEAL_CONE_CONCENTRATION_KRAFT_SUM, with           *)
(*   SUM_IMAGE_GEN and SUM_SUBSET_SIMPLE; at n = 0 the injectivity           *)
(*   hypothesis leaves at most one word).                                    *)
(* - BEAL_CONE_PROOF_COLOR_GOOD exchanges two finite sums (SUM_SWAP).        *)
(* - BEAL_CONE_PROOF_SMALL_BAD is BEAL_CONE_PROOF_KRAFT at the cost          *)
(*   c y = -t * beal_cone_proof_ind x y, t = log(1 + eps),                   *)
(*   d = log N + eps / N (N = CARD X), with the inequality 1 + u <= exp u    *)
(*   (REAL_EXP_LE_X) and its strict form for u <> 0, proved from             *)
(*   REAL_EXP_LE_X at u / 2 (BEAL_CONE_CONCENTRATION_EXP_STRICT).            *)
(* Inputs: Beal/beal_cone_deficit.ml (BEAL_CONE_PROOF_DEFICIT; through it    *)
(* Beal/beal_cone_projection.ml: BEAL_CONE_PROOF_MONOCHROMATIC, and          *)
(* Beal/beal_cone_price.ml: BEAL_CONE_BODY_SEP_BACKED).                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_deficit.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The Kraft inequality for sets of words.                                   *)
(* ------------------------------------------------------------------------- *)

(* The sum over a set of words of exp(-(cost of the word)) is at most the    *)
(* n-th power of the one-letter Kraft sum                                    *)
let BEAL_CONE_CONCENTRATION_KRAFT_SUM = prove
 (`!(X:D->bool) (c:D->real) n (Z:C->bool) (e:C->num->D).
        FINITE X /\ FINITE Z /\
        (!z i. z IN Z /\ i < n ==> e z i IN X) /\
        (!z z'. z IN Z /\ z' IN Z /\ (!i. i < n ==> e z i = e z' i)
                ==> z = z')
        ==> sum Z (\z. exp(--(sum {i:num | i < n} (\i. c (e z i))))) <=
            (sum X (\x. exp(--(c x)))) pow n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[LT; SUM_CLAUSES_NUMSEG_LT; REAL_NEG_0;
                REAL_EXP_0; real_pow] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[SUM_CONST; REAL_MUL_RID; REAL_OF_NUM_LE] THEN
    ASM_CASES_TAC `Z:C->bool = {}` THEN
    ASM_REWRITE_TAC[CARD_CLAUSES; ARITH] THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `z0:C` o
      GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    SUBGOAL_THEN `Z = {z0:C}` SUBST1_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[CARD_SING; LE_REFL]];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `S = sum (X:D->bool) (\x. exp(--(c x)))` THEN
  SUBGOAL_THEN `&0 <= S` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_POS_LE; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_CLAUSES_NUMSEG_LT; REAL_NEG_ADD; REAL_EXP_ADD] THEN
  MP_TAC(ISPECL [`\z:C. (e:C->num->D) z n`;
    `\z:C. exp(--(sum {i:num | i < n} (\i. (c:D->real) (e z i)))) *
           exp(--(c (e z n)))`; `Z:C->bool`] SUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (IMAGE (\z:C. (e:C->num->D) z n) Z)
        (\x. S pow n * exp(--((c:D->real) x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
    X_GEN_TAC `x:D` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `sum {z:C | z IN Z /\ (e:C->num->D) z n = x}
          (\z. exp(--(sum {i:num | i < n} (\i. (c:D->real) (e z i))))) *
      exp(--(c x))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[SUM_RMUL; REAL_EQ_IMP_LE; SUM_EQ];
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (X:D->bool) (\x. S pow n * exp(--((c:D->real) x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
      ASM_SMT_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_EXP_POS_LE]];
    ASM_REWRITE_TAC[SUM_LMUL; real_pow] THEN REAL_ARITH_TAC]);;

(* The Kraft inequality: if a collection Z of words has cost at most B per   *)
(* word, its log size is bounded in terms of B and the single-letter Kraft   *)
(* sum                                                                       *)
let BEAL_CONE_PROOF_KRAFT = prove
 (`!n (X:D->bool) (Z:C->bool) (e:C->num->D) c d B.
        FINITE X /\ FINITE Z /\ ~(Z = {}) /\
        (!z i. z IN Z /\ i < n ==> e z i IN X) /\
        (!z z'. z IN Z /\ z' IN Z /\ (!i. i < n ==> e z i = e z' i)
                ==> z = z') /\
        sum X (\x. exp(--(c x))) <= exp d /\
        (!z. z IN Z ==> sum {i:num | i < n} (\i. c (e z i)) <= B)
        ==> lib_rlog(&(CARD Z)) <= B + &n * d`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[LIB_RLOG_NUM; CARD_EQ_0] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP] THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1; CARD_EQ_0] THEN
  MP_TAC(SPEC_ALL BEAL_CONE_CONCENTRATION_KRAFT_SUM) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&(CARD(Z:C->bool)) * exp(--B) <=
    sum Z (\z. exp(--(sum {i:num | i < n} (\i. (c:D->real) (e z i)))))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_CONST; SUM_LE; REAL_EXP_MONO_LE] ;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum (X:D->bool) (\x. exp(--(c x))) pow n <= exp(&n * d)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_N; REAL_POW_LE2; SUM_POS_LE; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_ADD] THEN
  SUBGOAL_THEN `&(CARD(Z:C->bool)) = (&(CARD Z) * exp(--B)) * exp B`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD; REAL_ADD_LINV;
                REAL_EXP_0; REAL_MUL_RID];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_EXP_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* A large colour class must have good payoff control.                       *)
(* ------------------------------------------------------------------------- *)

let beal_cone_proof_ind = new_definition
 `beal_cone_proof_ind (x:D) (y:D) = if y = x then &1 else &0`;;

(* The letter x occurs too often in the word w *)
let beal_cone_proof_bad = new_definition
 `beal_cone_proof_bad (X:idx->bool) (n:num) (eps:real) (w:idx) (x:idx) <=>
    &n * ((&1 + eps) / &(CARD X)) <
    sum {i:num | i < n}
        (\i. beal_cone_proof_ind x (ixapp {i:num | i < n} w i))`;;

(* Color words by one violation, if any *)
let beal_cone_proof_color = new_definition
 `beal_cone_proof_color (X:idx->bool) (eps:real) (n:num) (w:idx) =
    if ?x. x IN X /\ beal_cone_proof_bad X n eps w x
    then SOME (@x. x IN X /\ beal_cone_proof_bad X n eps w x)
    else NONE`;;

(* The colours: NONE or SOME x with x in X *)
let BEAL_CONE_PROOF_COLOR_IN = prove
 (`!X eps n w.
        beal_cone_proof_color X eps n w IN NONE INSERT IMAGE SOME X`,
  ASM_SMT_TAC[beal_cone_proof_color; IN_IMAGE]);;

let BEAL_CONE_PROOF_COLOR_BAD = prove
 (`!X eps n w x.
        beal_cone_proof_color X eps n w = SOME x
        ==> x IN X /\ beal_cone_proof_bad X n eps w x`,
  ASM_SMT_TAC[beal_cone_proof_color]);;

let BEAL_CONE_PROOF_COLOR_GOOD = prove
 (`!X eps n w f.
        FINITE X /\ w IN ixpow X n /\
        beal_cone_proof_color X eps n w = NONE /\
        (!x. x IN X ==> &0 <= f x)
        ==> sum {i:num | i < n} (\i. f (ixapp {i:num | i < n} w i)) <=
            &n * (&1 + eps) * (sum X f / &(CARD X))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_proof_color] THEN
  COND_CASES_TAC THEN REWRITE_TAC[distinctness "option"] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NOT_EXISTS_THM; beal_cone_proof_bad;
    beal_cone_proof_ind; TAUT `~(p /\ q) <=> p ==> ~q`; REAL_NOT_LT]) THEN
  STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum X (\x. (&n * ((&1 + eps) / &(CARD(X:idx->bool)))) * f x)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUM_LMUL; real_div] THEN REAL_ARITH_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum X (\x. sum {i:num | i < n}
                 (\i. if ixapp {i:num | i < n} w i = x then &1 else &0) *
               f x)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[SUM_LE; REAL_LE_RMUL]] THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN
  REWRITE_TAC[GSYM SUM_RMUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o rand o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[COND_RAND; COND_RATOR; REAL_MUL_LZERO; REAL_MUL_LID] THEN
  ONCE_REWRITE_TAC[MESON[]
   `(if (a:idx) = x then b else c:real) = (if x = a then b else c)`] THEN
  ASM_SIMP_TAC[SUM_DELTA; TR_TENSOR_PRICE_POWER_IXPOW_APP]);;

(* The strict form of REAL_EXP_LE_X                                          *)
let BEAL_CONE_CONCENTRATION_EXP_STRICT = prove
 (`!u. ~(u = &0) ==> &1 + u < exp u`,
  GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `&1 + u <= &0` THENL
   [MP_TAC(SPEC `u:real` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `exp u = exp(u / &2) * exp(u / &2)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LTE_TRANS `(&1 + u / &2) * (&1 + u / &2)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LT_SQUARE];
    ASM_SMT_TAC[REAL_LE_MUL2; REAL_EXP_LE_X]]);;

let BEAL_CONE_PROOF_SMALL_BAD = prove
 (`!X eps.
        FINITE X /\ ~(X = {}) /\ &0 < eps
        ==> ?delta. &0 < delta /\
                    !n s x.
                        s SUBSET ixpow X n /\ ~(s = {}) /\ x IN X /\
                        (!w. w IN s
                             ==> beal_cone_proof_color X eps n w = SOME x)
                        ==> &n * delta <=
                            &n * lib_rlog(&(CARD X)) - lib_rlog(&(CARD s))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &(CARD(X:idx->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1; CARD_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC `N = &(CARD(X:idx->bool))` THEN
  ABBREV_TAC `t = log(&1 + eps)` THEN
  SUBGOAL_THEN `&0 < t /\ exp t = &1 + eps` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_POS_LT; EXP_LOG];
    ALL_TAC] THEN
  SUBGOAL_THEN `eps < t * (&1 + eps)` ASSUME_TAC THENL
   [MP_TAC(SPEC `--t:real` BEAL_CONE_CONCENTRATION_EXP_STRICT) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] REAL_LT_RMUL)) THEN
    DISCH_THEN(MP_TAC o SPEC `exp t`) THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT; GSYM REAL_EXP_ADD; REAL_ADD_LINV;
      REAL_EXP_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `(t * (&1 + eps) - eps) / N` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(s:idx->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; TR_BASIC_FINITE_IXPOW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w i. w IN s /\ i < n ==> ixapp {i:num | i < n} w i IN (X:idx->bool)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_TENSOR_PRICE_POWER_IXPOW_APP; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`n:num`; `X:idx->bool`; `s:idx->bool`;
    `\(z:idx) (i:num). ixapp {i:num | i < n} z i`;
    `\y:idx. --t * beal_cone_proof_ind (x:idx) y`;
    `log N + eps / N`; `--t * (&n * ((&1 + eps) / N))`]
   BEAL_CONE_PROOF_KRAFT) THEN
  ASM_SIMP_TAC[LIB_RLOG_POS] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_IXPI_EXT; FINITE_NUMSEG_LT; ixpow];
      REWRITE_TAC[beal_cone_proof_ind] THEN
        SUBGOAL_THEN
         `!y:idx. exp(--(--t * (if y = x then &1 else &0))) =
                  &1 + (if y = x then eps else &0)`
         (fun th -> REWRITE_TAC[th]) THENL
         [ASM_SMT_TAC[REAL_EXP_0];
          ALL_TAC] THEN
        ASM_SIMP_TAC[SUM_ADD; SUM_CONST; SUM_DELTA; REAL_MUL_RID; REAL_EXP_ADD;
          EXP_LOG] THEN
        MP_TAC(SPEC `eps / N` REAL_EXP_LE_X) THEN
        DISCH_THEN(MP_TAC o SPEC `N:real` o MATCH_MP
         (REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_LMUL)) THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        MATCH_MP_TAC(REAL_ARITH `a = b ==> a <= c ==> b <= c`) THEN
        UNDISCH_TAC `&0 < N` THEN CONV_TAC REAL_FIELD;
      X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `z:idx` o check (free_in
          `beal_cone_proof_color` o concl)) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o MATCH_MP BEAL_CONE_PROOF_COLOR_BAD) THEN
        ASM_SIMP_TAC[beal_cone_proof_bad; SUM_LMUL; REAL_MUL_LNEG; REAL_LE_NEG2;
          REAL_LE_LMUL; REAL_LT_IMP_LE]];
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Concentration.                                                            *)
(* ------------------------------------------------------------------------- *)

(* Concentration, in the form of the law BEAL_CONE_COSTS_CONCENTRATION *)
let BEAL_CONE_PROOF_CONCENTRATION = prove
 (`!(L:beal_pm) X b R eps.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        beal_cone_body_sep L X b /\ &0 < eps
        ==> eventually
             (\r. ?n s.
                    0 < n /\ s SUBSET ixpow X n /\ ~(s = {}) /\
                    &n * (beal_cone_body_ord L X
                            (beal_cone_body_backed L X b R r) - eps) <=
                    beal_cone_body_ord L s
                      (beal_cone_body_batch L X
                         (beal_cone_body_backed L X b R r) n s) /\
                    !w f. w IN s /\ (!x. x IN X ==> &0 <= f x)
                          ==> sum {i | i < n}
                                (\i. f (ixapp {i | i < n} w i)) <=
                              &n * (&1 + eps) * (sum X f / &(CARD X)))
             at_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CONE_PROOF_DEFICIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `K:real`) THEN
  MP_TAC(SPEC_ALL BEAL_CONE_PROOF_SMALL_BAD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `delta:real` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN
  EXISTS_TAC `max (&0) ((K + eps) / delta) + &1` THEN
  X_GEN_TAC `r:real` THEN REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
  ABBREV_TAC `c = beal_cone_body_backed (L:beal_pm) X b R r` THEN
  SUBGOAL_THEN
   `beal_cone_body (L:beal_pm) X c /\ beal_cone_body_sep L X c`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_BACKED; BEAL_CONE_BODY_SEP_BACKED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`; `c:beal_body`;
    `(NONE:idx option) INSERT IMAGE SOME (X:idx->bool)`;
    `\(n:num) (w:idx). beal_cone_proof_color X eps n w`; `eps:real`]
   BEAL_CONE_PROOF_MONOCHROMATIC) THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; BEAL_CONE_PROOF_COLOR_IN] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:idx->bool` THEN
  DISCH_THEN(X_CHOOSE_THEN `j:idx option` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(j:idx option) IN NONE INSERT IMAGE SOME (X:idx->bool)` THEN
  REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `x:idx` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))) THENL
   [ASM_SMT_TAC[BEAL_CONE_PROOF_COLOR_GOOD];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `F ==> p`) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `s:idx->bool`; `x:idx`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`r:real`; `n:num`; `s:idx->bool`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`r:real`; `&n * delta`;
                `&n * lib_rlog(&(CARD(X:idx->bool))) -
                 lib_rlog(&(CARD(s:idx->bool)))`] REAL_LE_LMUL) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`&n`; `K + eps`; `r * delta`] REAL_LT_LMUL) THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LT; GSYM REAL_LT_LDIV_EQ] THEN
  ASM_REAL_ARITH_TAC);;

type_invention_error := false;;
