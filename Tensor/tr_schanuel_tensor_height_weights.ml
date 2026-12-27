(* ========================================================================= *)
(* Grouping words and restricting to nonnegative weights. Graded tensors     *)
(* (length, object, integer weight) form a commutative monoid                *)
(* (TR_SCHANUEL_TENSOR_HEIGHT_GRADED_TENSOR); the bank of a weighted price   *)
(* family (tokens meeting the price cut, only the unit at length zero) is a  *)
(* submonoid (TR_SCHANUEL_TENSOR_HEIGHT_WEIGHTED_PRICES_BANK); payouts from  *)
(* an inventory; a finitely generated inventory in the bank funds all words  *)
(* of a finite alphabet of power-bounded letters at a uniform liquidity      *)
(* (TR_SCHANUEL_TENSOR_HEIGHT_STOCK); its nonnegative weight payouts are     *)
(* words of one finite alphabet at the target prices                         *)
(* (TR_SCHANUEL_TENSOR_HEIGHT_WITHDRAW, by the Gordan lemma                  *)
(* TR_SCHANUEL_TENSOR_HEIGHT_FG_CUT); and the redemption of a funded ticket  *)
(* with a single finite alphabet at a small overhead rate                    *)
(* (TR_SCHANUEL_TENSOR_HEIGHT_REDEEM).                                       *)
(*                                                                           *)
(*   tr_schanuel_tensor_height_graded_tensor k (:S)                          *)
(*                                the monoid of the graded tensors, as a     *)
(*                                tuple (G,z,op)                             *)
(*   tr_schanuel_tensor_height_weighted_prices_bank k Is pr sl b             *)
(*                                the bank for the price cut b               *)
(*   tr_schanuel_tensor_height_issues M n                                    *)
(*                                the payouts of length n from the           *)
(*                                inventory M                                *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_tensor_height_powers.ml; the monoid notions  *)
(* of Tensor/tr_schanuel_tensor_height_finite_generation.ml; words and dual  *)
(* bounds of Tensor/tr_schanuel_tensor_price_basic.ml and                    *)
(* Tensor/tr_schanuel_tensor_price_duality.ml).                              *)
(* - A graded tensor has the type num#((S)layout#(idx->A))#int; the monoid   *)
(*   tuple is (carrier (:num) CROSS (tr_schanuel_tensor_price_obj k CROSS    *)
(*   (:int)), unit (0,tr_schanuel_tensor_price_obj_one k,&0), componentwise  *)
(*   sum, tr_schanuel_tensor_price_obj_mul and sum); the token of length n,  *)
(*   object x and weight j is the triple (n,x,j). Submonoids, closures and   *)
(*   finite generation are tr_schanuel_tensor_height_submonoid,              *)
(*   tr_schanuel_tensor_height_closure and tr_schanuel_tensor_height_fg on   *)
(*   the tuple; an inventory M in the bank is M SUBSET bank.                 *)
(* - Weighted prices are the data Is, pr, sl of                              *)
(*   Tensor/tr_schanuel_tensor_height_powers.ml. An alphabet is a set of     *)
(*   pairs num#object, a finite alphabet is FINITE; its words are            *)
(*   tr_schanuel_tensor_price_words; that the entries of the alphabets are   *)
(*   objects is stated in the theorems. The price bounds                     *)
(*   pr i x <= &n * b i range over the i in Is.                              *)
(* - For all large n is ?N. !n. N <= n ==> ...; a raw pair is r with         *)
(*   tr_schanuel_tensor_price_raw k r, and its format is                     *)
(*   tr_tensor_layout_fmt (FST r).                                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_tensor_height_powers.ml";;
needs "Tensor/tr_schanuel_tensor_height_finite_generation.ml";;
needs "Tensor/tr_schanuel_tensor_price_duality.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Graded tensors, the bank, payouts.                                        *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_height_graded_tensor = new_definition
 `tr_schanuel_tensor_height_graded_tensor (k:A ring) (sty:S->bool) =
    ((:num) CROSS
     ((tr_schanuel_tensor_price_obj k:(S)layout#(idx->A)->bool) CROSS (:int)),
     (0,(tr_schanuel_tensor_price_obj_one k:(S)layout#(idx->A)),(&0:int)),
     (\p q:num#((S)layout#(idx->A))#int.
         (FST p + FST q,
          tr_schanuel_tensor_price_obj_mul k (FST(SND p)) (FST(SND q)),
          SND(SND p) + SND(SND q))))`;;

let tr_schanuel_tensor_height_weighted_prices_bank = new_definition
 `tr_schanuel_tensor_height_weighted_prices_bank (k:A ring) (Is:I->bool)
     (pr:I->(S)layout#(idx->A)->real) (sl:I->real) (b:I->real) =
    {t:num#((S)layout#(idx->A))#int |
       FST(SND t) IN tr_schanuel_tensor_price_obj k /\
       tr_schanuel_tensor_height_weighted_prices_within Is pr sl (\i. &(FST t) * b i)
         (FST(SND t)) (SND(SND t)) /\
       (FST t = 0 ==> FST(SND t) = tr_schanuel_tensor_price_obj_one k)}`;;

let tr_schanuel_tensor_height_issues = new_definition
 `tr_schanuel_tensor_height_issues (M:num#((S)layout#(idx->A))#int->bool)
     (n:num) =
    \x j. (n,x,j) IN M`;;

let TR_SCHANUEL_TENSOR_HEIGHT_GRADED_TENSOR = prove
 (`!k:A ring.
        field k
        ==> tr_schanuel_tensor_height_monoid
              (tr_schanuel_tensor_height_graded_tensor k (:S))`,
  ASM_SMT_TAC[tr_schanuel_tensor_height_graded_tensor; tr_schanuel_tensor_height_monoid;
    IN_CROSS; TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_SYM;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_ASSOC]);;

let TR_SCHANUEL_TENSOR_HEIGHT_WEIGHTED_PRICES_BANK = prove
 (`!(k:A ring) (Is:I->bool) (pr:I->(S)layout#(idx->A)->real) sl b.
        field k /\ tr_schanuel_tensor_height_weighted_prices k Is pr sl
        ==> tr_schanuel_tensor_height_submonoid
              (tr_schanuel_tensor_height_graded_tensor k (:S))
              (tr_schanuel_tensor_height_weighted_prices_bank k Is pr sl b)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_height_weighted_prices] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_height_graded_tensor; tr_schanuel_tensor_height_submonoid;
    tr_schanuel_tensor_height_weighted_prices_bank;
    tr_schanuel_tensor_height_weighted_prices_within; SUBSET; IN_ELIM_THM; IN_CROSS_FST_SND;
    IN_UNIV] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN; TR_SCHANUEL_TENSOR_PRICE_PRICE_ONE;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN; TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL_LE;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Stock, withdrawal, redemption.                                            *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_HEIGHT_WEIGHTS_LE_OBJ_LEMMA = prove
 (`!(k:A ring) (L:(S)layout) v a b W.
        tr_schanuel_tensor_height_local_expansion k L v a b W
        ==> tr_schanuel_tensor_height_local_expansion k L v a b
              (\r j. W r j /\ r IN tr_schanuel_tensor_price_obj k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_local_expansion] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `u:(A->complex)option->real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:(A->complex)option` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP
    (ASSUME `(t:(A->complex)option) IN tr_schanuel_tensor_height_local_index k`)) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw]);;

let TR_SCHANUEL_TENSOR_HEIGHT_WEIGHTS_HSB_OBJ_LEMMA = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) a b W.
        tr_schanuel_tensor_height_has_span_bound k x a b W
        ==> tr_schanuel_tensor_height_has_span_bound k x a b
              (\r j. W r j /\ r IN tr_schanuel_tensor_price_obj k)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_height_has_span_bound;
              tr_schanuel_tensor_height_span_bound] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_WEIGHTS_LE_OBJ_LEMMA]);;

let TR_SCHANUEL_TENSOR_HEIGHT_WEIGHTS_MPOW_LEMMA = prove
 (`!(k:A ring) n (y:(S)layout#(idx->A)) m.
        y IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_height_mpow (tr_schanuel_tensor_price_word_monoid k)
              (n,y) m = (m * n,tr_schanuel_tensor_price_obj_pow k y m)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_word_monoid; TR_SCHANUEL_TENSOR_HEIGHT_MPOW_CLAUSES;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC]);;

let TR_SCHANUEL_TENSOR_HEIGHT_WEIGHTS_CLOSURE_LEMMA = prove
 (`!(k:A ring) (Is:I->bool) (pr:I->(S)layout#(idx->A)->real) sl b.
        field k /\ tr_schanuel_tensor_height_weighted_prices k Is pr sl
        ==> !t. t SUBSET tr_schanuel_tensor_height_weighted_prices_bank k Is pr sl b
                ==> tr_schanuel_tensor_height_submonoid
                      (tr_schanuel_tensor_height_graded_tensor k (:S))
                      (tr_schanuel_tensor_height_closure
                         (tr_schanuel_tensor_height_graded_tensor k (:S)) t) /\
                    t SUBSET tr_schanuel_tensor_height_closure
                               (tr_schanuel_tensor_height_graded_tensor k (:S)) t /\
                    (!P. tr_schanuel_tensor_height_submonoid
                           (tr_schanuel_tensor_height_graded_tensor k (:S)) P /\
                         t SUBSET P
                         ==> tr_schanuel_tensor_height_closure
                               (tr_schanuel_tensor_height_graded_tensor k (:S)) t
                             SUBSET P)`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_CLOSURE; TR_SCHANUEL_TENSOR_HEIGHT_GRADED_TENSOR;
    TR_SCHANUEL_TENSOR_HEIGHT_WEIGHTED_PRICES_BANK; tr_schanuel_tensor_height_graded_tensor;
    tr_schanuel_tensor_height_submonoid]);;

let TR_SCHANUEL_TENSOR_HEIGHT_WEIGHTS_CASH_LEMMA = prove
 (`!(k:A ring) (Is:I->bool) (pr:I->(S)layout#(idx->A)->real) sl b a d N x e c.
        number_field k /\ tr_schanuel_tensor_height_weighted_prices k Is pr sl /\
        x IN tr_schanuel_tensor_price_obj k /\ 0 < N /\
        tr_schanuel_tensor_height_has_span_bound k x (&N * a + e) e
          (tr_schanuel_tensor_height_weighted_prices_within Is pr sl (\i. &N * b i)) /\
        e <= &N * d + c
        ==> ?s. FINITE s /\
                tr_schanuel_tensor_height_has_span_bound k x
                  (&N * a + (&N * d + c)) (&N * d + c)
                  (tr_schanuel_tensor_height_issues
                     (tr_schanuel_tensor_height_closure
                        (tr_schanuel_tensor_height_graded_tensor k (:S))
                        (s INTER
                         tr_schanuel_tensor_height_weighted_prices_bank k Is pr sl b))
                     N)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_WEIGHTS_HSB_OBJ_LEMMA) THEN
  MP_TAC(ISPECL [`k:A ring`; `x:(S)layout#(idx->A)`; `&N * a + e`; `e:real`;
                 `\r j. tr_schanuel_tensor_height_weighted_prices_within Is
                          (pr:I->(S)layout#(idx->A)->real) sl (\i. &N * b i) r j /\
                        r IN tr_schanuel_tensor_price_obj (k:A ring)`]
    TR_SCHANUEL_TENSOR_HEIGHT_HAS_SPAN_BOUND_FINITE_MONO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Fs:((S)layout#(idx->A))#int->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `IMAGE (\(r:(S)layout#(idx->A),j:int). ((N:num),r,j)) Fs` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  MATCH_MP_TAC(MESON[TR_SCHANUEL_TENSOR_HEIGHT_HAS_SPAN_BOUND_MONO]
   `!(k:A ring) (x:(S)layout#(idx->A)) a b a' b' W.
        tr_schanuel_tensor_height_has_span_bound k x a b W /\ a <= a' /\ b <= b'
        ==> tr_schanuel_tensor_height_has_span_bound k x a' b' W`) THEN
  MAP_EVERY EXISTS_TAC [`&N * a + e`; `e:real`] THEN
  REPEAT CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_height_issues] THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_HEIGHT_WEIGHTS_CLOSURE_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o C MATCH_MP (SET_RULE
   `IMAGE (\(r:(S)layout#(idx->A),j:int). ((N:num),r,j)) Fs INTER
    tr_schanuel_tensor_height_weighted_prices_bank k Is
      (pr:I->(S)layout#(idx->A)->real) sl b SUBSET
    tr_schanuel_tensor_height_weighted_prices_bank k Is pr sl b`)) THEN
  REWRITE_TAC[SUBSET] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_INTER; IN_IMAGE] THEN CONJ_TAC THENL
   [EXISTS_TAC `(r:(S)layout#(idx->A),j:int)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME
    `((r:(S)layout#(idx->A)),(j:int)) IN Fs`)) THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_height_weighted_prices_bank; IN_ELIM_THM;
    ARITH_RULE `0 < N ==> ~(N = 0)`]);;

let TR_SCHANUEL_TENSOR_HEIGHT_STOCK = prove
 (`!(k:A ring) (Is:I->bool) (pr:I->(S)layout#(idx->A)->real) sl Al a b d.
        number_field k /\ tr_schanuel_tensor_height_weighted_prices k Is pr sl /\
        FINITE Al /\
        (!n x. (n,x) IN Al
               ==> x IN tr_schanuel_tensor_price_obj k /\
                   tr_schanuel_tensor_height_power_bound k Is pr sl x
                     (&n * a) (\i. &n * b i)) /\
        &0 < d
        ==> ?M. tr_schanuel_tensor_height_fg
                  (tr_schanuel_tensor_height_graded_tensor k (:S)) M /\
                M SUBSET tr_schanuel_tensor_height_weighted_prices_bank k Is pr sl b /\
                ?c. !n x. x IN tr_schanuel_tensor_price_words k Al n
                          ==> tr_schanuel_tensor_height_has_span_bound k x
                                (&n * a + (&n * d + c)) (&n * d + c)
                                (tr_schanuel_tensor_height_issues M n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_HEIGHT_WEIGHTED_PRICES_BANK) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_HEIGHT_WEIGHTS_CLOSURE_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `B = tr_schanuel_tensor_height_weighted_prices_bank k Is
                    (pr:I->(S)layout#(idx->A)->real) sl b` THEN
  DISCH_THEN(LABEL_TAC "CL") THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`FST(tr_schanuel_tensor_price_word_monoid (k:A ring)):num#((S)layout#(idx->A))->bool`;
    `FST(SND(tr_schanuel_tensor_price_word_monoid (k:A ring))):num#((S)layout#(idx->A))`;
    `SND(SND(tr_schanuel_tensor_price_word_monoid (k:A ring))):
       num#((S)layout#(idx->A))->num#((S)layout#(idx->A))->num#((S)layout#(idx->A))`;
    `\(t:num#((S)layout#(idx->A))) s (c:real).
       tr_schanuel_tensor_height_has_span_bound k (SND t)
         (&(FST t) * a + (&(FST t) * d + c)) (&(FST t) * d + c)
         (tr_schanuel_tensor_height_issues
            (tr_schanuel_tensor_height_closure
               (tr_schanuel_tensor_height_graded_tensor (k:A ring) (:S))
               (s INTER (B:num#((S)layout#(idx->A))#int->bool)))
            (FST t))`;
    `tr_schanuel_tensor_price_alpha_generators (Al:num#((S)layout#(idx->A))->bool)`]
    TR_SCHANUEL_TENSOR_HEIGHT_BATCH_UNIFORMLY) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_WORD_MONOID;
    TR_SCHANUEL_TENSOR_PRICE_ALPHA_GENERATORS_FINITE] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[tr_schanuel_tensor_height_batch; tr_schanuel_tensor_price_word_monoid;
        IN_CROSS_FST_SND; IN_UNIV] THEN REPEAT CONJ_TAC THENL
       [GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN REWRITE_TAC[] THEN
        MAP_EVERY X_GEN_TAC
         [`n:num`; `x:(S)layout#(idx->A)`; `s:num#((S)layout#(idx->A))#int->bool`;
          `t:num#((S)layout#(idx->A))#int->bool`; `b1:real`; `c1:real`] THEN
        STRIP_TAC THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
          TR_SCHANUEL_TENSOR_HEIGHT_HAS_SPAN_BOUND_MONO)) THEN
        REPEAT CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN
         `tr_schanuel_tensor_height_closure
            (tr_schanuel_tensor_height_graded_tensor (k:A ring) (:S))
            (s INTER (B:num#((S)layout#(idx->A))#int->bool)) SUBSET
          tr_schanuel_tensor_height_closure
            (tr_schanuel_tensor_height_graded_tensor k (:S)) (t INTER B)`
        MP_TAC THENL
         [ALL_TAC; REWRITE_TAC[SUBSET; tr_schanuel_tensor_height_issues] THEN MESON_TAC[]] THEN
        USE_THEN "CL" (MP_TAC o SPEC `(t:num#((S)layout#(idx->A))#int->bool) INTER B`) THEN
        USE_THEN "CL" (MP_TAC o SPEC `(s:num#((S)layout#(idx->A))#int->bool) INTER B`) THEN
        REWRITE_TAC[INTER_SUBSET] THEN
        DISCH_THEN(fun th -> STRIP_TAC THEN MATCH_MP_TAC(last(CONJUNCTS th))) THEN
        ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
        ASM_SMT_TAC[REAL_MUL_LZERO; REAL_ADD_LID; TR_SCHANUEL_TENSOR_HEIGHT_HAS_SPAN_BOUND_ONE;
          tr_schanuel_tensor_height_issues;
          tr_schanuel_tensor_height_graded_tensor;
          tr_schanuel_tensor_height_submonoid];
        X_GEN_TAC `s:num#((S)layout#(idx->A))#int->bool` THEN
        GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
        MAP_EVERY X_GEN_TAC [`m:num`; `x:(S)layout#(idx->A)`] THEN
        GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
        MAP_EVERY X_GEN_TAC [`n:num`; `y:(S)layout#(idx->A)`; `b1:real`; `c1:real`] THEN
        REWRITE_TAC[] THEN STRIP_TAC THEN
        USE_THEN "CL" (MP_TAC o SPEC `(s:num#((S)layout#(idx->A))#int->bool) INTER B`) THEN
        REWRITE_TAC[INTER_SUBSET] THEN
        DISCH_THEN(LABEL_TAC "OP" o CONJUNCT2 o CONJUNCT2 o
          REWRITE_RULE[tr_schanuel_tensor_height_submonoid] o
          GEN_REWRITE_RULE (RATOR_CONV o RAND_CONV)
           [tr_schanuel_tensor_height_graded_tensor] o CONJUNCT1) THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_ADD; REAL_ARITH
         `(m + n) * a + ((m + n) * d + (b + c)) =
          (m * a + (m * d + b)) + (n * a + (n * d + c)) /\
          (m + n) * d + (b + c) = (m * d + b) + (n * d + c)`] THEN
        MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_HAS_SPAN_BOUND_MUL THEN
        MAP_EVERY EXISTS_TAC
         [`tr_schanuel_tensor_height_issues
             (tr_schanuel_tensor_height_closure
                (tr_schanuel_tensor_height_graded_tensor (k:A ring) (:S))
                (s INTER (B:num#((S)layout#(idx->A))#int->bool))) m`;
          `tr_schanuel_tensor_height_issues
             (tr_schanuel_tensor_height_closure
                (tr_schanuel_tensor_height_graded_tensor (k:A ring) (:S))
                (s INTER (B:num#((S)layout#(idx->A))#int->bool))) n`] THEN
        ASM_REWRITE_TAC[tr_schanuel_tensor_height_issues] THEN
        MAP_EVERY X_GEN_TAC
         [`r:(S)layout#(idx->A)`; `j:int`; `r':(S)layout#(idx->A)`; `i:int`] THEN
        STRIP_TAC THEN
        REMOVE_THEN "OP" (MP_TAC o SPECL
         [`(m:num,(r:(S)layout#(idx->A)),(j:int))`;
          `(n:num,(r':(S)layout#(idx->A)),(i:int))`]) THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[tr_schanuel_tensor_price_alpha_generators;
                  tr_schanuel_tensor_price_word_monoid; SUBSET; IN_ELIM_THM;
                  IN_CROSS_FST_SND; IN_UNIV] THEN
      ASM_MESON_TAC[PAIR];
      GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
      REWRITE_TAC[tr_schanuel_tensor_price_alpha_generators; IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`n:num`; `x:(S)layout#(idx->A)`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP th)) ASSUME_TAC) THEN
      MP_TAC(ISPECL [`k:A ring`; `Is:I->bool`; `pr:I->(S)layout#(idx->A)->real`;
                     `sl:I->real`; `x:(S)layout#(idx->A)`; `&n * a`;
                     `\i:I. &n * (b:I->real) i`]
        TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_LIQUID) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `e:real`) THEN
      ONCE_REWRITE_TAC[SWAP_EXISTS_THM] THEN EXISTS_TAC `e:real` THEN
      EXPAND_TAC "B" THEN MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_WEIGHTS_CASH_LEMMA THEN
      ASM_SMT_TAC[REAL_LE_MUL];
      GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
      REWRITE_TAC[tr_schanuel_tensor_price_alpha_generators; IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`n:num`; `x:(S)layout#(idx->A)`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP th)) ASSUME_TAC) THEN
      MP_TAC(ISPECL [`k:A ring`; `Is:I->bool`; `pr:I->(S)layout#(idx->A)->real`;
                     `sl:I->real`; `x:(S)layout#(idx->A)`; `&n * a`;
                     `\i:I. &n * (b:I->real) i`; `&n * d`]
        TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_LIQUID_POW) THEN
      ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT] THEN
      DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "POW"))) THEN
      ONCE_REWRITE_TAC[SWAP_EXISTS_THM] THEN EXISTS_TAC `m:num` THEN
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_WEIGHTS_MPOW_LEMMA] THEN
      EXPAND_TAC "B" THEN MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_WEIGHTS_CASH_LEMMA THEN
      EXISTS_TAC `&n * d * &m` THEN
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN; LT_MULT; GSYM REAL_OF_NUM_MUL] THEN
      CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
      USE_THEN "POW" MP_TAC THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num#((S)layout#(idx->A))#int->bool`
    (X_CHOOSE_THEN `c:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ALL")))) THEN
  EXISTS_TAC `tr_schanuel_tensor_height_closure
     (tr_schanuel_tensor_height_graded_tensor (k:A ring) (:S))
     ((s:num#((S)layout#(idx->A))#int->bool) INTER B)` THEN
  USE_THEN "CL" (MP_TAC o SPEC `(s:num#((S)layout#(idx->A))#int->bool) INTER B`) THEN
  REWRITE_TAC[INTER_SUBSET] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_height_graded_tensor; tr_schanuel_tensor_height_fg;
      FINITE_INTER; tr_schanuel_tensor_height_submonoid];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[INTER_SUBSET];
    EXISTS_TAC `c:real` THEN ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_WORDS_IFF]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_WEIGHTS_FG_LEMMA = prove
 (`!(g:(M->bool)#M#(M->M->M)) P.
        tr_schanuel_tensor_height_fg g P <=>
        ?s. FINITE s /\ s SUBSET FST g /\ tr_schanuel_tensor_height_closure g s = P`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_schanuel_tensor_height_fg]);;

let TR_SCHANUEL_TENSOR_HEIGHT_WITHDRAW = prove
 (`!(k:A ring) (Is:I->bool) (pr:I->(S)layout#(idx->A)->real) sl b M.
        field k /\ tr_schanuel_tensor_height_weighted_prices k Is pr sl /\
        tr_schanuel_tensor_height_fg
          (tr_schanuel_tensor_height_graded_tensor k (:S)) M /\
        M SUBSET tr_schanuel_tensor_height_weighted_prices_bank k Is pr sl b
        ==> ?Bl. FINITE Bl /\
                 (!n x. (n,x) IN Bl ==> x IN tr_schanuel_tensor_price_obj k) /\
                 (!n x i. (n,x) IN Bl /\ i IN Is ==> pr i x <= &n * b i) /\
                 !n x j. tr_schanuel_tensor_height_issues M n x j /\ &0 <= j
                         ==> x IN tr_schanuel_tensor_price_words k Bl n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_GRADED_TENSOR) THEN
  MP_TAC(ISPECL
   [`FST(tr_schanuel_tensor_height_graded_tensor (k:A ring) (:S))`;
    `FST(SND(tr_schanuel_tensor_height_graded_tensor (k:A ring) (:S)))`;
    `SND(SND(tr_schanuel_tensor_height_graded_tensor (k:A ring) (:S)))`;
    `\t:num#((S)layout#(idx->A))#int. SND(SND t)`;
    `M:num#((S)layout#(idx->A))#int->bool`]
    TR_SCHANUEL_TENSOR_HEIGHT_FG_CUT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[tr_schanuel_tensor_height_graded_tensor]; ALL_TAC] THEN
  REWRITE_TAC[TR_SCHANUEL_TENSOR_HEIGHT_WEIGHTS_FG_LEMMA] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num#((S)layout#(idx->A))#int->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`FST(tr_schanuel_tensor_height_graded_tensor (k:A ring) (:S))`;
    `FST(SND(tr_schanuel_tensor_height_graded_tensor (k:A ring) (:S)))`;
    `SND(SND(tr_schanuel_tensor_height_graded_tensor (k:A ring) (:S)))`;
    `s:num#((S)layout#(idx->A))#int->bool`]
    TR_SCHANUEL_TENSOR_HEIGHT_CLOSURE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "sgen") (LABEL_TAC "min"))) THEN
  SUBGOAL_THEN
   `!t:num#((S)layout#(idx->A))#int. t IN s
        ==> FST(SND t) IN tr_schanuel_tensor_price_obj (k:A ring) /\
            (!i. i IN Is
                 ==> (pr:I->(S)layout#(idx->A)->real) i (FST(SND t)) <= &(FST t) * b i) /\
            (FST t = 0 ==> FST(SND t) = tr_schanuel_tensor_price_obj_one k)`
  (LABEL_TAC "s") THENL
   [X_GEN_TAC `t:num#((S)layout#(idx->A))#int` THEN DISCH_TAC THEN
    USE_THEN "sgen" (MP_TAC o C MATCH_MP (ASSUME `(t:num#((S)layout#(idx->A))#int) IN s`) o
      GEN_REWRITE_RULE I [SUBSET]) THEN
    REWRITE_TAC[tr_schanuel_tensor_height_cut; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      DISCH_THEN(MP_TAC o MATCH_MP (GEN_REWRITE_RULE I [SUBSET] th))) THEN
    REWRITE_TAC[tr_schanuel_tensor_height_weighted_prices_bank; IN_ELIM_THM;
                tr_schanuel_tensor_height_weighted_prices_within] THEN
    ASM_SMT_TAC[REAL_LE_MUL; tr_schanuel_tensor_height_weighted_prices];
    ALL_TAC] THEN
  ABBREV_TAC `Bl = IMAGE (\t:num#((S)layout#(idx->A))#int. (FST t,FST(SND t))) s` THEN
  SUBGOAL_THEN
   `(!l z. (l,z) IN Bl ==> z IN tr_schanuel_tensor_price_obj (k:A ring)) /\
    (!l z i. (l,z) IN Bl /\ i IN Is
             ==> (pr:I->(S)layout#(idx->A)->real) i z <= &l * b i)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE];
    ALL_TAC] THEN
  EXISTS_TAC `Bl:num#((S)layout#(idx->A))->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [EXPAND_TAC "Bl" THEN ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_height_cut (\t:num#((S)layout#(idx->A))#int. SND(SND t))
      (M:num#((S)layout#(idx->A))#int->bool) SUBSET
    {t:num#((S)layout#(idx->A))#int |
       t IN FST(tr_schanuel_tensor_height_graded_tensor k (:S)) /\
       FST(SND t) IN tr_schanuel_tensor_price_words k Bl (FST t)}`
  MP_TAC THENL
   [REMOVE_THEN "min" MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[tr_schanuel_tensor_height_graded_tensor;
        tr_schanuel_tensor_height_submonoid; SUBSET; IN_ELIM_THM; IN_CROSS_FST_SND; IN_UNIV;
        TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN; TR_SCHANUEL_TENSOR_PRICE_WORD_ONE;
        TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN; TR_SCHANUEL_TENSOR_PRICE_WORD_MUL];
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_WORD_ONE; TR_SCHANUEL_TENSOR_PRICE_WORD_SINGLE;
        IN_IMAGE]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; tr_schanuel_tensor_height_cut; tr_schanuel_tensor_height_issues;
              IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let TR_SCHANUEL_TENSOR_HEIGHT_REDEEM = prove
 (`!(k:A ring) (Is:I->bool) (pr:I->(S)layout#(idx->A)->real) sl Al a b
    (r:(S)layout#(idx->A)) c e.
        number_field k /\ tr_schanuel_tensor_height_weighted_prices k Is pr sl /\
        FINITE Al /\
        (!n x. (n,x) IN Al
               ==> x IN tr_schanuel_tensor_price_obj k /\
                   tr_schanuel_tensor_height_power_bound k Is pr sl x
                     (&n * a) (\i. &n * b i)) /\
        tr_schanuel_tensor_price_raw k r /\ &0 < c /\ &0 < e /\
        a + e / &2 + c + &2 * tr_tensor_bits (tr_tensor_layout_fmt (FST r)) <= &0
        ==> ?Bl. FINITE Bl /\
                 (!n x. (n,x) IN Bl ==> x IN tr_schanuel_tensor_price_obj k) /\
                 (!n x i. (n,x) IN Bl /\ i IN Is ==> pr i x <= &n * b i) /\
                 ?N. !n. N <= n
                         ==> tr_schanuel_tensor_price_dual_bound k
                               (tr_schanuel_tensor_price_words k Al n)
                               (c * &n) (e / &2 * &n)
                               (tr_schanuel_tensor_price_obj_pow k
                                  (tr_schanuel_tensor_price_raw_obj k r) n)
                             ==> tr_schanuel_tensor_price_dual_bound k
                                   (tr_schanuel_tensor_price_words k Bl n)
                                   (c * &n) (e * &n)
                                   (tr_schanuel_tensor_price_obj_pow k
                                      (tr_schanuel_tensor_price_raw_obj k r) n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  MP_TAC(INST [`e / &8`,`d:real`] (SPEC_ALL TR_SCHANUEL_TENSOR_HEIGHT_STOCK)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:num#((S)layout#(idx->A))#int->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `d0:real` (LABEL_TAC "STOCK"))))) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_HEIGHT_WITHDRAW) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Bl:num#((S)layout#(idx->A))->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `tr_schanuel_tensor_height_local_index (k:A ring)`
    TR_TENSOR_BITS_NONNEG) THEN DISCH_TAC THEN
  MP_TAC(SPEC `(abs d0 + tr_tensor_bits (tr_schanuel_tensor_height_local_index (k:A ring)) +
                &1) / (e / &8)` REAL_ARCH_SIMPLE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `abs d0 + tr_tensor_bits (tr_schanuel_tensor_height_local_index (k:A ring)) + &1
    <= &n * (e / &8)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tr_schanuel_tensor_price_raw]) THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_obj_pow k (tr_schanuel_tensor_price_raw_obj k r) n =
    tr_schanuel_tensor_price_raw_obj k
      (tr_tensor_layout_pow (FST(r:(S)layout#(idx->A))) n,
       tr_tensor_tpow k (SND r) n)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_HEIGHT_POWERS_RAW_POWER_LEMMA;
      TR_SCHANUEL_TENSOR_PRICE_RAW_POWER_OBJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_raw k
      (tr_tensor_layout_pow (FST(r:(S)layout#(idx->A))) n,
       tr_tensor_tpow k (SND r) n)`
  ASSUME_TAC THENL
   [REWRITE_TAC[tr_schanuel_tensor_price_raw; TR_TENSOR_TPOW_APPLY;
                RING_PRODUCT];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_TESTS_TICKET THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `e * &n = e / &2 * &n + e / &2 * &n` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_TESTS_TRANS THEN
  EXISTS_TAC `tr_schanuel_tensor_price_words k
                (Al:num#((S)layout#(idx->A))->bool) n` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_dual_bound];
    ALL_TAC] THEN
  X_GEN_TAC `w:idx->A` THEN STRIP_TAC THEN
  REMOVE_THEN "STOCK" (MP_TAC o SPECL [`n:num`;
    `tr_schanuel_tensor_price_raw_obj k
       (tr_tensor_layout_pow (FST(r:(S)layout#(idx->A))) n,(w:idx->A))`]) THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_height_has_span_bound] THEN
  DISCH_THEN(MP_TAC o SPECL [`tr_tensor_layout_pow (FST(r:(S)layout#(idx->A))) n`;
                             `w:idx->A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_TESTS_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`tr_schanuel_tensor_price_words k (Bl:num#((S)layout#(idx->A))->bool) n`;
    `c * &n`;
    `(&n * (e / &8) + d0) +
     (tr_tensor_bits (tr_schanuel_tensor_height_local_index (k:A ring)) +
      (&n * (e / &8) + d0))`] THEN
  ASM_REWRITE_TAC[SUBSET_REFL; REAL_LE_REFL] THEN CONJ_TAC THENL
   [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_SPAN_BOUND_EXIT THEN
  MAP_EVERY EXISTS_TAC
   [`&n * a + &n * (e / &8) + d0`;
    `tr_schanuel_tensor_height_issues (M:num#((S)layout#(idx->A))#int->bool) n`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_schanuel_tensor_price_raw; FST; SND]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POS; REAL_LT_IMP_LE];
    REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW; TR_TENSOR_BITS_FUN] THEN
    SUBGOAL_THEN
     `&n * (a + e / &2 + c + &2 * tr_tensor_bits (tr_tensor_layout_fmt
        (FST(r:(S)layout#(idx->A))))) <= &0`
    MP_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM (SPEC `&n` REAL_MUL_RZERO)] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS];
      ASM_REAL_ARITH_TAC];
    ASM_SMT_TAC[]]);;
