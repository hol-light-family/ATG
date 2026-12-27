(* ========================================================================= *)
(* Span compression for symmetric tensors and the Zariski price lemma. A     *)
(* tensor on words of length n is symmetric if it is invariant under         *)
(* permutations of the letters; tensor powers are symmetric; a symmetric     *)
(* tensor is a function of the type (letter counts) of the word; a           *)
(* combination of symmetric tensors is a combination of at most              *)
(* (n + 1) EXP (card letters) of them, hence of 2 rpow (e n) of them for     *)
(* large n; so price sublevels are Zariski closed                            *)
(* (TR_TENSOR_TP_OF_MEM_ZCL).                                                *)
(*                                                                           *)
(*   tr_tensor_is_symmetric X n TT    the tensor TT on the words of length   *)
(*                                    n over X is symmetric                  *)
(*                                                                           *)
(* Encoding (as in Tensor/tr_tensor_price_sums.ml and                        *)
(* Tensor/tr_shared_power_span.ml).                                          *)
(* - Words of length n over a finite set of letters are the points of the    *)
(*   format ixpow X n of a finite set X of idx, letter j of w being ixapp    *)
(*   at the numbers below n; tensors are TT:idx->A on ixpow X n. The word    *)
(*   w with its letters permuted is the code ixfun of the letters at e j,    *)
(*   for a bijection e of the numbers below n. The type of a word is         *)
(*   tr_tensor_word_type n of the letter function                            *)
(*   (Tensor/tr_tensor_price_sums.ml).                                       *)
(* - Coefficients: a field k:A ring, values in the carrier. That a tensor    *)
(*   is a combination of tensors of a family is explicit, as in              *)
(*   Tensor/tr_shared_power_span.ml: a finite set Fs of tensors of the       *)
(*   family with coefficients c in the carrier, agreeing on ixpow X n with   *)
(*   the combination. The compressed families of TR_TENSOR_COMPRESS_SPAN and *)
(*   TR_TENSOR_EVENTUALLY_COMPRESS are finite subsets Gs of the family       *)
(*   (their sizes are CARD Gs and tr_tensor_bits Gs).                        *)
(* - For large n is written ?N. !n. N <= n ==> ... .                         *)
(* - TR_TENSOR_TP_OF_MEM_ZCL: the Zariski closure of A in the functions on   *)
(*   the finite format of L is                                               *)
(*   tr_zcl complex_ring (tr_tensor_layout_fmt L) A of                       *)
(*   Tensor/tr_shared_zariski_curve.ml; the distance d is explicit.          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "Tensor/tr_tensor_price_sums.ml";;
needs "Tensor/tr_shared_power_span.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Symmetric tensors.                                                        *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_is_symmetric = new_definition
 `tr_tensor_is_symmetric (X:idx->bool) (n:num) (TT:idx->A) <=>
    !e w. BIJ e {j | j < n} {j | j < n} /\ w IN ixpow X n
          ==> TT (ixfun {j | j < n} (\j. ixapp {j | j < n} w (e j))) = TT w`;;

let TR_TENSOR_DUAL_SYMMETRIC_PRODUCT_BIJ_LEMMA = prove
 (`!(k:A ring) (e:K->K) s (h:K->A).
        BIJ e s s ==> ring_product k s h = ring_product k s (\j. h (e j))`,
  MATCH_ACCEPT_TAC TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_PRODUCT_BIJ_LEMMA);;

let TR_TENSOR_IS_SYMMETRIC_TPOW = prove
 (`!(k:A ring) X (x:idx->A) n.
        tr_tensor_is_symmetric X n (tr_tensor_tpow k x n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_is_symmetric; TR_TENSOR_TPOW_APPLY] THEN
  ASM_SMT_TAC[FINITE_NUMSEG_LT; RING_PRODUCT_EQ; TR_BASIC_IXAPP_IXFUN;
    TR_TENSOR_DUAL_SYMMETRIC_PRODUCT_BIJ_LEMMA]);;

let TR_TENSOR_IS_SYMMETRIC_FACTOR = prove
 (`!X n (TT:idx->A).
        tr_tensor_is_symmetric X n TT
        ==> ?f. !w. w IN ixpow X n
                    ==> TT w =
                        f (tr_tensor_word_type n (\j. ixapp {j | j < n} w j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_is_symmetric] THEN DISCH_TAC THEN
  EXISTS_TAC `\h. (TT:idx->A) (@w. w IN ixpow X n /\
                     tr_tensor_word_type n (\j. ixapp {j:num | j < n} w j) = h)` THEN
  X_GEN_TAC `w:idx` THEN DISCH_TAC THEN BETA_TAC THEN
  ABBREV_TAC `w' = @w'. w' IN ixpow X n /\
                   tr_tensor_word_type n (\j. ixapp {j:num | j < n} w' j) =
                   tr_tensor_word_type n (\j. ixapp {j | j < n} w j)` THEN
  SUBGOAL_THEN
   `w' IN ixpow X n /\
    tr_tensor_word_type n (\j. ixapp {j:num | j < n} w' j) =
    tr_tensor_word_type n (\j. ixapp {j | j < n} w j)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w'" THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `e:num->num` STRIP_ASSUME_TAC o BETA_RULE o
    MATCH_MP TR_TENSOR_PERM_OF_WORD_TYPE_EQ o SYM) THEN
  SUBGOAL_THEN `w = ixfun {j:num | j < n} (\j. ixapp {j | j < n} w' (e j))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `ixfun {j:num | j < n} (ixapp {j | j < n} w)` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_IXFUN_IXAPP; ixpow; FINITE_NUMSEG_LT];
      ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM]];
    ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Span compression.                                                         *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DUAL_SYMMETRIC_SUM_EXPAND_LEMMA = prove
 (`!(k:A ring) (s:C->bool) (c:C->A) (u:C->A) (v:C->A) (a:A) (b:A).
        FINITE s /\
        (!i. i IN s ==> c i IN ring_carrier k /\ u i IN ring_carrier k /\
                        v i IN ring_carrier k) /\
        a IN ring_carrier k /\ b IN ring_carrier k
        ==> ring_sum k s (\i. ring_mul k (c i)
                                (ring_sub k (u i) (ring_mul k (ring_mul k (v i) a) b))) =
            ring_sub k (ring_sum k s (\i. ring_mul k (c i) (u i)))
                       (ring_mul k (ring_mul k (ring_sum k s (\i. ring_mul k (c i) (v i)))
                                               a) b)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k s (\i:C. ring_sub k (ring_mul k ((c:C->A) i) ((u:C->A) i))
                           (ring_mul k (ring_mul k (c i) ((v:C->A) i))
                                       (ring_mul k (a:A) b)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:C` THEN DISCH_TAC THEN BETA_TAC THEN
    RING_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_SUM_SUB; RING_MUL; RING_SUM_RMUL; RING_MUL_ASSOC; RING_SUM]);;

let TR_TENSOR_DUAL_SYMMETRIC_COMPRESS_LEMMA = prove
 (`!(k:A ring) (W:B->bool).
        field k /\ FINITE W
        ==> !(Is:C->bool) (Fm:C->B->A) c.
              FINITE Is /\
              (!i w. i IN Is /\ w IN W ==> Fm i w IN ring_carrier k) /\
              (!i. i IN Is ==> c i IN ring_carrier k)
              ==> ?G c'. G SUBSET Is /\ CARD G <= CARD W /\
                         (!i. i IN G ==> c' i IN ring_carrier k) /\
                         !w. w IN W
                             ==> ring_sum k Is (\i. ring_mul k (c i) (Fm i w)) =
                                 ring_sum k G (\i. ring_mul k (c' i) (Fm i w))`,
  GEN_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `FINITE (W:B->bool)` THEN SPEC_TAC(`W:B->bool`, `W:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `{}:C->bool` THEN EXISTS_TAC `c:C->A` THEN
    REWRITE_TAC[EMPTY_SUBSET; CARD_CLAUSES; LE_REFL; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`h:B`; `W:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i IN Is ==> (Fm:C->B->A) i h IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[IN_INSERT]; ALL_TAC] THEN
  ASM_CASES_TAC `!i. i IN Is ==> (Fm:C->B->A) i h = ring_0 k` THENL
   [REMOVE_THEN "ih" (MP_TAC o SPECL [`Is:C->bool`; `Fm:C->B->A`; `c:C->A`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[IN_INSERT]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `G:C->bool` (X_CHOOSE_THEN `c':C->A`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`G:C->bool`; `c':C->A`] THEN
    ASM_SMT_TAC[CARD_CLAUSES; RING_SUM_EQ_0; RING_MUL_RZERO];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `i0:C` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  ABBREV_TAC `a = ring_inv k ((Fm:C->B->A) i0 h)` THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\
                ring_mul k ((Fm:C->B->A) i0 h) a = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
    ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL
   [`(Is:C->bool) DELETE i0`;
    `\i w. ring_sub k ((Fm:C->B->A) i w)
                      (ring_mul k (ring_mul k (Fm i h) (a:A)) (Fm i0 w))`;
    `c:C->A`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[RING_MUL; IN_INSERT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:C->bool` (X_CHOOSE_THEN `c'':C->A`
    STRIP_ASSUME_TAC) o BETA_RULE) THEN
  SUBGOAL_THEN `FINITE (G:C->bool) /\ ~((i0:C) IN G) /\ G SUBSET Is`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC
   `e0 = ring_add k ((c:C->A) i0)
      (ring_mul k (ring_sub k (ring_sum k ((Is:C->bool) DELETE i0)
                       (\i. ring_mul k (c i) ((Fm:C->B->A) i h)))
                    (ring_sum k G (\i. ring_mul k ((c'':C->A) i) (Fm i h))))
                  (a:A))` THEN
  SUBGOAL_THEN `(e0:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_SUB; RING_SUM; RING_ADD; RING_MUL];
    ALL_TAC] THEN
  EXISTS_TAC `(i0:C) INSERT G` THEN
  EXISTS_TAC `\i. if i = i0 then (e0:A) else (c'':C->A) i` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM SET_TAC[];
    ASM_SIMP_TAC[CARD_CLAUSES] THEN ASM_ARITH_TAC;
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sum k ((Is:C->bool) DELETE i0)
      (\i. ring_mul k ((c:C->A) i)
             (ring_sub k ((Fm:C->B->A) i w)
                (ring_mul k (ring_mul k (Fm i h) (a:A)) (Fm i0 w)))) =
    ring_sum k G
      (\i. ring_mul k ((c'':C->A) i)
             (ring_sub k (Fm i w)
                (ring_mul k (ring_mul k (Fm i h) a) (Fm i0 w))))`
  MP_TAC THENL
   [UNDISCH_TAC `(w:B) IN h INSERT W` THEN REWRITE_TAC[IN_INSERT] THEN
    STRIP_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    TRANS_TAC EQ_TRANS `ring_0 k:A` THEN CONJ_TAC THENL
     [ALL_TAC; CONV_TAC SYM_CONV] THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `i:C` THEN STRIP_TAC THEN
    (SUBGOAL_THEN `(i:C) IN Is` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC]) THEN
    SUBGOAL_THEN
     `ring_sub k ((Fm:C->B->A) i h)
        (ring_mul k (ring_mul k (Fm i h) (a:A)) (Fm i0 h)) = ring_0 k`
     (fun th -> ASM_SIMP_TAC[th; RING_MUL_RZERO]) THEN
    MP_TAC(RING_RULE
     `!x y z. x IN ring_carrier (k:A ring) /\ y IN ring_carrier k /\
              z IN ring_carrier k /\ ring_mul k z y = ring_1 k
              ==> ring_sub k x (ring_mul k (ring_mul k x y) z) = ring_0 k`) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(Is:C->bool) DELETE i0`; `c:C->A`;
                 `\i. (Fm:C->B->A) i w`; `\i. (Fm:C->B->A) i h`; `a:A`;
                 `(Fm:C->B->A) i0 w`] TR_TENSOR_DUAL_SYMMETRIC_SUM_EXPAND_LEMMA) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:C->bool`; `c'':C->A`;
                 `\i. (Fm:C->B->A) i w`; `\i. (Fm:C->B->A) i h`; `a:A`;
                 `(Fm:C->B->A) i0 w`] TR_TENSOR_DUAL_SYMMETRIC_SUM_EXPAND_LEMMA) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE];
    DISCH_THEN SUBST1_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(Is:C->bool) = i0 INSERT (Is DELETE i0)`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_DELETE; IN_DELETE; RING_MUL] THEN
  SUBGOAL_THEN
   `ring_sum k G (\i. ring_mul k (if i = i0 then (e0:A) else (c'':C->A) i)
                                 ((Fm:C->B->A) i w)) =
    ring_sum k G (\i. ring_mul k (c'' i) (Fm i w))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ];
    ALL_TAC] THEN
  EXPAND_TAC "e0" THEN RING_TAC THEN ASM_SIMP_TAC[RING_SUM; RING_INV]);;

let TR_TENSOR_DUAL_SYMMETRIC_WORD_TYPE_IN_LEMMA = prove
 (`!X n z.
        z IN ixpow X n
        ==> tr_tensor_word_type n (\j. ixapp {j | j < n} z j) IN
            {a:idx->num | !i. if i IN X then a i <= n else a i = 0}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:idx` THEN
  COND_CASES_TAC THEN REWRITE_TAC[TR_TENSOR_WORD_TYPE_LE; tr_tensor_word_type] THEN
  SUBGOAL_THEN `{j:num | j < n /\ ixapp {j:num | j < n} z j = i} = {}`
    (fun th -> REWRITE_TAC[th; CARD_CLAUSES]) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`{j:num | j < n}`; `\j:num. (X:idx->bool)`; `z:idx`; `j:num`]
    TR_BASIC_IXAPP_IN_IXPI) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ixpow]) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]);;

let TR_TENSOR_COMPRESS_SPAN = prove
 (`!(k:A ring) X n (As:(idx->A)->bool) Fs c U.
        field k /\ FINITE X /\
        (!T'. T' IN As
              ==> tr_tensor_is_symmetric X n T' /\
                  !w. w IN ixpow X n ==> T' w IN ring_carrier k) /\
        FINITE Fs /\ Fs SUBSET As /\
        (!T'. T' IN Fs ==> c T' IN ring_carrier k) /\
        (!w. w IN ixpow X n
             ==> U w = ring_sum k Fs (\T'. ring_mul k (c T') (T' w)))
        ==> ?Gs c'. FINITE Gs /\ Gs SUBSET As /\
                    CARD Gs <= (n + 1) EXP CARD X /\
                    (!T'. T' IN Gs ==> c' T' IN ring_carrier k) /\
                    (!w. w IN ixpow X n
                         ==> U w = ring_sum k Gs (\T'. ring_mul k (c' T') (T' w)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!T'. ?f. T' IN As
             ==> !w. w IN ixpow X n
                     ==> (T':idx->A) w =
                         f (tr_tensor_word_type n (\j. ixapp {j:num | j < n} w j))`
  MP_TAC THENL
   [ASM_MESON_TAC[TR_TENSOR_IS_SYMMETRIC_FACTOR];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `fac:(idx->A)->(idx->num)->A`) THEN
  ABBREV_TAC `Wt = IMAGE (\w. tr_tensor_word_type n (\j. ixapp {j:num | j < n} w j))
                         (ixpow X n)` THEN
  MP_TAC(ISPECL [`k:A ring`; `Wt:(idx->num)->bool`; `Fs:(idx->A)->bool`;
                 `fac:(idx->A)->(idx->num)->A`; `c:(idx->A)->A`]
    (REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
       TR_TENSOR_DUAL_SYMMETRIC_COMPRESS_LEMMA)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "Wt" THEN ASM_SIMP_TAC[FINITE_IMAGE; TR_BASIC_FINITE_IXPOW];
      ALL_TAC] THEN
    EXPAND_TAC "Wt" THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Gs:(idx->A)->bool` (X_CHOOSE_THEN `c':(idx->A)->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq")))))) THEN
  MAP_EVERY EXISTS_TAC [`Gs:(idx->A)->bool`; `c':(idx->A)->A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET];
    ASM_SMT_TAC[];
    TRANS_TAC LE_TRANS `CARD (Wt:(idx->num)->bool)` THEN
    MP_TAC(ISPECL [`X:idx->bool`; `n:num`] TR_TENSOR_PRICE_SUMS_TYPES_LEMMA) THEN
    ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "Wt" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE;
      TR_TENSOR_DUAL_SYMMETRIC_WORD_TYPE_IN_LEMMA];
    ALL_TAC] THEN
  X_GEN_TAC `w:idx` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (Fs:(idx->A)->bool)
      (\T'. ring_mul k ((c:(idx->A)->A) T')
              ((fac:(idx->A)->(idx->num)->A) T'
                 (tr_tensor_word_type n (\j. ixapp {j:num | j < n} w j))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ];
    ALL_TAC] THEN
  REMOVE_THEN "eq" (MP_TAC o SPEC
    `tr_tensor_word_type n (\j. ixapp {j:num | j < n} w j)`) THEN
  ASM_SMT_TAC[IN_IMAGE; RING_SUM_EQ]);;

let TR_TENSOR_EVENTUALLY_COMPRESS = prove
 (`!(k:A ring) X e.
        field k /\ FINITE X /\ &0 < e
        ==> ?N. !n. N <= n
                    ==> !(As:(idx->A)->bool) Fs c U.
                          (!T'. T' IN As
                                ==> tr_tensor_is_symmetric X n T' /\
                                    !w. w IN ixpow X n
                                        ==> T' w IN ring_carrier k) /\
                          FINITE Fs /\ Fs SUBSET As /\
                          (!T'. T' IN Fs ==> c T' IN ring_carrier k) /\
                          (!w. w IN ixpow X n
                               ==> U w = ring_sum k Fs
                                           (\T'. ring_mul k (c T') (T' w)))
                          ==> ?Gs c'. FINITE Gs /\ Gs SUBSET As /\
                                      tr_tensor_bits Gs <= e * &n /\
                                      (!T'. T' IN Gs
                                            ==> c' T' IN ring_carrier k) /\
                                      (!w. w IN ixpow X n
                                           ==> U w = ring_sum k Gs
                                                (\T'. ring_mul k (c' T')
                                                                 (T' w)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`CARD (X:idx->bool)`; `e:real`] TR_TENSOR_EVENTUALLY_POLY_LE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
  DISCH_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_COMPRESS_SPAN) THEN
  ASM_SMT_TAC[tr_tensor_bits; REAL_LE_MUL; TR_TENSOR_BITS_LE_IFF;
    REAL_OF_NUM_POW]);;

(* ------------------------------------------------------------------------- *)
(* Price sublevels are Zariski closed.                                       *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_TP_OF_MEM_ZCL = prove
 (`!(d:S#S->real) (L:(S)layout) p (A:(idx->complex)->bool) U.
        (!TT. TT IN A ==> tr_tensor_tp d L TT p) /\
        U IN tr_zcl complex_ring (tr_tensor_layout_fmt L) A
        ==> tr_tensor_tp d L U p`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:idx->complex`,`:B`] TR_TENSOR_TP_OF_BLOCKS) THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `tr_tensor_layout_fmt (L:(S)layout)`; `e:real`]
    TR_TENSOR_EVENTUALLY_COMPRESS) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; TR_TENSOR_LAYOUT_FINITE] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `MAX N 1`) THEN
  REWRITE_TAC[ARITH_RULE `N <= MAX N 1`] THEN
  ABBREV_TAC `n = MAX N 1` THEN
  SUBGOAL_THEN `0 < n` ASSUME_TAC THENL [EXPAND_TAC "n" THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `tr_tensor_layout_fmt (L:(S)layout)`;
                 `A:(idx->complex)->bool`; `U:idx->complex`; `n:num`]
    TR_TENSOR_TPOW_MEM_SPAN_OF_ZCL) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; TR_TENSOR_LAYOUT_FINITE;
                  COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `Fs:(idx->complex)->bool`
    (X_CHOOSE_THEN `c:(idx->complex)->complex` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`IMAGE (\y. tr_tensor_tpow complex_ring y n) (A:(idx->complex)->bool)`;
    `IMAGE (\y. tr_tensor_tpow complex_ring y n) (Fs:(idx->complex)->bool)`;
    `\T'. ring_sum complex_ring
            {y | y IN Fs /\ tr_tensor_tpow complex_ring y n = T'}
            (c:(idx->complex)->complex)`;
    `tr_tensor_tpow complex_ring (U:idx->complex) n`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_SUBSET; FORALL_IN_IMAGE;
                 TR_TENSOR_IS_SYMMETRIC_TPOW] THEN
    X_GEN_TAC `w:idx` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
       (ISPECL [`complex_ring`; `\y:idx->complex. tr_tensor_tpow complex_ring y n`]
         RING_SUM_IMAGE_GEN) o lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_RING_CLAUSES] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `T':idx->complex` THEN DISCH_TAC THEN
    BETA_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum complex_ring
        {y | y IN Fs /\ tr_tensor_tpow complex_ring y n = (T':idx->complex)}
        (\y. ring_mul complex_ring ((c:(idx->complex)->complex) y) (T' w))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM];
      ASM_SIMP_TAC[RING_SUM_RMUL; COMPLEX_RING_CLAUSES; IN_UNIV; FINITE_RESTRICT]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Gs:(idx->complex)->bool`
    (X_CHOOSE_THEN `c':(idx->complex)->complex` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `Gs:(idx->complex)->bool`;
                        `\T' x. (c':(idx->complex)->complex) T' * T' x`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `T':idx->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?y. y IN A /\ T' = tr_tensor_tpow complex_ring y n`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[TR_TENSOR_TP_MONO; TR_TENSOR_TP_TPOW; TR_TENSOR_TP_SMUL];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_POW; COMPLEX_RING_SUM]]);;
