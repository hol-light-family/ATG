(* ========================================================================= *)
(* Sign expansions. The constant-one tensor of a layout is spanned by few    *)
(* pure integral tensors, each contracting a given finite family of complex  *)
(* tensors without increasing its Frobenius norm (choice of signs by the     *)
(* parallelogram law, binary masks, products, pullbacks, pi and the leg      *)
(* decomposition). The power of a pure tensor is a combination of            *)
(* polynomially many pure zero-one masks                                     *)
(* (TR_SCHANUEL_TENSOR_HEIGHT_MASK_POW), and a pure restriction kernel at a  *)
(* power is a combination of few integral kernels benign on a given family   *)
(* (TR_SCHANUEL_TENSOR_HEIGHT_BENIGN_POWER).                                 *)
(*                                                                           *)
(*   tr_schanuel_tensor_height_sign_expansion L n   a sign expansion of the  *)
(*                                                  layout L with n terms    *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_layout_restrictions.ml).        *)
(* - Sums over the entries of a tensor are sums over the format              *)
(*   tr_tensor_layout_fmt L (vsum for complex values, sum for real values,   *)
(*   isum for integers, ring_sum in the field). The format of the pow        *)
(*   layout is ixpow (tr_tensor_layout_fmt L) n; a pair (x,y) of the product *)
(*   of powers is ixpair x y and the component x j is ixapp at the numbers   *)
(*   below n. Integer tensors are idx -> int; their purity is over           *)
(*   integer_ring; the cast of an integer into the field is ring_of_int k,   *)
(*   into the complex numbers Cx(real_of_int .).                             *)
(* - tr_schanuel_tensor_height_sign_expansion quantifies over the families   *)
(*   of complex tensors indexed by finite sets Is of idx (a definition       *)
(*   cannot quantify over types);                                            *)
(*   TR_SCHANUEL_TENSOR_HEIGHT_SIGN_EXPANSION_ANY gives the families indexed *)
(*   by finite sets of any type. The coefficients are num -> int functions   *)
(*   on the numbers below n.                                                 *)
(* - The sites are a finite site set Js containing the supports (the number  *)
(*   of sites is CARD Js), as in Tensor/tr_tensor_tropical_laws.ml; the      *)
(*   field is a ring k:A ring (no inverses are used).                        *)
(* - The index sets that the theorems provide (Bs in                         *)
(*   TR_SCHANUEL_TENSOR_HEIGHT_MASK_POW, Jb in                               *)
(*   TR_SCHANUEL_TENSOR_HEIGHT_BENIGN_POWER) are finite sets of idx; the     *)
(*   coefficients c lie in the carrier.                                      *)
(* - TR_SCHANUEL_TENSOR_HEIGHT_TINT_SIGN and _TINT_MASK are stated for sets  *)
(*   of any type (_TINT_MASK inside a finite universe U).                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "Tensor/tr_tensor_layout_restrictions.ml";;
needs "Tensor/tr_tensor_price_sums.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Sign expansions.                                                          *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_height_sign_expansion = new_definition
 `tr_schanuel_tensor_height_sign_expansion (L:(S)layout) (n:num) <=>
    !(Is:idx->bool) (f:idx->idx->complex).
      FINITE Is
      ==> ?(c:num->int) (d:num->idx->int).
            (!x. x IN tr_tensor_layout_fmt L
                 ==> isum {j | j < n} (\j. c j * d j x) = &1) /\
            (!j. j < n
                 ==> tr_tensor_layout_pure integer_ring L (d j) /\
                     sum Is (\i. norm(vsum (tr_tensor_layout_fmt L)
                                       (\x. Cx(real_of_int(d j x)) * f i x))
                                 pow 2) <=
                     sum Is (\i. sum (tr_tensor_layout_fmt L)
                                   (\x. norm(f i x) pow 2)))`;;

let TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_SUM_BIJ_LEMMA = prove
 (`!(e:A->B) J' J (h:B->real).
     BIJ e J' J /\ FINITE J' ==> sum J h = sum J' (\i. h (e i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `J = IMAGE (e:A->B) J'` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o lhand o snd) THEN
  ASM_REWRITE_TAC[o_DEF]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_VSUM_BIJ_LEMMA = prove
 (`!(e:A->B) J' J (h:B->real^N).
     BIJ e J' J /\ FINITE J' ==> vsum J h = vsum J' (\i. h (e i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `J = IMAGE (e:A->B) J'` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
  ASM_REWRITE_TAC[o_DEF]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_BIJ_INVERSE_LEMMA = prove
 (`!(f:A->B) s t.
        BIJ f s t
        ==> ?g. (!y. y IN t ==> g y IN s /\ f (g y) = y) /\
                (!x. x IN s ==> g (f x) = x)`,
  ASM_SMT_TAC[BIJ; INJ; SURJ]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_ISUM_LT_SUC_LEMMA = prove
 (`!(f:num->int) n.
        isum {j | j < SUC n} f = f 0 + isum {j | j < n} (\j. f (SUC j))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{j:num | j < SUC n} = 0 INSERT IMAGE SUC {j | j < n}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; num_CASES];
    ALL_TAC] THEN
  SIMP_TAC[ISUM_CLAUSES; FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
  ASM_SMT_TAC[IN_IMAGE; INTEGER_RING_SUM; RING_SUM_IMAGE; o_DEF]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_ISUM_LMUL_LEMMA = prove
 (`!(s:A->bool) (f:A->int) c.
        FINITE s ==> isum s (\x. c * f x) = c * isum s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INTEGER_RING_SUM] THEN
  MP_TAC(ISPECL [`integer_ring`; `f:A->int`; `c:int`; `s:A->bool`]
    RING_SUM_LMUL) THEN
  ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_ISUM_EQ_LEMMA = prove
 (`!(s:A->bool) (f:A->int) g.
        (!x. x IN s ==> f x = g x) ==> isum s f = isum s g`,
  MATCH_ACCEPT_TAC ISUM_EQ);;

let TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_ISUM_MOD_DIV_LEMMA = prove
 (`!(G:num->num->int) a b.
        isum {t | t < a * b} (\t. G (t MOD a) (t DIV a)) =
        isum {j | j < b} (\j. isum {i | i < a} (\i. G i j))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; CONJUNCT1 LT; EMPTY_GSPEC; ISUM_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `a * SUC b = a * b + a`; GSYM INTEGER_RING_SUM; RING_SUM_NUMSEG_LT_ADD;
    RING_SUM_CLAUSES_NUMSEG_LT] THEN
  REWRITE_TAC[INTEGER_RING_SUM; INTEGER_RING; IN_UNIV] THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_ISUM_EQ_LEMMA; DIVMOD_UNIQ]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_PARALLELOGRAM_LEMMA = prove
 (`!w z:real^N. norm(w + z) pow 2 + norm(--w + z) pow 2 =
                &2 * norm(z) pow 2 + &2 * norm(w) pow 2`,
  ASM_SMT_TAC[NORM_POW_2; DOT_RADD; DOT_RNEG; DOT_SYM]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_SUM_IXPROD_LEMMA = prove
 (`!X Y (H:idx->real).
        FINITE X /\ FINITE Y
        ==> sum (ixprod X Y) H = sum X (\x. sum Y (\y. H (ixpair x y)))`,
  MATCH_ACCEPT_TAC TR_BASIC_SUM_IXPROD);;

let TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_STEP_LEMMA = prove
 (`!(Is:B->bool) (z:B->complex) (w:B->complex).
        FINITE Is
        ==> ?e:int. (e = &1 \/ e = -- &1) /\
                    sum Is (\i. norm(Cx(real_of_int e) * w i + z i) pow 2) <=
                    sum Is (\i. norm(z i) pow 2) + sum Is (\i. norm(w i) pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `sum Is (\i:B. norm((w:B->complex) i + z i) pow 2) +
    sum Is (\i. norm(--(w i) + (z:B->complex) i) pow 2) =
    &2 * sum Is (\i. norm(z i) pow 2) + &2 * sum Is (\i. norm(w i) pow 2)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_ADD; SUM_LMUL; SUM_EQ; TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_PARALLELOGRAM_LEMMA];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `sum Is (\i:B. norm((w:B->complex) i + z i) pow 2) <=
    sum Is (\i. norm((z:B->complex) i) pow 2) + sum Is (\i. norm(w i) pow 2)` THENL
   [EXISTS_TAC `&1:int` THEN
    ASM_REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LID];
    EXISTS_TAC `-- &1:int` THEN
    REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG; COMPLEX_MUL_LNEG;
                COMPLEX_MUL_LID] THEN
    ASM_REAL_ARITH_TAC]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SIGN_EXPANSION_ANY = prove
 (`!(L:(S)layout) n (Is:B->bool) (f:B->idx->complex).
        tr_schanuel_tensor_height_sign_expansion L n /\ FINITE Is
        ==> ?(c:num->int) (d:num->idx->int).
              (!x. x IN tr_tensor_layout_fmt L
                   ==> isum {j | j < n} (\j. c j * d j x) = &1) /\
              (!j. j < n
                   ==> tr_tensor_layout_pure integer_ring L (d j) /\
                       sum Is (\i. norm(vsum (tr_tensor_layout_fmt L)
                                         (\x. Cx(real_of_int(d j x)) * f i x))
                                   pow 2) <=
                       sum Is (\i. sum (tr_tensor_layout_fmt L)
                                     (\x. norm(f i x) pow 2)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_sign_expansion] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `en:idx->B` o MATCH_MP TR_TENSOR_ENUM_LEMMA) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`ixnums (CARD (Is:B->bool))`;
                                `\i:idx. (f:B->idx->complex) ((en:idx->B) i)`]) THEN
  ASM_SMT_TAC[TR_BASIC_FINITE_IXNUMS; TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_SUM_BIJ_LEMMA]);;

let TR_SCHANUEL_TENSOR_HEIGHT_TINT_SIGN = prove
 (`!(Is:B->bool) (f:B->C->complex) (s:C->bool).
        FINITE Is /\ FINITE s
        ==> ?sg:C->int.
              (!x. sg x = &1 \/ sg x = -- &1) /\
              sum Is (\i. norm(vsum s (\x. Cx(real_of_int(sg x)) * f i x))
                          pow 2) <=
              sum Is (\i. sum s (\x. norm(f i x) pow 2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`s:C->bool`,`s:C->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [EXISTS_TAC `\x:C. &1:int` THEN
    REWRITE_TAC[VSUM_CLAUSES; SUM_CLAUSES; NORM_0; REAL_POW_2;
                REAL_MUL_LZERO; REAL_LE_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:C`; `s:C->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `sg:C->int` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`Is:B->bool`;
                 `\i:B. vsum s (\x:C. Cx(real_of_int(sg x)) * f i x)`;
                 `\i:B. (f:B->C->complex) i a`]
    TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_STEP_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  EXISTS_TAC `\y:C. if y = a then (e:int) else sg y` THEN CONJ_TAC THENL
   [GEN_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; SUM_CLAUSES] THEN
  SUBGOAL_THEN
   `!i:B. vsum s (\x:C. Cx(real_of_int(if x = a then (e:int) else sg x)) *
                        f i x) =
          vsum s (\x. Cx(real_of_int(sg x)) * f i x)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[VSUM_EQ];
    ALL_TAC] THEN
  ASM_SMT_TAC[SUM_ADD]);;

let TR_SCHANUEL_TENSOR_HEIGHT_TINT_MASK = prove
 (`!(Is:B->bool) (f:B->C->complex) (U:C->bool) n s.
        FINITE Is /\ FINITE U /\ s SUBSET U /\ CARD s < 2 EXP n
        ==> ?(c:num->int) (d:num->C->int).
              (!x. x IN U
                   ==> isum {j | j < n} (\j. c j * d j x) =
                       if x IN s then &1 else &0) /\
              (!j. j < n
                   ==> sum Is (\i. norm(vsum U (\x. Cx(real_of_int(d j x)) *
                                                    f i x)) pow 2) <=
                       sum Is (\i. sum U (\x. norm(f i x) pow 2)))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [X_GEN_TAC `s:C->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `s:C->bool = {}` SUBST_ALL_TAC THENL
     [ASM_SMT_TAC[CARD_EQ_0; FINITE_SUBSET];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LT; EMPTY_GSPEC; ISUM_CLAUSES; NOT_IN_EMPTY];
    ALL_TAC] THEN
  X_GEN_TAC `s:C->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (s:C->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_HEIGHT_TINT_SIGN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:C->int` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `?(e:int) (t:C->bool).
       t SUBSET U /\ CARD t < 2 EXP n /\
       !x. x IN U
           ==> e * (if x IN s then sg x else &0) +
               &2 * (if x IN t then &1 else &0) =
               (if x IN s then &1 else &0)`
  STRIP_ASSUME_TAC THENL
   [ABBREV_TAC `P = {x:C | x IN s /\ (sg:C->int) x = &1}` THEN
    ABBREV_TAC `N = {x:C | x IN s /\ ~((sg:C->int) x = &1)}` THEN
    SUBGOAL_THEN `CARD(P:C->bool) + CARD(N:C->bool) = CARD(s:C->bool)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[CARD_UNION_EQ];
      ALL_TAC] THEN
    ASM_CASES_TAC `CARD(P:C->bool) < 2 EXP n` THENL
     [EXISTS_TAC `-- &1:int` THEN EXISTS_TAC `P:C->bool` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [EXPAND_TAC "P" THEN ASM SET_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `x:C` THEN DISCH_TAC THEN EXPAND_TAC "P" THEN
      ASM_SMT_TAC[];
      EXISTS_TAC `&1:int` THEN EXISTS_TAC `N:C->bool` THEN
      REPEAT CONJ_TAC THENL
       [EXPAND_TAC "N" THEN ASM SET_TAC[];
        ASM_SMT_TAC[EXP];
        ALL_TAC] THEN
      X_GEN_TAC `x:C` THEN DISCH_TAC THEN EXPAND_TAC "N" THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:C->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->int` (X_CHOOSE_THEN `d:num->C->int`
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  EXISTS_TAC `\j:num. if j = 0 then (e:int) else &2 * c (j - 1)` THEN
  EXISTS_TAC `\(j:num) (x:C). if j = 0 then (if x IN s then (sg:C->int) x else &0)
                              else d (j - 1) x` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_ISUM_LT_SUC_LEMMA; NOT_SUC; SUC_SUB1;
      GSYM INT_MUL_ASSOC; TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_ISUM_LMUL_LEMMA; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `j = 0` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `!i:B. vsum U (\x:C. Cx(real_of_int(if x IN s then sg x else &0)) * f i x) =
            vsum s (\x. Cx(real_of_int(sg x)) * f i x)`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      TRANS_TAC EQ_TRANS
       `vsum U (\x:C. if x IN s then Cx(real_of_int(sg x)) * (f:B->C->complex) i x
                      else vec 0)` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0; VSUM_EQ];
        REWRITE_TAC[GSYM VSUM_RESTRICT_SET] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        ASM SET_TAC[]];
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_TRANS; SUM_LE; SUM_SUBSET_SIMPLE; REAL_LE_POW_2];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let TR_SCHANUEL_TENSOR_HEIGHT_TINT_ATOM = prove
 (`!(s:S) X n.
        FINITE X /\ CARD X < 2 EXP n
        ==> tr_schanuel_tensor_height_sign_expansion
              (tr_tensor_layout_atom s X) n`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_height_sign_expansion; TR_TENSOR_LAYOUT_REL_ATOM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Is:idx->bool`; `f:idx->idx->complex`; `X:idx->bool`;
                 `n:num`; `X:idx->bool`] TR_SCHANUEL_TENSOR_HEIGHT_TINT_MASK) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PURE THEN EXISTS_TAC `s:S` THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_AT_ATOM; INTEGER_RING; IN_UNIV]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SIGN_EXPANSION_PROD = prove
 (`!(L:(S)layout) M a b.
        tr_schanuel_tensor_height_sign_expansion L a /\
        tr_schanuel_tensor_height_sign_expansion M b
        ==> tr_schanuel_tensor_height_sign_expansion
              (tr_tensor_layout_prod L M) (b * a)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_height_sign_expansion] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h") (LABEL_TAC "k")) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD] THEN
  REMOVE_THEN "k" (MP_TAC o SPECL
   [`ixprod (Is:idx->bool) (tr_tensor_layout_fmt (L:(S)layout))`;
    `\p y. (f:idx->idx->complex) (ixfst p) (ixpair (ixsnd p) y)`]) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_TENSOR_LAYOUT_FINITE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->int` (X_CHOOSE_THEN `d:num->idx->int`
    (CONJUNCTS_THEN2 (LABEL_TAC "kc") (LABEL_TAC "kd")))) THEN
  REMOVE_THEN "h" (MP_TAC o GEN `m:num` o C MP (ASSUME `FINITE(Is:idx->bool)`) o
    SPECL [`Is:idx->bool`;
           `\i x. vsum (tr_tensor_layout_fmt (M:(S)layout))
                    (\y. Cx(real_of_int((d:num->idx->int) m y)) *
                         (f:idx->idx->complex) i (ixpair x y))`]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->num->int` (X_CHOOSE_THEN
    `v:num->num->idx->int` (LABEL_TAC "hu"))) THEN
  EXISTS_TAC `\t. (c:num->int) (t DIV a) * (u:num->num->int) (t DIV a) (t MOD a)` THEN
  EXISTS_TAC `\t. tr_tensor_tmul integer_ring
                    ((v:num->num->idx->int) (t DIV a) (t MOD a))
                    ((d:num->idx->int) (t DIV a))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(b:num) * a = a * b` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_TENSOR_TMUL_APPLY; INTEGER_RING] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_ISUM_MOD_DIV_LEMMA] THEN
    TRANS_TAC EQ_TRANS `isum {j | j < b} (\j. (c:num->int) j * (d:num->idx->int) j y)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_ISUM_EQ_LEMMA THEN
      X_GEN_TAC `m:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      SIMP_TAC[INT_ARITH `((c:int) * u) * (v * d) = (c * d) * (u * v)`;
        TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_ISUM_LMUL_LEMMA; FINITE_NUMSEG_LT] THEN
      ASM_SMT_TAC[];
      USE_THEN "kc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `t:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `a:num = 0` THENL
   [UNDISCH_TAC `(t:num) < a * b` THEN ASM_REWRITE_TAC[MULT_CLAUSES; CONJUNCT1 LT];
    ALL_TAC] THEN
  ABBREV_TAC `m = t DIV a` THEN ABBREV_TAC `n = t MOD a` THEN
  SUBGOAL_THEN `(m:num) < b /\ (n:num) < a` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "n"] THEN ASM_SIMP_TAC[RDIV_LT_EQ; MOD_LT_EQ];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_TMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. vsum (ixprod (tr_tensor_layout_fmt (L:(S)layout))
                     (tr_tensor_layout_fmt (M:(S)layout)))
          (\x. Cx(real_of_int(tr_tensor_tmul integer_ring
                  ((v:num->num->idx->int) m n) ((d:num->idx->int) m) x)) *
               (f:idx->idx->complex) i x) =
        vsum (tr_tensor_layout_fmt L)
          (\x. Cx(real_of_int(v m n x)) *
               vsum (tr_tensor_layout_fmt M)
                 (\y. Cx(real_of_int(d m y)) * f i (ixpair x y)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[TR_TENSOR_VSUM_IXPROD_LEMMA; TR_TENSOR_LAYOUT_FINITE; VSUM_EQ;
     VSUM_COMPLEX_LMUL; TR_TENSOR_TMUL_APPLY; INTEGER_RING; int_mul_th; CX_MUL;
     COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum Is (\i. sum (tr_tensor_layout_fmt (L:(S)layout)) (\x. norm(vsum
    (tr_tensor_layout_fmt (M:(S)layout)) (\y. Cx(real_of_int((d:num->idx->int) m y)) *
    (f:idx->idx->complex) i (ixpair x y))) pow 2))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum (ixprod (Is:idx->bool) (tr_tensor_layout_fmt (L:(S)layout))) (\p.
    sum (tr_tensor_layout_fmt (M:(S)layout)) (\y. norm((f:idx->idx->complex) (ixfst p) (ixpair
    (ixsnd p) y)) pow 2))` THEN
  CONJ_TAC THENL
   [USE_THEN "kd" (fun th -> MP_TAC(CONJUNCT2(MP (SPEC `m:num` th)
      (ASSUME `(m:num) < b`)))) THEN
    SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_SUM_IXPROD_LEMMA;
             TR_TENSOR_LAYOUT_FINITE; TR_BASIC_IXPAIR;
             ASSUME `FINITE(Is:idx->bool)`];
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_SUM_IXPROD_LEMMA;
                 TR_TENSOR_LAYOUT_FINITE; TR_BASIC_IXPAIR; REAL_LE_REFL]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SIGN_EXPANSION_PULL = prove
 (`!(L:(S)layout) M b e.
        tr_schanuel_tensor_height_sign_expansion M b /\
        BIJ e (tr_tensor_layout_fmt L) (tr_tensor_layout_fmt M) /\
        tr_tensor_layout_local L M e
        ==> tr_schanuel_tensor_height_sign_expansion L b`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_height_sign_expansion] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `e':idx->idx` STRIP_ASSUME_TAC o
    MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_BIJ_INVERSE_LEMMA) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`Is:idx->bool`; `\i y. (f:idx->idx->complex) i ((e':idx->idx) y)`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->int` (X_CHOOSE_THEN `d:num->idx->int`
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  EXISTS_TAC `c:num->int` THEN
  EXISTS_TAC `\j x. (d:num->idx->int) j ((e:idx->idx) x)` THEN
  SUBGOAL_THEN `!x. x IN tr_tensor_layout_fmt (L:(S)layout)
                    ==> (e:idx->idx) x IN tr_tensor_layout_fmt (M:(S)layout)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BIJ; INJ]; ALL_TAC] THEN
  SUBGOAL_THEN `BIJ (e':idx->idx) (tr_tensor_layout_fmt (M:(S)layout))
                                  (tr_tensor_layout_fmt (L:(S)layout))`
  (LABEL_TAC "inv") THENL
   [ASM_SMT_TAC[BIJ; INJ; SURJ]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_PULL];
    ALL_TAC] THEN
  USE_THEN "inv" (fun th -> REWRITE_TAC(map
    (fun l -> MATCH_MP l (CONJ th (ISPEC `M:(S)layout` TR_TENSOR_LAYOUT_FINITE)))
    [TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_VSUM_BIJ_LEMMA;
     TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_SUM_BIJ_LEMMA])) THEN
  SUBGOAL_THEN
   `!i. vsum (tr_tensor_layout_fmt (M:(S)layout))
          (\y. Cx(real_of_int((d:num->idx->int) j ((e:idx->idx) ((e':idx->idx) y)))) *
               (f:idx->idx->complex) i (e' y)) =
        vsum (tr_tensor_layout_fmt M) (\y. Cx(real_of_int(d j y)) * f i (e' y))`
   (fun th -> ASM_SIMP_TAC[th]) THEN
  GEN_TAC THEN MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]);;

let TR_SCHANUEL_TENSOR_HEIGHT_TINT_SUBSINGLETON = prove
 (`!L:(S)layout.
        (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L
               ==> x = y)
        ==> tr_schanuel_tensor_height_sign_expansion L 1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_height_sign_expansion] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `\j:num. &1:int` THEN EXISTS_TAC `\(j:num) (x:idx). &1:int` THEN
  SUBGOAL_THEN `{j:num | j < 1} = {0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[ISUM_CLAUSES; FINITE_EMPTY; NOT_IN_EMPTY] THEN
  CONJ_TAC THENL [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[INTEGER_RING; IN_UNIV; TR_TENSOR_LAYOUT_PURE_CONST];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN BETA_TAC THEN
  REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LID] THEN
  SUBGOAL_THEN
   `tr_tensor_layout_fmt (L:(S)layout) = {} \/
    ?x0. tr_tensor_layout_fmt L = {x0}`
  STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[];
    ASM_REWRITE_TAC[VSUM_CLAUSES; SUM_CLAUSES; NORM_0] THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[VSUM_SING; SUM_SING]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_PI_INSERT_LEMMA = prove
 (`!(D:B->(S)layout) J i.
        FINITE J /\ ~(i IN J)
        ==> BIJ (\x. ixpair (ixapp (i INSERT J) x i)
                            (ixfun J (\j. ixapp (i INSERT J) x j)))
                (tr_tensor_layout_fmt (tr_tensor_layout_pi (i INSERT J) D))
                (tr_tensor_layout_fmt
                   (tr_tensor_layout_prod (D i) (tr_tensor_layout_pi J D))) /\
            tr_tensor_layout_local (tr_tensor_layout_pi (i INSERT J) D)
              (tr_tensor_layout_prod (D i) (tr_tensor_layout_pi J D))
              (\x. ixpair (ixapp (i INSERT J) x i)
                          (ixfun J (\j. ixapp (i INSERT J) x j)))`,
  REPEAT STRIP_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_PROD; FINITE_INSERT; IN_INSERT;
      TR_TENSOR_LAYOUT_LOCAL_EVAL; TR_TENSOR_LAYOUT_LOCAL_PI]] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_LAYOUT_REL_PROD; FINITE_INSERT; BIJ; INJ;
    SURJ; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IN_IXPI;
    IN_INSERT] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXFUN_EQ; TR_BASIC_IXPI_EXT; FINITE_INSERT];
    ALL_TAC] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD] THEN
  MAP_EVERY X_GEN_TAC [`u:idx`; `w:idx`] THEN STRIP_TAC THEN
  EXISTS_TAC `ixfun ((i:B) INSERT J) (\j. if j = i then u else ixapp J w j)` THEN
  ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; FINITE_INSERT; TR_BASIC_IXAPP_IXFUN;
               IN_INSERT; TR_BASIC_IXPAIR] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ixfun (J:B->bool) (ixapp J w)` THEN
  ASM_SMT_TAC[TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IXFUN; FINITE_INSERT; TR_BASIC_IXFUN_IXAPP]);;

let TR_SCHANUEL_TENSOR_HEIGHT_TINT_PI = prove
 (`!(J:B->bool) (D:B->(S)layout) b.
        FINITE J /\
        (!i. i IN J ==> tr_schanuel_tensor_height_sign_expansion (D i) b)
        ==> tr_schanuel_tensor_height_sign_expansion
              (tr_tensor_layout_pi J D) (b EXP CARD J)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`J:B->bool`,`J:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[CARD_CLAUSES; EXP; TR_TENSOR_LAYOUT_REL_PI; FINITE_EMPTY; TR_BASIC_IXPI_EMPTY;
                 IN_SING; TR_SCHANUEL_TENSOR_HEIGHT_TINT_SUBSINGLETON];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:B`; `J:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CARD_CLAUSES; EXP] THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_PI_INSERT_LEMMA) THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_SIGN_EXPANSION_PULL;
    TR_SCHANUEL_TENSOR_HEIGHT_SIGN_EXPANSION_PROD]);;

let TR_SCHANUEL_TENSOR_HEIGHT_TINT = prove
 (`!(Js:S->bool) (L:(S)layout) n.
        FINITE Js /\ tr_tensor_layout_supp L SUBSET Js /\
        ~(tr_tensor_layout_fmt L = {}) /\
        CARD (tr_tensor_layout_fmt L) < 2 EXP n
        ==> tr_schanuel_tensor_height_sign_expansion L (n EXP CARD Js)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_SIGN_EXPANSION_PULL THEN
  EXISTS_TAC `tr_tensor_layout_pi (Js:S->bool)
                (\s. tr_tensor_layout_atom s
                       (tr_tensor_layout_leg (L:(S)layout) s))` THEN
  EXISTS_TAC `tr_tensor_layout_leg_equiv_on (L:(S)layout) Js` THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_LEG_EQUIV_ON] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_TINT_PI; TR_SCHANUEL_TENSOR_HEIGHT_TINT_ATOM;
      TR_TENSOR_LAYOUT_LEG_SUBSET; CARD_SUBSET; TR_TENSOR_LAYOUT_FINITE];
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_LAYOUT_REL_ATOM;
                 TR_TENSOR_LAYOUT_LEG_SUBSET; TR_TENSOR_LAYOUT_LEG_EQUIV_ON]]);;

(* ------------------------------------------------------------------------- *)
(* Masks of powers of pure tensors.                                          *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_REPS_LEMMA = prove
 (`!(W:A->bool) (key:A->B).
        ?Bs. Bs SUBSET W /\
             (!z. z IN W ==> ?b. b IN Bs /\ key b = key z) /\
             (!b b'. b IN Bs /\ b' IN Bs /\ key b = key b' ==> b = b')`,
  REPEAT GEN_TAC THEN
  EXISTS_TAC `IMAGE (\z. @z'. z' IN W /\ (key:A->B) z' = key z) (W:A->bool)` THEN
  SUBGOAL_THEN
   `!z:A. z IN W ==> (@z'. z' IN W /\ (key:A->B) z' = key z) IN W /\
                     key (@z'. z' IN W /\ key z' = key z) = key z`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM;
              EXISTS_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN EXISTS_TAC `z:A` THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_WORD_TYPE_IN_LEMMA = prove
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

let TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_WORD_TYPE_PRODUCT_LEMMA = prove
 (`!(k:A ring) n (h:idx->A) z z'.
        tr_tensor_word_type n (\j. ixapp {j | j < n} z j) =
        tr_tensor_word_type n (\j. ixapp {j | j < n} z' j)
        ==> ring_product k {j | j < n} (\j. h (ixapp {j | j < n} z j)) =
            ring_product k {j | j < n} (\j. h (ixapp {j | j < n} z' j))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `e:num->num` STRIP_ASSUME_TAC o BETA_RULE o
    MATCH_MP TR_TENSOR_PERM_OF_WORD_TYPE_EQ) THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [MATCH_MP
    (ISPECL [`k:A ring`; `e:num->num`; `{j:num | j < n}`]
       TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_PRODUCT_BIJ_LEMMA) th]) THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]);;

let TR_SCHANUEL_TENSOR_HEIGHT_MASK_POW = prove
 (`!(k:A ring) (Js:S->bool) (L:(S)layout) (m:idx->A) n.
        FINITE Js /\ tr_tensor_layout_supp L SUBSET Js /\
        tr_tensor_layout_pure k L m
        ==> ?(Bs:idx->bool) (c:idx->A) (mask:idx->idx->int).
              FINITE Bs /\
              CARD Bs <= (n + 1) EXP CARD (tr_tensor_layout_fmt L) /\
              (!b. b IN Bs ==> c b IN ring_carrier k) /\
              (!z. z IN tr_tensor_layout_fmt (tr_tensor_layout_pow L n)
                   ==> tr_tensor_tpow k m n z =
                       ring_sum k Bs
                         (\b. ring_mul k (c b) (ring_of_int k (mask b z)))) /\
              (!b. b IN Bs
                   ==> tr_tensor_layout_pure integer_ring
                         (tr_tensor_layout_pow L n) (mask b)) /\
              (!b z. b IN Bs ==> mask b z = &0 \/ mask b z = &1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `L:(S)layout`; `m:idx->A`; `Js:S->bool`]
    TR_TENSOR_LAYOUT_PURE_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:A` (X_CHOOSE_THEN `f:S->idx->A` STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW] THEN
  ABBREV_TAC `g = \z (s:S). ring_product k {j:num | j < n}
                              (\j. (f:S->idx->A) s (ixapp {j | j < n} z j))` THEN
  MP_TAC(ISPECL [`ixpow (tr_tensor_layout_fmt (L:(S)layout)) n`;
                 `\z. RESTRICTION (Js:S->bool) ((g:idx->S->A) z)`]
    TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_REPS_LEMMA) THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  DISCH_THEN(X_CHOOSE_THEN `Bs:idx->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ex") (LABEL_TAC "un")))) THEN
  EXISTS_TAC `Bs:idx->bool` THEN
  EXISTS_TAC `\b. ring_mul k (ring_pow k (r:A) n)
                    (ring_product k (Js:S->bool) (\s. (g:idx->S->A) b s))` THEN
  EXISTS_TAC `\b z. if !s. s IN Js ==> (g:idx->S->A) b s = g z s
                    then &1:int else &0` THEN
  SUBGOAL_THEN `FINITE (Bs:idx->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; TR_BASIC_FINITE_IXPOW; TR_TENSOR_LAYOUT_FINITE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [TRANS_TAC LE_TRANS `CARD {a:idx->num | !i. if i IN tr_tensor_layout_fmt (L:(S)layout) then a
      i <= n else a i = 0}` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_SMT_TAC[TR_TENSOR_PRICE_SUMS_TYPES_LEMMA; TR_TENSOR_LAYOUT_FINITE; HAS_SIZE]] THEN
    SUBGOAL_THEN
     `CARD (Bs:idx->bool) =
      CARD (IMAGE (\z. tr_tensor_word_type n (\j. ixapp {j:num | j < n} z j)) Bs)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`b:idx`; `b':idx`] THEN STRIP_TAC THEN
      USE_THEN "un" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `s:S` THEN DISCH_TAC THEN EXPAND_TAC "g" THEN
      MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_WORD_TYPE_PRODUCT_LEMMA THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
     ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_WORD_TYPE_IN_LEMMA];
      ASM_SMT_TAC[TR_TENSOR_PRICE_SUMS_TYPES_LEMMA; TR_TENSOR_LAYOUT_FINITE; HAS_SIZE]];
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_PRODUCT];
    X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[TR_TENSOR_TPOW_APPLY] THEN
    SUBGOAL_THEN `!j. j < n ==> ixapp {j:num | j < n} z j IN
                                tr_tensor_layout_fmt (L:(S)layout)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC TR_BASIC_IXAPP_IN_IXPI THEN
      ASM_REWRITE_TAC[GSYM ixpow; FINITE_NUMSEG_LT; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_product k {j:num | j < n} (\j. (m:idx->A) (ixapp {j | j < n} z j)) =
      ring_mul k (ring_pow k (r:A) n)
        (ring_product k (Js:S->bool) (\s. (g:idx->S->A) z s))`
    SUBST1_TAC THENL
     [REMOVE_THEN "un" (K ALL_TAC) THEN
      TRANS_TAC EQ_TRANS
       `ring_product k {j:num | j < n}
          (\j. ring_mul k (r:A) (ring_product k (Js:S->bool)
                 (\s. (f:S->idx->A) s (ixapp {j | j < n} z j))))` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[RING_PRODUCT_EQ];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_PRODUCT_MUL; FINITE_NUMSEG_LT; RING_PRODUCT; RING_PRODUCT_CONST;
        CARD_NUMSEG_LT] THEN
      AP_TERM_TAC THEN EXPAND_TAC "g" THEN
      MP_TAC(ISPECL [`k:A ring`;
                     `\(j:num) (s:S). (f:S->idx->A) s (ixapp {j | j < n} z j)`;
                     `{j:num | j < n}`; `Js:S->bool`] RING_PRODUCT_SWAP) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
      ALL_TAC] THEN
    USE_THEN "ex" (MP_TAC o C MP (ASSUME
      `z IN ixpow (tr_tensor_layout_fmt (L:(S)layout)) n`) o SPEC `z:idx`) THEN
    DISCH_THEN(X_CHOOSE_THEN `b0:idx` STRIP_ASSUME_TAC) THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k (Bs:idx->bool)
        (\b. if b = b0 then ring_mul k (ring_pow k (r:A) n)
                              (ring_product k (Js:S->bool) (\s. (g:idx->S->A) b0 s))
             else ring_0 k)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RING_SUM_DELTA] THEN
      ASM_SMT_TAC[RING_MUL; RING_POW; RING_PRODUCT; RING_PRODUCT_EQ];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:idx` THEN DISCH_TAC THEN
    BETA_TAC THEN ASM_CASES_TAC `b:idx = b0` THENL
     [ASM_SIMP_TAC[RING_OF_INT_1; RING_MUL_RID; RING_MUL; RING_POW; RING_PRODUCT];
      ALL_TAC] THEN
    ASM_SMT_TAC[RING_OF_INT_0; RING_MUL_RZERO; RING_MUL; RING_POW; RING_PRODUCT];
    X_GEN_TAC `b:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[tr_tensor_layout_pure] THEN
    MAP_EVERY EXISTS_TAC
     [`Js:S->bool`; `&1:int`;
      `\(s:S) (z:idx). if (g:idx->S->A) b s = g z s then &1:int else &0`] THEN
    ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV; INT_MUL_LID] THEN CONJ_TAC THENL
     [X_GEN_TAC `s:S` THEN DISCH_TAC THEN
      REWRITE_TAC[tr_tensor_layout_at; TR_TENSOR_LAYOUT_REL_POW] THEN
      MAP_EVERY X_GEN_TAC [`z:idx`; `z':idx`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(g:idx->S->A) z s = g z' s` (fun th -> REWRITE_TAC[th]) THEN
      EXPAND_TAC "g" THEN ASM_SMT_TAC[RING_PRODUCT_EQ; tr_tensor_layout_at];
      ALL_TAC] THEN
    X_GEN_TAC `z:idx` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [ASM_SMT_TAC[RING_PRODUCT_EQ_1; INTEGER_RING];
      ASM_SMT_TAC[RING_PRODUCT_ZERO; INTEGER_RING]];
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_BERNOULLI_LEMMA = prove
 (`!k n. k * n + 1 <= (n + 1) EXP k`,
  INDUCT_TAC THEN REWRITE_TAC[EXP; MULT_CLAUSES; ADD_CLAUSES; LE_REFL] THEN
  GEN_TAC THEN TRANS_TAC LE_TRANS `(n + 1) * (k * n + 1)` THEN
  ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN
  ARITH_TAC);;

let TR_SCHANUEL_TENSOR_HEIGHT_TINT_POW = prove
 (`!(Js:S->bool) (L:(S)layout) n.
        FINITE Js /\ tr_tensor_layout_supp L SUBSET Js /\
        ~(tr_tensor_layout_fmt L = {})
        ==> tr_schanuel_tensor_height_sign_expansion (tr_tensor_layout_pow L n)
              ((n + 1) EXP (CARD (tr_tensor_layout_fmt L) * CARD Js))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM EXP_EXP] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_TINT THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_POW];
    ASM_REWRITE_TAC[ixpow; TR_BASIC_IXPI_EQ_EMPTY];
    SIMP_TAC[TR_BASIC_CARD_IXPOW; TR_TENSOR_LAYOUT_FINITE] THEN
    TRANS_TAC LET_TRANS `2 EXP (CARD(tr_tensor_layout_fmt (L:(S)layout)) * n)` THEN
    ASM_SMT_TAC[EXP_MULT; EXP_MONO_LE; LT_POW2_REFL; LT_EXP;
      TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_BERNOULLI_LEMMA]]);;

(* ------------------------------------------------------------------------- *)
(* Benign digit kernels at a power.                                          *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_IXN_DECODE_LEMMA = prove
 (`!t. (@t'. Ixn t' = Ixn t) = t`,
  REWRITE_TAC[injectivity "idx"; SELECT_REFL]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_SUM_CROSS_LEMMA = prove
 (`!(s:B->bool) (t:C->bool) (h:B->C->real).
        FINITE s /\ FINITE t
        ==> sum (s CROSS t) (\p. h (FST p) (SND p)) =
            sum s (\i. sum t (\j. h i j))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SUM_SUM_PRODUCT; CROSS] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_RING_SUM_IXNUMS_LEMMA = prove
 (`!(k:A ring) (Bs:idx->bool) K (h:idx->A).
        FINITE Bs /\
        (!p. p IN ixprod Bs (ixnums K) ==> h p IN ring_carrier k)
        ==> ring_sum k (ixprod Bs (ixnums K)) h =
            ring_sum k Bs (\b. ring_sum k {t | t < K} (\t. h (ixpair b (Ixn t))))`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_RING_SUM_IXPROD; TR_BASIC_FINITE_IXNUMS;
    TR_BASIC_IXPAIR_IN_IXPROD; RING_SUM_EQ; ixnums; RING_SUM_IMAGE; o_DEF]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_RING_EXPAND_LEMMA = prove
 (`!(k:A ring) K (cb:num->int) (db:num->int) (r:A) (mk:int).
        r IN ring_carrier k /\ isum {t | t < K} (\t. cb t * db t) = &1
        ==> ring_mul k r (ring_of_int k mk) =
            ring_sum k {t | t < K}
              (\t. ring_mul k (ring_mul k r (ring_of_int k (cb t)))
                              (ring_of_int k (db t * mk)))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k {t:num | t < K}
      (\t. ring_mul k (r:A) (ring_of_int k (mk * ((cb:num->int) t * (db:num->int) t))))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_LMUL; RING_OF_INT; FINITE_NUMSEG_LT] THEN
    ASM_SMT_TAC[RING_OF_INT_ISUM; FINITE_NUMSEG_LT;
      TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_ISUM_LMUL_LEMMA; INT_MUL_RID];
    ASM_SMT_TAC[RING_MUL_ASSOC; RING_OF_INT; RING_OF_INT_MUL; RING_SUM_EQ]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_LOCAL_ZIP_LEMMA = prove
 (`!(L:(S)layout) M n.
        tr_tensor_layout_local
          (tr_tensor_layout_prod (tr_tensor_layout_pow L n)
                                 (tr_tensor_layout_pow M n))
          (tr_tensor_layout_pow (tr_tensor_layout_prod L M) n)
          (\z. ixfun {j | j < n}
                 (\j. ixpair (ixapp {j | j < n} (ixfst z) j)
                             (ixapp {j | j < n} (ixsnd z) j)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_layout_pow] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PI THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PROD THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`tr_tensor_layout_prod (tr_tensor_layout_pi {i:num | i < n} (\i. L:(S)layout))
                             (tr_tensor_layout_pi {i:num | i < n} (\i. M:(S)layout))`;
      `tr_tensor_layout_pi {i:num | i < n} (\i. L:(S)layout)`; `L:(S)layout`;
      `ixfst`; `\y. ixapp {i:num | i < n} y j`] TR_TENSOR_LAYOUT_LOCAL_COMP) THEN
    REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_FST] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_EVAL; FINITE_NUMSEG_LT; IN_ELIM_THM];
    MP_TAC(ISPECL
     [`tr_tensor_layout_prod (tr_tensor_layout_pi {i:num | i < n} (\i. L:(S)layout))
                             (tr_tensor_layout_pi {i:num | i < n} (\i. M:(S)layout))`;
      `tr_tensor_layout_pi {i:num | i < n} (\i. M:(S)layout)`; `M:(S)layout`;
      `ixsnd`; `\y. ixapp {i:num | i < n} y j`] TR_TENSOR_LAYOUT_LOCAL_COMP) THEN
    REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_EVAL; FINITE_NUMSEG_LT; IN_ELIM_THM]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_BENIGN_POWER = prove
 (`!(k:A ring) (Js:S->bool) (L:(S)layout) (M:(S)layout) (m:idx->A) n
    (Is:B->bool) (f:B->idx->complex).
        FINITE Js /\ tr_tensor_layout_supp L SUBSET Js /\
        tr_tensor_layout_supp M SUBSET Js /\
        ~(tr_tensor_layout_fmt L = {}) /\ FINITE Is /\
        tr_tensor_layout_pure k (tr_tensor_layout_prod L M) m
        ==> ?(Jb:idx->bool) (c:idx->A) (d:idx->idx->int).
              FINITE Jb /\
              CARD Jb <=
              (n + 1) EXP (CARD (tr_tensor_layout_fmt L) *
                           CARD (tr_tensor_layout_fmt M) +
                           CARD (tr_tensor_layout_fmt L) * CARD Js) /\
              (!b. b IN Jb ==> c b IN ring_carrier k) /\
              (!x y. x IN ixpow (tr_tensor_layout_fmt L) n /\
                     y IN ixpow (tr_tensor_layout_fmt M) n
                     ==> ring_product k {j | j < n}
                           (\j. m (ixpair (ixapp {j | j < n} x j)
                                          (ixapp {j | j < n} y j))) =
                         ring_sum k Jb
                           (\b. ring_mul k (c b)
                                  (ring_of_int k (d b (ixpair x y))))) /\
              (!b. b IN Jb
                   ==> tr_tensor_layout_pure integer_ring
                         (tr_tensor_layout_prod (tr_tensor_layout_pow L n)
                                                (tr_tensor_layout_pow M n))
                         (d b) /\
                       sum Is (\i. sum (ixpow (tr_tensor_layout_fmt M) n)
                         (\y. norm(vsum (ixpow (tr_tensor_layout_fmt L) n)
                                 (\x. f i x *
                                      Cx(real_of_int(d b (ixpair x y)))))
                              pow 2)) <=
                       &(CARD (ixpow (tr_tensor_layout_fmt M) n)) *
                       sum Is (\i. sum (ixpow (tr_tensor_layout_fmt L) n)
                                     (\x. norm(f i x) pow 2)))`,
REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `Js:S->bool`; `tr_tensor_layout_prod (L:(S)layout) M`;
                 `m:idx->A`; `n:num`] TR_SCHANUEL_TENSOR_HEIGHT_MASK_POW) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_PROD];
    ALL_TAC] THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW; TR_TENSOR_LAYOUT_REL_PROD] THEN
  DISCH_THEN(X_CHOOSE_THEN `Bs:idx->bool` (X_CHOOSE_THEN `rb:idx->A`
    (X_CHOOSE_THEN `mask:idx->idx->int` STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC `K = (n + 1) EXP (CARD (tr_tensor_layout_fmt (L:(S)layout)) *
                               CARD (Js:S->bool))` THEN
  ABBREV_TAC `zip = \x y. ixfun {j:num | j < n}
                     (\j. ixpair (ixapp {j | j < n} x j) (ixapp {j | j < n} y j))` THEN
  SUBGOAL_THEN
   `!b. ?(cb:num->int) (db:num->idx->int).
      (!x. x IN ixpow (tr_tensor_layout_fmt (L:(S)layout)) n
           ==> isum {j | j < K} (\j. cb j * db j x) = &1) /\
      (!j. j < K
           ==> tr_tensor_layout_pure integer_ring (tr_tensor_layout_pow L n) (db j) /\
               sum ((Is:B->bool) CROSS ixpow (tr_tensor_layout_fmt (M:(S)layout)) n)
                 (\p. norm(vsum (ixpow (tr_tensor_layout_fmt L) n)
                        (\x. Cx(real_of_int(db j x)) *
                             ((f:B->idx->complex) (FST p) x *
                              Cx(real_of_int((mask:idx->idx->int) b
                                   ((zip:idx->idx->idx) x (SND p))))))) pow 2) <=
               sum (Is CROSS ixpow (tr_tensor_layout_fmt M) n)
                 (\p. sum (ixpow (tr_tensor_layout_fmt L) n)
                        (\x. norm(f (FST p) x *
                                  Cx(real_of_int(mask b (zip x (SND p))))) pow 2)))`
  MP_TAC THENL
   [X_GEN_TAC `b:idx` THEN
    MP_TAC(ISPECL [`tr_tensor_layout_pow (L:(S)layout) n`; `K:num`;
                   `(Is:B->bool) CROSS ixpow (tr_tensor_layout_fmt (M:(S)layout)) n`;
                   `\p x. (f:B->idx->complex) (FST p) x *
                          Cx(real_of_int((mask:idx->idx->int) b
                               ((zip:idx->idx->idx) x (SND p))))`]
      TR_SCHANUEL_TENSOR_HEIGHT_SIGN_EXPANSION_ANY) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_TINT_POW; FINITE_CROSS; TR_BASIC_FINITE_IXPOW;
       TR_TENSOR_LAYOUT_FINITE];
      REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW]];
    REWRITE_TAC[SKOLEM_THM]] THEN
  DISCH_THEN(X_CHOOSE_THEN `cb:idx->num->int` (X_CHOOSE_THEN
    `db:idx->num->idx->int` (LABEL_TAC "t"))) THEN
  SUBGOAL_THEN
   `CARD (ixprod (tr_tensor_layout_fmt (L:(S)layout)) (tr_tensor_layout_fmt (M:(S)layout))) =
    CARD (tr_tensor_layout_fmt L) * CARD (tr_tensor_layout_fmt M)`
  ASSUME_TAC THENL
   [SIMP_TAC[TR_BASIC_CARD_IXPROD; TR_TENSOR_LAYOUT_FINITE]; ALL_TAC] THEN
  EXISTS_TAC `ixprod (Bs:idx->bool) (ixnums K)` THEN
  EXISTS_TAC `\p. ring_mul k ((rb:idx->A) (ixfst p))
                    (ring_of_int k ((cb:idx->num->int) (ixfst p)
                                      (@t. Ixn t = ixsnd p)))` THEN
  EXISTS_TAC `\p z. (db:idx->num->idx->int) (ixfst p) (@t. Ixn t = ixsnd p) (ixfst z) *
                    (mask:idx->idx->int) (ixfst p)
                      ((zip:idx->idx->idx) (ixfst z) (ixsnd z))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS];
    ASM_SIMP_TAC[TR_BASIC_CARD_IXPROD; TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS] THEN
    ASM_MESON_TAC[EXP_ADD; LE_REFL; LE_MULT2];
    ASM_SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; RING_MUL; RING_OF_INT];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!j. j < n ==> ixapp {j:num | j < n} ((zip:idx->idx->idx) x y) j =
                    ixpair (ixapp {j | j < n} x j) (ixapp {j | j < n} y j)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "zip" THEN
      ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(zip:idx->idx->idx) x y IN
      ixpow (ixprod (tr_tensor_layout_fmt (L:(S)layout))
                    (tr_tensor_layout_fmt (M:(S)layout))) n`
    ASSUME_TAC THENL
     [EXPAND_TAC "zip" THEN
      SIMP_TAC[ixpow; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM;
               TR_BASIC_IXPAIR_IN_IXPROD] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`{j:num | j < n}`; `\j:num. tr_tensor_layout_fmt (L:(S)layout)`;
                       `x:idx`; `j:num`] TR_BASIC_IXAPP_IN_IXPI);
        MP_TAC(ISPECL [`{j:num | j < n}`; `\j:num. tr_tensor_layout_fmt (M:(S)layout)`;
                       `y:idx`; `j:num`] TR_BASIC_IXAPP_IN_IXPI)] THEN
      ASM_REWRITE_TAC[GSYM ixpow; FINITE_NUMSEG_LT; IN_ELIM_THM];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `tr_tensor_tpow k (m:idx->A) n ((zip:idx->idx->idx) x y)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_TPOW_APPLY; RING_PRODUCT_EQ];
      ALL_TAC] THEN
    FIRST_X_ASSUM(let tm = `(zip:idx->idx->idx) x y IN ixpow (ixprod (tr_tensor_layout_fmt
      (L:(S)layout)) (tr_tensor_layout_fmt (M:(S)layout))) n` in fun th -> GEN_REWRITE_TAC
      LAND_CONV [MATCH_MP th (ASSUME
      tm)]) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_RING_SUM_IXNUMS_LEMMA o
      rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; RING_MUL; RING_OF_INT];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[TR_BASIC_IXPAIR; TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_IXN_DECODE_LEMMA] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:idx` THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_RING_EXPAND_LEMMA THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IN_IXNUMS] THEN
    MAP_EVERY X_GEN_TAC [`b:idx`; `q:idx`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `t:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    REWRITE_TAC[TR_BASIC_IXPAIR; TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_IXN_DECODE_LEMMA] THEN
    USE_THEN "t" (MP_TAC o C MP (ASSUME `(t:num) < K`) o SPEC `t:num` o
                  CONJUNCT2 o SPEC `b:idx`) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tb")) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`;
                     `tr_tensor_layout_prod (tr_tensor_layout_pow (L:(S)layout) n)
                                            (tr_tensor_layout_pow (M:(S)layout) n)`;
                     `\z. (db:idx->num->idx->int) b t (ixfst z)`;
                     `\z. (mask:idx->idx->int) b ((zip:idx->idx->idx) (ixfst z) (ixsnd z))`]
        TR_TENSOR_LAYOUT_PURE_MUL) THEN
      REWRITE_TAC[INTEGER_RING] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`integer_ring`; `tr_tensor_layout_pow (L:(S)layout) n`;
                       `tr_tensor_layout_prod (tr_tensor_layout_pow (L:(S)layout) n)
                                              (tr_tensor_layout_pow (M:(S)layout) n)`;
                       `(db:idx->num->idx->int) b t`; `ixfst`]
          TR_TENSOR_LAYOUT_PURE_PULL) THEN
        ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_FST];
        MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_PULL THEN
        EXISTS_TAC `tr_tensor_layout_pow (tr_tensor_layout_prod (L:(S)layout) M) n` THEN
        ASM_SIMP_TAC[] THEN
        EXPAND_TAC "zip" THEN
        REWRITE_TAC[TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_LOCAL_ZIP_LEMMA]];
      ALL_TAC] THEN
    REMOVE_THEN "tb" MP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
     [`Is:B->bool`; `ixpow (tr_tensor_layout_fmt (M:(S)layout)) n`;
      `\i y. norm(vsum (ixpow (tr_tensor_layout_fmt (L:(S)layout)) n)
               (\x. Cx(real_of_int((db:idx->num->idx->int) b t x)) *
                    ((f:B->idx->complex) i x *
                     Cx(real_of_int((mask:idx->idx->int) b
                          ((zip:idx->idx->idx) x y)))))) pow 2`]
      TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_SUM_CROSS_LEMMA)) THEN
    MP_TAC(BETA_RULE(ISPECL
     [`Is:B->bool`; `ixpow (tr_tensor_layout_fmt (M:(S)layout)) n`;
      `\i y. sum (ixpow (tr_tensor_layout_fmt (L:(S)layout)) n)
               (\x. norm((f:B->idx->complex) i x *
                         Cx(real_of_int((mask:idx->idx->int) b
                              ((zip:idx->idx->idx) x y)))) pow 2)`]
      TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_SUM_CROSS_LEMMA)) THEN
    SIMP_TAC[TR_BASIC_FINITE_IXPOW; TR_TENSOR_LAYOUT_FINITE;
             ASSUME `FINITE(Is:B->bool)`] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `a = a' /\ b' <= c ==> a' <= b' ==> a <= c`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:B` THEN DISCH_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `y:idx` THEN DISCH_TAC THEN BETA_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN BETA_TAC THEN
      REWRITE_TAC[int_mul_th; CX_MUL] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `sum (Is:B->bool) (\i. sum (ixpow (tr_tensor_layout_fmt
      (M:(S)layout)) n) (\y. sum (ixpow (tr_tensor_layout_fmt (L:(S)layout)) n) (\x.
      norm((f:B->idx->complex) i x) pow 2)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `i:B` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUM_LE THEN
      SIMP_TAC[TR_BASIC_FINITE_IXPOW; TR_TENSOR_LAYOUT_FINITE] THEN
      X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUM_LE THEN
      ASM_SMT_TAC[TR_BASIC_FINITE_IXPOW; TR_TENSOR_LAYOUT_FINITE; COMPLEX_NORM_MUL;
        COMPLEX_NORM_CX; REAL_MUL_RID; REAL_LE_SQUARE];
      ASM_SIMP_TAC[SUM_CONST; TR_BASIC_FINITE_IXPOW; TR_TENSOR_LAYOUT_FINITE;
                   SUM_LMUL; REAL_LE_REFL]]]);;
