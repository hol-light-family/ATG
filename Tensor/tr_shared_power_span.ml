(* ========================================================================= *)
(* Tensor powers of points of an affine Zariski closure lie in the linear    *)
(* span of the tensor powers of the original points                          *)
(* (TR_TENSOR_TPOW_MEM_SPAN_OF_ZCL; a linear functional of the coefficients  *)
(* of an n-th tensor power is a polynomial in the coordinates).              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The coordinates form a finite format X:idx->bool; points are tensors    *)
(*   x:idx->A whose values matter on X (conventions of                       *)
(*   Tensor/tr_tensor_layout.ml), with coefficients in a field k:A ring. The *)
(*   Zariski closure is tr_zcl k X S of Tensor/tr_shared_zariski_curve.ml;   *)
(*   its points have coordinates in the carrier, and the points of S are     *)
(*   assumed to have them too.                                               *)
(* - The n-th tensor power of y is tr_tensor_tpow k y n, a tensor on the     *)
(*   format ixpow X n.                                                       *)
(* - Membership in the span of the n-th powers of the points of S is stated  *)
(*   explicitly: the n-th power of x agrees on ixpow X n with a finite       *)
(*   linear combination, with coefficients in k, of the n-th powers of       *)
(*   finitely many points of S (the finite set of points is called Fs).      *)
(* - The proof uses TR_TENSOR_TPOW_SPAN_DUALITY (a vector on which every     *)
(*   linear form vanishing on a set vanishes is in its span, over a finite   *)
(*   set of coordinates) and TR_TENSOR_TPOW_SPAN_EVAL (a linear form of the  *)
(*   tensor power is the evaluation of a polynomial).                        *)
(* Arithmetic priority: num (no arithmetic).                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "Tensor/tr_shared_zariski_curve.ml";;
needs "Tensor/tr_tensor_layout.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let TR_TENSOR_TPOW_SPAN_DUALITY = prove
 (`!(k:A ring) (W:B->bool).
        field k /\ FINITE W
        ==> !Ts u. (!t w. t IN Ts /\ w IN W ==> t w IN ring_carrier k) /\
                  (!w. w IN W ==> u w IN ring_carrier k) /\
                  (!a. (!w. w IN W ==> a w IN ring_carrier k) /\
                       (!t. t IN Ts
                            ==> ring_sum k W (\w. ring_mul k (a w) (t w)) =
                                ring_0 k)
                       ==> ring_sum k W (\w. ring_mul k (a w) (u w)) = ring_0 k)
                  ==> ?m ts c.
                        (!j. j < m ==> ts j IN Ts /\ c j IN ring_carrier k) /\
                        !w. w IN W
                            ==> u w = ring_sum k {j | j < m}
                                        (\j. ring_mul k (c j) (ts j w))`,
  GEN_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `FINITE(W:B->bool)` THEN SPEC_TAC(`W:B->bool`,`W:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC
     [`0`; `\j:num. (u:B->A)`; `\j:num. ring_0 k:A`] THEN
    REWRITE_TAC[LT; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`w0:B`; `W:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IH") STRIP_ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC [`Ts:(B->A)->bool`; `u:B->A`] THEN
  REWRITE_TAC[FORALL_IN_INSERT; IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (LABEL_TAC "ann0"))) THEN
  SUBGOAL_THEN
   `!a0 a:B->A.
        a0 IN ring_carrier k /\ (!w. w IN W ==> a w IN ring_carrier k) /\
        (!t. t IN Ts
             ==> ring_add k (ring_mul k a0 (t w0))
                   (ring_sum k W (\w. ring_mul k (a w) (t w))) = ring_0 k)
        ==> ring_add k (ring_mul k a0 (u w0))
              (ring_sum k W (\w. ring_mul k (a w) (u w))) = ring_0 k`
  (LABEL_TAC "ann") THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "ann0" (MP_TAC o SPEC `\w:B. if w = w0 then a0 else (a:B->A) w`) THEN
    SUBGOAL_THEN
     `!v:B->A. v w0 IN ring_carrier k
        ==> ring_sum k (w0 INSERT W)
              (\w. ring_mul k (if w = w0 then a0 else a w) (v w)) =
            ring_add k (ring_mul k a0 (v w0))
              (ring_sum k W (\w. ring_mul k (a w) (v w)))`
     (fun th -> ASM_SIMP_TAC[th]) THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_MUL] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN ASM_MESON_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[]];
    ALL_TAC]
 THEN
  ASM_CASES_TAC `?t0:B->A. t0 IN Ts /\ ~(t0 w0 = ring_0 k)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `t0:B->A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `?i. i IN ring_carrier k /\ ring_mul k i ((t0:B->A) w0) = ring_1 k /\
          (!w. w IN W ==> ring_mul k i (t0 w) IN ring_carrier k)`
    (X_CHOOSE_THEN `i:A` STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC `ring_inv k ((t0:B->A) w0)` THEN
      ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV; RING_MUL];
      ALL_TAC] THEN
    ABBREV_TAC
     `red = \(v:B->A) (w:B).
              ring_sub k (v w) (ring_mul k (v w0) (ring_mul k i ((t0:B->A) w)))` THEN
    POP_ASSUM(ASSUME_TAC o GSYM o REWRITE_RULE[FUN_EQ_THM]) THEN
    REMOVE_THEN "IH" (MP_TAC o SPECL
     [`IMAGE (red:(B->A)->B->A) Ts`; `(red:(B->A)->B->A) u`]) THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[RING_SUB; RING_MUL];
        ASM_SIMP_TAC[RING_SUB; RING_MUL];
        X_GEN_TAC `a:B->A` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ared")) THEN
        SUBGOAL_THEN
         `!w. w IN W ==> ring_mul k (a w) (ring_mul k i ((t0:B->A) w)) IN ring_carrier k`
        ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
        SUBGOAL_THEN
         `!v:B->A. v w0 IN ring_carrier k /\ (!w. w IN W ==> v w IN ring_carrier k)
             ==> ring_sum k W (\w. ring_mul k (a w) (red v w)) =
                 ring_sub k (ring_sum k W (\w. ring_mul k (a w) (v w)))
                   (ring_mul k (v w0)
                      (ring_sum k W (\w. ring_mul k (a w) (ring_mul k i (t0 w)))))`
        (LABEL_TAC "lin") THENL
         [REPEAT STRIP_TAC THEN TRANS_TAC EQ_TRANS
           `ring_sum k W (\w:B. ring_sub k (ring_mul k (a w) (v w))
              (ring_mul k (v w0) (ring_mul k (a w) (ring_mul k i ((t0:B->A) w)))))` THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC RING_SUM_EQ THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
            RING_TAC THEN ASM_SIMP_TAC[];
            ASM_SIMP_TAC[RING_SUM_SUB; RING_SUM_LMUL; RING_MUL]];
          ALL_TAC] THEN
        REMOVE_THEN "ann" (MP_TAC o SPECL
         [`ring_neg k (ring_sum k W (\w:B. ring_mul k (a w) (ring_mul k i ((t0:B->A) w))))`;
          `a:B->A`]) THEN
        ASM_SIMP_TAC[RING_NEG; RING_SUM] THEN ANTS_TAC THENL
         [X_GEN_TAC `t:B->A` THEN DISCH_TAC THEN
          REMOVE_THEN "ared" (MP_TAC o SPEC `t:B->A`) THEN ASM_SIMP_TAC[] THEN
          RING_TAC THEN ASM_SIMP_TAC[RING_SUM];
          RING_TAC THEN ASM_SIMP_TAC[RING_SUM]]];
      ALL_TAC]
 THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`m:num`; `ss:num->B->A`; `c:num->A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (MP_TAC o REWRITE_RULE[IN_IMAGE; LEFT_AND_EXISTS_THM; RIGHT_IMP_EXISTS_THM;
                             SKOLEM_THM])
      (LABEL_TAC "rep")) THEN
    DISCH_THEN(X_CHOOSE_THEN `ts:num->B->A` (LABEL_TAC "pre")) THEN
    ABBREV_TAC
     `d = ring_mul k (ring_sub k ((u:B->A) w0)
            (ring_sum k {j | j < m} (\j. ring_mul k (c j) ((ts:num->B->A) j w0)))) i` THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_SUM]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`SUC m`; `\j. if j < m then (ts:num->B->A) j else t0`;
      `\j. if j < m then (c:num->A) j else d`] THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!w:B. (t0:B->A) w IN ring_carrier k
            ==> ring_sum k {j | j < SUC m}
                 (\j. ring_mul k (if j < m then c j else d)
                         ((if j < m then ts j else t0) w)) =
                ring_add k (ring_sum k {j | j < m}
                              (\j. ring_mul k ((c:num->A) j) ((ts:num->B->A) j w)))
                           (ring_mul k d (t0 w))`
    (fun th -> ASM_SIMP_TAC[th]) THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_SUM_CLAUSES_NUMSEG_LT; LT_REFL; RING_MUL] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
      RING_TAC THEN ASM_SIMP_TAC[RING_SUM];
      X_GEN_TAC `w:B` THEN DISCH_TAC THEN
      REMOVE_THEN "rep" (MP_TAC o SPEC `w:B`) THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(t0:B->A) w IN ring_carrier k /\
        !j. j < m ==> ring_mul k (c j) ((ts:num->B->A) j w) IN ring_carrier k /\
                      ring_mul k (c j) (ts j w0) IN ring_carrier k`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sum k {j | j < m} (\j. ring_mul k ((c:num->A) j) ((ss:num->B->A) j w)) =
        ring_sub k (ring_sum k {j | j < m} (\j. ring_mul k (c j) ((ts:num->B->A) j w)))
          (ring_mul k (ring_sum k {j | j < m} (\j. ring_mul k (c j) (ts j w0)))
                      (ring_mul k i ((t0:B->A) w)))`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `ring_sum k {j | j < m}
            (\j. ring_sub k (ring_mul k ((c:num->A) j) ((ts:num->B->A) j w))
                   (ring_mul k (ring_mul k (c j) (ts j w0))
                               (ring_mul k i ((t0:B->A) w))))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
          X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
          RING_TAC THEN ASM_SIMP_TAC[RING_SUM];
          ASM_SIMP_TAC[RING_SUM_SUB; RING_SUM_RMUL; RING_MUL; FINITE_NUMSEG_LT;
                       IN_ELIM_THM]];
        RING_TAC THEN ASM_SIMP_TAC[RING_SUM]]];
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM;
      TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
    SUBGOAL_THEN `(u:B->A) w0 = ring_0 k` ASSUME_TAC THENL
     [REMOVE_THEN "ann" (MP_TAC o SPECL [`ring_1 k:A`; `\w:B. ring_0 k:A`]) THEN
      ASM_SIMP_TAC[RING_1; RING_0; RING_MUL_LID; RING_MUL_LZERO; RING_MUL_RZERO;
                   RING_SUM_EQ_0; RING_ADD_LZERO; RING_ADD_RZERO];
      ALL_TAC] THEN
    REMOVE_THEN "IH" (MP_TAC o SPECL [`Ts:(B->A)->bool`; `u:B->A`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN X_GEN_TAC `a:B->A` THEN STRIP_TAC THEN
      REMOVE_THEN "ann" (MP_TAC o SPECL [`ring_0 k:A`; `a:B->A`]) THEN
      ASM_SIMP_TAC[RING_0; RING_MUL_LZERO; RING_ADD_LZERO; RING_SUM];
      ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[RING_MUL_RZERO]]);;

let TR_TENSOR_TPOW_SPAN_EVAL = prove
 (`!(k:A ring) (X:idx->bool) n a z.
        FINITE X /\
        (!w. w IN ixpow X n ==> a w IN ring_carrier k) /\
        (!v. v IN X ==> z v IN ring_carrier k)
        ==> poly_evaluate k
              (ring_sum (poly_ring k X) (ixpow X n)
                 (\w. ring_mul (poly_ring k X) (poly_const k (a w))
                        (ring_product (poly_ring k X) {i | i < n}
                           (\i. poly_var k (ixapp {i | i < n} w i))))) z =
            ring_sum k (ixpow X n) (\w. ring_mul k (a w) (tr_tensor_tpow k z n w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `X:idx->bool`; `z:idx->A`]
    RING_HOMOMORPHISM_POLY_EVALUATE) THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(ASSUME_TAC o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[POLY_EVALUATE_RING_SUM; TR_BASIC_FINITE_IXPOW; RING_MUL; RING_PRODUCT;
               POLY_CONST] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `w:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_PRODUCT; POLY_CONST; POLY_EVALUATE_CONST; TR_TENSOR_TPOW_APPLY;
               POLY_EVALUATE_RING_PRODUCT; FINITE_NUMSEG_LT; IN_ELIM_THM; POLY_VAR;
               TR_BASIC_IXAPP_IN_IXPOW] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
  ASM_SIMP_TAC[IN_ELIM_THM; POLY_EVALUATE_VAR; TR_BASIC_IXAPP_IN_IXPOW]);;

let TR_TENSOR_TPOW_MEM_SPAN_OF_ZCL = prove
 (`!(k:A ring) (X:idx->bool) S x n.
        field k /\ FINITE X /\
        (!y v. y IN S /\ v IN X ==> y v IN ring_carrier k) /\
        x IN tr_zcl k X S
        ==> ?Fs c. FINITE Fs /\ Fs SUBSET S /\
                   (!y. y IN Fs ==> c y IN ring_carrier k) /\
                   !w. w IN ixpow X n
                       ==> tr_tensor_tpow k x n w =
                           ring_sum k Fs
                             (\y. ring_mul k (c y) (tr_tensor_tpow k y n w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [TR_MEM_ZCL_IFF] o
    check (fun th -> concl th = `(x:idx->A) IN tr_zcl k X S`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `ixpow (X:idx->bool) n`] TR_TENSOR_TPOW_SPAN_DUALITY) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`IMAGE (\y:idx->A. tr_tensor_tpow k y n) S`; `tr_tensor_tpow k (x:idx->A) n`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[TR_TENSOR_TPOW_APPLY; RING_PRODUCT] THEN
    X_GEN_TAC `a:idx->A` THEN DISCH_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `X:idx->bool`; `n:num`; `a:idx->A`; `x:idx->A`]
      TR_TENSOR_TPOW_SPAN_EVAL) THEN
    ASM_REWRITE_TAC[TR_TENSOR_TPOW_APPLY] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[RING_SUM] THEN
    X_GEN_TAC `y:idx->A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_TPOW_SPAN_EVAL; TR_TENSOR_TPOW_APPLY];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `ts:num->idx->A`; `c:num->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o REWRITE_RULE[IN_IMAGE; LEFT_AND_EXISTS_THM; RIGHT_IMP_EXISTS_THM;
                           SKOLEM_THM])
    (LABEL_TAC "rep")) THEN
  DISCH_THEN(X_CHOOSE_THEN `ys:num->idx->A` (LABEL_TAC "pre")) THEN
  MAP_EVERY EXISTS_TAC
   [`IMAGE (ys:num->idx->A) {j | j < m}`;
    `\y:idx->A. ring_sum k {j | j < m /\ ys j = y} (c:num->A)`] THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; RING_SUM] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:idx` THEN DISCH_TAC THEN
  USE_THEN "rep" (MP_TAC o C MP (ASSUME `(w:idx) IN ixpow X n`) o SPEC `w:idx`) THEN
  DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (ISPECL [`k:A ring`; `ys:num->idx->A`] RING_SUM_IMAGE_GEN) o
    lhand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k {i | i < m /\ (ys:num->idx->A) i = ys j}
      (\i. ring_mul k ((c:num->A) i) (tr_tensor_tpow k (ys j) n w))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ];
    MATCH_MP_TAC RING_SUM_RMUL THEN
    REWRITE_TAC[TR_TENSOR_TPOW_APPLY; RING_PRODUCT; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < m}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      ASM_SMT_TAC[]]]);;
