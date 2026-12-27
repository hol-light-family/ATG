(* ========================================================================= *)
(* Interpolation with one common index: the decoder kernel of the catalyst   *)
(* interpolation step (ERH manuscript, chapter 11).                          *)
(*                                                                           *)
(* Encoding. The field is a field k:A ring of Library/ringtheory.ml. The     *)
(* finite sets are J:J->bool (the indices), L:L->bool (the labels) and       *)
(* D:D->bool (over which the decoder is summed), with cardinalities CARD.    *)
(* Tuples indexed by J are functions whose values outside J are              *)
(* irrelevant: the identity of RH_ACTIVATION_EXTRACTION_EXISTS_DECODER is    *)
(* stated for tuples a, b with values in L and z with values in the          *)
(* carrier of k on J, and the test a = b is agreement on J. The sum over D   *)
(* is ring_sum k D. The decoder is a function dec of type                    *)
(* D -> (J -> A) -> (J -> L) -> A; the conclusion also says that it takes    *)
(* values in the carrier of k.                                               *)
(*                                                                           *)
(* Priority: prioritize_num (cardinalities); ring elements are typed.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/ringtheory.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The existence of the decoder.                                             *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_EXTRACTION_DEG_PRODUCT = prove
 (`!(k:A ring) (S:K->bool) (f:K->(1->num)->A) n.
        FINITE S /\
        (!i. i IN S ==> f i IN ring_carrier(poly_ring k (:1)) /\
                        poly_deg k (f i) <= n)
        ==> poly_deg k (ring_product (poly_ring k (:1)) S f) <= n * CARD S`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [SIMP_TAC[RING_PRODUCT_CLAUSES; POLY_RING_CLAUSES; poly_1; POLY_DEG_CONST;
             LE_0];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "fs")) THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; CARD_CLAUSES; POLY_RING_CLAUSES] THEN
  TRANS_TAC LE_TRANS `poly_deg k ((f:K->(1->num)->A) x) + poly_deg k (ring_product (poly_ring k
    (:1)) S f)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC POLY_DEG_MUL_LE THEN
    MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `S:K->bool`;
                   `f:K->(1->num)->A`] RING_PRODUCT) THEN
    UNDISCH_TAC `(f:K->(1->num)->A) x IN ring_carrier(poly_ring k (:1))` THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
    ASM_SMT_TAC[]]);;

let RH_ACTIVATION_EXTRACTION_POLY1 = prove
 (`!(k:A ring) p. p IN ring_carrier(poly_ring k (:1)) <=> ring_polynomial k p`,
  REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV]);;

let RH_ACTIVATION_EXTRACTION_EXTRAPOLATE = prove
 (`!(k:A ring) (D:D->bool) (t:D->A) p.
        field k /\ FINITE D /\ (!d. d IN D ==> t d IN ring_carrier k) /\
        (!d e. d IN D /\ e IN D /\ t d = t e ==> d = e) /\
        p IN ring_carrier(poly_ring k (:1)) /\ poly_deg k p < CARD D
        ==> poly_eval k p (ring_0 k) =
            ring_sum k D
             (\d. ring_mul k (poly_eval k p (t d))
                    (ring_div k
                       (ring_product k (D DELETE d) (\e. ring_neg k (t e)))
                       (ring_product k (D DELETE d)
                          (\e. ring_sub k (t d) (t e)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`D:D->bool`; `CARD(D:D->bool)`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num->D` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `m = CARD(D:D->bool)` THEN
  SUBGOAL_THEN `!u v. u < m:num /\ v < m /\ (g:num->D) u = g v ==> u = v`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `D = IMAGE (g:num->D) {u | u < m:num}` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `\u. (t:D->A) ((g:num->D) u)`; `m:num`;
                 `p:(1->num)->A`] POLY_LAGRANGE_INTERPOLATION) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVAL_RING_SUM o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_0; FINITE_NUMSEG_LT; RH_ACTIVATION_EXTRACTION_POLY1] THEN
    ASM_SMT_TAC[RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_CONST; RING_DIV; POLY_EVAL; RING_PRODUCT;
      RH_ACTIVATION_EXTRACTION_POLY1];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `!u. u < m:num ==> (D:D->bool) DELETE (g:num->D) u =
                                  IMAGE g ({v | v < m} DELETE u)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THEN
    REWRITE_TAC[EXTENSION; IN_DELETE; IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [th]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `u:num` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `!x y. x IN {v | v < m} DELETE u /\ y IN {v | v < m} DELETE u /\
                      (g:num->D) x = g y ==> x = y` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `g:num->D`; `\e. ring_neg k ((t:D->A) e)`;
                 `{v | v < m} DELETE (u:num)`] RING_PRODUCT_IMAGE) THEN
  MP_TAC(ISPECL [`k:A ring`; `g:num->D`;
                 `\e. ring_sub k ((t:D->A) ((g:num->D) u)) (t e)`;
                 `{v | v < m} DELETE (u:num)`] RING_PRODUCT_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[o_DEF] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVAL_MUL o lhand o snd) THEN
  ANTS_TAC THENL
   [SIMP_TAC[RING_POLYNOMIAL_CONST; RING_DIV; POLY_EVAL; RING_PRODUCT; RING_0;
      GSYM RH_ACTIVATION_EXTRACTION_POLY1];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[POLY_EVAL_CONST; RING_DIV; POLY_EVAL; RING_PRODUCT] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVAL_RING_PRODUCT o
    rand o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_0; FINITE_DELETE; FINITE_NUMSEG_LT; IN_DELETE;
                IN_ELIM_THM] THEN
    ASM_SMT_TAC[RH_ACTIVATION_EXTRACTION_POLY1; RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR;
      RING_POLYNOMIAL_CONST];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul k
     (ring_div k (poly_eval k p ((t:D->A) ((g:num->D) u)))
       (ring_product k ({s | s < m} DELETE u)
          (\s. ring_sub k (t (g u)) (t (g s)))))
     (ring_product k ({s | s < m} DELETE u) (\s. ring_neg k (t (g s))))` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN ASM_SMT_TAC[RING_PRODUCT_EQ; POLY_EVAL_SUB;
     RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST; POLY_EVAL_VAR; POLY_EVAL_CONST; RING_0;
     RING_SUB_LZERO];
    REWRITE_TAC[ring_div] THEN
    MATCH_MP_TAC(RING_RULE
     `!r a b c:A. a IN ring_carrier r /\ b IN ring_carrier r /\
                  c IN ring_carrier r
                  ==> ring_mul r (ring_mul r a b) c =
                      ring_mul r a (ring_mul r c b)`) THEN
    SIMP_TAC[POLY_EVAL; RING_INV; RING_PRODUCT]]);;

let RH_ACTIVATION_EXTRACTION_EXISTS_DECODER = prove
 (`!(k:A ring) (J:J->bool) (L:L->bool) (D:D->bool) (f:L->A) (s:D->A).
        field k /\ FINITE J /\ FINITE L /\ FINITE D /\
        (!x. x IN L ==> f x IN ring_carrier k) /\
        (!x y. x IN L /\ y IN L /\ f x = f y ==> x = y) /\
        (!d. d IN D ==> s d IN ring_carrier k /\ ~(s d = ring_0 k)) /\
        (!d e. d IN D /\ e IN D /\ s d = s e ==> d = e) /\
        CARD J * CARD L < CARD D
        ==> ?dec:D->(J->A)->(J->L)->A.
                (!d y b. dec d y b IN ring_carrier k) /\
                (!a z b.
                    (!i. i IN J ==> a i IN L /\ b i IN L /\
                                    z i IN ring_carrier k)
                    ==> ring_sum k D
                          (\d. dec d
                                 (\i. ring_add k (z i)
                                        (ring_mul k (s d) (f (a i))))
                                 b) =
                        (if !i. i IN J ==> a i = b i
                         then ring_1 k else ring_0 k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC
   `\(d:D) (y:J->A) (b:J->L).
      ring_mul k
       (ring_product k J
         (\i. ring_product k (L DELETE b i)
               (\x. ring_mul k (ring_inv k (ring_sub k (f (b i)) (f x)))
                      (ring_sub k (ring_mul k (ring_inv k (s d)) (y i))
                                  (f x)))))
       (ring_div k
         (ring_product k (D DELETE d) (\e. ring_neg k (ring_inv k (s e))))
         (ring_product k (D DELETE d)
            (\e. ring_sub k (ring_inv k (s d)) (ring_inv k (s e)))))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_PRODUCT; RING_DIV];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!d:D. d IN D ==> ring_inv k ((s:D->A) d) IN ring_carrier k /\
                                 ring_mul k (ring_inv k (s d)) (s d) = ring_1 k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_MUL_LINV; FIELD_UNIT]; ALL_TAC] THEN
  ABBREV_TAC
   `P = ring_product (poly_ring k (:1)) J
          (\i. ring_product (poly_ring k (:1)) (L DELETE (b:J->L) i)
                (\x. poly_mul k
                       (poly_const k (ring_inv k (ring_sub k (f (b i)) (f x))))
                       (poly_add k
                          (poly_mul k (poly_const k ((z:J->A) i))
                                      (poly_var k one))
                          (poly_const k (ring_sub k (f ((a:J->L) i)) (f x))))))` THEN
  SUBGOAL_THEN
   `!i x. i IN J /\ x IN L DELETE (b:J->L) i
          ==> poly_mul k
               (poly_const k (ring_inv k (ring_sub k (f (b i)) (f x))))
               (poly_add k
                  (poly_mul k (poly_const k ((z:J->A) i)) (poly_var k one))
                  (poly_const k (ring_sub k (f ((a:J->L) i)) (f x))))
              IN ring_carrier(poly_ring k (:1)) /\
              poly_deg k
               (poly_mul k
               (poly_const k (ring_inv k (ring_sub k (f (b i)) (f x))))
               (poly_add k
                  (poly_mul k (poly_const k ((z:J->A) i)) (poly_var k one))
                  (poly_const k (ring_sub k (f ((a:J->L) i)) (f x))))) <= 1`
  (LABEL_TAC "fac") THENL
   [ASM_SMT_TAC[RH_ACTIVATION_EXTRACTION_POLY1; RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_ADD;
     RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR; POLY_DEG_MUL_LE; POLY_DEG_CONST; POLY_DEG_ADD_LE;
     POLY_DEG_VAR; RING_INV; RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN `(P:(1->num)->A) IN ring_carrier(poly_ring k (:1)) /\ poly_deg k P < CARD(D:D->bool)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[RING_PRODUCT] THEN
    TRANS_TAC LET_TRANS `CARD(L:L->bool) * CARD(J:J->bool)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
    MATCH_MP_TAC RH_ACTIVATION_EXTRACTION_DEG_PRODUCT THEN
    ASM_REWRITE_TAC[RING_PRODUCT] THEN
    X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    TRANS_TAC LE_TRANS `1 * CARD(L DELETE (b:J->L) i)` THEN
    ASM_SMT_TAC[RH_ACTIVATION_EXTRACTION_DEG_PRODUCT; FINITE_DELETE; CARD_SUBSET;
      DELETE_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN ring_carrier k
        ==> poly_eval k (P:(1->num)->A) u =
            ring_product k J
             (\i. ring_product k (L DELETE (b:J->L) i)
                   (\x. ring_mul k (ring_inv k (ring_sub k ((f:L->A) (b i)) (f x)))
                          (ring_add k (ring_mul k ((z:J->A) i) u)
                                      (ring_sub k (f ((a:J->L) i)) (f x)))))`
  (LABEL_TAC "ev") THENL
   [X_GEN_TAC `u:A` THEN DISCH_TAC THEN EXPAND_TAC "P" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVAL_RING_PRODUCT o lhand o snd) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_PRODUCT]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVAL_RING_PRODUCT o lhand o snd) THEN
    ASM_SMT_TAC[FINITE_DELETE; RING_PRODUCT_EQ; RING_INV; RING_SUB; POLY_EVAL_MUL; POLY_EVAL_ADD;
      POLY_EVAL_CONST; POLY_EVAL_VAR; RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_ADD;
      RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `poly_eval k (P:(1->num)->A) (ring_0 k)` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `D:D->bool`; `\d. ring_inv k ((s:D->A) d)`;
                   `P:(1->num)->A`] RH_ACTIVATION_EXTRACTION_EXTRAPOLATE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_INV_INV; FIELD_UNIT];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `d:D` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `ring_inv k ((s:D->A) d) IN ring_carrier k /\
                  ring_mul k (ring_inv k (s d)) (s d) = ring_1 k`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "ev" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `ring_inv k ((s:D->A) d) IN ring_carrier k`)]) THEN
    MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `x:L` THEN
    REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    AP_TERM_TAC THEN
    RING_TAC THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  USE_THEN "ev" (fun th -> REWRITE_TAC[MATCH_MP th (ISPEC `k:A ring` RING_0)]) THEN
  COND_CASES_TAC THENL
   [ASM_SMT_TAC[RING_PRODUCT_EQ_1; RING_MUL_RZERO; RING_ADD_LZERO; RING_SUB;
     RING_MUL_LINV; FIELD_UNIT; RING_SUB_EQ_0];
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
    DISCH_THEN(X_CHOOSE_THEN `i0:J` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `i0:J` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_PRODUCT_ZERO THEN ASM_SMT_TAC[FINITE_DELETE; RING_SUB_REFL; RING_MUL_RZERO;
      RING_ADD_LZERO; RING_INV; RING_SUB]]);;
