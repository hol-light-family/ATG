(* ========================================================================= *)
(* Sharing versus blocks for integral restrictions                           *)
(* (tr_tensor_layout_i_res, kernels over a subring). A shared control label  *)
(* multiplexes integral restrictions of a fixed tensor to their sum          *)
(* (TR_TENSOR_LAYOUT_I_RES_SUM_SHARED); conversely, if disjoint blocks       *)
(* restrict integrally to a common tensor, their sum restricts to it         *)
(* tensored with a shared label (RH_IS_BLOCK_EXTRACT).                       *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_i_res.ml and                     *)
(* Tensor/rh_price_defs.ml).                                                 *)
(* - The coefficient ring is k:A ring and the subring is a set R:A->bool;    *)
(*   integral restrictions are tr_tensor_layout_i_res k R (no hypothesis on  *)
(*   R is needed: the kernels are pure over the ring subring_generated k R). *)
(* - The shared label is tr_tensor_layout_shared s (\a. a) Ia, with the site *)
(*   set s:S->bool (FINITE, nonempty) and the alphabet Ia a set of idx; its  *)
(*   tensor is tr_tensor_shared k s.                                         *)
(* - TR_TENSOR_LAYOUT_I_RES_SUM_SHARED: the family U is indexed by the       *)
(*   alphabet Ia itself, and the sum is the ring sum over Ia.                *)
(* - RH_IS_BLOCK_EXTRACT: the blocks TT : B -> idx -> A are indexed by a     *)
(*   finite set Ib of any type B, rh_is_block k s L Ib TT; the injection is  *)
(*   e:idx->B, injective on the alphabet Ja (a set of idx, finite because e  *)
(*   is injective) with values in Ib.                                        *)
(* - Tensors take values in ring_carrier k on the formats: the theorems      *)
(*   assume it for the restricted tensors.                                   *)
(* - TR_TENSOR_LAYOUT_I_RES_SUM_SHARED has the prefix of                     *)
(*   tr_tensor_layout_i_res (TR_).                                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_defs.ml";;
needs "Tensor/rh_price_i_res.ml";;
needs "Tensor/tr_tensor_layout_restrictions.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_BLOCK_SUBRING_IN_LEMMA = prove
 (`!(k:A ring) R x.
        x IN ring_carrier (subring_generated k R) ==> x IN ring_carrier k`,
  MESON_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET]);;

let RH_BLOCK_AT_PAIRS_LEMMA = prove
 (`!(L:(S)layout) a (h:idx->A) c.
        (!p q. p IN tr_tensor_layout_fmt L /\ q IN tr_tensor_layout_fmt L
               ==> (tr_tensor_layout_rel L a p q ==> h p = h q) /\ h p IN c)
        ==> (!x y. tr_tensor_layout_rel L a x y ==> h x = h y) /\
            (!x. x IN tr_tensor_layout_fmt L ==> h x IN c)`,
  MESON_TAC[TR_TENSOR_LAYOUT_REL_IN; TR_TENSOR_LAYOUT_REFL]);;

let RH_BLOCK_PRODUCT_IN_LEMMA = prove
 (`!(k:A ring) R (s:S->bool).
        !f. ring_product (subring_generated k R) s f IN ring_carrier k`,
  MESON_TAC[RH_BLOCK_SUBRING_IN_LEMMA; RING_PRODUCT]);;

let TR_TENSOR_LAYOUT_I_RES_SUM_SHARED = prove
 (`!(k:A ring) (R:A->bool) (s:S->bool) L M (Ia:idx->bool) TT U.
        FINITE s /\ ~(s = {}) /\ FINITE Ia /\
        tr_tensor_layout_supp L SUBSET s /\
        tr_tensor_layout_supp M SUBSET s /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!i. i IN Ia ==> tr_tensor_layout_i_res k R L TT M (U i))
        ==> tr_tensor_layout_i_res k R
              (tr_tensor_layout_prod L (tr_tensor_layout_shared s (\a. a) Ia))
              (tr_tensor_tmul k TT (tr_tensor_shared k s))
              M (\y. ring_sum k Ia (\i. U i y))`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE (BINDER_CONV o RAND_CONV)
   [tr_tensor_layout_i_res]) THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `f:idx->idx->A`) THEN
  SUBGOAL_THEN
   `tr_tensor_layout_supp (tr_tensor_layout_prod (L:(S)layout) M) SUBSET s`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_TENSOR_LAYOUT_SUPP_PROD; SUBSET_TRANS; UNION_SUBSET]; ALL_TAC] THEN
  MP_TAC(GEN `i:idx` (DISCH `(i:idx) IN Ia` (ISPECL
   [`subring_generated (k:A ring) R`; `tr_tensor_layout_prod (L:(S)layout) M`;
    `(f:idx->idx->A) i`; `s:S->bool`] TR_TENSOR_LAYOUT_PURE_FACTOR_NONEMPTY))) THEN
  ASM_SIMP_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:idx->S->idx->A`)) THEN
  (MP_TAC(ISPECL [`s:S->bool`; `\a:S. a`; `Ia:idx->bool`]
    TR_TENSOR_LAYOUT_REL_SHARED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_layout_i_res] THEN
  EXISTS_TAC
   `\p. ring_product (subring_generated (k:A ring) R) s
          (\a. (g:idx->S->idx->A) (ixapp s (ixsnd (ixfst p)) a) a
                 (ixpair (ixfst (ixfst p)) (ixsnd p)))` THEN
  CONJ_TAC) THENL
  [(MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_PROD THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:S` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PURE THEN EXISTS_TAC `a:S` THEN
  REWRITE_TAC[tr_tensor_layout_at] THEN
  MATCH_MP_TAC RH_BLOCK_AT_PAIRS_LEMMA THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                  TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
                  TR_BASIC_IXPAIR_IN_IXPROD] THEN
  REPEAT STRIP_TAC) THENL [(SUBGOAL_THEN `ixapp s (y:idx) a = ixapp s (y'':idx) (a:S)` SUBST1_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_MESON_TAC[tr_tensor_layout_at; TR_TENSOR_LAYOUT_REL_PROD_PAIR; TR_BASIC_IXAPP_IN_IXPI]);
    (FIRST_X_ASSUM(MP_TAC o SPEC `ixapp s (y:idx) (a:S)` o
    check (fun th -> try (fst(dest_var(fst(dest_forall(concl th)))) = "i" &&
                          is_imp(snd(dest_forall(concl th))) &&
                          is_conj(rand(snd(dest_forall(concl th)))) &&
                          is_conj(rand(rand(snd(dest_forall(concl th))))))
                     with _ -> false)) THEN
  ASM_SIMP_TAC[TR_BASIC_IXAPP_IN_IXPI] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD])];
   (X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR]) THEN
   (SUBGOAL_THEN
   `!w. w IN ixpi s (\i:S. Ia) ==> tr_tensor_shared (k:A ring) s w IN ring_carrier k`
  ASSUME_TAC THENL
   [REWRITE_TAC[TR_TENSOR_SHARED_APPLY; TR_TENSOR_LAYOUT_COND_01]; ALL_TAC]) THEN
   (ASSUME_TAC(ISPECL [`k:A ring`; `R:A->bool`; `s:S->bool`]
     RH_BLOCK_PRODUCT_IN_LEMMA)) THEN
   (W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_LAYOUT_RING_SUM_IXPROD o
    rand o snd)) THEN
   (ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE; TR_BASIC_FINITE_IXPI; TR_TENSOR_TMUL_APPLY; RING_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[TR_TENSOR_TMUL_APPLY; TR_BASIC_IXPAIR]) THEN
   (TRANS_TAC EQ_TRANS
   `ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
      (\x. ring_mul k ((TT:idx->A) x)
             (ring_sum k Ia (\i. (f:idx->idx->A) i (ixpair x y))))` THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum k Ia (\i. ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
                          (\x. ring_mul k ((TT:idx->A) x)
                                 ((f:idx->idx->A) i (ixpair x y))))` THEN
    CONJ_TAC THENL [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; RING_MUL; RING_SUM_EQ; RING_SUM_LMUL;
      TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (ixpi s (\i:S. Ia))
      (\w. ring_mul k ((TT:idx->A) x)
             (ring_mul k (tr_tensor_shared k s w)
                (ring_product (subring_generated k R) s
                   (\a. (g:idx->S->idx->A) (ixapp s w a) a (ixpair x y)))))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_ASSOC]] THEN
  ASM_SIMP_TAC[RING_SUM_LMUL; TR_BASIC_FINITE_IXPI; RING_MUL] THEN
  AP_TERM_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_SUM_SHARED_MUL] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN
  ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN])]);;

let RH_BLOCK_SUM_DELTA_LEMMA = prove
 (`!(k:A ring) (Ib:B->bool) (TT:B->idx->A) x c i0.
        FINITE Ib /\ i0 IN Ib /\ c IN ring_carrier k /\
        (!i. i IN Ib ==> TT i x IN ring_carrier k) /\
        (!i. i IN Ib /\ ~(i = i0) ==> ring_mul k (TT i x) c = ring_0 k)
        ==> ring_mul k (ring_sum k Ib (\i. TT i x)) c = ring_mul k (TT i0 x) c`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k Ib (\i. if i = i0 then ring_mul k ((TT:B->idx->A) i0 x) c
                       else ring_0 k)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ];
    ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL]]);;

let RH_IS_BLOCK_EXTRACT = prove
 (`!(k:A ring) (R:A->bool) (s:S->bool) L M (Ib:B->bool) TT U
    (Ja:idx->bool) (e:idx->B).
        FINITE s /\ ~(s = {}) /\ FINITE Ib /\
        rh_is_block k s L Ib TT /\
        tr_tensor_layout_supp L SUBSET s /\
        tr_tensor_layout_supp M SUBSET s /\
        (!i x. i IN Ib /\ x IN tr_tensor_layout_fmt L
               ==> TT i x IN ring_carrier k) /\
        (!j. j IN Ja ==> e j IN Ib) /\
        (!j j'. j IN Ja /\ j' IN Ja /\ e j = e j' ==> j = j') /\
        (!j. j IN Ja ==> tr_tensor_layout_i_res k R L (TT (e j)) M U)
        ==> tr_tensor_layout_i_res k R L (\x. ring_sum k Ib (\i. TT i x))
              (tr_tensor_layout_prod M (tr_tensor_layout_shared s (\a. a) Ja))
              (tr_tensor_tmul k U (tr_tensor_shared k s))`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(Ja:idx->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`e:idx->B`; `Ib:B->bool`; `Ja:idx->bool`]
      FINITE_IMAGE_INJ_GENERAL) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE (BINDER_CONV o RAND_CONV)
   [tr_tensor_layout_i_res]) THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `f:idx->idx->A`) THEN
  SUBGOAL_THEN
   `tr_tensor_layout_supp (tr_tensor_layout_prod (L:(S)layout) M) SUBSET s`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_TENSOR_LAYOUT_SUPP_PROD; SUBSET_TRANS; UNION_SUBSET]; ALL_TAC] THEN
  MP_TAC(GEN `j:idx` (DISCH `(j:idx) IN Ja` (ISPECL
   [`subring_generated (k:A ring) R`; `tr_tensor_layout_prod (L:(S)layout) M`;
    `(f:idx->idx->A) j`; `s:S->bool`] TR_TENSOR_LAYOUT_PURE_FACTOR_NONEMPTY))) THEN
  ASM_SIMP_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:idx->S->idx->A`) THEN
  MP_TAC(ISPECL [`s:S->bool`; `\a:S. a`; `Ja:idx->bool`]
    TR_TENSOR_LAYOUT_REL_SHARED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_layout_i_res] THEN
  EXISTS_TAC
   `\p. ring_product (subring_generated (k:A ring) R) s
          (\a. if ?z. tr_tensor_layout_rel (L:(S)layout) a (ixfst p) z /\
                      ~((TT:B->idx->A) ((e:idx->B) (ixapp s (ixsnd (ixsnd p)) a)) z =
                        ring_0 k)
               then (g:idx->S->idx->A) (ixapp s (ixsnd (ixsnd p)) a) a
                      (ixpair (ixfst p) (ixfst (ixsnd p)))
               else ring_0 k)` THEN
  CONJ_TAC) THENL
  [(MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_PROD THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:S` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PURE THEN EXISTS_TAC `a:S` THEN
  REWRITE_TAC[tr_tensor_layout_at] THEN
  MATCH_MP_TAC RH_BLOCK_AT_PAIRS_LEMMA THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                  TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
                  TR_BASIC_IXPAIR_IN_IXPROD] THEN
  REPEAT STRIP_TAC) THENL [(SUBGOAL_THEN `ixapp s (y:idx) a = ixapp s (y':idx) (a:S)` SUBST1_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ixapp s (y':idx) (a:S) IN Ja` ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_BASIC_IXAPP_IN_IXPI]; ALL_TAC] THEN
  SUBGOAL_THEN `!z. tr_tensor_layout_rel (L:(S)layout) a x z <=>
                    tr_tensor_layout_rel L a x'' z`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_SYMM; TR_TENSOR_LAYOUT_TRANS]; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  ASM_MESON_TAC[tr_tensor_layout_at; TR_TENSOR_LAYOUT_REL_PROD_PAIR]); (SUBGOAL_THEN `ixapp s (y:idx) (a:S) IN Ja` ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_BASIC_IXAPP_IN_IXPI]; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD];
    MP_TAC(ISPEC `subring_generated (k:A ring) R` RING_0) THEN
    REWRITE_TAC[SUBRING_GENERATED]])];
   (ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD] THEN
  MAP_EVERY X_GEN_TAC [`y:idx`; `w:idx`] THEN STRIP_TAC THEN
  REWRITE_TAC[TR_TENSOR_TMUL_APPLY; TR_BASIC_IXPAIR] THEN
  SUBGOAL_THEN `?b:S. b IN s` STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!a:S. a IN s ==> ixapp s (w:idx) a IN Ja` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI]; ALL_TAC]) THEN
   (ASSUME_TAC(ISPECL [`k:A ring`; `R:A->bool`; `s:S->bool`]
     RH_BLOCK_PRODUCT_IN_LEMMA) THEN
  SUBGOAL_THEN
   `!i x. i IN Ib /\ x IN tr_tensor_layout_fmt L /\
          (?a. a IN s /\ ~(i = (e:idx->B) (ixapp s (w:idx) a)))
          ==> ring_mul k ((TT:B->idx->A) i x)
                (ring_product (subring_generated k R) s
                  (\a. if ?z. tr_tensor_layout_rel (L:(S)layout) a x z /\
                              ~(TT (e (ixapp s w a)) z = ring_0 k)
                       then (g:idx->S->idx->A) (ixapp s w a) a (ixpair x y)
                       else ring_0 k)) = ring_0 k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `(TT:B->idx->A) i x = ring_0 k` THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_LZERO THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(MESON[RING_MUL_RZERO]
     `!k x p:A. x IN ring_carrier k /\ p = ring_0 k
                ==> ring_mul k x p = ring_0 k`) THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MATCH_MP_TAC(REWRITE_RULE[SUBRING_GENERATED]
       (ISPEC `subring_generated (k:A ring) R` RING_PRODUCT_ZERO)) THEN
      EXISTS_TAC `a:S` THEN ASM_SMT_TAC[rh_is_block]];
    ALL_TAC]) THEN
   (SUBGOAL_THEN `(e:idx->B) (ixapp s (w:idx) (b:S)) IN Ib` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
      (\x. ring_mul k ((TT:B->idx->A) ((e:idx->B) (ixapp s (w:idx) (b:S))) x)
             (ring_product (subring_generated k R) s
               (\a. if ?z. tr_tensor_layout_rel L a x z /\
                           ~(TT (e (ixapp s w a)) z = ring_0 k)
                    then (g:idx->S->idx->A) (ixapp s w a) a (ixpair x y)
                    else ring_0 k)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RH_BLOCK_SUM_DELTA_LEMMA THEN ASM_SMT_TAC[]]) THEN
   (SUBGOAL_THEN `(U:idx->A) y IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_SUM]; ALL_TAC] THEN
  REWRITE_TAC[TR_TENSOR_SHARED_APPLY] THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_RID] THEN
    SUBGOAL_THEN `(U:idx->A) y =
                  ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
                    (\x. ring_mul k ((TT:B->idx->A) ((e:idx->B) (ixapp s (w:idx) (b:S))) x)
                           ((f:idx->idx->A) (ixapp s w b) (ixpair x y)))`
    SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `(TT:B->idx->A) ((e:idx->B) (ixapp s (w:idx) (b:S))) x = ring_0 k`
    THENL
     [ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD; RING_MUL_LZERO];
      ALL_TAC] THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN `ixpair x y IN tr_tensor_layout_fmt
                    (tr_tensor_layout_prod (L:(S)layout) M)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_PRODUCT_EQ; TR_TENSOR_LAYOUT_REFL];
    ALL_TAC]) THEN
   (ASM_SIMP_TAC[RING_MUL_RZERO] THEN CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS `ring_sum (k:A ring) (tr_tensor_layout_fmt (L:(S)layout))
                        (\x:idx. ring_0 k)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ];
    REWRITE_TAC[RING_SUM_0]])]);;
