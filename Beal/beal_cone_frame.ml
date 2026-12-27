(* ========================================================================= *)
(* Comparison of bodies in all separated contexts (beal_cone_body_frame_le)  *)
(* from a contraction with a tensor; every body is within a finite cost of a *)
(* separating body; the comparison under translation and finite sums.        *)
(*                                                                           *)
(* The file has no definition. Its theorems are                              *)
(* BEAL_CONE_PROOF_FRAME_CONTRACT, _EXISTS_FRAME, _FRAME_SHIFT, _FRAME_SUM.  *)
(* (BEAL_CONE_PROOF_FRAME_SHIFT has the statement of                         *)
(* BEAL_CONE_BODY_FRAME_LE_SHIFT of Beal/beal_cone_costs_b.ml, which cites   *)
(* it; it is proved from BEAL_CONE_PROOF_ORD_SHIFT and may be used below     *)
(* Beal/beal_cone.ml.) No statement of this file uses a law of the costs.    *)
(*                                                                           *)
(* Encoding (that of Beal/beal_cone_price.ml and                             *)
(* Beal/beal_cone_ordinary.ml).                                              *)
(* - BEAL_CONE_PROOF_FRAME_CONTRACT: the tensor A on the pairs of indices of *)
(*   u and t is A:idx->A on the codes ixpair i j, with values in the carrier *)
(*   there; the sum over the indices of u is the ring sum over               *)
(*   beal_cone_fam_idx u; the product of the layouts of u and t is           *)
(*   tr_tensor_layout_prod; that the price of A is at most d is              *)
(*   rh_bot_le (..) (SOME d); the generator of c is                          *)
(*   beal_cone_body_out L X c.                                               *)
(*   The typing of u (beal_cone_fam) and of A is explicit.                   *)
(* - BEAL_CONE_PROOF_FRAME_SUM: the index set is a finite set s of any type  *)
(*   C; sums of bodies are beal_cone_body_sum L X s b, the sum of the reals  *)
(*   is sum s d.                                                             *)
(* - BEAL_CONE_PROOF_FRAME_CONTRACT, _FRAME_SHIFT and _FRAME_SUM have no     *)
(*   finiteness of X (Beal/beal_cone_wire.ml applies                         *)
(*   BEAL_CONE_PROOF_FRAME_CONTRACT to an arbitrary X, for                   *)
(*   BEAL_CONE_PROOF_LEG_DISCOUNT); BEAL_CONE_PROOF_EXISTS_FRAME has         *)
(*   FINITE X.                                                               *)
(* The proofs. BEAL_CONE_PROOF_FRAME_CONTRACT: in a separated context Y the  *)
(* two ordinary prices are the prices of the totals of the products with the *)
(* generator of the context (BEAL_CONE_PROOF_VAL_ORD); the total for b is    *)
(* the contraction of the total for the family u with the tensor A (the      *)
(* hypothesis, RING_SUM_SWAP), whose price is at most the sum of the two     *)
(* prices (BEAL_CONE_FRAME_CONTRACT_VAL:                                     *)
(* RH_FLEX_PRICE_VAL_LE_OF_PULL_CONTRACT of Tensor/rh_price_basic.ml with    *)
(* RH_FLEX_PRICE_VAL_TMUL of Tensor/rh_price_defs.ml), and the family u is   *)
(* simulated by the generator of c (BEAL_CONE_PROOF_VAL_LE_OF_SIM with       *)
(* BEAL_CONE_FAM_SIM_TMUL). BEAL_CONE_PROOF_EXISTS_FRAME:                    *)
(* BEAL_CONE_PROOF_FRAME_CONTRACT with the family of a separating view of c  *)
(* (BEAL_CONE_PROOF_SEP_SIM_VIEW) and the total of (view) tmul (generator of *)
(* b) as the tensor (BEAL_CONE_FAM_TOTAL_VIEW_TMUL_ENCODE of                 *)
(* Beal/beal_cone_batch.ml).                                                 *)
(* Auxiliary lemmas, prefix BEAL_CONE_FRAME_: _CONTRACT_VAL (the price of    *)
(* the contraction of two tensors over a common format is at most the sum of *)
(* their prices; any sites), _BOT_LEMMA (x <= y + z, x = SOME a,             *)
(* y <= SOME b, z <= SOME d for rh_bot_le and rh_bot_add give a <= b + d).   *)
(* Inputs: Beal/beal_cone_ordinary.ml (through it Beal/beal_cone_batch.ml,   *)
(* Beal/beal_cone_price.ml: beal_cone_body_frame_le, beal_cone_body_ord;     *)
(* Beal/beal_cone_separation.ml: beal_cone_body_sep);                        *)
(* Tensor/rh_price_basic.ml through Beal/beal_prelude.ml.                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_ordinary.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* Auxiliary lemmas. The first is the tensor part of the proof of            *)
(* BEAL_CONE_PROOF_FRAME_CONTRACT (RH_FLEX_PRICE_VAL_LE_OF_PULL_CONTRACT     *)
(* with RH_FLEX_PRICE_VAL_TMUL): the price of the contraction of two tensors *)
(* over a common format is at most the sum of their prices. The second is    *)
(* the arithmetic of the three inequalities with rh_bot_le and rh_bot_add.   *)
let BEAL_CONE_FRAME_CONTRACT_VAL = prove
 (`!(k:A ring) v (P:flex_price) D E G TT A U.
        rh_flex_price k v P /\
        (!p. p IN tr_tensor_layout_fmt (tr_tensor_layout_prod D E)
             ==> TT p IN ring_carrier k) /\
        (!q. q IN tr_tensor_layout_fmt (tr_tensor_layout_prod E G)
             ==> A q IN ring_carrier k) /\
        (!y. y IN tr_tensor_layout_fmt (tr_tensor_layout_prod D G)
             ==> U y = ring_sum k (tr_tensor_layout_fmt E)
                         (\z. ring_mul k (TT (ixpair (ixfst y) z))
                                         (A (ixpair z (ixsnd y)))))
        ==> rh_bot_le (P (tr_tensor_layout_prod D G) U)
                      (rh_bot_add (P (tr_tensor_layout_prod D E) TT)
                                  (P (tr_tensor_layout_prod E G) A))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:flex_price`;
    `tr_tensor_layout_prod (D:(S)layout) E`;
    `tr_tensor_layout_prod (E:(S)layout) G`;
    `TT:idx->A`; `A:idx->A`] RH_FLEX_PRICE_VAL_TMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RH_FLEX_PRICE_VAL_LE_OF_PULL_CONTRACT THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->real`; `E:(S)layout`;
    `\p. ixpair (ixpair (ixfst (ixfst p)) (ixsnd p)) (ixpair (ixsnd p) (ixsnd
    (ixfst p)))`; `\p:idx. ring_1 (k:A ring)`] THEN REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BASIC_FLEX) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_PURE_CONST; RING_1; REAL_LE_REFL] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TR_TENSOR_LAYOUT_REL_PROD]) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; tr_tensor_tmul] THEN
    ASM_SMT_TAC[RING_MUL; TR_BASIC_IXPROD_FST_SND];
    REWRITE_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD_PAIR] THEN
    REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD] THEN SIMP_TAC[];
    X_GEN_TAC `y:idx` THEN REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[tr_tensor_tmul; TR_BASIC_IXPAIR] THEN
    ASM_SMT_TAC[RING_MUL_RID; RING_MUL; TR_BASIC_IXPAIR_IN_IXPROD;
      TR_BASIC_IXPROD_FST_SND]]);;

let BEAL_CONE_FRAME_BOT_LEMMA = prove
 (`!x y z a b d.
        rh_bot_le x (rh_bot_add y z) /\ x = SOME a /\
        rh_bot_le y (SOME b) /\ rh_bot_le z (SOME d)
        ==> a <= b + d`,
  ASM_SMT_TAC[RH_BOT_LE_ADD2; RH_BOT_ADD; RH_BOT_LE_TRANS; RH_BOT_LE]);;

(* Feed through a tensor A: if a family available from body c gets converted *)
(* to body b upon contraction with A, the price of using b instead of c is   *)
(* at most the price of A                                                    *)
let BEAL_CONE_PROOF_FRAME_CONTRACT = prove
 (`!(L:beal_pm) X b c t u (A:idx->A) d.
        beal_cone_price_model L /\
        beal_cone_body L X b /\ beal_cone_body L X c /\
        beal_cone_fam (beal_cone_pm_ring L) X u /\
        beal_cone_body_gen L X b t /\
        beal_cone_fam_sim (beal_cone_pm_ring L) (beal_cone_pm_int L) X
          (beal_cone_body_out L X c) u /\
        (!i j. i IN beal_cone_fam_idx u /\ j IN beal_cone_fam_idx t
               ==> A (ixpair i j) IN ring_carrier (beal_cone_pm_ring L)) /\
        (!x j. x IN X /\ j IN beal_cone_fam_idx t
               ==> beal_cone_fam_coeff t x j =
                   ring_sum (beal_cone_pm_ring L) (beal_cone_fam_idx u)
                     (\i. ring_mul (beal_cone_pm_ring L)
                            (beal_cone_fam_coeff u x i) (A (ixpair i j)))) /\
        rh_bot_le
          (beal_cone_pm_price L
             (tr_tensor_layout_prod (beal_cone_fam_lay u) (beal_cone_fam_lay t))
             A)
          (SOME d)
        ==> beal_cone_body_frame_le L X b c d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_cone_body_frame_le] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`L:beal_pm`; `Y:idx->bool`; `s:beal_body`]
    BEAL_CONE_BODY_OUT_GEN) THEN
  MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`; `c:beal_body`]
    BEAL_CONE_BODY_OUT_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `co:beal_fam = beal_cone_body_out (L:beal_pm) X c` THEN
  ABBREV_TAC `so:beal_fam = beal_cone_body_out (L:beal_pm) Y s` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_cone_fam (beal_cone_pm_ring (L:beal_pm)) Y so /\
    beal_cone_fam (beal_cone_pm_ring L) X co /\
    beal_cone_fam (beal_cone_pm_ring L) X t`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_GENS_FAM]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_PM_INT_SUBRING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CONE_ORDINARY_FLEX) THEN
  MATCH_MP_TAC BEAL_CONE_FRAME_BOT_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`beal_cone_pm_price (L:beal_pm)
       (beal_cone_fam_lay
          (beal_cone_fam_tmul (beal_cone_pm_ring L) so
                              (beal_cone_fam_comap t f)))
       (beal_cone_fam_total (beal_cone_pm_ring L) Y
          (beal_cone_fam_tmul (beal_cone_pm_ring L) so
                              (beal_cone_fam_comap t f)))`;
    `beal_cone_pm_price (L:beal_pm)
       (beal_cone_fam_lay
          (beal_cone_fam_tmul (beal_cone_pm_ring L) so
                              (beal_cone_fam_comap u f)))
       (beal_cone_fam_total (beal_cone_pm_ring L) Y
          (beal_cone_fam_tmul (beal_cone_pm_ring L) so
                              (beal_cone_fam_comap u f)))`;
    `beal_cone_pm_price (L:beal_pm)
       (tr_tensor_layout_prod (beal_cone_fam_lay (u:beal_fam))
                              (beal_cone_fam_lay (t:beal_fam))) A`] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE
     [beal_cone_fam_tmul; beal_cone_fam_comap; beal_cone_fam_lay;
      beal_cone_fam_total; beal_cone_fam_coeff; beal_cone_fam_idx;
      beal_cone_fam]) THEN
    REWRITE_TAC
     [beal_cone_fam_tmul; beal_cone_fam_comap; beal_cone_fam_lay;
      beal_cone_fam_total; beal_cone_fam_coeff] THEN
    MATCH_MP_TAC BEAL_CONE_FRAME_CONTRACT_VAL THEN
    MAP_EVERY EXISTS_TAC
     [`beal_cone_pm_ring (L:beal_pm)`; `beal_cone_pm_av (L:beal_pm)`] THEN
    ASM_SIMP_TAC[RING_SUM; TR_TENSOR_LAYOUT_REL_PROD;
                    TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
    MAP_EVERY X_GEN_TAC [`i:idx`; `j:idx`] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (beal_cone_pm_ring (L:beal_pm)) Y
        (\x. ring_sum (beal_cone_pm_ring L)
               (tr_tensor_layout_fmt (FST (u:beal_fam)))
               (\z. ring_mul (beal_cone_pm_ring L) (SND (so:beal_fam) x i)
                      (ring_mul (beal_cone_pm_ring L)
                         (SND u ((f:idx->idx) x) z)
                         ((A:idx->A) (ixpair z j)))))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ; RING_SUM_LMUL; TR_TENSOR_LAYOUT_FINITE; RING_MUL];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; RING_MUL; RING_SUM_EQ; RING_SUM_RMUL;
      RING_MUL_ASSOC];
    MATCH_MP_TAC BEAL_CONE_PROOF_VAL_ORD THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_GEN_ADD;
      BEAL_CONE_BODY_SEP_ADD_RIGHT; BEAL_CONE_BODY_COMAP;
      BEAL_CONE_BODY_GEN_COMAP];
    MP_TAC(ISPECL
     [`L:beal_pm`; `Y:idx->bool`;
      `beal_cone_body_add (L:beal_pm) Y s (beal_cone_body_comap L X Y c f)`;
      `beal_cone_fam_tmul (beal_cone_pm_ring (L:beal_pm)) so
                          (beal_cone_fam_comap co f)`]
     BEAL_CONE_PROOF_VAL_ORD) THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_GEN_ADD;
      BEAL_CONE_BODY_SEP_ADD_RIGHT; BEAL_CONE_BODY_COMAP;
      BEAL_CONE_BODY_GEN_COMAP] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[BEAL_CONE_PROOF_VAL_LE_OF_SIM; BEAL_CONE_FAMILY_TMUL;
      BEAL_CONE_FAM_SIM_TMUL; BEAL_CONE_FAM_SIM_REFL; BEAL_CONE_FAM_SIM_COMAP;
        BEAL_CONE_FAMILY_COMAP]]);;

(* A separating body is powerful enough to produce anything for finite cost *)
let BEAL_CONE_PROOF_EXISTS_FRAME = prove
 (`!(L:beal_pm) X c b.
        beal_cone_price_model L /\ FINITE X /\
        beal_cone_body L X c /\ beal_cone_body L X b /\
        beal_cone_body_sep L X c
        ==> ?d. beal_cone_body_frame_le L X b c d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`; `c:beal_body`;
    `beal_cone_body_out (L:beal_pm) X c`] BEAL_CONE_PROOF_SEP_SIM_VIEW) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_OUT_GEN] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:(real^2)view` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL BEAL_CONE_BODY_OUT_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `tb:beal_fam = beal_cone_body_out (L:beal_pm) X b` THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `AA = beal_cone_fam_total (beal_cone_pm_ring (L:beal_pm)) X
           (beal_cone_fam_tmul (beal_cone_pm_ring L)
              (beal_cone_fam_view (beal_cone_pm_ring L) V) tb)` THEN
  EXISTS_TAC
   `rh_flex_price_real (beal_cone_pm_price (L:beal_pm))
      (tr_tensor_layout_prod
         (beal_cone_fam_lay (beal_cone_fam_view (beal_cone_pm_ring L) V))
         (beal_cone_fam_lay (tb:beal_fam))) (AA:idx->A)` THEN
  MATCH_MP_TAC BEAL_CONE_PROOF_FRAME_CONTRACT THEN
  MAP_EVERY EXISTS_TAC
   [`tb:beal_fam`; `beal_cone_fam_view (beal_cone_pm_ring (L:beal_pm)) V`;
    `AA:idx->A`] THEN
  ASM_SIMP_TAC[RH_FLEX_PRICE_VAL_LE_REAL] THEN
  SUBGOAL_THEN
   `!i j. (AA:idx->A) (ixpair i j) IN ring_carrier (beal_cone_pm_ring (L:beal_pm))`
  ASSUME_TAC THENL
   [EXPAND_TAC "AA" THEN REWRITE_TAC[beal_cone_fam_total; RING_SUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[beal_cone_fam; beal_cone_fam_view; beal_cone_fam_basis;
                beal_cone_fam_coeff; TR_TENSOR_LAYOUT_COND_01];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST
   [`beal_cone_pm_ring (L:beal_pm)`,`k:A ring`; `tb:beal_fam`,`t:beal_fam`]
   (SPEC_ALL BEAL_CONE_FAM_TOTAL_VIEW_TMUL_ENCODE)) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_GENS_FAM; beal_cone_fam_idx; beal_cone_fam_view;
    beal_cone_fam_basis; beal_cone_fam_coeff; RH_VIEW_LAYOUT; RING_SUM_DELTA_MUL;
    RH_VIEW_ENCODE_IN_SPACE]);;

let BEAL_CONE_PROOF_FRAME_SHIFT = prove
 (`!(L:beal_pm) X b c d a.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body L X c /\ beal_cone_body_frame_le L X b c d
        ==> beal_cone_body_frame_le L X (beal_cone_body_shift L X b a)
                                        (beal_cone_body_shift L X c a) d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cone_body_frame_le] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`Y:idx->bool`; `f:idx->idx`;
    `beal_cone_body_shift (L:beal_pm) Y s (--a)`] o
   GEN_REWRITE_RULE I [beal_cone_body_frame_le]) THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_SEP_SHIFT; BEAL_CONE_PROOF_ORD_SHIFT;
    BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_ADD_SHIFT; BEAL_CONE_BODY_SHIFT_SHIFT;
    VECTOR_ADD_LINV; BEAL_CONE_BODY_SHIFT_ZERO; BEAL_CONE_BODY_COMAP_SHIFT;
      beal_cone_body_shift; BEAL_CONE_BODY_MAP; BEAL_CONE_BODY_COMAP]);;

let BEAL_CONE_PROOF_FRAME_SUM = prove
 (`!(L:beal_pm) X (s:C->bool) b c d.
        beal_cone_price_model L /\ FINITE s /\
        (!i. i IN s ==> beal_cone_body L X (b i) /\ beal_cone_body L X (c i)) /\
        (!i. i IN s ==> beal_cone_body_frame_le L X (b i) (c i) (d i))
        ==> beal_cone_body_frame_le L X
              (beal_cone_body_sum L X s b) (beal_cone_body_sum L X s c)
              (sum s d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`s:C->bool`,`s:C->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_BODY_SUM_CLAUSES; SUM_CLAUSES; beal_cone_body_frame_le;
      REAL_ADD_RID; REAL_LE_REFL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_INSERT; BEAL_CONE_BODY_SUM_CLAUSES; SUM_CLAUSES;
    BEAL_CONE_BODY_FRAME_LE_ADD; BEAL_CONE_BODY_SUM]);;

type_invention_error := false;;
