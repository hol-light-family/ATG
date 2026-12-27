(* ========================================================================= *)
(* Generating families of finite sums of bodies and of batches, and the      *)
(* totals of the families (view of V) tmul t and of their batches:           *)
(* evaluation at encoded assignments, support, and compatibility with ring   *)
(* homomorphisms of the coefficients.                                        *)
(*                                                                           *)
(*   beal_cone_fam_batch k t n         the batch of the family t for the     *)
(*                                     words of length n                     *)
(*                                                                           *)
(* Encoding (that of Beal/beal_cone_price.ml for words).                     *)
(* - A family does not carry its set of assignments, so the batch of a       *)
(*   family depends on t and n only: beal_cone_fam_batch k t n is the batch  *)
(*   for every set s of words; the set s (s SUBSET ixpow X n) appears where  *)
(*   the total is taken (beal_cone_fam_total k s) and where a body on s is   *)
(*   generated.                                                              *)
(* - Words of length n are codes w IN ixpow X n with letters                 *)
(*   ixapp {i | i < n} w i. An index of a batch family is a code             *)
(*   j IN ixpow (ixprod (rh_view_space V) (beal_cone_fam_idx t)) n; in       *)
(*   BEAL_CONE_FAM_TOTAL_BATCH_ENCODE, where it is built from indices of t,  *)
(*   j is a function j:num->idx and the index is                             *)
(*   ixfun {i | i < n} (\i. ixpair (rh_view_encode V ..) (j i)).             *)
(* - A ring homomorphism of the coefficients is                              *)
(*   ring_homomorphism (k,k') ph; the index set of a finite sum of bodies    *)
(*   is a finite set J of any type.                                          *)
(* - The statements have the typing hypotheses beal_cone_fam k X t and the   *)
(*   memberships of the indices (j in the format): ring_mul and the          *)
(*   homomorphism are not specified outside the carriers.                    *)
(* - BEAL_CONE_FAM_SIM_TPI has the typing of the families t i only, not of   *)
(*   the u i (as BEAL_CONE_FAM_SIM_TMUL).                                    *)
(* Inputs: Beal/beal_cone_price.ml (beal_cone_body_batch; through it         *)
(* Beal/beal_cone_body.ml, Beal/beal_cone_family.ml, Beal/beal_cone_tap.ml); *)
(* Tensor/rh_price_view_push.ml, Tensor/tr_tensor_layout_restrictions.ml     *)
(* (TR_TENSOR_LAYOUT_PURE_PROD, _PURE_PULL) through Beal/beal_prelude.ml.    *)
(* The proofs. BEAL_CONE_FAM_SIM_TPI: the kernel of the product is the       *)
(* product of the kernels pulled back along the evaluations                  *)
(* (BEAL_CONE_BATCH_PURE_PRODUCT, TR_TENSOR_LAYOUT_PURE_PULL), and the       *)
(* product of the sums is expanded by TR_TENSOR_LAYOUT_PRODUCT_SUM_IXPI.     *)
(* BEAL_CONE_BODY_GEN_SUM: induction on the index set                        *)
(* (FINITE_INDUCT_STRONG), with the reindexing between ixpi (a INSERT J)     *)
(* and the pairs (BEAL_CONE_BATCH_IXPI_INSERT). The totals: the sum over     *)
(* the assignments has one nonzero term (RING_SUM_DELTA), or none.           *)
(* Auxiliary lemmas, prefix BEAL_CONE_BATCH_:                                *)
(* BEAL_CONE_BATCH_PURE_PRODUCT (a product in                                *)
(* k of kernels pure over the subring is pure over the subring), _TPI_FAM    *)
(* (the product family is typed), _TPI_EMPTY (the empty product is the unit  *)
(* family), _IXPI_INSERT (the bijection between ixprod (A a) (ixpi J A) and  *)
(* ixpi (a INSERT J) A), _PI_INSERT_REL (it respects the relations of the    *)
(* layouts), _GEN_SUM_LEMMA (BEAL_CONE_BODY_GEN_SUM in the form of the       *)
(* induction).                                                               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 17 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_price.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Finite products of families and finite sums of bodies.                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_BATCH_PURE_PRODUCT = prove
 (`!(k:A ring) R (L:(S)layout) (s:B->bool) TT.
        FINITE s /\
        (!i. i IN s ==> tr_tensor_layout_pure (subring_generated k R) L (TT i))
        ==> tr_tensor_layout_pure (subring_generated k R) L
              (\x. ring_product k s (\i. TT i x))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_CONGR THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_PROD; ring_product_subring_generated_v2;
    TR_TENSOR_LAYOUT_PURE_IN_CARRIER]);;

let BEAL_CONE_FAM_SIM_TPI = prove
 (`!(k:A ring) R X (J:B->bool) t u.
        R subring_of k /\ FINITE J /\
        (!i. i IN J ==> beal_cone_fam k X (t i)) /\
        (!i. i IN J ==> beal_cone_fam_sim k R X (t i) (u i))
        ==> beal_cone_fam_sim k R X (beal_cone_fam_tpi k J t)
                                    (beal_cone_fam_tpi k J u)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cone_fam_sim; beal_cone_fam; beal_cone_fam_tpi;
              beal_cone_fam_idx; beal_cone_fam_lay; beal_cone_fam_coeff] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV
   [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `f:B->idx->A`) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PI] THEN
  ABBREV_TAC `P = ixpi (J:B->bool)
                    (\i. tr_tensor_layout_fmt (FST ((t:B->beal_fam) i)))` THEN
  ABBREV_TAC `Q = ixpi (J:B->bool)
                    (\i. tr_tensor_layout_fmt (FST ((u:B->beal_fam) i)))` THEN
  SUBGOAL_THEN
   `(!z (i:B). z IN P /\ i IN J
               ==> ixapp J z i IN tr_tensor_layout_fmt (FST ((t:B->beal_fam) i))) /\
    (!z (i:B). z IN Q /\ i IN J
               ==> ixapp J z i IN tr_tensor_layout_fmt (FST ((u:B->beal_fam) i)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  EXISTS_TAC
   `\p. ring_product k J
          (\i:B. (f:B->idx->A) i
                   (ixpair (ixapp J (ixfst p) i) (ixapp J (ixsnd p) i)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_BATCH_PURE_PRODUCT THEN
    ASM_SIMP_TAC[] THEN
    X_GEN_TAC `i:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_PULL THEN
    ASM_SMT_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD_PAIR;
      TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_PI];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[TR_BASIC_IXPAIR] THEN
  TRANS_TAC EQ_TRANS
   `ring_product k (J:B->bool)
      (\i. ring_sum k (tr_tensor_layout_fmt (FST ((t:B->beal_fam) i)))
             (\a. ring_mul k (SND (t i) x a)
                    ((f:B->idx->A) i (ixpair a (ixapp J j i)))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_PRODUCT_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `J:B->bool`;
    `\i. tr_tensor_layout_fmt (FST ((t:B->beal_fam) i))`;
    `\(i:B) a. ring_mul k (SND ((t:B->beal_fam) i) x a)
                 ((f:B->idx->A) i (ixpair a (ixapp J j i)))`]
   TR_TENSOR_LAYOUT_PRODUCT_SUM_IXPI) THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; RING_MUL; RING_SUM_EQ; RING_PRODUCT_MUL;
    TR_TENSOR_LAYOUT_I_RES_PURE_IN_CARRIER; TR_TENSOR_LAYOUT_REL_PROD;
    TR_BASIC_IXPAIR_IN_IXPROD]);;

(* Auxiliary lemmas: the product family is typed, the empty product is the   *)
(* unit family, and the reindexing between ixpi (a INSERT J) and the pairs:  *)
(* a bijection that respects the layouts. Then BEAL_CONE_BODY_GEN_SUM by     *)
(* induction on the index set.                                               *)
let BEAL_CONE_BATCH_TPI_FAM = prove
 (`!(k:A ring) X (J:B->bool) t.
        beal_cone_fam k X (beal_cone_fam_tpi k J t)`,
  REWRITE_TAC[beal_cone_fam; beal_cone_fam_tpi; beal_cone_fam_coeff;
              RING_PRODUCT]);;

let BEAL_CONE_BATCH_TPI_EMPTY = prove
 (`!(k:A ring) (t:B->beal_fam).
        beal_cone_fam_tpi k {} t = beal_cone_fam_unit k`,
  REWRITE_TAC[beal_cone_fam_tpi; beal_cone_fam_unit; RING_PRODUCT_CLAUSES;
              tr_tensor_layout_pi; tr_tensor_layout_subsingle;
              TR_BASIC_IXPI_EMPTY; NOT_IN_EMPTY]);;

let BEAL_CONE_BATCH_IXPI_INSERT = prove
 (`!(a:B) J A.
        FINITE J /\ ~(a IN J)
        ==> BIJ (\p. ixfun (a INSERT J)
                       (\j. if j = a then ixfst p else ixapp J (ixsnd p) j))
                (ixprod (A a) (ixpi J A)) (ixpi (a INSERT J) A)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BIJ; INJ; SURJ] THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ r ==> (p /\ q) /\ p /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXPROD_FST_SND;
      TR_BASIC_IXAPP_IN_IXPI; FINITE_INSERT];
    MAP_EVERY X_GEN_TAC [`p:idx`; `q:idx`] THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ; FORALL_IN_INSERT; FINITE_INSERT] THEN
    ASM_SMT_TAC[TR_BASIC_IXPI_EXT;
      TR_BASIC_IXPROD_FST_SND];
    X_GEN_TAC `z:idx` THEN REWRITE_TAC[TR_BASIC_IN_IXPI] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:B->idx` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ixpair ((g:B->idx) a) (ixfun J g)` THEN
    ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXFUN_IN_IXPI;
                 TR_BASIC_IXPAIR; IN_INSERT; TR_BASIC_IXFUN_EQ; FINITE_INSERT] THEN
    ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN]]);;

let BEAL_CONE_BATCH_PI_INSERT_REL = prove
 (`!(a:B) J (D:B->(S)layout) s p q.
        FINITE J /\ ~(a IN J) /\
        p IN ixprod (tr_tensor_layout_fmt (D a))
                    (ixpi J (\i. tr_tensor_layout_fmt (D i))) /\
        q IN ixprod (tr_tensor_layout_fmt (D a))
                    (ixpi J (\i. tr_tensor_layout_fmt (D i)))
        ==> (tr_tensor_layout_rel
               (tr_tensor_layout_prod (D a) (tr_tensor_layout_pi J D)) s p q <=>
             tr_tensor_layout_rel (tr_tensor_layout_pi (a INSERT J) D) s
               (ixfun (a INSERT J)
                  (\j. if j = a then ixfst p else ixapp J (ixsnd p) j))
               (ixfun (a INSERT J)
                  (\j. if j = a then ixfst q else ixapp J (ixsnd q) j)))`,
  ASM_SMT_TAC[FINITE_INSERT; TR_TENSOR_LAYOUT_REL_PI_FUN; TR_TENSOR_LAYOUT_REL_PROD;
    TR_TENSOR_LAYOUT_REL_PI; TR_BASIC_IXPROD_FST_SND]);;

let BEAL_CONE_BATCH_GEN_SUM_LEMMA = prove
 (`!(L:beal_pm) X b t.
        beal_cone_price_model L
        ==> !J:B->bool.
                FINITE J
                ==> (!i. i IN J
                         ==> beal_cone_body L X (b i) /\
                             beal_cone_body_gen L X (b i) (t i))
                    ==> beal_cone_body_gen L X (beal_cone_body_sum L X J b)
                          (beal_cone_fam_tpi (beal_cone_pm_ring L) J t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_SUM_CLAUSES; BEAL_CONE_BATCH_TPI_EMPTY;
     BEAL_CONE_BODY_ZERO];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `J:B->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `k = beal_cone_pm_ring (L:beal_pm)` THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_SUM_CLAUSES; FORALL_IN_INSERT] THEN
  SUBGOAL_THEN
   `beal_cone_body_gen (L:beal_pm) X
      (beal_cone_body_add L X (b (a:B)) (beal_cone_body_sum L X J b))
      (beal_cone_fam_tmul k (t a) (beal_cone_fam_tpi k J t))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_GEN_ADD; BEAL_CONE_BODY_SUM];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CONE_BODY_GEN_REINDEX THEN
  MAP_EVERY EXISTS_TAC [`beal_cone_fam_tmul (k:A ring) ((t:B->beal_fam) a)
    (beal_cone_fam_tpi k J t)`; `\p. ixfun ((a:B) INSERT J) (\j. if j = a then ixfst
    p else ixapp J (ixsnd p) j)`] THEN
  ASM_SIMP_TAC[BEAL_CONE_BATCH_TPI_FAM] THEN
  REWRITE_TAC[beal_cone_fam_tmul; beal_cone_fam_tpi; beal_cone_fam_idx;
              beal_cone_fam_lay; beal_cone_fam_coeff] THEN
  SUBGOAL_THEN
   `tr_tensor_layout_fmt
      (tr_tensor_layout_pi (J:B->bool) (\i. FST ((t:B->beal_fam) i))) =
    ixpi J (\i. tr_tensor_layout_fmt (FST (t i))) /\
    tr_tensor_layout_fmt
      (tr_tensor_layout_pi ((a:B) INSERT J) (\i. FST ((t:B->beal_fam) i))) =
    ixpi (a INSERT J) (\i. tr_tensor_layout_fmt (FST (t i)))`
   (fun th -> REWRITE_TAC[th; CONJUNCT1(SPEC_ALL TR_TENSOR_LAYOUT_REL_PROD)])
  THENL [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PI; FINITE_INSERT]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BATCH_IXPI_INSERT];
    MAP_EVERY X_GEN_TAC [`s:real^2`; `p:idx`; `q:idx`] THEN STRIP_TAC THEN
    MATCH_MP_TAC BEAL_CONE_BATCH_PI_INSERT_REL THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`x:idx`; `p:idx`] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_product k ((a:B) INSERT J)
        (\j. SND ((t:B->beal_fam) j) x
               (if j = a then ixfst p else ixapp J (ixsnd p) j))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_SMT_TAC[RING_PRODUCT_EQ; TR_BASIC_IXAPP_IXFUN; FINITE_INSERT]] THEN
    SUBGOAL_THEN
     `SND ((t:B->beal_fam) a) x (ixfst p) IN ring_carrier (k:A ring)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[beal_cone_fam; beal_cone_fam_idx; beal_cone_fam_coeff;
       TR_BASIC_IXPROD_FST_SND; BEAL_CONE_BODY_GENS_FAM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES] THEN
    AP_TERM_TAC THEN
    ASM_SMT_TAC[RING_PRODUCT_EQ]]);;

let BEAL_CONE_BODY_GEN_SUM = prove
 (`!(L:beal_pm) X (J:B->bool) b t.
        beal_cone_price_model L /\ FINITE J /\
        (!i. i IN J
             ==> beal_cone_body L X (b i) /\
                 beal_cone_body_gen L X (b i) (t i))
        ==> beal_cone_body_gen L X (beal_cone_body_sum L X J b)
              (beal_cone_fam_tpi (beal_cone_pm_ring L) J t)`,
  ASM_SMT_TAC[BEAL_CONE_BATCH_GEN_SUM_LEMMA]);;

(* The batch of a family: restrict a power to the words in s (the family     *)
(* does not depend on s)                                                     *)
let beal_cone_fam_batch = new_definition
 `beal_cone_fam_batch (k:A ring) (t:beal_fam) (n:num) =
    beal_cone_fam_tpi k {i:num | i < n}
      (\i. beal_cone_fam_comap t (\x. ixapp {i:num | i < n} x i))`;;

let BEAL_CONE_BODY_GEN_BATCH = prove
 (`!(L:beal_pm) X b t (n:num) s.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body_gen L X b t /\ FINITE s /\ s SUBSET ixpow X n
        ==> beal_cone_body_gen L s (beal_cone_body_batch L X b n s)
              (beal_cone_fam_batch (beal_cone_pm_ring L) t n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cone_body_batch; beal_cone_fam_batch] THEN
  MATCH_MP_TAC BEAL_CONE_BODY_GEN_SUM THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_COMAP; BEAL_CONE_BODY_GEN_COMAP;
    TR_TENSOR_PRICE_POWER_IXPOW_APP]);;

(* ------------------------------------------------------------------------- *)
(* Totals of (view of V) tmul t and of its batches.                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_FAM_TOTAL_VIEW_TMUL_ENCODE = prove
 (`!(k:A ring) X V t x j.
        FINITE X /\ rh_view_carrier V = X /\ beal_cone_fam k X t /\
        rh_view_separates V /\ x IN X /\ j IN beal_cone_fam_idx t
        ==> beal_cone_fam_total k X
              (beal_cone_fam_tmul k (beal_cone_fam_view k V) t)
              (ixpair (rh_view_encode V x) j) =
            beal_cone_fam_coeff t x j`,
  REWRITE_TAC[beal_cone_fam; beal_cone_fam_total; beal_cone_fam_tmul;
              beal_cone_fam_view; beal_cone_fam_basis; beal_cone_fam_coeff;
              beal_cone_fam_idx; TR_BASIC_IXPAIR] THEN
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k X (\y:idx. if y = x then SND (t:beal_fam) x j
                          else ring_0 k)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LID; RH_VIEW_SEPARATES_INJECTIVE;
     RING_MUL_LZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA]]);;

let BEAL_CONE_FAM_TOTAL_BATCH_ENCODE = prove
 (`!(k:A ring) X V t (n:num) s w j.
        FINITE X /\ rh_view_carrier V = X /\ beal_cone_fam k X t /\
        rh_view_separates V /\ s SUBSET ixpow X n /\ w IN s /\
        (!i. i < n ==> j i IN beal_cone_fam_idx t)
        ==> beal_cone_fam_total k s
              (beal_cone_fam_batch k
                 (beal_cone_fam_tmul k (beal_cone_fam_view k V) t) n)
              (ixfun {i | i < n}
                 (\i. ixpair (rh_view_encode V (ixapp {i | i < n} w i))
                             (j i))) =
            ring_product k {i | i < n}
              (\i. beal_cone_fam_coeff t (ixapp {i | i < n} w i) (j i))`,
  REWRITE_TAC[beal_cone_fam; beal_cone_fam_total; beal_cone_fam_batch;
              beal_cone_fam_tpi; beal_cone_fam_comap; beal_cone_fam_tmul;
              beal_cone_fam_view; beal_cone_fam_basis; beal_cone_fam_coeff;
              beal_cone_fam_idx; ixpow] THEN
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `N = {i:num | i < n}` THEN
  SUBGOAL_THEN `FINITE (N:num->bool) /\ (!i:num. i IN N <=> i < n)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k s
      (\v:idx. if v = w
               then ring_product k (N:num->bool)
                      (\i. SND (t:beal_fam) (ixapp N w i) ((j:num->idx) i))
               else ring_0 k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `v:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [ASM_SMT_TAC[RING_PRODUCT_EQ; TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXPAIR;
       RING_MUL_LID; TR_BASIC_IXAPP_IN_IXPI];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_PRODUCT_ZERO THEN ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN;
      TR_BASIC_IXPAIR; RH_VIEW_SEPARATES_INJECTIVE; RING_MUL_LZERO;
        TR_BASIC_IXPI_EXT; TR_BASIC_IXAPP_IN_IXPI];
    ASM_SIMP_TAC[RING_SUM_DELTA; RING_PRODUCT]]);;

let BEAL_CONE_FAM_TOTAL_BATCH_NE = prove
 (`!(k:A ring) X V t (n:num) s j.
        FINITE X /\ rh_view_carrier V = X /\ beal_cone_fam k X t /\
        s SUBSET ixpow X n /\
        j IN ixpow (ixprod (rh_view_space V) (beal_cone_fam_idx t)) n /\
        ~(beal_cone_fam_total k s
            (beal_cone_fam_batch k
               (beal_cone_fam_tmul k (beal_cone_fam_view k V) t) n) j =
          ring_0 k)
        ==> ?w. w IN s /\
                !i. i < n
                    ==> rh_view_encode V (ixapp {i | i < n} w i) =
                        ixfst (ixapp {i | i < n} j i)`,
  REWRITE_TAC[beal_cone_fam; beal_cone_fam_total; beal_cone_fam_batch;
              beal_cone_fam_tpi; beal_cone_fam_comap; beal_cone_fam_tmul;
              beal_cone_fam_view; beal_cone_fam_basis; beal_cone_fam_coeff;
              beal_cone_fam_idx; ixpow] THEN
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `N = {i:num | i < n}` THEN
  SUBGOAL_THEN `FINITE (N:num->bool) /\ (!i:num. i IN N <=> i < n)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[TAUT `p <=> ~ ~p`] THEN
  PURE_REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `v:idx` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:idx`) THEN
  ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `i:num` THEN
  ASM_SMT_TAC[RING_MUL_LZERO; TR_BASIC_IXAPP_IN_IXPI; TR_BASIC_IXPROD_FST_SND]);;

let BEAL_CONE_FAM_TOTAL_VIEW_TMUL_MAP = prove
 (`!(k:A ring) (k':B ring) X V t ph j.
        FINITE X /\ rh_view_carrier V = X /\ ring_homomorphism (k,k') ph /\
        beal_cone_fam k X t /\
        j IN ixprod (rh_view_space V) (beal_cone_fam_idx t)
        ==> beal_cone_fam_total k' X
              (beal_cone_fam_tmul k' (beal_cone_fam_view k' V)
                                     (beal_cone_fam_map_coeff t ph)) j =
            ph (beal_cone_fam_total k X
                  (beal_cone_fam_tmul k (beal_cone_fam_view k V) t) j)`,
  REWRITE_TAC[beal_cone_fam; beal_cone_fam_total; beal_cone_fam_tmul;
              beal_cone_fam_view; beal_cone_fam_basis; beal_cone_fam_coeff;
              beal_cone_fam_map_coeff;
              beal_cone_fam_idx] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
     (MATCH_MP RING_HOMOMORPHISM_SUM th) o rand o snd)) THEN
  ASM_SIMP_TAC[RING_MUL; TR_TENSOR_LAYOUT_COND_01; TR_BASIC_IXPROD_FST_SND] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                 TR_TENSOR_LAYOUT_COND_01; TR_BASIC_IXPROD_FST_SND]) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1]);;

let BEAL_CONE_FAM_TOTAL_BATCH_MAP = prove
 (`!(k:A ring) (k':B ring) X V t ph (n:num) s j.
        FINITE X /\ rh_view_carrier V = X /\ ring_homomorphism (k,k') ph /\
        beal_cone_fam k X t /\ s SUBSET ixpow X n /\
        j IN ixpow (ixprod (rh_view_space V) (beal_cone_fam_idx t)) n
        ==> beal_cone_fam_total k' s
              (beal_cone_fam_batch k'
                 (beal_cone_fam_tmul k' (beal_cone_fam_view k' V)
                                        (beal_cone_fam_map_coeff t ph)) n) j =
            ph (beal_cone_fam_total k s
                  (beal_cone_fam_batch k
                     (beal_cone_fam_tmul k (beal_cone_fam_view k V) t) n) j)`,
  REWRITE_TAC[beal_cone_fam; beal_cone_fam_total; beal_cone_fam_batch;
              beal_cone_fam_tpi; beal_cone_fam_comap; beal_cone_fam_tmul;
              beal_cone_fam_view; beal_cone_fam_basis; beal_cone_fam_coeff;
              beal_cone_fam_map_coeff;
              beal_cone_fam_idx; ixpow] THEN
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `N = {i:num | i < n}` THEN
  SUBGOAL_THEN `FINITE (N:num->bool) /\ (!i:num. i IN N <=> i < n)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (s:idx->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; TR_BASIC_FINITE_IXPI];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v (i:num). v IN s /\ i IN N
                ==> SND (t:beal_fam) (ixapp N v i) (ixsnd (ixapp N j i)) IN
                    ring_carrier (k:A ring)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM th;
    o_DEF; RING_PRODUCT]) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `v:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_PRODUCT th;
    o_DEF; RING_MUL; TR_TENSOR_LAYOUT_COND_01]) THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                 TR_TENSOR_LAYOUT_COND_01]) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1]);;

type_invention_error := false;;
