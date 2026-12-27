(* ========================================================================= *)
(* The calculus of integral restrictions (restrictions whose pure kernel has *)
(* entries in a subring), parallel to the one of tr_tensor_layout_res in     *)
(* Tensor/tr_tensor_layout_restrictions.ml: transitivity                     *)
(* (TR_TENSOR_LAYOUT_I_RES_TRANS), the whole ring                            *)
(* (TR_TENSOR_LAYOUT_IRES_TOP) and pulling back along local maps             *)
(* (_I_RES_PULL).                                                            *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_i_res.ml): the ring is k:A ring, *)
(* the subring a set R:A->bool; the kernel is pure over                      *)
(* subring_generated k R. No hypothesis on R is needed by these theorems.    *)
(* The whole ring is R = ring_carrier k. TR_TENSOR_LAYOUT_I_RES_TRANS and    *)
(* _I_RES_PULL assume that the tensor TT that is restricted takes values in  *)
(* the carrier of k on its format, as TR_TENSOR_LAYOUT_RES_TRANS and         *)
(* _RES_PULL do.                                                             *)
(* Arithmetic priority: num (no arithmetic).                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 9 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "Tensor/rh_price_i_res.ml";;
needs "Tensor/tr_tensor_layout_restrictions.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let TR_TENSOR_LAYOUT_I_RES_MUL_LEMMA = prove
 (`!(k:A ring) R. ring_mul (subring_generated k R) = ring_mul k`,
  REWRITE_TAC[SUBRING_GENERATED]);;

let TR_TENSOR_LAYOUT_I_RES_SUM_LEMMA = prove
 (`!(k:A ring) R (s:B->bool) f.
        (!x. x IN s ==> f x IN ring_carrier (subring_generated k R))
        ==> ring_sum (subring_generated k R) s f = ring_sum k s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_SUM_SUBRING_GENERATED_GEN] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[]);;

let TR_TENSOR_LAYOUT_I_RES_PURE_IN_CARRIER = prove
 (`!(k:A ring) R (L:(S)layout) f x.
        tr_tensor_layout_pure (subring_generated k R) L f /\
        x IN tr_tensor_layout_fmt L
        ==> f x IN ring_carrier (subring_generated k R) /\
            f x IN ring_carrier k`,
  ASM_SMT_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET;
    TR_TENSOR_LAYOUT_PURE_IN_CARRIER]);;

let TR_TENSOR_LAYOUT_I_RES_TRANS = prove
 (`!(k:A ring) R (L:(S)layout) TT M U N V.
     (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
     tr_tensor_layout_i_res k R L TT M U /\
     tr_tensor_layout_i_res k R M U N V
     ==> tr_tensor_layout_i_res k R L TT N V`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_layout_i_res] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `f:idx->A` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `g:idx->A` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC
   `\q. ring_sum k (tr_tensor_layout_fmt (M:(S)layout))
          (\y. ring_mul k ((f:idx->A) (ixpair (ixfst q) y))
                          ((g:idx->A) (ixpair y (ixsnd q))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_CONGR THEN
    EXISTS_TAC
     `\q. ring_sum (subring_generated (k:A ring) R)
            (tr_tensor_layout_fmt (M:(S)layout))
            (\y. ring_mul (subring_generated k R)
                   ((f:idx->A) (ixpair (ixfst q) y))
                   ((g:idx->A) (ixpair y (ixsnd q))))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`subring_generated (k:A ring) R`;
        `tr_tensor_layout_prod (L:(S)layout) N`; `M:(S)layout`;
        `\p. ring_mul (subring_generated (k:A ring) R)
               ((f:idx->A) (ixpair (ixfst (ixfst p)) (ixsnd p)))
               ((g:idx->A) (ixpair (ixsnd p) (ixsnd (ixfst p))))`]
       TR_TENSOR_LAYOUT_PURE_CONTRACT) THEN
      REWRITE_TAC[TR_BASIC_IXPAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_MUL THEN CONJ_TAC THEN
      MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_PULL THENL
       [EXISTS_TAC `tr_tensor_layout_prod (L:(S)layout) M`;
        EXISTS_TAC `tr_tensor_layout_prod (M:(S)layout) N`] THEN
      ASM_SMT_TAC[tr_tensor_layout_local;
        TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR;
        TR_BASIC_IXPAIR_IN_IXPROD; TR_TENSOR_LAYOUT_REL_IN];
      REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD;
                  TR_BASIC_IXPAIR] THEN
      MAP_EVERY X_GEN_TAC [`x:idx`; `z:idx`] THEN STRIP_TAC THEN
      REWRITE_TAC[TR_TENSOR_LAYOUT_I_RES_MUL_LEMMA] THEN
      ASM_SMT_TAC[TR_TENSOR_LAYOUT_I_RES_PURE_IN_CARRIER; TR_TENSOR_LAYOUT_REL_PROD;
        TR_BASIC_IXPAIR_IN_IXPROD; TR_TENSOR_LAYOUT_I_RES_SUM_LEMMA; RING_MUL;
        TR_TENSOR_LAYOUT_I_RES_MUL_LEMMA]];
    ALL_TAC] THEN
  X_GEN_TAC `z:idx` THEN DISCH_TAC THEN REWRITE_TAC[TR_BASIC_IXPAIR] THEN
  ASM_SIMP_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (tr_tensor_layout_fmt (M:(S)layout))
      (\y. ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
             (\x. ring_mul k ((TT:idx->A) x)
                    (ring_mul k ((f:idx->A) (ixpair x y))
                                ((g:idx->A) (ixpair y z)))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_I_RES_PURE_IN_CARRIER; TR_TENSOR_LAYOUT_REL_PROD;
      TR_BASIC_IXPAIR_IN_IXPROD; RING_SUM_EQ; RING_SUM_RMUL; RING_MUL;
      TR_TENSOR_LAYOUT_FINITE; RING_MUL_ASSOC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_I_RES_PURE_IN_CARRIER; TR_TENSOR_LAYOUT_REL_PROD;
    TR_BASIC_IXPAIR_IN_IXPROD; TR_TENSOR_LAYOUT_FINITE; RING_MUL; RING_SUM_EQ;
    RING_SUM_LMUL]);;

let TR_TENSOR_LAYOUT_IRES_TOP = prove
 (`!(k:A ring) (L:(S)layout) TT M U.
     tr_tensor_layout_i_res k (ring_carrier k) L TT M U <=>
     tr_tensor_layout_res k L TT M U`,
  REWRITE_TAC[tr_tensor_layout_i_res; tr_tensor_layout_res;
              SUBRING_GENERATED_RING_CARRIER]);;

let TR_TENSOR_LAYOUT_I_RES_PULL = prove
 (`!(k:A ring) R (L:(S)layout) TT (M:(S)layout) f.
     (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
     tr_tensor_layout_local M L f
     ==> tr_tensor_layout_i_res k R L TT M (\y. TT (f y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_layout_i_res] THEN
  EXISTS_TAC `\p. if ixfst p = (f:idx->idx) (ixsnd p) then ring_1 k
                  else ring_0 (k:A ring)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`subring_generated (k:A ring) R`;
                   `tr_tensor_layout_prod (L:(S)layout) M`; `L:(S)layout`;
                   `ixfst`; `\p. (f:idx->idx) (ixsnd p)`]
      TR_TENSOR_LAYOUT_PURE_EQ) THEN
    REWRITE_TAC[SUBRING_GENERATED; TR_TENSOR_LAYOUT_LOCAL_FST] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_COMP; TR_TENSOR_LAYOUT_LOCAL_SND];
    ALL_TAC] THEN
  X_GEN_TAC `y:idx` THEN DISCH_TAC THEN REWRITE_TAC[TR_BASIC_IXPAIR] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
      (\x. if x = (f:idx->idx) y then (TT:idx->A) (f y) else ring_0 k)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_DELTA; TR_TENSOR_LAYOUT_LOCAL_IN];
    ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RID; RING_MUL_RZERO]]);;
