(* ========================================================================= *)
(* Field restriction of prices. A price for an absolute value v on a field   *)
(* A restricts along any field embedding i : K -> A to a price on K for the  *)
(* absolute value w with w x = v (i x) (same width); a cold price restricts  *)
(* along any embedding to a cold price on K. The value of the restriction    *)
(* at a tensor T over K is the value at the tensor i o T over A.             *)
(*                                                                           *)
(*   rh_price_restrict P i     the restriction of the price P along i        *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_defs.ml).                        *)
(* - Prices are value functions; the fields K and A are rings k:B ring and   *)
(*   a:A ring, the embedding a map i:B->A with ring_homomorphism (k,a) i,    *)
(*   and field k (field a comes from the price on A). The hypothesis         *)
(*   v (i x) = w x is stated on the carrier of k.                            *)
(* - The restriction of a price and of a cold price is the same value        *)
(*   function, \L TT. P L (\x. i (TT x)): rh_price_restrict P i.             *)
(*   RH_PRICE_RESTRICT and RH_COLD_PRICE_RESTRICT state that it is a price   *)
(*   (for w) and a cold price; the absolute value w needs no separate        *)
(*   hypothesis (it is an absolute value on k, nonarchimedean, because v is  *)
(*   and i is injective). The values are given by RH_PRICE_RESTRICT_VAL and, *)
(*   at the sites real^2, by RH_COLD_PRICE_RESTRICT_VAL (the same statement) *)
(*   and _REAL.                                                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 10 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Tensor/rh_price_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_price_restrict = new_definition
 `rh_price_restrict (P:flex_price) (i:B->A) = \L TT. P L (\x. i (TT x))`;;

let RH_PRICE_RESTRICT_INJ_LEMMA = prove
 (`!(k:B ring) (a:A ring) i.
        field k /\ field a /\ ring_homomorphism (k,a) i
        ==> (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\ i x = i y
                   ==> x = y) /\
            (!x. x IN ring_carrier k ==> (i x = ring_0 a <=> x = ring_0 k)) /\
            (!x. x IN ring_carrier k ==> i x IN ring_carrier a)`,
  ASM_SMT_TAC[FIELD_HOMOMORPHISM_IMP_MONOMORPHISM; RING_1; RING_HOMOMORPHISM_1;
    FIELD_NONTRIVIAL; ring_monomorphism; RING_HOMOMORPHISM_0; RING_0;
    RING_HOMOMORPHISM_IN_CARRIER]);;

let RH_PRICE_RESTRICT_AV_LEMMA = prove
 (`!(k:B ring) (a:A ring) i v w.
        field k /\ field a /\ ring_homomorphism (k,a) i /\
        nonarchimedean_absolute_value a v /\
        (!x. x IN ring_carrier k ==> v (i x) = w x)
        ==> nonarchimedean_absolute_value k w`,
  ASM_SMT_TAC[RH_PRICE_RESTRICT_INJ_LEMMA; RING_HOMOMORPHISM_MUL;
    RING_HOMOMORPHISM_ADD; nonarchimedean_absolute_value; absolute_value; RING_ADD;
    RING_MUL]);;

let RH_PRICE_RESTRICT_BLOCK_LEMMA = prove
 (`!(k:B ring) (a:A ring) (h:B->A) s (L:(S)layout) (J:C->bool) TT.
        (!x. x IN ring_carrier k ==> (h x = ring_0 a <=> x = ring_0 k)) /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L
               ==> TT j x IN ring_carrier k) /\
        rh_is_block k s L J TT
        ==> rh_is_block a s L J (\j x. h (TT j x))`,
  ASM_SMT_TAC[rh_is_block; TR_TENSOR_LAYOUT_REL_IN]);;

let RH_PRICE_RESTRICT = prove
 (`!(a:A ring) (k:B ring) (W:(S->bool)->real) v w
    (P:flex_price) i.
        rh_price a W v P /\ field k /\ ring_homomorphism (k,a) i /\
        (!x. x IN ring_carrier k ==> v (i x) = w x)
        ==> rh_price k W w (rh_price_restrict P i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_price]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_flex_price]) THEN
  MP_TAC(SPEC_ALL RH_PRICE_RESTRICT_INJ_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  SUBGOAL_THEN `nonarchimedean_absolute_value k (w:B->real)` ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL RH_PRICE_RESTRICT_AV_LEMMA) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_price; rh_flex_price; rh_price_restrict; GSYM CONJ_ASSOC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `(P:flex_price)
        (tr_tensor_layout_prod (L:(S)layout) (M:(S)layout))
        (tr_tensor_tmul a (\x. (i:B->A) ((TT:idx->B) x)) (\x. i (U x)))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN TR_ASM_MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
      ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD;
                      TR_TENSOR_TMUL_APPLY; TR_BASIC_IXPAIR] THEN
      ASM_SIMP_TAC[RING_MUL];
      TR_ASM_MATCH_MP_TAC RH_FLEX_PRICE_VAL_TMUL THEN ASM_SIMP_TAC[]];
    ASM_SMT_TAC[RH_FLEX_PRICE_CONGR; RING_MUL];
    REPEAT STRIP_TAC THEN TR_ASM_MATCH_MP_TAC RH_FLEX_PRICE_MONO_KERNEL THEN
    EXISTS_TAC `\p. (i:B->A) ((f:idx->B) p)` THEN
    ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_HOM];
      ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_IN_CARRIER; TR_TENSOR_LAYOUT_REL_PROD;
        TR_BASIC_IXPAIR_IN_IXPROD];
      X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o ISPECL
       [`\x. ring_mul k ((TT:idx->B) x) ((f:idx->B) (ixpair x y))`;
        `tr_tensor_layout_fmt (L:(S)layout)`] o
        MATCH_MP RING_HOMOMORPHISM_SUM) THEN
      ASM_SMT_TAC[RING_MUL; TR_TENSOR_LAYOUT_FINITE; RING_SUM_EQ; o_DEF;
        TR_TENSOR_LAYOUT_PURE_IN_CARRIER; TR_TENSOR_LAYOUT_REL_PROD;
        TR_BASIC_IXPAIR_IN_IXPROD]];
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `(P:flex_price) L
        (\x. ring_sum a J (\j. (i:B->A) ((TT:idx->idx->B) j x)))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN TR_ASM_MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
      ASM_SIMP_TAC[RING_SUM; o_DEF];
      MP_TAC(ISPECL [`a:A ring`; `W:(S->bool)->real`; `v:A->real`;
                     `P:flex_price`; `J:idx->bool`; `s:S->bool`; `L:(S)layout`;
                     `\(j:idx) (x:idx). (i:B->A) ((TT:idx->idx->B) j x)`]
             RH_PRICE_DIRECT) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[] THEN
      TR_ASM_MATCH_MP_TAC RH_PRICE_RESTRICT_BLOCK_LEMMA THEN ASM_SIMP_TAC[]]]);;

let RH_COLD_PRICE_RESTRICT = prove
 (`!(a:A ring) (k:B ring) (P:plane_price) i.
        rh_cold_price a P /\ field k /\ ring_homomorphism (k,a) i
        ==> rh_cold_price k (rh_price_restrict P i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_FLEX_PRICE_FIELD) THEN
  REWRITE_TAC[rh_cold_price] THEN ASM_SMT_TAC[RH_PRICE_RESTRICT; RH_TRIV_AV_APPLY;
    rh_price_restrict; RH_COLD_PRICE_HOM; RH_PRICE_RESTRICT_INJ_LEMMA]);;

let RH_PRICE_RESTRICT_VAL = prove
 (`!(P:flex_price) (i:B->A) L TT.
        rh_price_restrict P i L TT = P L (\x. i (TT x))`,
  REWRITE_TAC[rh_price_restrict]);;

let RH_COLD_PRICE_RESTRICT_VAL = prove
 (`!(P:plane_price) (i:B->A) L TT.
        rh_price_restrict P i L TT = P L (\x. i (TT x))`,
  REWRITE_TAC[rh_price_restrict]);;

let RH_COLD_PRICE_RESTRICT_REAL = prove
 (`!(P:plane_price) (i:B->A) L TT.
        rh_flex_price_real (rh_price_restrict P i) L TT =
        rh_flex_price_real P L (\x. i (TT x))`,
  REWRITE_TAC[rh_price_restrict; rh_flex_price_real]);;
