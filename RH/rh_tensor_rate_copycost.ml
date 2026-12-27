(* ========================================================================= *)
(* Copy cost for ordinary prices (the label copy bound, transferred from     *)
(* prices over infinite fields to all rate systems) and more lemmas on the   *)
(* width.                                                                    *)
(*                                                                           *)
(*   RH_TENSOR_RATE_RATES_COPY_COST    the copy cost for a rate system       *)
(*   RH_TENSOR_RATE_RATES_WIDTH_CONGR  the width depends only on the range   *)
(*                                     of the family of sites                *)
(*   RH_TENSOR_RATE_RATES_WIDTH_EMPTY  the width of the empty family is 0    *)
(*                                                                           *)
(* Encoding (Tensor/rh_tensor_rate_basic.ml).                                *)
(* - A rate system is p with rh_tensor_rate_is_rates k (:S) p; the width of  *)
(*   a family of sites f is rh_tensor_rate_rates_width k p Is f with a       *)
(*   finite index set Is of any type; the range of f is IMAGE f Is; the      *)
(*   empty family has the index set {}.                                      *)
(* - RH_TENSOR_RATE_RATES_COPY_COST: as rh_tensor_rate_label_copy_bound_copy *)
(*   (Tensor/rh_tensor_rate_price_laws.ml) and the first part of             *)
(*   rh_tensor_rate_copy_law (Tensor/rh_tensor_rate_copy_law.ml): index sets *)
(*   J, Ia, Ib of idx; the joint site map is ixcase a b on ixsum Ia Ib; the  *)
(*   stamped tensor is rh_tensor_rate_stamp k L J t Ib b. The label copy     *)
(*   bound is used for the big field of RH_TENSOR_RATE_RATES_BIG: the proof  *)
(*   cites the theorem RH_TENSOR_RATE_LABEL_COPY_BOUND                       *)
(*   (RH/rh_tensor_rate_copy_cost.ml, which this file needs) at the          *)
(*   coefficient type (((real->num)->A)#((real->num)->A)->bool) (and the     *)
(*   sites S).                                                               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_tensor_rate_distance.ml";;
needs "RH/rh_tensor_rate_copy_cost.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_TENSOR_RATE_RATES_WIDTH_CONGR = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (Is:B->bool) (f:B->S)
    (Js:C->bool) (g:C->S).
        field k /\ rh_tensor_rate_is_rates k (:S) p /\
        FINITE Is /\ FINITE Js /\ IMAGE f Is = IMAGE g Js
        ==> rh_tensor_rate_rates_width k p Is f =
            rh_tensor_rate_rates_width k p Js g`,
  ASM_SMT_TAC[RH_TENSOR_RATE_RATES_BIG; rh_tensor_rate_price_lift; RH_TENSOR_RATE_PRICE_LIFT_WIDTH;
    REAL_LE_ANTISYM; TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_MONO]);;

let RH_TENSOR_RATE_RATES_WIDTH_EMPTY = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (f:B->S).
        field k /\ rh_tensor_rate_is_rates k (:S) p
        ==> rh_tensor_rate_rates_width k p {} f = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_RATES_BIG) THEN
  ASM_SMT_TAC[rh_tensor_rate_price_lift; RH_TENSOR_RATE_PRICE_LIFT_WIDTH; FINITE_EMPTY;
    tr_schanuel_tensor_price_price_width; TR_SCHANUEL_TENSOR_PRICE_PRICE_EMPTY_SITES;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_LABELS_SUPP_LABEL;
    TR_BASIC_FINITE_IXNUMS; IMAGE_CLAUSES]);;

let RH_TENSOR_RATE_RATES_COPY_COST = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (L:(S)layout) (J:idx->bool)
    (t:idx->idx->A) (Ia:idx->bool) (a:idx->S) (Ib:idx->bool) (b:idx->S).
        field k /\ rh_tensor_rate_is_rates k (:S) p /\
        FINITE J /\ ~(J = {}) /\ FINITE Ia /\ ~(Ia = {}) /\ FINITE Ib /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        (!i. i IN Ia ==> rh_tensor_rate_reads k J L t (a i))
        ==> p (tr_schanuel_tensor_price_raw_obj k
                 (rh_tensor_rate_stamp k L J t Ib b)) <=
            p (tr_schanuel_tensor_price_raw_obj k
                 (L,\x. ring_sum k J (\j. t j x))) +
            (rh_tensor_rate_rates_width k p (ixsum Ia Ib) (ixcase a b) -
             rh_tensor_rate_rates_width k p Ia a) * tr_tensor_bits J`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_RATES_BIG) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(((real->num)->A)#((real->num)->A)->bool) ring`
    (X_CHOOSE_THEN `sg:A->(((real->num)->A)#((real->num)->A)->bool)`
      (X_CHOOSE_THEN `q:(S)layout#(idx->(((real->num)->A)#((real->num)->A)->bool))->real`
        STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_TENSOR_RATE_DISTANCE_LIFT)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; rh_tensor_rate_stamp;
    RING_SUM] THEN
  W(MP_TAC o PART_MATCH (rand o rand) (REWRITE_RULE[rh_tensor_rate_label_copy_bound;
      rh_tensor_rate_label_copy_bound_copy; rh_tensor_rate_stamp]
    RH_TENSOR_RATE_LABEL_COPY_BOUND) o rand o snd) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[rh_tensor_rate_reads; RING_HOMOMORPHISM_0]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x = y ==> y <= z ==> x <= z`) THEN AP_TERM_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR THEN
  X_GEN_TAC `z:idx` THEN
  SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IN_IXPROD; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[TR_TENSOR_TMUL_APPLY] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    (MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME `ring_homomorphism (k:A ring,
      l:(((real->num)->A)#((real->num)->A)->bool) ring)
      (sg:A->(((real->num)->A)#((real->num)->A)->bool))`)) o lhand o snd) THEN
  ASM_SMT_TAC[RING_MUL; RING_0; RING_1; RING_SUM_EQ; o_THM; RING_HOMOMORPHISM_MUL;
    RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1]);;
