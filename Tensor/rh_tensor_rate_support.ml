(* ========================================================================= *)
(* The support calculus of tensor price objects: every object with support   *)
(* in a finite site set J is the object of a literal cartesian layout over   *)
(* J (RH_TENSOR_RATE_OBJ_CART).                                              *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_schanuel_tensor_price_tensor.ml):      *)
(* objects are canonical representatives; an object is                       *)
(* x IN tr_schanuel_tensor_price_obj k with x:(S)layout#(idx->A), the        *)
(* support is tr_schanuel_tensor_price_obj_supp k. The coefficients are a    *)
(* ring k:A ring (the proofs use no inverses).                               *)
(* - RH_TENSOR_RATE_OBJ_CART: J is a finite site set containing the support  *)
(*   of x, and the cartesian layout is rh_tensor_rate_cart J A               *)
(*   (Tensor/rh_tensor_rate_layout.ml), alphabets finite on J; for a finite  *)
(*   site type take J = (:S). The values of the literal tensor lie in the    *)
(*   carrier.                                                                *)
(* - Objects live on the ambient site type; that an object lives on          *)
(*   finitely many sites is the finiteness of its support,                   *)
(*   TR_SCHANUEL_TENSOR_PRICE_OBJ_FINITE_SUPP.                               *)
(* Arithmetic priority: num (no arithmetic).                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 4 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "Tensor/tr_schanuel_tensor_price_tensor.ml";;
needs "Tensor/rh_tensor_rate_coordinates.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let RH_TENSOR_RATE_BIJ_INVERSE_LEMMA = prove
 (`!(f:A->B) s t.
        BIJ f s t
        ==> ?g. (!y. y IN t ==> g y IN s /\ f (g y) = y) /\
                (!x. x IN s ==> g (f x) = x)`,
  ASM_SMT_TAC[BIJ; INJ; SURJ]);;

let RH_TENSOR_RATE_OBJ_CART = prove
 (`!(k:A ring) (J:S->bool) (x:(S)layout#(idx->A)).
        FINITE J /\ x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_supp k x SUBSET J
        ==> ?(A:S->idx->bool) (TT:idx->A).
              (!s. s IN J ==> FINITE (A s)) /\
              (!y. y IN tr_tensor_layout_fmt (rh_tensor_rate_cart J A)
                   ==> TT y IN ring_carrier k) /\
              x = tr_schanuel_tensor_price_raw_obj k (rh_tensor_rate_cart J A,TT)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `x = tr_schanuel_tensor_price_obj_zero (k:A ring):(S)layout#(idx->A)` THENL
   [EXISTS_TAC `\s:S. {ixunit}` THEN EXISTS_TAC `\y:idx. ring_0 (k:A ring)` THEN
    ASM_SMT_TAC[FINITE_SING; RING_0; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_price_raw] THEN STRIP_TAC THEN
  UNDISCH_TAC `tr_schanuel_tensor_price_obj_supp k (x:(S)layout#(idx->A)) SUBSET J` THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_price_obj_supp] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(tr_tensor_layout_fmt (FST (x:(S)layout#(idx->A))) = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF]; ALL_TAC] THEN
  MP_TAC(ISPECL [`FST (x:(S)layout#(idx->A))`; `J:S->bool`]
    TR_TENSOR_LAYOUT_LEG_EQUIV_ON) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_TENSOR_RATE_BIJ_INVERSE_LEMMA) THEN
  DISCH_THEN(X_CHOOSE_THEN `e':idx->idx` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\s:S. tr_tensor_layout_leg (FST (x:(S)layout#(idx->A))) s` THEN
  EXISTS_TAC `\y:idx. SND (x:(S)layout#(idx->A)) (e' y)` THEN
  SUBGOAL_THEN
   `tr_tensor_layout_fmt (rh_tensor_rate_cart J
      (\s:S. tr_tensor_layout_leg (FST (x:(S)layout#(idx->A))) s)) =
    ixpi J (\s. tr_tensor_layout_leg (FST x) s)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_tensor_rate_cart; TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_LAYOUT_REL_ATOM;
      TR_TENSOR_LAYOUT_LEG_SUBSET];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_LEG_SUBSET] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ; tr_schanuel_tensor_price_raw_rel;
    tr_schanuel_tensor_price_raw_iso; rh_tensor_rate_cart;
    TR_TENSOR_LAYOUT_LOCAL_LEG_EQUIV_ON]);;
