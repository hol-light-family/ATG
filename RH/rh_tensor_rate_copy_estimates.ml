(* ========================================================================= *)
(* Price bounds for sums and products. Lots (rh_tensor_rate_copy_lot) of     *)
(* products, pi and powers are products and powers of lots; the width of     *)
(* finite site sets (nonnegative, its value by ranges); the calculus of      *)
(* rh_tensor_rate_copy_fits (monotone, restriction, products, cancellation,  *)
(* powers, finite products, sums at the cost of the width per bit).          *)
(*                                                                           *)
(* Encoding (RH/rh_tensor_rate_copy_basic.ml,                                *)
(* Tensor/tr_schanuel_tensor_price_labels.ml).                               *)
(* - Prices are functions p with tr_schanuel_tensor_price_is_price k p (it   *)
(*   includes field k); objects are x IN tr_schanuel_tensor_price_obj k; a   *)
(*   tensor t has values in the carrier on the format. The site sets are     *)
(*   sets s:S->bool; FINITE is a hypothesis where it is needed.              *)
(* - RH_TENSOR_RATE_COPY_LOT_PI: the layouts are a family L:B->(S)layout     *)
(*   over a finite index set J of any type, with the tensor                  *)
(*   tr_tensor_tpi k J t. Finite products of objects are                     *)
(*   tr_schanuel_tensor_price_obj_product.                                   *)
(* - RH_TENSOR_RATE_COPY_FITS_SUM: the summands are indexed by a finite set  *)
(*   Js of idx (as in TR_SCHANUEL_TENSOR_PRICE_PRICE_SUM_HIT); the bits are  *)
(*   tr_tensor_bits Js.                                                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 29 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_tensor_rate_copy_basic.ml";;
needs "Tensor/tr_schanuel_tensor_price_labels.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Lots.                                                                     *)
(* ------------------------------------------------------------------------- *)

let RH_TENSOR_RATE_COPY_LOT_PROD = prove
 (`!(k:A ring) (L:(S)layout) (M:(S)layout) t v.
        (!x. x IN tr_tensor_layout_fmt L ==> t x IN ring_carrier k) /\
        (!y. y IN tr_tensor_layout_fmt M ==> v y IN ring_carrier k)
        ==> rh_tensor_rate_copy_lot k (tr_tensor_layout_prod L M) (tr_tensor_tmul k t v) =
            tr_schanuel_tensor_price_obj_mul k (rh_tensor_rate_copy_lot k L t)
              (rh_tensor_rate_copy_lot k M v)`,
  ASM_SMT_TAC[rh_tensor_rate_copy_lot; TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ;
    tr_schanuel_tensor_price_raw; tr_schanuel_tensor_price_raw_prod]);;

let RH_TENSOR_RATE_COPY_LOT_PI = prove
 (`!(k:A ring) (J:B->bool) (L:B->(S)layout) (t:B->idx->A).
        FINITE J /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt (L i) ==> t i x IN ring_carrier k)
        ==> rh_tensor_rate_copy_lot k (tr_tensor_layout_pi J L) (tr_tensor_tpi k J t) =
            tr_schanuel_tensor_price_obj_product k J
              (\i. rh_tensor_rate_copy_lot k (L i) (t i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_tensor_rate_copy_lot] THEN
  MP_TAC(ISPECL [`k:A ring`; `J:B->bool`; `\i:B. ((L:B->(S)layout) i,(t:B->idx->A) i)`]
    TR_SCHANUEL_TENSOR_PRICE_RAW_PI_OBJ) THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_price_raw; tr_schanuel_tensor_price_raw_pi; ETA_AX]);;

let RH_TENSOR_RATE_COPY_LOT_POWER = prove
 (`!(k:A ring) (L:(S)layout) t n.
        (!x. x IN tr_tensor_layout_fmt L ==> t x IN ring_carrier k)
        ==> rh_tensor_rate_copy_lot k (tr_tensor_layout_pow L n) (tr_tensor_tpow k t n) =
            tr_schanuel_tensor_price_obj_pow k (rh_tensor_rate_copy_lot k L t) n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_tensor_rate_copy_lot; tr_tensor_layout_pow; tr_tensor_tpow] THEN
  MP_TAC(ISPECL [`k:A ring`; `(L:(S)layout,t:idx->A)`; `n:num`]
    TR_SCHANUEL_TENSOR_PRICE_RAW_POWER_OBJ) THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_price_raw; tr_schanuel_tensor_price_raw_power;
                  tr_schanuel_tensor_price_raw_pi]);;

(* ------------------------------------------------------------------------- *)
(* Width.                                                                    *)
(* ------------------------------------------------------------------------- *)

let RH_TENSOR_RATE_COPY_WID_NONNEG = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) s.
        tr_schanuel_tensor_price_is_price k p ==> &0 <= rh_tensor_rate_copy_wid k p s`,
  SIMP_TAC[rh_tensor_rate_copy_wid; TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_NONNEG]);;

let RH_TENSOR_RATE_COPY_WIDTH_VALUE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (Is:B->bool) (g:B->S) s.
        tr_schanuel_tensor_price_is_price k p /\ FINITE Is /\ IMAGE g Is = s
        ==> tr_schanuel_tensor_price_price_width k p Is g = rh_tensor_rate_copy_wid k p s`,
  ASM_SMT_TAC[rh_tensor_rate_copy_wid; FINITE_IMAGE; TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_MONO;
    IMAGE_ID]);;

(* ------------------------------------------------------------------------- *)
(* The calculus of rh_tensor_rate_copy_fits.                                 *)
(* ------------------------------------------------------------------------- *)

let RH_TENSOR_RATE_COPY_FITS_SELF = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) x.
        rh_tensor_rate_copy_fits k p x (p x)`,
  REWRITE_TAC[rh_tensor_rate_copy_fits; REAL_LE_REFL]);;

let RH_TENSOR_RATE_COPY_FITS_MONO = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) x c d.
        rh_tensor_rate_copy_fits k p x c /\ c <= d ==> rh_tensor_rate_copy_fits k p x d`,
  REWRITE_TAC[rh_tensor_rate_copy_fits] THEN MESON_TAC[REAL_LE_TRANS]);;

let RH_TENSOR_RATE_COPY_FITS_RES = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) x y c.
        tr_schanuel_tensor_price_is_price k p /\
        x IN tr_schanuel_tensor_price_obj k /\ y IN tr_schanuel_tensor_price_obj k /\
        rh_tensor_rate_copy_fits k p x c /\ tr_schanuel_tensor_price_obj_res k x y
        ==> rh_tensor_rate_copy_fits k p y c`,
  ASM_SMT_TAC[rh_tensor_rate_copy_fits; TR_SCHANUEL_TENSOR_PRICE_PRICE_RES;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_NE]);;

let RH_TENSOR_RATE_COPY_FITS_MUL = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) x y c d.
        tr_schanuel_tensor_price_is_price k p /\
        x IN tr_schanuel_tensor_price_obj k /\ y IN tr_schanuel_tensor_price_obj k /\
        rh_tensor_rate_copy_fits k p x c /\ rh_tensor_rate_copy_fits k p y d
        ==> rh_tensor_rate_copy_fits k p (tr_schanuel_tensor_price_obj_mul k x y) (c + d)`,
  ASM_SMT_TAC[rh_tensor_rate_copy_fits; TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_EQ_ZERO; TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL_LE]);;

let RH_TENSOR_RATE_COPY_FITS_CANCEL = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) x y c.
        tr_schanuel_tensor_price_is_price k p /\
        x IN tr_schanuel_tensor_price_obj k /\ y IN tr_schanuel_tensor_price_obj k /\
        rh_tensor_rate_copy_fits k p (tr_schanuel_tensor_price_obj_mul k x y) c /\
        ~(y = tr_schanuel_tensor_price_obj_zero k)
        ==> rh_tensor_rate_copy_fits k p x (c - p y)`,
  ASM_SMT_TAC[rh_tensor_rate_copy_fits; TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_EQ_ZERO; TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL]);;

let RH_TENSOR_RATE_COPY_FITS_POW = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) x c n.
        tr_schanuel_tensor_price_is_price k p /\ x IN tr_schanuel_tensor_price_obj k /\
        rh_tensor_rate_copy_fits k p x c
        ==> rh_tensor_rate_copy_fits k p (tr_schanuel_tensor_price_obj_pow k x n) (&n * c)`,
  REWRITE_TAC[rh_tensor_rate_copy_fits] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `x = tr_schanuel_tensor_price_obj_zero (k:A ring):(S)layout#(idx->A)` THENL
   [ASM_SMT_TAC[num_CASES; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0; TR_SCHANUEL_TENSOR_PRICE_PRICE_ONE;
     TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC;
     TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN;
     TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_RZERO];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_POW; REAL_LE_LMUL; REAL_POS]]);;

let RH_TENSOR_RATE_COPY_PRODUCT_NZ = prove
 (`!(k:A ring) (J:B->bool) (x:B->(S)layout#(idx->A)).
        field k /\ FINITE J /\ (!i. i IN J ==> x i IN tr_schanuel_tensor_price_obj k) /\
        ~(tr_schanuel_tensor_price_obj_product k J x = tr_schanuel_tensor_price_obj_zero k)
        ==> !i. i IN J ==> ~(x i = tr_schanuel_tensor_price_obj_zero k)`,
  ASM_SMT_TAC[FINITE_INDUCT_STRONG; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_INSERT;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_EQ_ZERO; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN]);;

let RH_TENSOR_RATE_COPY_FITS_PROD = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (J:B->bool) x c.
        tr_schanuel_tensor_price_is_price k p /\ FINITE J /\
        (!i. i IN J ==> x i IN tr_schanuel_tensor_price_obj k) /\
        (!i. i IN J ==> rh_tensor_rate_copy_fits k p (x i) (c i))
        ==> rh_tensor_rate_copy_fits k p (tr_schanuel_tensor_price_obj_product k J x)
              (sum J c)`,
  ASM_SMT_TAC[rh_tensor_rate_copy_fits; TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD;
    RH_TENSOR_RATE_COPY_PRODUCT_NZ; REAL_LE_TRANS; TR_SCHANUEL_TENSOR_PRICE_PRICE_PROD_LE;
    SUM_LE]);;

let RH_TENSOR_RATE_COPY_FITS_SUM = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (L:(S)layout) (Js:idx->bool)
    (t:idx->idx->A) c s.
        tr_schanuel_tensor_price_is_price k p /\ FINITE Js /\ FINITE s /\
        (!j x. j IN Js /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        (!j. j IN Js ==> rh_tensor_rate_copy_fits k p (rh_tensor_rate_copy_lot k L (t j)) c) /\
        tr_tensor_layout_supp L SUBSET s
        ==> rh_tensor_rate_copy_fits k p
              (rh_tensor_rate_copy_lot k L (\x. ring_sum k Js (\j. t j x)))
              (c + rh_tensor_rate_copy_wid k p s * tr_tensor_bits Js)`,
  REWRITE_TAC[rh_tensor_rate_copy_fits; rh_tensor_rate_copy_lot] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `Js:idx->bool = {}` THENL
   [ASM_SMT_TAC[RING_SUM_CLAUSES; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_SUM_HIT; IMAGE_ID; rh_tensor_rate_copy_wid]);;
