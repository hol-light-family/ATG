(* ========================================================================= *)
(* The layout dictionary of Tensor/rh_tensor_rate_layout.ml checked: pure    *)
(* tensors are the products of local factors and restrictions are given by   *)
(* local matrices. Together these theorems are the array laws.               *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_tensor_rate_layout.ml).                *)
(* - The products in rh_tensor_rate_factors_val and rh_tensor_rate_send are  *)
(*   over a finite site set J; RH_TENSOR_RATE_PURE_FACTORS and               *)
(*   RH_TENSOR_RATE_RES_LEG_MAPS assume J nonempty and containing the        *)
(*   supports (automatic for J all sites). The coefficients are a ring       *)
(*   k:A ring; factors are asked to be in its carrier on J.                  *)
(* - The array laws are not a constant (they quantify over types; see        *)
(*   Tensor/rh_tensor_rate_layout.ml); they are the theorems below:          *)
(*   RH_TENSOR_RATE_PURE_FACTORS and _RES_LEG_MAPS (the directions that      *)
(*   hold for every finite J are RH_TENSOR_RATE_FACTORS_PURE and             *)
(*   _LEG_MAPS_RES); that the support is finite is                           *)
(*   TR_TENSOR_LAYOUT_FINITE_SUPP.                                           *)
(* Arithmetic priority: num (no arithmetic).                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 19 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "Tensor/rh_tensor_rate_layout.ml";;
needs "Tensor/tr_tensor_layout_restrictions.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Local factors and local matrices.                                         *)
(* ------------------------------------------------------------------------- *)

let RH_TENSOR_RATE_FACTORS_PURE = prove
 (`!(k:A ring) (J:S->bool) (L:(S)layout) f.
        FINITE J /\ rh_tensor_rate_factors L f /\
        (!s x. s IN J /\ x IN tr_tensor_layout_fmt L ==> f s x IN ring_carrier k)
        ==> tr_tensor_layout_pure k L (rh_tensor_rate_factors_val k J f)`,
  ASM_SMT_TAC[tr_tensor_layout_pure; rh_tensor_rate_factors_val;
    rh_tensor_rate_factors; RING_1; RING_MUL_LID; RING_PRODUCT]);;

let RH_TENSOR_RATE_LEG_MAPS_RES = prove
 (`!(k:A ring) (J:S->bool) (L:(S)layout) M f t.
        FINITE J /\ rh_tensor_rate_leg_maps L M f /\
        (!s p. s IN J /\ p IN tr_tensor_layout_fmt (tr_tensor_layout_prod L M)
               ==> f s p IN ring_carrier k)
        ==> tr_tensor_layout_res k L t M (rh_tensor_rate_send k J L f t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_layout_res; rh_tensor_rate_send] THEN
  EXISTS_TAC `rh_tensor_rate_factors_val (k:A ring) (J:S->bool) f` THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_FACTORS_PURE; rh_tensor_rate_leg_maps]);;

let RH_TENSOR_RATE_PURE_FACTORS = prove
 (`!(k:A ring) (J:S->bool) (L:(S)layout) t.
        FINITE J /\ ~(J = {}) /\ tr_tensor_layout_supp L SUBSET J
        ==> (tr_tensor_layout_pure k L t <=>
             ?f. rh_tensor_rate_factors L f /\
                 (!s x. s IN J /\ x IN tr_tensor_layout_fmt L
                        ==> f s x IN ring_carrier k) /\
                 (!x. x IN tr_tensor_layout_fmt L
                      ==> t x = rh_tensor_rate_factors_val k J f x))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `L:(S)layout`; `t:idx->A`; `J:S->bool`]
      TR_TENSOR_LAYOUT_PURE_FACTOR_NONEMPTY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:S->idx->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\s:S. if s IN J then (f:S->idx->A) s else (\x:idx. ring_1 k)` THEN
    REWRITE_TAC[rh_tensor_rate_factors; rh_tensor_rate_factors_val] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[tr_tensor_layout_at];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_CONGR; RH_TENSOR_RATE_FACTORS_PURE]]);;

let RH_TENSOR_RATE_RES_LEG_MAPS = prove
 (`!(k:A ring) (J:S->bool) (L:(S)layout) M t u.
        FINITE J /\ ~(J = {}) /\
        tr_tensor_layout_supp L SUBSET J /\ tr_tensor_layout_supp M SUBSET J
        ==> (tr_tensor_layout_res k L t M u <=>
             ?f. rh_tensor_rate_leg_maps L M f /\
                 (!s p. s IN J /\
                        p IN tr_tensor_layout_fmt (tr_tensor_layout_prod L M)
                        ==> f s p IN ring_carrier k) /\
                 (!y. y IN tr_tensor_layout_fmt M
                      ==> u y = rh_tensor_rate_send k J L f t y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_layout_supp (tr_tensor_layout_prod (L:(S)layout) M)
                SUBSET J` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_PROD]; ALL_TAC] THEN
  EQ_TAC THENL
   [REWRITE_TAC[tr_tensor_layout_res] THEN
    DISCH_THEN(X_CHOOSE_THEN `F0:idx->A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `J:S->bool`;
                   `tr_tensor_layout_prod (L:(S)layout) M`; `F0:idx->A`]
      RH_TENSOR_RATE_PURE_FACTORS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:S->idx->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `f:S->idx->A` THEN
    ASM_REWRITE_TAC[rh_tensor_rate_leg_maps; rh_tensor_rate_send] THEN
    ASM_SMT_TAC[RING_SUM_EQ; TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD];
    DISCH_THEN(X_CHOOSE_THEN `f:S->idx->A` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
    EXISTS_TAC `rh_tensor_rate_send (k:A ring) (J:S->bool) L f t` THEN
    ASM_SIMP_TAC[RH_TENSOR_RATE_LEG_MAPS_RES]]);;
