(* ========================================================================= *)
(* Spatial results: the price hull laws (complete CAT(0) hull, joint         *)
(* convexity of prices along betweenness) and joint convexity for all rate   *)
(* systems.                                                                  *)
(*                                                                           *)
(*   RH_TENSOR_RATE_PRICE_HULL_JOINT   joint convexity of prices             *)
(*   RH_TENSOR_RATE_PRICE_HULL         the price hull laws                   *)
(*   RH_TENSOR_RATE_JOINT_CONVEXITY    joint convexity for all rate systems  *)
(*                                                                           *)
(* Encoding (Tensor/rh_tensor_rate_price_laws.ml,                            *)
(* RH/rh_tensor_rate_space.ml, RH/rh_tensor_rate_hull.ml).                   *)
(* - The price hull laws are the conjunction rh_tensor_rate_price_hull (:A)  *)
(*   (:S) (:T) of rh_tensor_rate_price_hull_hull and                         *)
(*   rh_tensor_rate_price_hull_joint, with one phantom type T for both. The  *)
(*   first holds at the type T of RH_TENSOR_RATE_CROSSING_HULL (it cannot    *)
(*   hold for every T: a one-point T has no room for the hull), the second   *)
(*   for all types: RH_TENSOR_RATE_PRICE_HULL is the conjunction at that     *)
(*   hull type and RH_TENSOR_RATE_PRICE_HULL_JOINT the second conjunct for   *)
(*   all T.                                                                  *)
(* - RH_TENSOR_RATE_JOINT_CONVEXITY states rh_tensor_rate_joint_convexity    *)
(*   (:A) (:S) (:T) of RH/rh_tensor_rate_space.ml. It needs no hypothesis:   *)
(*   its proof takes the price lift of RH_TENSOR_RATE_RATES_BIG (with the    *)
(*   facts of RH_TENSOR_RATE_DISTANCE_LIFT, RH/rh_tensor_rate_distance.ml)   *)
(*   and uses RH_TENSOR_RATE_PRICE_HULL_JOINT at its field type.             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 8 theorems of this file are kept.    *)

type_invention_error := false;;
needs "RH/rh_tensor_rate_space.ml";;
needs "Tensor/rh_tensor_rate_price_laws.ml";;
needs "RH/rh_tensor_rate_hull.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The price hull laws and joint convexity.                                  *)
(* ------------------------------------------------------------------------- *)

let RH_TENSOR_RATE_PRICE_HULL_JOINT = prove
 (`rh_tensor_rate_price_hull_joint (:A) (:S) (:T)`,
  ASM_SMT_TAC[rh_tensor_rate_price_hull_joint; RH_TENSOR_RATE_CROSSING_JOINT;
    tr_schanuel_tensor_price_is_price; RH_TENSOR_RATE_CROSSING_BETWEEN]);;

let RH_TENSOR_RATE_PRICE_HULL = prove
 (`rh_tensor_rate_price_hull (:A) (:S)
     (:(((S->bool)#num)->(geodesic_term->bool))->bool)`,
  ASM_SMT_TAC[rh_tensor_rate_price_hull; RH_TENSOR_RATE_PRICE_HULL_JOINT;
    rh_tensor_rate_price_hull_hull; RH_TENSOR_RATE_CROSSING_HULL;
    tr_schanuel_tensor_price_is_price]);;

let RH_TENSOR_RATE_JOINT_CONVEXITY = prove
 (`rh_tensor_rate_joint_convexity (:A) (:S) (:T)`,
  REWRITE_TAC[rh_tensor_rate_joint_convexity] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(T)layout#(idx->A)->real`] RH_TENSOR_RATE_RATES_BIG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(((real->num)->A)#((real->num)->A)->bool) ring`
    (X_CHOOSE_THEN `sg:A->(((real->num)->A)#((real->num)->A)->bool)`
      (X_CHOOSE_THEN `q:(T)layout#(idx->(((real->num)->A)#((real->num)->A)->bool))->real`
        STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] RH_TENSOR_RATE_DISTANCE_LIFT)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN STRIP_ASSUME_TAC th) THEN
  FIRST_X_ASSUM(ASSUME_TAC o GSYM o CONJUNCT2 o REWRITE_RULE[RH_TENSOR_RATE_OBJS_UNIV] o
    GEN_REWRITE_RULE I [rh_tensor_rate_price_lift]) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN;
    GSYM TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_BASE] THEN
  MP_TAC(INST_TYPE [`:(((real->num)->A)#((real->num)->A)->bool)`,`:A`]
    RH_TENSOR_RATE_PRICE_HULL_JOINT) THEN
  ASM_SMT_TAC[rh_tensor_rate_price_hull_joint; TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_IN]);;
