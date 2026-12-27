(* ========================================================================= *)
(* The lower bound of the capacity lemma of the ERH paper                    *)
(* (RH_REFLECTION_MIRROR_CAPACITY_CONTROLLED_VECTORS). Every plane price     *)
(* extends by a new point as in RH_REFLECTION_MIRROR_ADD_POINT, so           *)
(* controlled vectors exist: otherwise an extension with tip distance 1 - e  *)
(* exists, while the CAT(0) hull of the extended price puts the new point    *)
(* at distance at least 1 from tip (exchange separation;                     *)
(* RH_REFLECTION_MIRROR_CAPACITY_MAIN_BOUND).                                *)
(* The fitting step is not a hypothesis: the proof cites the theorem         *)
(* RH_REFLECTION_MIRROR_ADD_POINT of                                         *)
(* RH/rh_reflection_mirror_fit_add_proof.ml, which this file needs.          *)
(*                                                                           *)
(* Encoding (RH/rh_reflection_mirror_capacity_spec.ml,                       *)
(* RH/rh_reflection_mirror_fit_add_point.ml,                                 *)
(* RH/rh_reflection_mirror_width_law.ml,                                     *)
(* Tensor/rh_tensor_rate_price_laws.ml): no statement has the hull law or a  *)
(* law of widths as a hypothesis. The proof of                               *)
(* RH_REFLECTION_MIRROR_CAPACITY_MAIN_BOUND cites the hull law               *)
(* RH_TENSOR_RATE_PRICE_HULL of RH/rh_tensor_rate_convexity.ml (which this   *)
(* file also needs) for its conjunct rh_tensor_rate_price_hull_hull, at the  *)
(* hull type of the sites (real^2)option; the proof names that type in full. *)
(* It also cites RH_REFLECTION_MIRROR_WIDTH_LAW_IMAGE of                     *)
(* RH/rh_reflection_mirror_mean_width.ml (which this file loads), and the    *)
(* separation RH_REFLECTION_MIRROR_CAPACITY_SEPARATION of                    *)
(* RH/rh_reflection_mirror_capacity_exchange.ml; the other laws of widths    *)
(* are cited in the proofs of that file.                                     *)
(* RH_REFLECTION_MIRROR_CAPACITY_MAIN_BOUND is internal to the proof. No     *)
(* proposition names the statement of                                        *)
(* RH_REFLECTION_MIRROR_CAPACITY_CONTROLLED_VECTORS (the notes on its        *)
(* encoding are in RH/rh_reflection_mirror_capacity_spec.ml). Arithmetic     *)
(* priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_mirror_capacity_spec.ml";;
needs "RH/rh_reflection_mirror_fit_add_point.ml";;
needs "RH/rh_reflection_mirror_width_law.ml";;
needs "Tensor/rh_tensor_rate_price_laws.ml";;
needs "RH/rh_reflection_mirror_capacity_exchange.ml";;
needs "RH/rh_reflection_mirror_capacity_contraction.ml";;
needs "RH/rh_reflection_mirror_fit_add_proof.ml";;
needs "RH/rh_tensor_rate_convexity.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_REFLECTION_MIRROR_CAPACITY_MAIN_BOUND = prove
 (`!(k:A ring) (S:real^2->bool) (p:(real^2)layout#(idx->A)->real)
    (q:((real^2)option)layout#(idx->A)->real).
        rh_reflection_mirror_controls S /\
        tr_schanuel_tensor_price_is_price k p /\
        (!a b. tr_schanuel_tensor_price_price_d k p a b = dist(a,b)) /\
        tr_schanuel_tensor_price_is_price k q /\
        tr_schanuel_tensor_price_price_pull k q SOME = p /\
        rh_reflection_mirror_wid k q (NONE INSERT IMAGE SOME S) <=
        rh_reflection_mirror_wid k p S
        ==> &1 <= tr_schanuel_tensor_price_price_d k q NONE
                    (SOME rh_reflection_mirror_tip)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `q:((real^2)option)layout#(idx->A)->real`]
    (REWRITE_RULE[rh_tensor_rate_price_hull_hull]
      (CONJUNCT1(REWRITE_RULE[rh_tensor_rate_price_hull]
        (INST_TYPE [`:(real^2)option`,`:S`] RH_TENSOR_RATE_PRICE_HULL))))) THEN
  ASM_SMT_TAC[rh_reflection_mirror_controls; TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL;
    RH_REFLECTION_MIRROR_CAPACITY_SEPARATION; IMAGE_CLAUSES; IMAGE_o; o_DEF;
    RH_REFLECTION_MIRROR_WIDTH_LAW_IMAGE; FINITE_INSERT; FINITE_IMAGE]);;

let RH_REFLECTION_MIRROR_CAPACITY_CONTROLLED_VECTORS = prove
 (`!(k:A ring) (S:real^2->bool) (p:(real^2)layout#(idx->A)->real) e N.
        field k /\ ~(number_field k) /\ rh_reflection_mirror_controls S /\
        tr_schanuel_tensor_price_is_price k p /\
        (!a b. tr_schanuel_tensor_price_price_d k p a b = dist(a,b)) /\
        &0 < e
        ==> ?(Ms:idx->bool) (Ds:idx->bool) (v:idx->idx->A).
              FINITE Ms /\ FINITE Ds /\ ~(Ms = {}) /\ ~(Ds = {}) /\
              N <= CARD Ds /\
              (!c j. c IN Ms /\ j IN Ds ==> v c j IN ring_carrier k) /\
              ~(rh_reflection_mirror_capacity_controlled k S Ms Ds v =
                tr_schanuel_tensor_price_obj_zero k) /\
              rh_reflection_mirror_wid k p S * tr_tensor_bits Ms +
              (&1 - e) * tr_tensor_bits Ds <=
              p (rh_reflection_mirror_capacity_controlled k S Ms Ds v)`,
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN GEN_REWRITE_TAC I [TAUT `p <=> ~p ==> F`] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `S:real^2->bool`; `p:(real^2)layout#(idx->A)->real`;
                `&1 - e`]
    RH_REFLECTION_MIRROR_ADD_POINT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `S:real^2->bool`; `p:(real^2)layout#(idx->A)->real`;
                   `&1 - e`; `x:(real^2)layout#(idx->A)`; `y:(real^2)layout#(idx->A)`;
                   `a:num`; `b:num`; `N:num`]
                  RH_REFLECTION_MIRROR_CAPACITY_OF_INCONSISTENT) THEN
    ASM_SMT_TAC[rh_reflection_mirror_controls];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_CAPACITY_MAIN_BOUND]);;
