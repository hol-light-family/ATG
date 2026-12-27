(* ========================================================================= *)
(* The radial probe tariff. Its costs are the suprema of the rates (bounded  *)
(* above by induction with the increment rule; the rate of the empty batch   *)
(* is 0); with the depth models of RH/rh_reflection_probes_model.ml          *)
(* (exactly the forced bounds), the increment rule (RH_PROBES_INSERT_BOUND)  *)
(* and convexity (RH_PROBES_COST_CONVEX_BAND) this is a tariff realizing     *)
(* the supremum formula (RH_PROBES_EXISTS_TARIFF). The remaining rules,      *)
(* comparing with finite prices, are in                                      *)
(* RH/rh_reflection_probes_comparison_main.ml.                               *)
(*                                                                           *)
(* Encoding (RH/rh_reflection_probes_tariff.ml,                              *)
(* RH/rh_reflection_probes_implementation.ml,                                *)
(* RH/rh_reflection_probes_model.ml).                                        *)
(* - The modulus is prime (prime q), the labels are the carrier of the view  *)
(*   Tv, FINITE and nonempty, and the cold price is J with                   *)
(*   rh_cold_price (integer_mod_ring q) J.                                   *)
(* - The tariff is the tariff data (dr, di, dh, cost) with                   *)
(*   rh_probes_tariff q Tv dr di dh cost, the depth models on the type of    *)
(*   the polynomials of RH/rh_reflection_probes_model.ml,                    *)
(*   ((idx->int)#(real^2->real)#pl#pl->num)->idx->int; that the costs are    *)
(*   the suprema of the rates of the good batches is                         *)
(*   rh_probes_tariff_realizes q J Tv cost.                                  *)
(* - RH_PROBES_COST_RATES_EMPTY, RH_PROBES_COST_RATES_BDD and                *)
(*   RH_PROBES_COST_LUB are internal.                                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_probes_implementation.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_reflection_probes_model.ml";;
needs "RH/rh_reflection_probes_increment.ml";;
needs "RH/rh_reflection_probes_convex.ml";;
needs "RH/rh_activation_mask_price_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: the rates of the empty batch, the rates of a good batch  *)
(* are bounded above, and the least upper bound property of the sup of the   *)
(* rates of a good batch.                                                    *)
(* ------------------------------------------------------------------------- *)

let RH_PROBES_COST_RATES_EMPTY = prove
 (`!q (J:plane_price_int) (Tv:(real^2)view).
        rh_cold_price (integer_mod_ring q) J /\
        FINITE (rh_view_carrier Tv) /\ ~(rh_view_carrier Tv = {})
        ==> rh_probes_rates q J Tv {} = {&0}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_SING; rh_probes_rates; IN_ELIM_THM] THEN
  X_GEN_TAC `w:real` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `t:real` (X_CHOOSE_THEN `As:idx->bool`
      (X_CHOOSE_THEN `M:idx->rh_mask` (X_CHOOSE_THEN `x:idx->idx->int`
        STRIP_ASSUME_TAC)))) THEN
    SUBGOAL_THEN `As:idx->bool = {}` SUBST_ALL_TAC THENL
     [ASM_SMT_TAC[rh_probes_implements];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RH_PRICING_MASK_PRICE_EMPTY; RH_COLD_PRICE_PRICING; rh_pricing_price;
      rh_cold_price_pricing] THEN REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXISTS_TAC [`&1`; `{}:idx->bool`; `(\i:idx. ARB):idx->rh_mask`;
                          `(\i:idx. ARB):idx->idx->int`] THEN
    ASM_SMT_TAC[FINITE_EMPTY; rh_probes_implements; RH_PRICING_MASK_PRICE_EMPTY;
      RH_COLD_PRICE_PRICING; rh_pricing_price; rh_cold_price_pricing]]);;

let RH_PROBES_COST_RATES_BDD = prove
 (`!q (J:plane_price_int) (Tv:(real^2)view)
    (X:((idx->int)#pl)->bool).
        prime q /\
        rh_cold_price (integer_mod_ring q) J /\
        FINITE (rh_view_carrier Tv) /\ ~(rh_view_carrier Tv = {}) /\
        X IN rh_probes_batch q (rh_view_carrier Tv) /\ rh_probes_good X
        ==> ?c. !w. w IN rh_probes_rates q J Tv X ==> w <= c`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `b /\ c /\ d /\ e /\ f /\ g ==> h <=>
                    b /\ c /\ d /\ e ==> g ==> f ==> h`] THEN
  STRIP_TAC THEN REWRITE_TAC[rh_probes_good; IMP_CONJ] THEN
  SPEC_TAC(`X:((idx->int)#pl)->bool`,`X:((idx->int)#pl)->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_PROBES_COST_RATES_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`zz:(idx->int)#pl`; `X:((idx->int)#pl)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT; RH_PROBES_BATCH_INSERT; GSYM rh_probes_signal_ring] THEN
  REPEAT STRIP_TAC THEN
  REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:real`) THEN
  MP_TAC(ISPECL [`q:num`; `J:plane_price_int`;
                 `Tv:(real^2)view`; `X:((idx->int)#pl)->bool`;
                 `FST (zz:(idx->int)#pl)`; `SND (zz:(idx->int)#pl)`;
                 `\P:real^2. &0`; `c:real`] RH_PROBES_INSERT_BOUND) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_REFL; o_DEF; MEASURABLE_ON_CONST; rh_probes_good;
      RH_PROBES_FORCED_BOTTOM];
    MESON_TAC[]]);;

let RH_PROBES_COST_LUB = prove
 (`!q (J:plane_price_int) (Tv:(real^2)view)
    (X:((idx->int)#pl)->bool).
        prime q /\
        rh_cold_price (integer_mod_ring q) J /\
        FINITE (rh_view_carrier Tv) /\ ~(rh_view_carrier Tv = {}) /\
        X IN rh_probes_batch q (rh_view_carrier Tv) /\ rh_probes_good X
        ==> (!w. w IN rh_probes_rates q J Tv X
                 ==> w <= sup (rh_probes_rates q J Tv X)) /\
            (!b. (!w. w IN rh_probes_rates q J Tv X ==> w <= b)
                 ==> sup (rh_probes_rates q J Tv X) <= b)`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[SUP; RH_PROBES_RATES_MONO;
    RH_PROBES_COST_RATES_EMPTY; RH_PROBES_COST_RATES_BDD]);;

let RH_PROBES_EXISTS_TARIFF = prove
 (`!q (J:plane_price_int) (Tv:(real^2)view).
        prime q /\
        rh_cold_price (integer_mod_ring q) J /\
        FINITE (rh_view_carrier Tv) /\ ~(rh_view_carrier Tv = {})
        ==> ?(dr:(((idx->int)#pl)->bool)->
                 ((((idx->int)#(real^2->real)#pl#pl)->num)->idx->int) ring)
             di dh cost.
              rh_probes_tariff q Tv dr di dh cost /\
              rh_probes_tariff_realizes q J Tv cost`,
  REPEAT STRIP_TAC THEN
  MP_TAC(GEN `X:((idx->int)#pl)->bool`
    (SPEC_ALL RH_PROBES_EXISTS_DEPTH)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  REPLICATE_TAC 3 (MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  DISCH_THEN(LABEL_TAC "dm") THEN
  SUBGOAL_THEN
   `!X (z:(idx->int)#pl). X IN rh_probes_batch q (rh_view_carrier (Tv:(real^2)view)) /\ z IN X
        ==> FST z IN
            ring_carrier (rh_probes_signal_ring q (rh_view_carrier (Tv:(real^2)view)))`
  (LABEL_TAC "fst") THENL
   [ASM_SIMP_TAC[rh_probes_batch; rh_probes_signal_ring; IN_ELIM_THM];
    ALL_TAC] THEN
  EXISTS_TAC `\X. sup (rh_probes_rates q J Tv X)` THEN
  REWRITE_TAC[rh_probes_tariff; rh_probes_tariff_realizes] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[RH_PROBES_FORCED_REQUEST];
    ASM_SMT_TAC[RH_PROBES_FORCED_HOLDS];
    ASM_SMT_TAC[RH_PROBES_FORCED_MONO];
    ASM_SIMP_TAC[RH_PROBES_COST_RATES_EMPTY; SUP_SING];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(X:((idx->int)#pl)->bool) IN rh_probes_batch q (rh_view_carrier (Tv:(real^2)view)) /\
      rh_probes_good X`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RH_PROBES_BATCH_SUBSET; RH_PROBES_GOOD_SUBSET]; ALL_TAC] THEN
    ASM_SMT_TAC[RH_PROBES_COST_LUB; RH_PROBES_RATES_MONO];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `((x:idx->int),(f:pl)) INSERT (X:((idx->int)#pl)->bool) IN
        rh_probes_batch q (rh_view_carrier (Tv:(real^2)view)) /\
      rh_probes_good ((x,f) INSERT X)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RH_PROBES_BATCH_INSERT; RH_PROBES_GOOD_INSERT; GSYM rh_probes_signal_ring];
      ALL_TAC] THEN
    ASM_SMT_TAC[RH_PROBES_COST_LUB; RH_PROBES_INSERT_BOUND];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`q:num`; `J:plane_price_int`; `Tv:(real^2)view`;
                   `\X:((idx->int)#pl)->bool. sup (rh_probes_rates q J Tv X)`;
                   `X:((idx->int)#pl)->bool`; `f:pl`; `Is:num->bool`;
                   `x:idx->num->int`] RH_PROBES_COST_CONVEX_BAND) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[RH_PROBES_COST_LUB];
    ASM_SMT_TAC[RH_PROBES_COST_LUB]]);;
