(* ========================================================================= *)
(* Mask implementations of probe lists. A family of masks implements a       *)
(* family of signals in a batch if each signal is requested in the batch at  *)
(* a profile that the mask profile falls short of uniformly; the rates of a  *)
(* batch are the normalized mask pressures over the central price, over all  *)
(* scales and finite implementations; a tariff realizes the sup-of-rates     *)
(* formula if its cost of every good batch is the least upper bound of the   *)
(* rates.                                                                    *)
(*                                                                           *)
(*   rh_probes_implements X As M x          the masks M implement the        *)
(*                                          signals x in the batch X         *)
(*   rh_probes_rates q J Tv X               the set of the rates of X        *)
(*   rh_probes_tariff_realizes q J Tv cost  cost realizes the sup-of-rates   *)
(*                                          formula                          *)
(*                                                                           *)
(* Encoding (RH/rh_reflection_probes_tariff.ml,                              *)
(* RH/rh_reflection_probes_batch.ml,                                         *)
(* RH/rh_activation_mask_price_defs.ml, RH/rh_pressure_mask_approx.ml).      *)
(* - Batches X are sets of pairs (signal, pl) (rh_probes_batch q Es for the  *)
(*   label set Es); the index set of a family is a set As of idx; the masks  *)
(*   are M:idx->rh_mask with the profiles rh_mask_profile (M i); FINITE As   *)
(*   and the validity rh_mask_valid (M i) of the masks are hypotheses or     *)
(*   conjuncts of rh_probes_rates; the signals of a family are               *)
(*   x:idx->idx->int (with residue values on the labels in                   *)
(*   rh_probes_rates; (x i,f) IN X is literal membership, so the signals of  *)
(*   a batch are the extensional ones of the signal ring).                   *)
(* - The cold price is its value function J (no statement of this file has   *)
(*   the hypothesis rh_cold_price (integer_mod_ring q) J; the files that     *)
(*   use this one have it); the mask price at the scale t is                 *)
(*   rh_pricing_mask_price (integer_mod_ring q) (integer_mod_ring q)         *)
(*   (rh_cold_price_pricing (integer_mod_ring q) J) t Tv As M x; the         *)
(*   central price is rh_price_center (integer_mod_ring q) J Tv; the view    *)
(*   is Tv. The implementations in rh_probes_rates are indexed by finite     *)
(*   sets As of idx.                                                         *)
(* - rh_probes_tariff_realizes takes only the cost function cost of the      *)
(*   tariff data. That cost X is the least upper bound of the rates is       *)
(*   written out (an upper bound below every upper bound).                   *)
(* - RH_PROBES_EXISTS_MASK gives a valid mask (rh_mask_valid M).             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_probes_tariff.ml";;
needs "RH/rh_activation_mask_price_defs.ml";;
needs "RH/rh_pressure_mask_approx.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_probes_implements = new_definition
 `rh_probes_implements (X:((idx->int)#pl)->bool) (As:idx->bool)
                       (M:idx->rh_mask) (x:idx->idx->int) <=>
    !i. i IN As
        ==> ?f:pl. (x i,f) IN X /\
                   ?d. &0 < d /\
                       !P. rh_pl_fun (rh_mask_profile (M i)) P <=
                           rh_pl_fun f P - d`;;

let RH_PROBES_IMPLEMENTS_MONO = prove
 (`!(X:((idx->int)#pl)->bool) Y As M x.
        rh_probes_implements X As M x /\ X SUBSET Y
        ==> rh_probes_implements Y As M x`,
  REWRITE_TAC[rh_probes_implements; SUBSET] THEN MESON_TAC[]);;

let RH_PROBES_IMPLEMENTS_NEG = prove
 (`!(X:((idx->int)#pl)->bool) As M x i.
        rh_probes_implements X As M x /\ rh_probes_good X /\ i IN As
        ==> rh_pl_fun (rh_mask_profile (M i)) (vec 0) < &0`,
  REWRITE_TAC[rh_probes_implements; rh_probes_good; rh_probes_is_probe] THEN
  ASM_SMT_TAC[NORM_0]);;

let RH_PROBES_IMPLEMENTS_MARGIN = prove
 (`!(X:((idx->int)#pl)->bool) As M x.
        FINITE As /\ rh_probes_implements X As M x
        ==> ?d. &0 < d /\
                !i. i IN As
                    ==> ?f:pl. (x i,f) IN X /\
                               !P. rh_pl_fun (rh_mask_profile (M i)) P <=
                                   rh_pl_fun f P - d`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[rh_probes_implements; NOT_IN_EMPTY; IN_INSERT] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:idx`; `Bs:idx->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN
  ASM_SMT_TAC[]);;

let RH_PROBES_EXISTS_MASK = prove
 (`!(f:pl) e.
        &0 < e
        ==> ?M. rh_mask_valid M /\
                (!P. rh_pl_fun f P - e <= rh_pl_fun (rh_mask_profile M) P) /\
                ?d. &0 < d /\
                    !P. rh_pl_fun (rh_mask_profile M) P <= rh_pl_fun f P - d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rh_pl_sub f (rh_pl_const (e / &2))`; `e / &2`]
    RH_MASK_EXISTS_PROFILE) THEN
  ASM_SMT_TAC[RH_PL_SUB_APPLY; RH_PL_CONST_APPLY]);;

let rh_probes_rates = new_definition
 `rh_probes_rates (q:num) (J:plane_price_int)
                  (Tv:(real^2)view) (X:((idx->int)#pl)->bool) =
    {v:real | ?t (As:idx->bool) (M:idx->rh_mask) (x:idx->idx->int).
                &0 < t /\ FINITE As /\
                (!i. i IN As ==> rh_mask_valid (M i)) /\
                (!i e. i IN As /\ e IN rh_view_carrier Tv
                       ==> x i e IN ring_carrier (integer_mod_ring q)) /\
                rh_probes_implements X As M x /\
                v = rh_pricing_mask_price (integer_mod_ring q)
                      (integer_mod_ring q)
                      (rh_cold_price_pricing (integer_mod_ring q) J)
                      t Tv As M x -
                    rh_price_center (integer_mod_ring q) J Tv}`;;

let RH_PROBES_RATE_MEM = prove
 (`!q (J:plane_price_int) (Tv:(real^2)view) X
    (As:idx->bool) (M:idx->rh_mask) (x:idx->idx->int) t.
        &0 < t /\ FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i e. i IN As /\ e IN rh_view_carrier Tv
               ==> x i e IN ring_carrier (integer_mod_ring q)) /\
        rh_probes_implements X As M x
        ==> rh_pricing_mask_price (integer_mod_ring q) (integer_mod_ring q)
              (rh_cold_price_pricing (integer_mod_ring q) J) t Tv As M x -
            rh_price_center (integer_mod_ring q) J Tv IN
            rh_probes_rates q J Tv X`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_probes_rates; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let RH_PROBES_RATES_MONO = prove
 (`!q (J:plane_price_int) (Tv:(real^2)view) X Y.
        X SUBSET Y
        ==> rh_probes_rates q J Tv X SUBSET rh_probes_rates q J Tv Y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `v:real` THEN REWRITE_TAC[rh_probes_rates; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RH_PROBES_IMPLEMENTS_MONO]);;

let rh_probes_tariff_realizes = new_definition
 `rh_probes_tariff_realizes (q:num)
                            (J:plane_price_int)
                            (Tv:(real^2)view)
                            (cost:(((idx->int)#pl)->bool)->real) <=>
    !X. X IN rh_probes_batch q (rh_view_carrier Tv) /\ rh_probes_good X
        ==> (!v. v IN rh_probes_rates q J Tv X ==> v <= cost X) /\
            (!b. (!v. v IN rh_probes_rates q J Tv X ==> v <= b)
                 ==> cost X <= b)`;;
