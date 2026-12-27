(* ========================================================================= *)
(* Power series with coefficients integral for an absolute value v (all      *)
(* coefficients of absolute value at most 1: rh_integral_series v x): closed *)
(* under products, renaming and substitution when v is nonarchimedean        *)
(* (RH_INTEGRAL_SERIES_MUL, _RENAME, _SUBST).                                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - K is a general field (not Q): a ring k:B ring; an absolute value of K  *)
(*    is absolute_value k v, a nonarchimedean one                            *)
(*    nonarchimedean_absolute_value k v (ANT/dedekind_absolute.ml). Field    *)
(*    hypotheses are not needed.                                             *)
(*  - Power series as in RH/rh_pressure_bose_weight.ml; renaming is          *)
(*    rh_mv_rename, for a finite variable set Xs with x in powser_ring k Xs; *)
(*    substitution is rh_powser_subst with rh_powser_has_subst               *)
(*    (RH/rh_pressure_tag_exp.ml). The other theorems take series in         *)
(*    powser_ring k (:X), which contains every powser_ring k Xs.             *)
(*  - rh_integral_series v x quantifies over all d:X->num (a power series    *)
(*    vanishes off the monomials, and v 0 = 0).                              *)
(*  - The theorems ask the series to be in the carrier of powser_ring k.     *)
(*  - Lemmas: RH_INTEGRAL_NONARCH_SUM_LE (the ultrametric bound for any      *)
(*    ring_sum, finite support or not) and RH_INTEGRAL_SERIES_POW (powers    *)
(*    of an integral series).                                                *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "RH/rh_pressure_bose_signal.ml";;
needs "RH/rh_pressure_tag_exp.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_integral_series = new_definition
 `rh_integral_series (v:B->real) (x:(X->num)->B) <=> !d. v (x d) <= &1`;;

let RH_INTEGRAL_NONARCH_SUM_LE = prove
 (`!(k:B ring) v (s:K->bool) f b.
        nonarchimedean_absolute_value k v /\ &0 <= b /\
        (!i. i IN s ==> v (f i) <= b)
        ==> v (ring_sum k s f) <= b`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `FINITE {i | i IN s /\ (f:K->B) i IN ring_carrier k /\ ~(f i = ring_0 k)}`
  THENL
   [SUBGOAL_THEN
     `ring_sum k s (f:K->B) =
      ring_sum k {i | i IN s /\ f i IN ring_carrier k /\ ~(f i = ring_0 k)} f`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM RING_SUM_RESTRICT] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM RING_SUM_SUPPORT] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN SET_TAC[];
      ASM_SIMP_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_LE; IN_ELIM_THM]];
    ASM_SMT_TAC[RING_SUM_TRIVIAL; INFINITE; ABSOLUTE_VALUE_0;
      NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]]);;

let RH_INTEGRAL_SERIES_ONE = prove
 (`!(k:B ring) v.
        absolute_value k v
        ==> rh_integral_series v (poly_1 k:(X->num)->B)`,
  ASM_SMT_TAC[rh_integral_series; poly_1; poly_const; ABSOLUTE_VALUE_0;
    ABSOLUTE_VALUE_1]);;

let RH_INTEGRAL_SERIES_MUL = prove
 (`!(k:B ring) v (x:(X->num)->B) y.
        nonarchimedean_absolute_value k v /\
        x IN ring_carrier(powser_ring k (:X)) /\
        y IN ring_carrier(powser_ring k (:X)) /\
        rh_integral_series v x /\ rh_integral_series v y
        ==> rh_integral_series v (poly_mul k x y)`,
  REWRITE_TAC[rh_integral_series; POWSER_RING_CLAUSES; IN_ELIM_THM;
              ring_powerseries] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[poly_mul] THEN
  MATCH_MP_TAC RH_INTEGRAL_NONARCH_SUM_LE THEN
  ASM_REWRITE_TAC[REAL_POS; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`m1:X->num`; `m2:X->num`] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
  TRANS_TAC REAL_LE_TRANS `&1 * &1` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SMT_TAC[ABSOLUTE_VALUE_POS]);;

let RH_INTEGRAL_SERIES_RENAME = prove
 (`!(k:B ring) v (Xs:X->bool) (x:(X->num)->B) (e:X->Y).
        nonarchimedean_absolute_value k v /\ FINITE Xs /\
        x IN ring_carrier(powser_ring k Xs) /\ rh_integral_series v x
        ==> rh_integral_series v (rh_mv_rename k e x)`,
  ASM_SMT_TAC[rh_integral_series; rh_mv_rename; RH_INTEGRAL_NONARCH_SUM_LE]);;

let RH_INTEGRAL_SERIES_UNIVARIATE = prove
 (`!(v:B->real) (f:(1->num)->B).
        rh_integral_series v f <=> !n. v (coeff n f) <= &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_integral_series; coeff] THEN
  EQ_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `d = (\u:1. (d:1->num) one)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[one]; ASM_REWRITE_TAC[]]);;

let RH_INTEGRAL_SERIES_POW = prove
 (`!(k:B ring) v (x:(X->num)->B) n.
        nonarchimedean_absolute_value k v /\
        x IN ring_carrier(powser_ring k (:X)) /\ rh_integral_series v x
        ==> rh_integral_series v (poly_pow k x n)`,
  REPLICATE_TAC 3 GEN_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[POLY_POW;
    RH_INTEGRAL_SERIES_ONE; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE;
    RH_INTEGRAL_SERIES_MUL; poly_pow; RING_POW]);;

let RH_INTEGRAL_SERIES_SUBST = prove
 (`!(k:B ring) v (x:(X->num)->B) f.
        nonarchimedean_absolute_value k v /\
        x IN ring_carrier(powser_ring k (:X)) /\ rh_integral_series v x /\
        rh_powser_has_subst k x /\
        f IN ring_carrier(powser_ring k (:1)) /\ rh_integral_series v f
        ==> rh_integral_series v (rh_powser_subst k x f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!n. rh_integral_series v (poly_pow k (x:(X->num)->B) n)`
  MP_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RH_INTEGRAL_SERIES_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. poly_pow k (x:(X->num)->B) n IN ring_carrier(powser_ring k (:X))`
  MP_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[poly_pow; RING_POW];
    ALL_TAC] THEN
  UNDISCH_TAC `rh_integral_series v (f:(1->num)->B)` THEN
  UNDISCH_TAC `(f:(1->num)->B) IN ring_carrier(powser_ring k (:1))` THEN
  REWRITE_TAC[rh_integral_series; POWSER_RING_CLAUSES; IN_ELIM_THM;
              ring_powerseries] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_powser_subst; coeff] THEN
  MATCH_MP_TAC RH_INTEGRAL_NONARCH_SUM_LE THEN
  ASM_REWRITE_TAC[REAL_POS; IN_UNIV] THEN X_GEN_TAC `n:num` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
  TRANS_TAC REAL_LE_TRANS `&1 * &1` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SMT_TAC[ABSOLUTE_VALUE_POS]);;
