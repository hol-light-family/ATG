(* ========================================================================= *)
(* Arithmetic tools for the height obstruction: the ultrametric inequality   *)
(* for finite sums at a finite place (RH_PRICE_HEIGHT_ABV_SUM_LE), and the   *)
(* expansion of the global mean of a function with finite support            *)
(* (RH_PRICE_HEIGHT_HAS_MEAN_OF_SUPPORT).                                    *)
(*                                                                           *)
(* Encoding: number fields, places and the gauge system as in the heads of   *)
(* Tensor/tr_arith_place_defs.ml and Tensor/tr_arith_gauge_defs.ml: a number *)
(* field is k:A ring with number_field k, the finite places are              *)
(* tr_arith_fin_place k (P a nonzero prime ideal) with the absolute value    *)
(* tr_arith_fin_place_abv k P, the infinite places are infinite_places k     *)
(* (w used as a function), a function on the places is                       *)
(* r:(A->real)+(A->bool)->real with the values r (INR P) at the finite       *)
(* places and r (INL w) at the infinite places, and the mean is              *)
(* tr_arith_gauge_has_mean.                                                  *)
(*  - RH_PRICE_HEIGHT_ABV_SUM_LE and RH_PRICE_HEIGHT_HAS_MEAN_OF_SUPPORT are *)
(*    stated for every number field.                                         *)
(*  - A finite set of finite places is a finite subset s of                  *)
(*    tr_arith_fin_place k.                                                  *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Tensor/tr_arith_gauge_defs.ml";;
needs "Tensor/tr_arith_place_defs.ml";;
needs "Tensor/tr_arith_gauge_basic.ml";;
needs "Tensor/tr_arith_gauge_minkowski.ml";;
needs "Tensor/tr_arith_place_approx.ml";;
needs "Tensor/tr_arith_place_budget.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The ultrametric inequality for finite sums, in exponential form.          *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_HEIGHT_ABV_SUM_LE = prove
 (`!(k:A ring) P (s:J->bool) f r.
        number_field k /\ P IN tr_arith_fin_place k /\ FINITE s /\
        (!i. i IN s
             ==> f i IN ring_carrier k /\
                 tr_arith_fin_place_abv k P (f i) <= exp r)
        ==> tr_arith_fin_place_abv k P (ring_sum k s f) <= exp r`,
  ASM_SMT_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_LE;
    TR_ARITH_FIN_PLACE_IS_NONARCHIMEDEAN; REAL_EXP_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* The global mean of a function supported at finitely many finite places.   *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_HEIGHT_HAS_MEAN_OF_SUPPORT = prove
 (`!(k:A ring) s r.
        number_field k /\ FINITE s /\ s SUBSET tr_arith_fin_place k /\
        (!P. P IN tr_arith_fin_place k /\ ~(P IN s) ==> r(INR P) = &0)
        ==> tr_arith_gauge_has_mean k r
              (sum s (\P. tr_arith_place_weight k (INR P) * r(INR P)) +
               sum (infinite_places k)
                   (\w. tr_arith_place_weight k (INL w) * r(INL w)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!v. v IN tr_arith_place (k:A ring) /\
        ~(v IN IMAGE INL (infinite_places k) UNION
               IMAGE INR (s:(A->bool)->bool))
        ==> (r:(A->real)+(A->bool)->real) v = &0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_IN_PLACE; IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE INL (infinite_places (k:A ring)) UNION IMAGE INR (s:(A->bool)->bool)
    SUBSET tr_arith_place k`
  ASSUME_TAC THENL
   [REWRITE_TAC[tr_arith_place] THEN ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[tr_arith_gauge_has_mean; tr_arith_gauge_light] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    ASM_SMT_TAC[FINITE_UNION; FINITE_IMAGE;
      FINITE_INFINITE_PLACES];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] TR_ARITH_GAUGE_MEAN_SUPERSET) th]) THEN
  ASM_SMT_TAC[SUM_UNION; FINITE_IMAGE; FINITE_INFINITE_PLACES; DISJOINT;
    IN_IMAGE; SUM_IMAGE; o_DEF]);;
