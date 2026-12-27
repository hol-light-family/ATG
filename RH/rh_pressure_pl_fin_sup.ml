(* ========================================================================= *)
(* Suprema and infima over a finite nonempty index set, for the reals        *)
(* (rh_fin_sup, rh_fin_inf) and for PL functions.                            *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - The index set is a FINITE nonempty set s:I->bool of any type I; the    *)
(*    statements are over i IN s.                                            *)
(*  - The values are reals or PL functions. For the reals the supremum and   *)
(*    the infimum are the new constants rh_fin_sup s f = sup (IMAGE f s) and *)
(*    rh_fin_inf s f = inf (IMAGE f s). For PL functions they are            *)
(*    rh_pl_finset_sup s f and rh_pl_finset_inf s f of                       *)
(*    RH/rh_pressure_pl_basic.ml, so no new constant is needed; the lemmas   *)
(*    used for PL functions are stated for them (RH_PL_LE_FIN_SUP,           *)
(*    RH_PL_FIN_SUP_CONST, RH_PL_FIN_SUP_INDUCTION and the duals             *)
(*    RH_PL_FIN_INF_LE, RH_PL_FIN_INF_INDUCTION, with the order rh_pl_le).   *)
(*  - The theorems on infima are the duals of those on suprema and have the  *)
(*    dual names (RH_LE_FIN_INF, RH_FIN_INF_LE, RH_LT_FIN_INF_IFF ...).      *)
(*  - RH_APPLY_FIN_SUP and RH_MONOTONE_FIN_SUP (a map g applied to a         *)
(*    supremum) are stated for g:real->real; the case of the evaluation of   *)
(*    PL functions is RH_PL_FIN_SUP_APPLY.                                   *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 29 of the 50 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_pl_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Real suprema and infima over finite nonempty index sets.                  *)
(* ------------------------------------------------------------------------- *)

let rh_fin_sup = new_definition
 `rh_fin_sup (s:I->bool) (f:I->real) = sup (IMAGE f s)`;;

let rh_fin_inf = new_definition
 `rh_fin_inf (s:I->bool) (f:I->real) = inf (IMAGE f s)`;;

let RH_FIN_SUP_EQ_SUP_PRIME = prove
 (`!(s:I->bool) (f:I->real). rh_fin_sup s f = sup (IMAGE f s)`,
  REWRITE_TAC[rh_fin_sup]);;

let RH_FIN_INF_EQ_INF_PRIME = prove
 (`!(s:I->bool) (f:I->real). rh_fin_inf s f = inf (IMAGE f s)`,
  REWRITE_TAC[rh_fin_inf]);;

let RH_FIN_SUP_LE_IFF = prove
 (`!(s:I->bool) (f:I->real) a.
        FINITE s /\ ~(s = {})
        ==> (rh_fin_sup s f <= a <=> !i. i IN s ==> f i <= a)`,
  ASM_SIMP_TAC[rh_fin_sup; REAL_SUP_LE_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY;
    FORALL_IN_IMAGE]);;

let RH_LE_FIN_INF_IFF = prove
 (`!(s:I->bool) (f:I->real) a.
        FINITE s /\ ~(s = {})
        ==> (a <= rh_fin_inf s f <=> !i. i IN s ==> a <= f i)`,
  ASM_SIMP_TAC[rh_fin_inf; REAL_LE_INF_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY;
    FORALL_IN_IMAGE]);;

let RH_FIN_SUP_LE = prove
 (`!(s:I->bool) (f:I->real) a.
        FINITE s /\ ~(s = {}) /\ (!i. i IN s ==> f i <= a)
        ==> rh_fin_sup s f <= a`,
  SIMP_TAC[RH_FIN_SUP_LE_IFF]);;

let RH_LE_FIN_INF = prove
 (`!(s:I->bool) (f:I->real) a.
        FINITE s /\ ~(s = {}) /\ (!i. i IN s ==> a <= f i)
        ==> a <= rh_fin_inf s f`,
  SIMP_TAC[RH_LE_FIN_INF_IFF]);;

let RH_LE_FIN_SUP = prove
 (`!(s:I->bool) (f:I->real) i.
        FINITE s /\ i IN s ==> f i <= rh_fin_sup s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_fin_sup] THEN
  MP_TAC(ISPEC `IMAGE (f:I->real) s` SUP_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE] THEN
  ASM_MESON_TAC[NOT_IN_EMPTY]);;

let RH_FIN_INF_LE = prove
 (`!(s:I->bool) (f:I->real) i.
        FINITE s /\ i IN s ==> rh_fin_inf s f <= f i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_fin_inf] THEN
  MP_TAC(ISPEC `IMAGE (f:I->real) s` INF_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE] THEN
  ASM_MESON_TAC[NOT_IN_EMPTY]);;

let RH_FIN_SUP_CONST = prove
 (`!(s:I->bool) a. FINITE s /\ ~(s = {}) ==> rh_fin_sup s (\i. a) = a`,
  REWRITE_TAC[rh_fin_sup] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (\i:I. a:real) s = {a}` SUBST1_TAC THENL
   [ASM SET_TAC[]; REWRITE_TAC[SUP_SING]]);;

let RH_APPLY_FIN_SUP = prove
 (`!(g:real->real) (s:I->bool) (f:I->real).
        FINITE s /\ ~(s = {}) /\ (!a b. g (max a b) = max (g a) (g b))
        ==> g (rh_fin_sup s f) = rh_fin_sup s (\i. g (f i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_fin_sup;
    TAUT `a /\ b /\ c ==> d <=> c ==> a ==> b ==> d`] THEN
  DISCH_TAC THEN SPEC_TAC(`s:I->bool`,`s:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_SMT_TAC[IMAGE_CLAUSES;
    SUP_INSERT_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY]);;

let RH_APPLY_FIN_INF = prove
 (`!(g:real->real) (s:I->bool) (f:I->real).
        FINITE s /\ ~(s = {}) /\ (!a b. g (min a b) = min (g a) (g b))
        ==> g (rh_fin_inf s f) = rh_fin_inf s (\i. g (f i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_fin_inf;
    TAUT `a /\ b /\ c ==> d <=> c ==> a ==> b ==> d`] THEN
  DISCH_TAC THEN SPEC_TAC(`s:I->bool`,`s:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_SMT_TAC[IMAGE_CLAUSES;
    INF_INSERT_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY]);;

let RH_EXISTS_EQ_FIN_SUP = prove
 (`!(s:I->bool) (f:I->real).
        FINITE s /\ ~(s = {}) ==> ?i. i IN s /\ f i = rh_fin_sup s f`,
  ASM_SMT_TAC[rh_fin_sup; SUP_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY;
              IN_IMAGE]);;

let RH_FIN_SUP_LT_IFF = prove
 (`!(s:I->bool) (f:I->real) a.
        FINITE s /\ ~(s = {})
        ==> (rh_fin_sup s f < a <=> !i. i IN s ==> f i < a)`,
  SIMP_TAC[rh_fin_sup; REAL_SUP_LT_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY;
           FORALL_IN_IMAGE]);;

let RH_LT_FIN_INF_IFF = prove
 (`!(s:I->bool) (f:I->real) a.
        FINITE s /\ ~(s = {})
        ==> (a < rh_fin_inf s f <=> !i. i IN s ==> a < f i)`,
  SIMP_TAC[rh_fin_inf; REAL_LT_INF_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY;
           FORALL_IN_IMAGE]);;

let RH_MONOTONE_FIN_SUP = prove
 (`!(g:real->real) (s:I->bool) (f:I->real).
        FINITE s /\ ~(s = {}) /\ (!x y. x <= y ==> g x <= g y)
        ==> g (rh_fin_sup s f) = rh_fin_sup s (\i. g (f i))`,
  ASM_SMT_TAC[RH_APPLY_FIN_SUP; real_max; REAL_LE_TOTAL]);;

let RH_MONOTONE_FIN_INF = prove
 (`!(g:real->real) (s:I->bool) (f:I->real).
        FINITE s /\ ~(s = {}) /\ (!x y. x <= y ==> g x <= g y)
        ==> g (rh_fin_inf s f) = rh_fin_inf s (\i. g (f i))`,
  ASM_SMT_TAC[RH_APPLY_FIN_INF; real_min; REAL_LE_TOTAL]);;

(* ------------------------------------------------------------------------- *)
(* PL functions: evaluation (RH_PL_FIN_SUP_APPLY, RH_PL_FIN_INF_APPLY) and   *)
(* the lemmas on suprema and infima for the order rh_pl_le.                  *)
(* ------------------------------------------------------------------------- *)

let RH_PL_FIN_SUP_APPLY = prove
 (`!(s:I->bool) (f:I->pl) (x:real^2).
        FINITE s /\ ~(s = {})
        ==> rh_pl_fun (rh_pl_finset_sup s f) x =
            rh_fin_sup s (\i. rh_pl_fun (f i) x)`,
  SIMP_TAC[RH_PL_SUP_PRIME_APPLY; rh_fin_sup]);;

let RH_PL_FIN_INF_APPLY = prove
 (`!(s:I->bool) (f:I->pl) (x:real^2).
        FINITE s /\ ~(s = {})
        ==> rh_pl_fun (rh_pl_finset_inf s f) x =
            rh_fin_inf s (\i. rh_pl_fun (f i) x)`,
  SIMP_TAC[RH_PL_INF_PRIME_APPLY; rh_fin_inf]);;

let RH_PL_LE_FIN_SUP = prove
 (`!(s:I->bool) (f:I->pl) i.
        FINITE s /\ i IN s ==> rh_pl_le (f i) (rh_pl_finset_sup s f)`,
  REPEAT STRIP_TAC THEN SUBGOAL_THEN `~(s:I->bool = {})` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[rh_pl_le; RH_PL_FIN_SUP_APPLY] THEN
  ASM_SMT_TAC[RH_LE_FIN_SUP]);;

let RH_PL_FIN_INF_LE = prove
 (`!(s:I->bool) (f:I->pl) i.
        FINITE s /\ i IN s ==> rh_pl_le (rh_pl_finset_inf s f) (f i)`,
  REPEAT STRIP_TAC THEN SUBGOAL_THEN `~(s:I->bool = {})` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[rh_pl_le; RH_PL_FIN_INF_APPLY] THEN
  ASM_SMT_TAC[RH_FIN_INF_LE]);;

let RH_PL_FIN_SUP_CONST = prove
 (`!(s:I->bool) (a:pl).
        FINITE s /\ ~(s = {}) ==> rh_pl_finset_sup s (\i. a) = a`,
  ASM_SMT_TAC[RH_PL_EXT; RH_PL_FIN_SUP_APPLY; RH_FIN_SUP_CONST]);;

let RH_PL_FIN_SUP_SING_LEMMA = prove
 (`!(f:I->pl) x. rh_pl_finset_sup {x} f = f x`,
  ASM_SMT_TAC[RH_PL_EXT; RH_PL_SUP_PRIME_APPLY; FINITE_SING; IMAGE_CLAUSES;
    SUP_SING]);;

let RH_PL_FIN_INF_SING_LEMMA = prove
 (`!(f:I->pl) x. rh_pl_finset_inf {x} f = f x`,
  ASM_SMT_TAC[RH_PL_EXT; RH_PL_INF_PRIME_APPLY; FINITE_SING; IMAGE_CLAUSES;
    INF_SING]);;

let RH_PL_FIN_SUP_INSERT_LEMMA = prove
 (`!(f:I->pl) x t.
        FINITE t /\ ~(t = {})
        ==> rh_pl_finset_sup (x INSERT t) f =
            rh_pl_sup (f x) (rh_pl_finset_sup t f)`,
  ASM_SMT_TAC[RH_PL_EXT; RH_PL_SUP_PRIME_APPLY; FINITE_INSERT;
    RH_PL_SUP_APPLY; IMAGE_CLAUSES; SUP_INSERT_FINITE;
    FINITE_IMAGE; IMAGE_EQ_EMPTY]);;

let RH_PL_FIN_INF_INSERT_LEMMA = prove
 (`!(f:I->pl) x t.
        FINITE t /\ ~(t = {})
        ==> rh_pl_finset_inf (x INSERT t) f =
            rh_pl_inf (f x) (rh_pl_finset_inf t f)`,
  ASM_SMT_TAC[RH_PL_EXT; RH_PL_INF_PRIME_APPLY; FINITE_INSERT;
    RH_PL_INF_APPLY; IMAGE_CLAUSES; INF_INSERT_FINITE;
    FINITE_IMAGE; IMAGE_EQ_EMPTY]);;

let RH_PL_FIN_SUP_INDUCTION = prove
 (`!P (s:I->bool) (f:I->pl).
        FINITE s /\ ~(s = {}) /\
        (!a b. P a /\ P b ==> P (rh_pl_sup a b)) /\ (!i. i IN s ==> P (f i))
        ==> P (rh_pl_finset_sup s f)`,
  ASM_SMT_TAC[FINITE_INDUCT_STRONG; RH_PL_FIN_SUP_SING_LEMMA;
    RH_PL_FIN_SUP_INSERT_LEMMA]);;

let RH_PL_FIN_INF_INDUCTION = prove
 (`!P (s:I->bool) (f:I->pl).
        FINITE s /\ ~(s = {}) /\
        (!a b. P a /\ P b ==> P (rh_pl_inf a b)) /\ (!i. i IN s ==> P (f i))
        ==> P (rh_pl_finset_inf s f)`,
  ASM_SMT_TAC[FINITE_INDUCT_STRONG; RH_PL_FIN_INF_SING_LEMMA;
    RH_PL_FIN_INF_INSERT_LEMMA]);;
