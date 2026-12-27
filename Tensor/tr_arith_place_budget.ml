(* ========================================================================= *)
(* The maximum of the absolute values of a finite family at a place, and     *)
(* its behaviour at almost all places.                                       *)
(*                                                                           *)
(* Conventions: see the head of Tensor/tr_arith_place_defs.ml.               *)
(*                                                                           *)
(*   tr_arith_place_abv_max k v s x = the supremum of 0 and the values       *)
(*                                    tr_arith_place_abv k v (x i), i IN s   *)
(*                                                                           *)
(* for a family x:B->A indexed by a set s:B->bool. That the range of x is    *)
(* finite is the hypothesis FINITE(IMAGE x s); then this is the maximum (0   *)
(* for an empty family, the values being nonnegative).                       *)
(*                                                                           *)
(* At all but finitely many places the maximum is at most 1                  *)
(* (TR_ARITH_PLACE_EVENTUALLY_ABV_MAX_LE_ONE), and it is 1 when some member  *)
(* of the family is not zero (TR_ARITH_PLACE_EVENTUALLY_ABV_MAX); then its   *)
(* logarithm vanishes at all but finitely many places                        *)
(* (TR_ARITH_PLACE_HAS_FINITE_SUPPORT_LOG_ABV_MAX). The log statement needs  *)
(* a nonzero family (HOL log 0 is unspecified).                              *)
(*                                                                           *)
(* Priority: prioritize_real(); every arithmetic variable is typed anyway.   *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 11 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Tensor/tr_arith_place_product.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let tr_arith_place_abv_max = new_definition
 `tr_arith_place_abv_max (k:A ring) v (s:B->bool) (x:B->A) =
        sup ((&0) INSERT IMAGE (\i. tr_arith_place_abv k v (x i)) s)`;;

let TR_ARITH_PLACE_ABV_MAX_FINITE = prove
 (`!(k:A ring) v (s:B->bool) x.
        FINITE(IMAGE x s)
        ==> FINITE((&0) INSERT IMAGE (\i. tr_arith_place_abv k v (x i)) s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FINITE_INSERT] THEN
  SUBGOAL_THEN
   `IMAGE (\i. tr_arith_place_abv k v ((x:B->A) i)) s =
    IMAGE (tr_arith_place_abv k v) (IMAGE x s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o; o_DEF]; ASM_SIMP_TAC[FINITE_IMAGE]]);;

let TR_ARITH_PLACE_LE_ABV_MAX = prove
 (`!(k:A ring) v (s:B->bool) x i.
        FINITE(IMAGE x s) /\ i IN s
        ==> tr_arith_place_abv k v (x i) <= tr_arith_place_abv_max k v s x`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[tr_arith_place_abv_max; REAL_LE_SUP_FINITE;
    TR_ARITH_PLACE_ABV_MAX_FINITE; NOT_INSERT_EMPTY] THEN
  ASM_SMT_TAC[IN_INSERT; IN_IMAGE; REAL_LE_REFL]);;

let TR_ARITH_PLACE_ABV_MAX_LE = prove
 (`!(k:A ring) v (s:B->bool) x r.
        &0 <= r /\ (!i. i IN s ==> tr_arith_place_abv k v (x i) <= r)
        ==> tr_arith_place_abv_max k v s x <= r`,
  ASM_SIMP_TAC[tr_arith_place_abv_max; REAL_SUP_LE; NOT_INSERT_EMPTY;
    FORALL_IN_INSERT; FORALL_IN_IMAGE]);;

let TR_ARITH_PLACE_ABV_MAX_POS = prove
 (`!(k:A ring) v (s:B->bool) x.
        number_field k /\ v IN tr_arith_place k /\ FINITE(IMAGE x s) /\
        (!i. i IN s ==> x i IN ring_carrier k) /\
        (?i. i IN s /\ ~(x i = ring_0 k))
        ==> &0 < tr_arith_place_abv_max k v s x`,
  ASM_SMT_TAC[TR_ARITH_PLACE_LE_ABV_MAX; ABSOLUTE_VALUE_POS_LT;
    TR_ARITH_PLACE_ABSOLUTE_VALUE]);;

let TR_ARITH_PLACE_EXISTS_EQ_ABV_MAX = prove
 (`!(k:A ring) v (s:B->bool) x.
        number_field k /\ v IN tr_arith_place k /\ FINITE(IMAGE x s) /\
        (!i. i IN s ==> x i IN ring_carrier k) /\ ~(s = {})
        ==> ?i. i IN s /\
                tr_arith_place_abv k v (x i) = tr_arith_place_abv_max k v s x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC
   `(&0) INSERT IMAGE (\i. tr_arith_place_abv k v ((x:B->A) i)) s`
   SUP_FINITE) THEN
  ASM_SIMP_TAC[TR_ARITH_PLACE_ABV_MAX_FINITE; NOT_INSERT_EMPTY; IN_INSERT;
    IN_IMAGE; FORALL_IN_INSERT; FORALL_IN_IMAGE;
      GSYM tr_arith_place_abv_max] THEN
  ASM_SMT_TAC[ABSOLUTE_VALUE_POS;
    TR_ARITH_PLACE_ABSOLUTE_VALUE]);;

let TR_ARITH_PLACE_EVENTUALLY_ABV_MAX_LE_ONE = prove
 (`!(k:A ring) (s:B->bool) x.
        number_field k /\ FINITE(IMAGE x s) /\
        (!i. i IN s ==> x i IN ring_carrier k)
        ==> FINITE {v | v IN tr_arith_place k /\
                        ~(tr_arith_place_abv_max k v s x <= &1)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `UNIONS (IMAGE (\y. {v | v IN tr_arith_place k /\
                            ~(tr_arith_place_abv k v y <= &1)})
                  (IMAGE (x:B->A) s))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[TR_ARITH_PLACE_EVENTUALLY_LE_ONE];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; UNIONS_IMAGE; EXISTS_IN_IMAGE] THEN
    X_GEN_TAC `v:(A->real)+(A->bool)` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(tr_arith_place_abv_max k v s (x:B->A) <= &1)` THEN
    ASM_SIMP_TAC[tr_arith_place_abv_max; REAL_NOT_LE; REAL_LT_SUP_FINITE;
      TR_ARITH_PLACE_ABV_MAX_FINITE; NOT_INSERT_EMPTY; EXISTS_IN_INSERT;
      EXISTS_IN_IMAGE] THEN
    MESON_TAC[REAL_ARITH `~(&1 < &0)`]]);;

let TR_ARITH_PLACE_EVENTUALLY_ABV_MAX = prove
 (`!(k:A ring) (s:B->bool) x.
        number_field k /\ FINITE(IMAGE x s) /\
        (!i. i IN s ==> x i IN ring_carrier k) /\
        (?i. i IN s /\ ~(x i = ring_0 k))
        ==> FINITE {v | v IN tr_arith_place k /\
                        ~(tr_arith_place_abv_max k v s x = &1)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{v | v IN tr_arith_place k /\
         ~(tr_arith_place_abv_max k v s (x:B->A) <= &1)} UNION
    {v | v IN tr_arith_place k /\
         ~(tr_arith_place_abv k v ((x:B->A) i) = &1)}` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_UNION; TR_ARITH_PLACE_EVENTUALLY_ABV_MAX_LE_ONE;
     TR_ARITH_PLACE_EVENTUALLY_ONE];
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[TR_ARITH_PLACE_LE_ABV_MAX]]);;

let TR_ARITH_PLACE_HAS_FINITE_SUPPORT_LOG_ABV_MAX = prove
 (`!(k:A ring) (s:B->bool) x.
        number_field k /\ FINITE(IMAGE x s) /\
        (!i. i IN s ==> x i IN ring_carrier k) /\
        (?i. i IN s /\ ~(x i = ring_0 k))
        ==> FINITE {v | v IN tr_arith_place k /\
                        ~(log(tr_arith_place_abv_max k v s x) = &0)}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  ASM_SMT_TAC[TR_ARITH_PLACE_EVENTUALLY_ABV_MAX; LOG_1]);;
