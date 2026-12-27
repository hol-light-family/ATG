(* ========================================================================= *)
(* Iterating extrusion. A list of shifts gives copies translated by all      *)
(* subset sums (the box of the list); their values are bounded by the sum of *)
(* hinges, attained by the greedy subset sum, from which any one shift can   *)
(* be toggled (RH_BOSE_INSERTION_BOX_LE, RH_BOSE_INSERTION_BOX_GREEDY).      *)
(* Extruding a full regular model by a list of shifts of negative intercept  *)
(* raises its cost by the number of rows times the Bose integral of the      *)
(* hinge sum (RH_BOSE_INSERTION_SETUP_COST_BOXED).                           *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_mask_proof_extrusion.ml,                         *)
(* RH/rh_pressure_measure_hinge.ml).                                         *)
(*  - The box of a list l (a set of pairs, by recursion on the list) is      *)
(*    rh_bose_insertion_box l; it is finite and contains the zero pair       *)
(*    (RH_BOSE_INSERTION_BOX_FINITE, RH_BOSE_INSERTION_ZERO_BOX). The        *)
(*    sum of hinges of l is rh_hinges l, a member d of the list is MEM d l,  *)
(*    the value of a pair x at p is rh_pair_eval x p, the zero pair is       *)
(*    vec 0.                                                                 *)
(*  - Tap index sets are sets of idx, so the elements of the box are coded   *)
(*    in idx by the injective code rh_bose_insertion_pair_code               *)
(*    (with the left inverse rh_bose_insertion_pair_decode). The index set   *)
(*    of the copies is rh_bose_insertion_box_index Is l, that is ixprod Is   *)
(*    (IMAGE rh_bose_insertion_pair_code (rh_bose_insertion_box l)), and     *)
(*    their placement is rh_bose_insertion_boxed a on it (the list l only    *)
(*    enters through the index set), with RH_BOSE_INSERTION_BOXED_APPLY:     *)
(*    rh_bose_insertion_boxed a (ixpair i (rh_bose_insertion_pair_code x))   *)
(*    = a i + x. The forms of the copies are (\ix. Am (ixfst ix)).           *)
(*  - Setup, cost, regularity and fullness as in                             *)
(*    RH/rh_pressure_mask_proof_extrusion.ml.                                *)
(*  - Auxiliary lemmas: RH_BOSE_INSERTION_BOX_STEP (the cost for CONS d l    *)
(*    is the cost for l extruded by d), RH_BOSE_INSERTION_BOX_HINGES_CONS    *)
(*    (hinges of a cons), _BOX_TYPING, _BOX_NIL_COST and _BOX_COST_INDUCT    *)
(*    (RH_BOSE_INSERTION_SETUP_COST_BOXED by list induction).                *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 27 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_mask_proof_extrusion.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Subset sums.                                                              *)
(* ------------------------------------------------------------------------- *)

let rh_bose_insertion_box = define
 `(rh_bose_insertion_box ([]:(real^(2,1)finite_sum)list) = {vec 0}) /\
  (rh_bose_insertion_box (CONS (d:real^(2,1)finite_sum) l) =
     rh_bose_insertion_box l UNION
     IMAGE (\x. x + d) (rh_bose_insertion_box l))`;;

let RH_BOSE_INSERTION_BOX_FINITE = prove
 (`!l:(real^(2,1)finite_sum)list. FINITE (rh_bose_insertion_box l)`,
  LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[rh_bose_insertion_box; FINITE_SING; FINITE_UNION; FINITE_IMAGE]);;

let RH_BOSE_INSERTION_BOX_CONS_LEFT = prove
 (`!(l:(real^(2,1)finite_sum)list) x d.
        x IN rh_bose_insertion_box l ==> x IN rh_bose_insertion_box (CONS d l)`,
  SIMP_TAC[rh_bose_insertion_box; IN_UNION]);;

let RH_BOSE_INSERTION_BOX_CONS_RIGHT = prove
 (`!(l:(real^(2,1)finite_sum)list) x d.
        x IN rh_bose_insertion_box l
        ==> x + d IN rh_bose_insertion_box (CONS d l)`,
  REWRITE_TAC[rh_bose_insertion_box; IN_UNION; IN_IMAGE] THEN MESON_TAC[]);;

let RH_BOSE_INSERTION_ZERO_BOX = prove
 (`!l:(real^(2,1)finite_sum)list. vec 0 IN rh_bose_insertion_box l`,
  LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[rh_bose_insertion_box; IN_SING; IN_UNION]);;

let RH_BOSE_INSERTION_BELOW_ADD = prove
 (`!a b c d:real^(2,1)finite_sum.
        rh_bose_insertion_below a b /\ rh_bose_insertion_below c d
        ==> rh_bose_insertion_below (a + c) (b + d)`,
  ASM_SMT_TAC[rh_bose_insertion_below; RH_PAIR_ADD_B]);;

let RH_BOSE_INSERTION_BOX_BELOW = prove
 (`!(l:(real^(2,1)finite_sum)list) x.
        (!d. MEM d l ==> rh_pair_b d < &0) /\ x IN rh_bose_insertion_box l
        ==> rh_bose_insertion_below x (vec 0)`,
  LIST_INDUCT_TAC THEN
  SIMP_TAC[rh_bose_insertion_box; IN_SING; MEM; IN_UNION; IN_IMAGE;
    RH_BOSE_INSERTION_BELOW_REFL] THEN
  REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [VECTOR_ARITH `vec 0:real^N = vec 0 + vec 0`] THEN
    ASM_SMT_TAC[RH_BOSE_INSERTION_BELOW_ADD; rh_bose_insertion_below;
      RH_PAIR_ZERO_B]]);;

let RH_BOSE_INSERTION_BOX_HINGES_CONS = prove
 (`!(d:real^(2,1)finite_sum) l p.
        rh_pl_fun (rh_hinges (CONS d l)) p =
        max (rh_pair_eval d p) (&0) + rh_pl_fun (rh_hinges l) p`,
  REWRITE_TAC[RH_HINGES_CONS; RH_PL_ADD_APPLY; RH_PL_SUP_APPLY; RH_PAIR_PL_APPLY;
              RH_PL_ZERO_APPLY]);;

let RH_BOSE_INSERTION_BOX_LE = prove
 (`!(l:(real^(2,1)finite_sum)list) x p.
        x IN rh_bose_insertion_box l
        ==> rh_pair_eval x p <= rh_pl_fun (rh_hinges l) p`,
  LIST_INDUCT_TAC THEN
  ASM_SMT_TAC[rh_bose_insertion_box; IN_IMAGE;
    RH_BOSE_INSERTION_BOX_HINGES_CONS; RH_HINGES_NIL; RH_PL_ZERO_APPLY;
    RH_PAIR_ZERO_APPLY; REAL_LE_REFL; RH_PAIR_ADD_APPLY]);;

let RH_BOSE_INSERTION_BOX_GREEDY = prove
 (`!(l:(real^(2,1)finite_sum)list) p.
        ?x. x IN rh_bose_insertion_box l /\
            rh_pair_eval x p = rh_pl_fun (rh_hinges l) p /\
            !d. MEM d l
                ==> x + (if rh_pair_eval d p <= &0 then d else --d) IN
                    rh_bose_insertion_box l`,
  LIST_INDUCT_TAC THEN GEN_TAC THENL
   [ASM_SMT_TAC[rh_bose_insertion_box; MEM; RH_HINGES_NIL; RH_PL_ZERO_APPLY;
      RH_PAIR_ZERO_APPLY];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x:real^(2,1)finite_sum` STRIP_ASSUME_TAC o
                SPEC `p:real^2`) THEN
  REWRITE_TAC[RH_BOSE_INSERTION_BOX_HINGES_CONS; MEM] THEN
  ASM_CASES_TAC `rh_pair_eval (h:real^(2,1)finite_sum) p <= &0` THENL
   [EXISTS_TAC `x:real^(2,1)finite_sum` THEN
    ASM_SMT_TAC[RH_BOSE_INSERTION_BOX_CONS_LEFT; RH_BOSE_INSERTION_BOX_CONS_RIGHT];
    EXISTS_TAC `(x:real^(2,1)finite_sum) + h` THEN
    ASM_SIMP_TAC[RH_BOSE_INSERTION_BOX_CONS_RIGHT; RH_PAIR_ADD_APPLY] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `e:real^(2,1)finite_sum` THEN STRIP_TAC THENL
     [ASM_SIMP_TAC[VECTOR_ARITH `(x + h) + --h:real^N = x`;
        RH_BOSE_INSERTION_BOX_CONS_LEFT];
      ONCE_REWRITE_TAC[VECTOR_ARITH `(x + h) + e:real^N = (x + e) + h`] THEN
      MATCH_MP_TAC RH_BOSE_INSERTION_BOX_CONS_RIGHT THEN ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Codes of pairs in idx and the boxed placements.                           *)
(* ------------------------------------------------------------------------- *)

let rh_bose_insertion_pair_code = new_definition
 `rh_bose_insertion_pair_code (p:real^(2,1)finite_sum) =
    Ixl [ixreal (p$1); ixreal (p$2); ixreal (p$3)]`;;

let rh_bose_insertion_pair_decode = new_definition
 `rh_bose_insertion_pair_decode (c:idx) =
    @p:real^(2,1)finite_sum. rh_bose_insertion_pair_code p = c`;;

let RH_BOSE_INSERTION_PAIR_DECODE_CODE = prove
 (`!p:real^(2,1)finite_sum.
        rh_bose_insertion_pair_decode (rh_bose_insertion_pair_code p) = p`,
  ASM_SMT_TAC[rh_bose_insertion_pair_decode; rh_bose_insertion_pair_code;
    TR_BASIC_IXNUM_INJ; CART_EQ; DIMINDEX_FINITE_SUM; DIMINDEX_1; DIMINDEX_2]);;

let rh_bose_insertion_box_index = new_definition
 `rh_bose_insertion_box_index (Is:idx->bool)
     (l:(real^(2,1)finite_sum)list) =
    ixprod Is (IMAGE rh_bose_insertion_pair_code (rh_bose_insertion_box l))`;;

let rh_bose_insertion_boxed = new_definition
 `rh_bose_insertion_boxed (a:idx->real^(2,1)finite_sum) =
    \ix. a (ixfst ix) + rh_bose_insertion_pair_decode (ixsnd ix)`;;

let RH_BOSE_INSERTION_BOX_INDEX = prove
 (`!Is (l:(real^(2,1)finite_sum)list) ix.
        ix IN rh_bose_insertion_box_index Is l <=>
        ?i x. i IN Is /\ x IN rh_bose_insertion_box l /\
              ix = ixpair i (rh_bose_insertion_pair_code x)`,
  REWRITE_TAC[rh_bose_insertion_box_index; TR_BASIC_IN_IXPROD; IN_IMAGE] THEN
  MESON_TAC[]);;

let RH_BOSE_INSERTION_BOX_INDEX_FINITE = prove
 (`!Is (l:(real^(2,1)finite_sum)list).
        FINITE Is ==> FINITE (rh_bose_insertion_box_index Is l)`,
  SIMP_TAC[rh_bose_insertion_box_index; TR_BASIC_FINITE_IXPROD; FINITE_IMAGE;
           RH_BOSE_INSERTION_BOX_FINITE]);;

let RH_BOSE_INSERTION_BOXED_APPLY = prove
 (`!(a:idx->real^(2,1)finite_sum) i x.
        rh_bose_insertion_boxed a (ixpair i (rh_bose_insertion_pair_code x)) =
        a i + x`,
  REWRITE_TAC[rh_bose_insertion_boxed; TR_BASIC_IXPAIR;
              RH_BOSE_INSERTION_PAIR_DECODE_CODE]);;

let RH_BOSE_INSERTION_BELOW_BOXED = prove
 (`!(a:real^(2,1)finite_sum) b l x.
        rh_bose_insertion_below a b /\
        (!d. MEM d l ==> rh_pair_b d < &0) /\ x IN rh_bose_insertion_box l
        ==> rh_bose_insertion_below (a + x) b`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [VECTOR_ARITH `b:real^N = b + vec 0`] THEN
  ASM_SMT_TAC[RH_BOSE_INSERTION_BELOW_ADD; RH_BOSE_INSERTION_BOX_BELOW]);;

let RH_BOSE_INSERTION_REGULAR_BOXED = prove
 (`!(r:A ring) Ys rw Is a Am l.
        rh_bose_insertion_regular r Ys rw Is a Am /\
        (!d. MEM d l ==> rh_pair_b d < &0)
        ==> rh_bose_insertion_regular r Ys rw
              (rh_bose_insertion_box_index Is l) (rh_bose_insertion_boxed a)
              (\ix. Am (ixfst ix))`,
  ASM_SMT_TAC[rh_bose_insertion_regular; RH_BOSE_INSERTION_BOX_INDEX;
    RH_BOSE_INSERTION_BOXED_APPLY; RH_BOSE_INSERTION_BELOW_BOXED; TR_BASIC_IXPAIR]);;

let RH_BOSE_INSERTION_FULL_BOXED = prove
 (`!(r:A ring) Ys rw Is a Am l.
        rh_bose_insertion_full r Ys rw Is a Am
        ==> rh_bose_insertion_full r Ys rw
              (rh_bose_insertion_box_index Is l) (rh_bose_insertion_boxed a)
              (\ix. Am (ixfst ix))`,
  REWRITE_TAC[rh_bose_insertion_full] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:idx`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:idx` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ixpair i (rh_bose_insertion_pair_code (vec 0))` THEN
  ASM_SMT_TAC[RH_BOSE_INSERTION_BOX_INDEX; RH_BOSE_INSERTION_BOXED_APPLY;
    TR_BASIC_IXPAIR; VECTOR_ADD_RID; RH_BOSE_INSERTION_ZERO_BOX]);;

(* ------------------------------------------------------------------------- *)
(* The cost of a boxed model.                                                *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_INSERTION_BOX_TYPING = prove
 (`!(r:A ring) (Ys:idx->bool) Is (Am:idx->idx->A) (l:(real^(2,1)finite_sum)list).
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r)
        ==> (!ix y. ix IN rh_bose_insertion_box_index Is l /\ y IN Ys
                    ==> Am (ixfst ix) y IN ring_carrier r)`,
  ASM_SMT_TAC[RH_BOSE_INSERTION_BOX_INDEX; TR_BASIC_IXPAIR]);;

let RH_BOSE_INSERTION_BOX_STEP = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Is a Am l d.
        rh_bose_insertion_setup r k pr t /\ FINITE Ys /\ FINITE Is /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r)
        ==> rh_bose_insertion_setup_cost r k pr t Ys rw
              (rh_bose_insertion_box_index Is (CONS d l))
              (rh_bose_insertion_boxed a) (\ix. Am (ixfst ix)) =
            rh_bose_insertion_setup_cost r k pr t Ys rw
              (ixsum (rh_bose_insertion_box_index Is l)
                     (rh_bose_insertion_box_index Is l))
              (rh_bose_insertion_extrude (rh_bose_insertion_boxed a) d)
              (ixcase (\ix. Am (ixfst ix)) (\ix. Am (ixfst ix)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LIB_EREAL_LE_ANTISYM] THEN
  CONJ_TAC THEN MATCH_MP_TAC RH_BOSE_INSERTION_SETUP_COST_MONO_REINDEX THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; RH_BOSE_INSERTION_BOX_INDEX_FINITE] THEN
  REPEAT CONJ_TAC THEN
  TRY(FIRST
   [MATCH_MP_TAC RH_BOSE_INSERTION_BOX_TYPING THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    MATCH_MP_TAC RH_BOSE_INSERTION_EXT_IXCASE_TYPING THEN BETA_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC RH_BOSE_INSERTION_BOX_TYPING THEN
    ASM_REWRITE_TAC[] THEN NO_TAC]) THENL
   [X_GEN_TAC `ix:idx` THEN REWRITE_TAC[RH_BOSE_INSERTION_BOX_INDEX] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:idx` (X_CHOOSE_THEN `x:real^(2,1)finite_sum`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[TR_BASIC_IXPAIR; RH_BOSE_INSERTION_BOXED_APPLY] THEN
    UNDISCH_TAC `x IN rh_bose_insertion_box (CONS (d:real^(2,1)finite_sum) l)` THEN
    REWRITE_TAC[rh_bose_insertion_box; IN_UNION; IN_IMAGE] THEN STRIP_TAC THENL
     [EXISTS_TAC `ixinl (ixpair i (rh_bose_insertion_pair_code x)):idx` THEN
      REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM; RH_BOSE_INSERTION_BOX_INDEX;
                  rh_bose_insertion_extrude; TR_BASIC_IXCASE;
                  RH_BOSE_INSERTION_BOXED_APPLY; TR_BASIC_IXPAIR] THEN
      ASM_MESON_TAC[];
      EXISTS_TAC `ixinr (ixpair i (rh_bose_insertion_pair_code x')):idx` THEN
      REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM; RH_BOSE_INSERTION_BOX_INDEX;
                  rh_bose_insertion_extrude; TR_BASIC_IXCASE;
                  RH_BOSE_INSERTION_BOXED_APPLY; TR_BASIC_IXPAIR] THEN
      ASM_SMT_TAC[VECTOR_ADD_ASSOC]];
    REWRITE_TAC[RH_BOSE_INSERTION_EXT_FORALL_IXSUM] THEN CONJ_TAC THEN
    X_GEN_TAC `ix:idx` THEN REWRITE_TAC[RH_BOSE_INSERTION_BOX_INDEX] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:idx` (X_CHOOSE_THEN `x:real^(2,1)finite_sum`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[TR_BASIC_IXPAIR; RH_BOSE_INSERTION_BOXED_APPLY;
                    rh_bose_insertion_extrude; TR_BASIC_IXCASE] THENL
     [ASM_SMT_TAC[RH_BOSE_INSERTION_BOXED_APPLY; TR_BASIC_IXPAIR;
        RH_BOSE_INSERTION_BOX_CONS_LEFT];
      ASM_SMT_TAC[RH_BOSE_INSERTION_BOXED_APPLY; TR_BASIC_IXPAIR; VECTOR_ADD_ASSOC;
        RH_BOSE_INSERTION_BOX_CONS_RIGHT]]]);;

let RH_BOSE_INSERTION_BOX_NIL_COST = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Is a Am.
        rh_bose_insertion_setup r k pr t /\ FINITE Ys /\ FINITE Is /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r)
        ==> rh_bose_insertion_setup_cost r k pr t Ys rw
              (rh_bose_insertion_box_index Is []) (rh_bose_insertion_boxed a)
              (\ix. Am (ixfst ix)) =
            rh_bose_insertion_setup_cost r k pr t Ys rw Is a Am`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LIB_EREAL_LE_ANTISYM] THEN
  CONJ_TAC THEN MATCH_MP_TAC RH_BOSE_INSERTION_SETUP_COST_MONO_REINDEX THEN
  ASM_SIMP_TAC[RH_BOSE_INSERTION_BOX_INDEX_FINITE] THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC RH_BOSE_INSERTION_BOX_TYPING THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  REWRITE_TAC[RH_BOSE_INSERTION_BOX_INDEX; rh_bose_insertion_box; IN_SING;
    LEFT_IMP_EXISTS_THM] THEN ASM_SMT_TAC[RH_BOSE_INSERTION_BOXED_APPLY;
    TR_BASIC_IXPAIR; VECTOR_ADD_RID]);;

let RH_BOSE_INSERTION_BOX_COST_INDUCT = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Is a Am.
        rh_bose_insertion_setup r k pr t /\ FINITE Ys /\ FINITE Is /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
        rh_bose_insertion_regular r Ys rw Is a Am /\
        rh_bose_insertion_full r Ys rw Is a Am
        ==> !l. (!d. MEM d l ==> rh_pair_b d < &0)
        ==> rh_bose_insertion_setup_cost r k pr t Ys rw
              (rh_bose_insertion_box_index Is l) (rh_bose_insertion_boxed a)
              (\ix. Am (ixfst ix)) =
            lib_ereal_add
              (rh_bose_insertion_setup_cost r k pr t Ys rw Is a Am)
              (lib_ereal (&(CARD Ys) *
                          rh_bose_integral t (rh_pl_fun (rh_hinges l))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THENL
   [ASM_SIMP_TAC[MEM; RH_BOSE_INSERTION_BOX_NIL_COST; RH_HINGES_NIL] THEN
    ASM_SMT_TAC[FUN_EQ_THM; RH_PL_ZERO_APPLY; RH_BOSE_INSERTION_EXT_INTEGRABLE_ZERO;
      LIB_EREAL_ADD_LID];
    ALL_TAC] THEN
  REWRITE_TAC[MEM; TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`;
              FORALL_AND_THM; FORALL_UNWIND_THM2] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_BOSE_INSERTION_BOX_STEP] THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`; `t:real`;
    `Ys:idx->bool`; `rw:idx->real^(2,1)finite_sum`;
    `rh_bose_insertion_box_index Is (t':(real^(2,1)finite_sum)list)`;
    `rh_bose_insertion_boxed a`; `\ix:idx. (Am:idx->idx->A) (ixfst ix)`;
    `h:real^(2,1)finite_sum`] RH_BOSE_INSERTION_SETUP_COST_EXTRUDE)) THEN
  ASM_SIMP_TAC[RH_BOSE_INSERTION_BOX_INDEX_FINITE;
               RH_BOSE_INSERTION_REGULAR_BOXED; RH_BOSE_INSERTION_FULL_BOXED] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RH_BOSE_INSERTION_BOX_TYPING THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM LIB_EREAL_ADD_ASSOC; RH_BOSE_INSERTION_EXT_EREAL_ADD_COE] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `rh_pl_fun (rh_hinges (CONS (h:real^(2,1)finite_sum) t')) =
    (\p. max (rh_pair_eval h p) (&0) + rh_pl_fun (rh_hinges t') p)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; RH_BOSE_INSERTION_BOX_HINGES_CONS]; ALL_TAC] THEN
  ASM_SMT_TAC[RH_PRESSURE_MEASURE_HINGE_INTEGRAL_ADD; RH_INTEGRABLE_PAIR_BOSE;
    RH_INTEGRABLE_HINGES]);;

let RH_BOSE_INSERTION_SETUP_COST_BOXED = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Is a Am l.
        rh_bose_insertion_setup r k pr t /\ FINITE Ys /\ FINITE Is /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
        rh_bose_insertion_regular r Ys rw Is a Am /\
        rh_bose_insertion_full r Ys rw Is a Am /\
        (!d. MEM d l ==> rh_pair_b d < &0)
        ==> rh_bose_insertion_setup_cost r k pr t Ys rw
              (rh_bose_insertion_box_index Is l) (rh_bose_insertion_boxed a)
              (\ix. Am (ixfst ix)) =
            lib_ereal_add
              (rh_bose_insertion_setup_cost r k pr t Ys rw Is a Am)
              (lib_ereal (&(CARD Ys) *
                          rh_bose_integral t (rh_pl_fun (rh_hinges l))))`,
  ASM_SMT_TAC[RH_BOSE_INSERTION_BOX_COST_INDUCT]);;
