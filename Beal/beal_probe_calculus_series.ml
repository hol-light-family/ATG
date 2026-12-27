(* ========================================================================= *)
(* The series of the probe calculus: a series is an ultrafilter on the index *)
(* type I, given as a net, with a family of price models indexed by I. With  *)
(* it the typing predicates of the families and of world values that the     *)
(* whole probe calculus uses, and the pointwise operations on world values.  *)
(*                                                                           *)
(*   beal_pc_series L                  L:beal_series = (I)net#(I->beal_pm)   *)
(*                                     is a series: FST L is an ultrafilter  *)
(*                                     and every SND L i a price model       *)
(*   beal_pc_groups X                  X:I->(idx)group is a family of finite *)
(*                                     abelian groups                        *)
(*   beal_pc_envs A                    A:I->beal_env is a family of          *)
(*                                     environments with finite nonempty     *)
(*                                     carriers                              *)
(*   beal_pc_val X x                   x is a world value in X               *)
(*                                     (X:I->idx->bool the carriers;         *)
(*                                     x:I->S->idx, S the type of samples)   *)
(*   beal_pc_val_zero X, beal_pc_val_neg X x, beal_pc_val_add X x y,         *)
(*   beal_pc_val_sub X x y             0, -x, x + y, x - y of world values   *)
(*   beal_pc_val_sum X d x             the sum of the x j over j in d        *)
(*                                     (d:B->bool, x:B->I->S->idx)           *)
(* (beal_pc_series_pack is in Beal/beal_probe_calculus_series_products.ml,   *)
(* beal_pc_good and beal_pc_valid in Beal/beal_probe_calculus_validity.ml.)  *)
(* Theorems: BEAL_PC_SERIES_PAIR, and three typing rules for the predicates: *)
(* BEAL_PC_ENVS_CONST, BEAL_PC_GROUPS_RING, BEAL_PC_VAL_MAP.                 *)
(*                                                                           *)
(* Encoding. A series is the pair of the ultrafilter and a family of price   *)
(* models on ONE type A. The internal model of the probe calculus takes the  *)
(* series as TWO arguments u, L (net and family) and uses beal_pc_series at  *)
(* the pair (u,L): BEAL_PC_SERIES_PAIR is the unfolding for a pair. The      *)
(* operations on world values are pointwise, in the groups X i; the finite   *)
(* sum is group_sum of Library/grouptheory.ml (the sum of the family for     *)
(* FINITE d and abelian groups).                                             *)
(* Inputs: Tensor/lib_nets.ml (lib_ultrafilter, through                      *)
(* Beal/beal_prelude.ml), Beal/beal_asymptotic.ml,                           *)
(* Beal/beal_cone_environment.ml (beal_env), Beal/beal_cone_price_model.ml   *)
(* (beal_pm, beal_cone_price_model). Arithmetic priority: real.              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_asymptotic.ml";;
needs "Beal/beal_cone_environment.ml";;
needs "Beal/beal_cone_price_model.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

new_type_abbrev("beal_series", `:(I)net#(I->beal_pm)`);;

(* ------------------------------------------------------------------------- *)
(* The series.                                                               *)
(* ------------------------------------------------------------------------- *)

(* A series: an ultrafilter with a family of price models *)
let beal_pc_series = new_definition
 `beal_pc_series (L:beal_series) <=>
    lib_ultrafilter (FST L) /\ !i. beal_cone_price_model (SND L i)`;;

let BEAL_PC_SERIES_PAIR = prove
 (`!(u:(I)net) (L:I->beal_pm).
        beal_pc_series (u,L) <=>
        lib_ultrafilter u /\ !i. beal_cone_price_model (L i)`,
  REWRITE_TAC[beal_pc_series]);;

(* ------------------------------------------------------------------------- *)
(* The typing predicates of the families and of world values.                *)
(* ------------------------------------------------------------------------- *)

let beal_pc_groups = new_definition
 `beal_pc_groups (X:I->(idx)group) <=>
    !i. FINITE (group_carrier (X i)) /\ abelian_group (X i)`;;

let beal_pc_envs = new_definition
 `beal_pc_envs (A:I->beal_env) <=>
    !i. FINITE (beal_cone_env_carrier (A i)) /\
        ~(beal_cone_env_carrier (A i) = {})`;;

let beal_pc_val = new_definition
 `beal_pc_val (X:I->idx->bool) (x:I->S->idx) <=> !i w. x i w IN X i`;;

(* Pointwise group operations on world values *)
let beal_pc_val_zero = new_definition
 `beal_pc_val_zero (X:I->(idx)group) = \i (w:S). group_id (X i)`;;

let beal_pc_val_neg = new_definition
 `beal_pc_val_neg (X:I->(idx)group) (x:I->S->idx) =
    \i w. group_inv (X i) (x i w)`;;

let beal_pc_val_add = new_definition
 `beal_pc_val_add (X:I->(idx)group) (x:I->S->idx) (y:I->S->idx) =
    \i w. group_mul (X i) (x i w) (y i w)`;;

let beal_pc_val_sub = new_definition
 `beal_pc_val_sub (X:I->(idx)group) (x:I->S->idx) (y:I->S->idx) =
    \i w. group_mul (X i) (x i w) (group_inv (X i) (y i w))`;;

(* The pointwise sum of a finite family of world values *)
let beal_pc_val_sum = new_definition
 `beal_pc_val_sum (X:I->(idx)group) (d:B->bool) (x:B->I->S->idx) =
    \i w. group_sum (X i) d (\j. x j i w)`;;

(* ------------------------------------------------------------------------- *)
(* Typing in the form of rules: a constant family of environments, a family  *)
(* of additive groups of rings, and a world value under a family of maps.    *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_ENVS_CONST = prove
 (`!A:beal_env.
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {})
        ==> beal_pc_envs (\i:I. A)`,
  SIMP_TAC[beal_pc_envs]);;

let BEAL_PC_GROUPS_RING = prove
 (`!R:I->(idx)ring.
        (!i. FINITE (ring_carrier (R i)))
        ==> beal_pc_groups (\i. ring_additive_group (R i))`,
  SIMP_TAC[beal_pc_groups; RING_ADDITIVE_GROUP; ABELIAN_RING_ADDITIVE_GROUP]);;

let BEAL_PC_VAL_MAP = prove
 (`!(C:I->idx->bool) (D:I->idx->bool) (x:I->S->idx) (f:I->idx->idx).
        beal_pc_val C x /\ (!i c. c IN C i ==> f i c IN D i)
        ==> beal_pc_val D (\i w. f i (x i w))`,
  SIMP_TAC[beal_pc_val]);;

type_invention_error := false;;
