(* ========================================================================= *)
(* The common kernel requirement (part of the transport-data interface,      *)
(* section 8.1). For each channel j the discrepancies split into E, of low   *)
(* rank after stacking the labels, and E', of lower rank at each label.      *)
(*                                                                           *)
(*   abc_cost_vcat mats                  the matrices mats i stacked         *)
(*                                       vertically                          *)
(*   abc_cost_has_split r labs Y X n lam kappa B Delta                       *)
(*                                       the discrepancies Delta split       *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_matrix_approx_defs.ml).                *)
(* - Matrices are those of Library/rmatrix.ml: a matrix is a function        *)
(*   K->L->A with row set Y:K->bool and column set X:L->bool (any types;     *)
(*   only entries on Y x X matter). abc_cost_vcat (stack vertically) has     *)
(*   rows indexed by pairs, row set labs CROSS Y.                            *)
(* - abc_cost_has_split: the field is a ring r:A ring (field r where it is   *)
(*   used); the labels are the set labs:I->bool (the name I is a HOL         *)
(*   constant), the channels are the numbers j < n, and the discrepancies    *)
(*   are Delta:I->num->K->L->A. The equation Delta i j = E i + E' i is       *)
(*   stated entrywise on Y x X for i in labs, with the typing of E and E'    *)
(*   (entries in ring_carrier r). Low rank is tr_matrix_approx_low_rank;     *)
(*   the number of columns is CARD X (X FINITE where it is used).            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_matrix_approx_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let abc_cost_vcat = new_definition
 `abc_cost_vcat (mats:I->K->L->A) = \(p:I#K) (x:L). mats (FST p) (SND p) x`;;

let abc_cost_has_split = new_definition
 `abc_cost_has_split (r:A ring) (labs:I->bool) (Y:K->bool) (X:L->bool)
                     (n:num) (lam:real) (kappa:real) (B:real)
                     (Delta:I->num->K->L->A) <=>
    !j. j < n
        ==> ?(E:I->K->L->A) (E':I->K->L->A).
              (!i y x. i IN labs /\ y IN Y /\ x IN X
                       ==> E i y x IN ring_carrier r /\
                           E' i y x IN ring_carrier r /\
                           Delta i j y x = ring_add r (E i y x) (E' i y x)) /\
              tr_matrix_approx_low_rank r (labs CROSS Y) X
                (exp(--lam * B) * &(CARD X)) (abc_cost_vcat E) /\
              (!i. i IN labs
                   ==> tr_matrix_approx_low_rank r Y X
                         (exp(--kappa * B) * &(CARD X)) (E' i))`;;

let ABC_COST_VCAT_APPLY = prove
 (`!(mats:I->K->L->A) i y x. abc_cost_vcat mats (i,y) x = mats i y x`,
  REWRITE_TAC[abc_cost_vcat; FST; SND]);;
