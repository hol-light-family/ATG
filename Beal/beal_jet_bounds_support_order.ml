(* ========================================================================= *)
(* Library support of the jet bounds: a strict linear order on an arbitrary  *)
(* type, chosen once, for Beal/beal_jet_bounds_separation.ml                 *)
(* (BEAL_JETS_FRAME_ADDITIVE_UNRAM), Beal/beal_jet_bounds_envelope.ml        *)
(* (BEAL_JETS_CLEARING_DISCOUNT) and Beal/beal_jet_bounds_mark.ml            *)
(* (beal_jets_fold_collisions, BEAL_JETS_FRAME_CAP_BATCH), which take it on  *)
(* the branches (K->complex) and on the pairs num#(complex->complex) to      *)
(* form the contacts beal_jets_prism_contacts of                             *)
(* Beal/beal_jet_bounds_aligned.ml.                                          *)
(*                                                                           *)
(*   beal_jb_order_lt : X->X->bool   the strict order x < y of the chosen    *)
(*                                   linear order of the type X (chosen by   *)
(*                                   @); BEAL_JB_ORDER_LT: it is a strict    *)
(*                                   linear order on every set of the type   *)
(*                                                                           *)
(* Encoding. A linear order on a set s is a relation lt:X->X->bool with      *)
(* beal_jets_linear_order s lt of Beal/beal_jets_prism.ml (the predicate of  *)
(* BEAL_JETS_PRISM_CONTACT_DISCR and of beal_jets_prism_contacts in          *)
(* Beal/beal_jet_bounds_aligned.ml). beal_jb_order_lt is one such relation   *)
(* for every type; a statement that needs SOME order on a set takes it (or   *)
(* any other) by BEAL_JB_ORDER_LT; a definition that needs a fixed order     *)
(* (beal_jets_fold_collisions) is written with beal_jb_order_lt.             *)
(* Statements: BEAL_JB_ORDER_EXISTS (a strict linear order of a whole type   *)
(* exists: the well-ordering theorem WO), BEAL_JB_ORDER_SUBSET (an order on  *)
(* a set is an order on its subsets), BEAL_JB_ORDER_LT.                      *)
(* Inputs: Beal/beal_jets_prism.ml (beal_jets_linear_order).                 *)
(* Arithmetic priority: real (no arithmetic in the file).                    *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 5 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jets_prism.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The chosen linear order of a type.                                        *)
(* ------------------------------------------------------------------------- *)

(* Every type has a strict linear order (well-ordering theorem) *)
let BEAL_JB_ORDER_EXISTS = prove
 (`?lt:X->X->bool. beal_jets_linear_order (:X) lt`,
  MP_TAC(ISPEC `(:X)` WO) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:X->X->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\(x:X) (y:X). l x y /\ ~(x = y)` THEN
  ASM_SMT_TAC[beal_jets_linear_order; woset]);;

(* A strict linear order on a set is one on every subset *)
let BEAL_JB_ORDER_SUBSET = prove
 (`!(s:X->bool) t lt.
        beal_jets_linear_order t lt /\ s SUBSET t
        ==> beal_jets_linear_order s lt`,
  REWRITE_TAC[beal_jets_linear_order; SUBSET] THEN MESON_TAC[]);;

(* The strict order x < y of the chosen linear order of a type               *)
let beal_jb_order_lt = new_definition
 `beal_jb_order_lt = @lt:X->X->bool. beal_jets_linear_order (:X) lt`;;

(* it is a strict linear order on every set of the type *)
let BEAL_JB_ORDER_LT = prove
 (`!s:X->bool. beal_jets_linear_order s beal_jb_order_lt`,
  GEN_TAC THEN MATCH_MP_TAC BEAL_JB_ORDER_SUBSET THEN
  EXISTS_TAC `(:X)` THEN REWRITE_TAC[SUBSET_UNIV; beal_jb_order_lt] THEN
  CONV_TAC SELECT_CONV THEN REWRITE_TAC[BEAL_JB_ORDER_EXISTS]);;

type_invention_error := false;;
