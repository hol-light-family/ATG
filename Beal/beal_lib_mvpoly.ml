(* ========================================================================= *)
(* The counting lemma for multi-indices that Beal/beal_gauss_coefficients.ml *)
(* uses, BEAL_MVPOLY_CARD_LE_OF_DEGREE_LE: a set of multi-indices of degree  *)
(* at most b in a finite set of variables has at most                        *)
(* (b + 1) EXP (number of variables) elements.                               *)
(*                                                                           *)
(* Encoding: that of Tensor/tr_shared_poly_action_defs.ml. A multi-index is  *)
(* a monomial d:V->num with monomial v d (finite support inside the set v of *)
(* variables); its degree is monomial_deg d. The finiteness of the set s is  *)
(* part of the conclusion (it follows from the bound).                       *)
(* Inputs: Tensor/tr_shared_poly_action_defs.ml through                      *)
(* Beal/beal_prelude.ml. Arithmetic priority: real; natural number variables *)
(* are annotated.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_MVPOLY_CARD_LE_OF_DEGREE_LE = prove
 (`!(v:V->bool) (s:(V->num)->bool) (b:num).
        FINITE v /\ (!d. d IN s ==> monomial v d /\ monomial_deg d <= b)
        ==> FINITE s /\ CARD s <= (b + 1) EXP (CARD v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:(V->num)->bool) SUBSET tr_poly_action_mon v b`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBSET; tr_poly_action_mon; IN_ELIM_THM]; ALL_TAC] THEN
  ASM_SMT_TAC[FINITE_SUBSET; TR_POLY_ACTION_MON_FINITE;
    TR_POLY_ACTION_MON_CARD_LE; CARD_SUBSET]);;

type_invention_error := false;;
