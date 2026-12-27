(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,5): no obstruction exists.              *)
(*                                                                           *)
(* The three statements of this file are proved from the five statements of  *)
(* the finite verification (plan in the header of                            *)
(* Beal/beal_edwards_search.ml): this file only chains them.                 *)
(*                                                                           *)
(* - BEAL_EDWARDS_SEARCH_FORMS: beal_edwards_candidate v x y z implies that  *)
(*   v is in beal_edwards_search_forms (from BEAL_EDWARDS_SEARCH_SQUARES and *)
(*   BEAL_EDWARDS_SEARCH_FORMS_NONZERO for z nonzero, from                   *)
(*   BEAL_EDWARDS_SEARCH_FORMS_ZERO for z = 0).                              *)
(* - BEAL_EDWARDS_SEARCH_LAST: no form of beal_edwards_search_forms          *)
(*   satisfies beal_edwards_last (from BEAL_EDWARDS_SEARCH_CHEAP_TESTS and   *)
(*   BEAL_EDWARDS_SEARCH_BOX).                                               *)
(* - BEAL_EDWARDS_SEARCH_IMPOSSIBLE: there is no obstruction.                *)
(*                                                                           *)
(* Needs: Beal/beal_edwards_spec.ml, Beal/beal_edwards_search.ml and the     *)
(* four files of the computation. Used in Beal/beal_edwards_main.ml.         *)
(* Priority: num (the variables are integers and are annotated).             *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_edwards_form.ml";;
needs "Beal/beal_edwards_spec.ml";;
needs "Beal/beal_edwards_search.ml";;
needs "Beal/beal_edwards_search_sieve.ml";;
needs "Beal/beal_edwards_search_shear.ml";;
needs "Beal/beal_edwards_search_last.ml";;
needs "Beal/beal_edwards_search_box.ml";;

prioritize_real();;
prioritize_num();;

let BEAL_EDWARDS_SEARCH_FORMS = prove
 (`!(v:beal_edwards_form_int) (x:int) (y:int) (z:int).
        beal_edwards_candidate v x y z
        ==> MEM v beal_edwards_search_forms`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `z:int = &0` THENL
   [ASM_REWRITE_TAC[BEAL_EDWARDS_SEARCH_FORMS_ZERO]; ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC BEAL_EDWARDS_SEARCH_FORMS_NONZERO THEN
  MAP_EVERY EXISTS_TAC [`x:int`; `y:int`; `z:int`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_EDWARDS_SEARCH_SQUARES THEN
  ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN
  SPEC_TAC(`v:beal_edwards_form_int`,`v:beal_edwards_form_int`) THEN
  ASM_SIMP_TAC[FORALL_PAIR_THM; beal_edwards_candidate]);;

let BEAL_EDWARDS_SEARCH_LAST = prove
 (`!v:beal_edwards_form_int.
        MEM v beal_edwards_search_forms ==> ~beal_edwards_last v`,
  ASM_SMT_TAC[BEAL_EDWARDS_SEARCH_CHEAP_TESTS; beal_edwards_last;
    BEAL_EDWARDS_SEARCH_BOX]);;

let BEAL_EDWARDS_SEARCH_IMPOSSIBLE = prove
 (`!(v:beal_edwards_form_int) (x:int) (y:int) (z:int).
        ~beal_edwards_obstruction v x y z`,
  REWRITE_TAC[beal_edwards_obstruction] THEN
  MESON_TAC[BEAL_EDWARDS_SEARCH_FORMS; BEAL_EDWARDS_SEARCH_LAST]);;
