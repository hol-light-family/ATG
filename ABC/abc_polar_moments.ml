(* ========================================================================= *)
(* The second and fourth moment conditions on the rows of an integer matrix  *)
(* (a display of the paper). The existence of sign matrices with these       *)
(* moments (a lemma of the paper) is the theorem ABC_POLAR_SIGNS of          *)
(* ABC/abc_polar_signs.ml.                                                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The index sets are finite carrier sets II:A->bool, JJ:B->bool (I is a   *)
(*   HOL constant); the matrix is a function A:A->B->int whose values        *)
(*   outside II x JJ are irrelevant. abc_polar_moments does not contain the  *)
(*   finiteness of II and JJ: users add FINITE II /\ FINITE JJ where         *)
(*   needed. The real vectors v are functions B->real (values outside JJ     *)
(*   irrelevant), the cast of A i j is real_of_int, the number of rows is    *)
(*   CARD II.                                                                *)
(* - No constant names the statement of ABC_POLAR_SIGNS (encoding in the     *)
(*   header of ABC/abc_polar_signs.ml): the theorem is cited directly where  *)
(*   it is needed.                                                           *)
(* Priority: real.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Moment conditions: the second and the fourth moment.                      *)
(* ------------------------------------------------------------------------- *)

let abc_polar_moments = new_definition
 `abc_polar_moments (II:A->bool) (JJ:B->bool) (A:A->B->int) <=>
        (!v:B->real.
            sum II (\i. sum JJ (\j. real_of_int(A i j) * v j) pow 2) =
            &(CARD II) * sum JJ (\j. v j pow 2)) /\
        (!v:B->real.
            sum II (\i. sum JJ (\j. real_of_int(A i j) * v j) pow 4) <=
            &3 * &(CARD II) * sum JJ (\j. v j pow 2) pow 2)`;;

let ABC_POLAR_MOMENTS_SECOND = prove
 (`!(II:A->bool) (JJ:B->bool) (A:A->B->int) (v:B->real).
        abc_polar_moments II JJ A
        ==> sum II (\i. sum JJ (\j. real_of_int(A i j) * v j) pow 2) =
            &(CARD II) * sum JJ (\j. v j pow 2)`,
  SIMP_TAC[abc_polar_moments]);;
