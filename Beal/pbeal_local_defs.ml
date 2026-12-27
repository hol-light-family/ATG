(* ========================================================================= *)
(* Absolute values above a prime p on the algebraic numbers: the definition. *)
(*                                                                           *)
(*   pbeal_pabs p f       f is a nonarchimedean absolute value on the field  *)
(*                        of the algebraic numbers with f (p) = 1 / p        *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - In place of the completion C_p of an algebraic closure of Q_p the       *)
(*   proofs use the field of algebraic numbers inside C (algebraic_numbers,  *)
(*   ANT/algebraic_numbers.ml) with an absolute value f:complex->real that   *)
(*   extends the p-adic one. An embedding of a number field k into C_p is    *)
(*   then an embedding g of k into C followed by f.                          *)
(* - Valuations are written through absolute values, v(x) >= c being         *)
(*   f x <= p^(-c), so that zero needs no special value.                     *)
(* Priority: num (all real and complex quantities are annotated).            *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 28 theorems of this file is kept.    *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_defs.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Absolute values above p on the algebraic numbers.                         *)
(* ------------------------------------------------------------------------- *)

let pbeal_pabs = new_definition
 `pbeal_pabs (p:num) (f:complex->real) <=>
    nonarchimedean_absolute_value algebraic_numbers f /\
    f(Cx(&p)) = inv(&p)`;;
