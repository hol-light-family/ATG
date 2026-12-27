(* ========================================================================= *)
(* Hilbert's tenth problem over Q: the height bound (the definition).        *)
(*                                                                           *)
(* The files of this directory prove that Z is a Diophantine subset of Q,    *)
(* following M. Bhargava and A. Burungale, "A Diophantine definition of Z in *)
(* Q" (arXiv 2611.16130) and "Hilbert's tenth problem over number fields"    *)
(* (arXiv 2612.08971). In the place of the height estimate of the first      *)
(* paper (Proposition 3.1) the proof uses a bound that follows from the abc  *)
(* conjecture, which is a theorem of this library.                           *)
(*                                                                           *)
(* - h10_height_bound C: for coprime integers x, y at which the sextic       *)
(*   form (x^2 - y^2)(x^2 - 9 y^2)(x^2 - 25 y^2) is nonzero, and a nonzero   *)
(*   integer D divisible by every prime not dividing 14 that occurs in the   *)
(*   value of the form to an odd power, max(|x|,|y|) <= C |D|.               *)
(*                                                                           *)
(* Some C has this property: H10_HEIGHT_BOUND of H10/squaring.ml, which is   *)
(* ABC_ODD_CONTACT_SEXTIC_DIVIDES of ABC/abc_app_odd_radical.ml (the abc     *)
(* conjecture, through Langevin's radical bound for binary forms) folded     *)
(* with this definition. This file loads none of that: H10/contact.ml gives  *)
(* the bound the form in which the proof uses it, for an arbitrary C with    *)
(* the property; H10/squaring.ml and H10/integers.ml choose C by             *)
(* H10_HEIGHT_BOUND.                                                         *)
(* ========================================================================= *)

needs "Library/pocklington.ml";;
needs "Library/floor.ml";;

prioritize_num();;
prioritize_real();;

let h10_height_bound = new_definition
 `h10_height_bound (C:real) <=>
        &0 < C /\
        !(x:int) (y:int) (m:num) (D:int).
           coprime(x,y) /\
           &m = abs((real_of_int x pow 2 - real_of_int y pow 2) *
                    (real_of_int x pow 2 - &9 * real_of_int y pow 2) *
                    (real_of_int x pow 2 - &25 * real_of_int y pow 2)) /\
           ~(m = 0) /\ ~(D = &0) /\
           (!p. prime p /\ ~(p divides 14) /\ ODD(index p m)
                ==> (&p:int) divides D)
           ==> max (real_of_int(abs x)) (real_of_int(abs y))
               <= C * real_of_int(abs D)`;;
