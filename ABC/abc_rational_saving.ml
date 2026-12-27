(* ========================================================================= *)
(* Arithmetic input on a triple of integer probe matrices:                   *)
(* abc_rational_saving rowset colset s M says that the three matrices have   *)
(* positive, pairwise coprime common integer divisors whose product exceeds  *)
(* the archimedean size of the first matrix by a factor exp s;               *)
(* abc_rational_good_probe adds a crude size bound exp(3 height) on all      *)
(* entries and row support disjointness of the first probe from the other    *)
(* two.                                                                      *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The rows and columns are carrier sets rowset:R->bool and                *)
(*   colset:C->bool (type variables R, C), given first; the conditions are   *)
(*   stated for r IN rowset, c IN colset. The triple of matrices is          *)
(*   M:num->R->C->int (values for i < 3 on the carriers matter), and the     *)
(*   divisors are d:num->num (values for i < 3).                             *)
(* - Pairwise coprime is: for i, j < 3 with i <> j, coprime(d i,d j). The    *)
(*   sum of the logarithms is the sum over the i < 3; the logarithms are of  *)
(*   positive numbers (0 < d i), so plain log.                               *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let abc_rational_saving = new_definition
 `abc_rational_saving (rowset:R->bool) (colset:C->bool) (s:real)
                      (M:num->R->C->int) <=>
    ?d:num->num.
      (!i. i < 3 ==> 0 < d i) /\
      (!i j. i < 3 /\ j < 3 /\ ~(i = j) ==> coprime(d i,d j)) /\
      (!i r c. i < 3 /\ r IN rowset /\ c IN colset
               ==> (&(d i):int) divides M i r c) /\
      (!r c. r IN rowset /\ c IN colset
             ==> abs(real_of_int(M 0 r c)) <=
                 exp(sum {i | i < 3} (\i. log(&(d i))) - s))`;;

let abc_rational_good_probe = new_definition
 `abc_rational_good_probe (rowset:R->bool) (colset:C->bool) (saving:real)
                          (height:real) (M:num->R->C->int) <=>
    (!i r c. i < 3 /\ r IN rowset /\ c IN colset
             ==> abs(real_of_int(M i r c)) <= exp(&3 * height)) /\
    abc_rational_saving rowset colset saving M /\
    (!i r c c'. i < 3 /\ ~(i = 0) /\ r IN rowset /\ c IN colset /\ c' IN colset
                ==> M 0 r c * M i r c' = &0)`;;
