(* ========================================================================= *)
(* The Schwartz-Bruhat condition on a complex function on a topological      *)
(* space, in the form used for non-archimedean local fields.                 *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 9 theorems of this file is kept.     *)

needs "FLT/haarmeasure.ml";;
needs "FLT/adeles_topology.ml";;

(* schwartz_bruhat, the NON-ARCHIMEDEAN LOCAL form: locally constant         *)
(* (every preimage open) with compact closure of the support; an adelic      *)
(* Schwartz-Bruhat notion gets its own name later.                           *)

let schwartz_bruhat = new_definition
 `schwartz_bruhat (top:A topology) (f:A->complex) <=>
    (!s. open_in top {x | x IN topspace top /\ f x IN s}) /\
    compact_in top
     (top closure_of {x | x IN topspace top /\ ~(f x = Cx(&0))})`;;
