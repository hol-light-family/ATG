(* ========================================================================= *)
(* Explicit wiring: a restriction with a specified pure kernel, sites linked *)
(* to a family of sites by a graph of edges, and the vertex condition        *)
(* equating the labels incident to a site. The explicit kernels of wiring    *)
(* (of the tree restriction from wires to a shared label, and of moving an   *)
(* index along a wire) are proved to couple in                               *)
(* RH/rh_tensor_rate_restriction.ml (RH_TENSOR_RATE_RESTRICTION_TREE,        *)
(* RH_TENSOR_RATE_RESTRICTION_CONTRACT).                                     *)
(*                                                                           *)
(*   rh_tensor_rate_wiring_couples k x y kk   y is the restriction of x with *)
(*                                          the pure kernel kk               *)
(*   rh_tensor_rate_wiring_linked Is f J a b s   the site s is linked to the *)
(*                                          sites f i by the edges a j, b j  *)
(*   rh_tensor_rate_wiring_vertex Is f J a b X d p s   the vertex condition  *)
(*                                          for the code p at the site s     *)
(*                                                                           *)
(* Encoding (RH/rh_tensor_rate_placement.ml).                                *)
(* - The raw tensors x, y are pairs (layout,values); a kernel from the       *)
(*   format of x to the format of y is kk:idx->A on the product format, read *)
(*   at the codes ixpair i o; the sum over the format of x is ring_sum       *)
(*   (formats are finite).                                                   *)
(* - rh_tensor_rate_wiring_linked and rh_tensor_rate_wiring_vertex take      *)
(*   index sets of any types (Is for f, J for a, b); p is a code in          *)
(*   ixprod (ixpi J (\j. ixprod X X)) (ixpi Is (\i. X)): the label that it   *)
(*   gives to i IN Is is ixapp Is (ixsnd p) i, the labels that it gives to   *)
(*   the ends a j, b j of j IN J are ixfst and ixsnd of                      *)
(*   ixapp J (ixfst p) j. Labels are elements of the format X: d IN X, and   *)
(*   x IN X in rh_tensor_rate_wiring_vertex.                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 6 theorems of this file are kept.    *)

type_invention_error := false;;
needs "RH/rh_tensor_rate_placement.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_tensor_rate_wiring_couples = new_definition
 `rh_tensor_rate_wiring_couples (k:A ring) (x:(S)layout#(idx->A)) (y:(S)layout#(idx->A))
                                (kk:idx->A) <=>
    tr_tensor_layout_pure k (tr_tensor_layout_prod (FST x) (FST y)) kk /\
    !o'. o' IN tr_tensor_layout_fmt (FST y)
         ==> SND y o' = ring_sum k (tr_tensor_layout_fmt (FST x))
                          (\i. ring_mul k (SND x i) (kk (ixpair i o')))`;;

let rh_tensor_rate_wiring_linked = new_definition
 `rh_tensor_rate_wiring_linked (Is:B->bool) (f:B->S) (J:C->bool) (a:C->S) (b:C->S) (s:S) <=>
    !c. (!i. i IN Is ==> f i IN c) /\ (!j. j IN J ==> (a j IN c <=> b j IN c))
        ==> s IN c`;;

let rh_tensor_rate_wiring_vertex = new_definition
 `rh_tensor_rate_wiring_vertex (Is:B->bool) (f:B->S) (J:C->bool) (a:C->S) (b:C->S)
                               (X:idx->bool) (d:idx) (p:idx) (s:S) <=>
    ?x. x IN X /\
        (~rh_tensor_rate_wiring_linked Is f J a b s ==> x = d) /\
        (!i. i IN Is /\ f i = s ==> ixapp Is (ixsnd p) i = x) /\
        (!j. j IN J /\ a j = s ==> ixfst (ixapp J (ixfst p) j) = x) /\
        (!j. j IN J /\ b j = s ==> ixsnd (ixapp J (ixfst p) j) = x)`;;
