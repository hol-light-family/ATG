(* ========================================================================= *)
(* Log prices of complex tensors at finitely many sites (monotone under      *)
(* restriction, additive on products and powers, the distance times bits on  *)
(* binary wires, and almost subadditive on sums). The statement that their   *)
(* wire distances satisfy the wire laws is the theorem                       *)
(* TR_TENSOR_WIRE_GEOMETRY_PRICE_GEOMETRY_ASSEMBLY_STEP of                   *)
(* Tensor/tr_tensor_wire_geometry_crossing.ml; no proposition names it.      *)
(*                                                                           *)
(*   tr_tensor_wire_geometry_log_price A val d pen                           *)
(*                      a log price on the site set A: the values val, the   *)
(*                      distance d and the penalty pen                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A log price is the bare data val:(S)layout->(idx->complex)->real        *)
(*   (formats are sets of idx, conventions of Tensor/tr_tensor_layout.ml),   *)
(*   the distance d:S->S->real (curried as in                                *)
(*   Tensor/tr_tensor_wire_geometry_defs.ml) and pen:real, with the          *)
(*   predicate.                                                              *)
(* - That a tensor T is not zero is written as: it is not zero at some       *)
(*   point of the format; sums of tensors are pointwise.                     *)
(* - The first condition of the predicate: val L T depends only on the       *)
(*   values of T on the format of L (a tensor is a function on all of idx).  *)
(* - Sites: the site type S is arbitrary and the predicate has an explicit   *)
(*   site set A: every condition is stated for layouts with support in A     *)
(*   (and wires between sites of A). So a finite set A of a larger type      *)
(*   (finitely many points of the plane, say) carries log prices without     *)
(*   passing to a new type.                                                  *)
(* - TR_TENSOR_WIRE_GEOMETRY_PRICE_GEOMETRY_ASSEMBLY_STEP is polymorphic in  *)
(*   S and quantifies over the finite nonempty site sets A of S and the log  *)
(*   prices on them; the wire laws of the distance are                       *)
(*   tr_tensor_wire_geometry_wire_laws A d.                                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_tensor_wire_geometry_defs.ml";;
needs "Tensor/tr_tensor_price.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let tr_tensor_wire_geometry_log_price = new_definition
 `tr_tensor_wire_geometry_log_price (A:S->bool)
    (val:(S)layout->(idx->complex)->real) (d:S->S->real) (pen:real) <=>
    (!L TT U. tr_tensor_layout_supp L SUBSET A /\
              (!x. x IN tr_tensor_layout_fmt L ==> TT x = U x)
              ==> val L TT = val L U) /\
    &0 <= pen /\
    (!L TT M U.
        tr_tensor_layout_supp L SUBSET A /\ tr_tensor_layout_supp M SUBSET A /\
        (?y. y IN tr_tensor_layout_fmt M /\ ~(U y = Cx(&0))) /\
        tr_tensor_layout_res complex_ring L TT M U
        ==> val M U <= val L TT) /\
    (!L M TT U.
        tr_tensor_layout_supp L SUBSET A /\ tr_tensor_layout_supp M SUBSET A /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = Cx(&0))) /\
        (?y. y IN tr_tensor_layout_fmt M /\ ~(U y = Cx(&0)))
        ==> val (tr_tensor_layout_prod L M) (tr_tensor_tmul complex_ring TT U) =
            val L TT + val M U) /\
    (!L TT n.
        tr_tensor_layout_supp L SUBSET A /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = Cx(&0)))
        ==> val (tr_tensor_layout_pow L n) (tr_tensor_tpow complex_ring TT n) =
            &n * val L TT) /\
    (!s t X.
        s IN A /\ t IN A /\ FINITE X /\ ~(X = {})
        ==> val (tr_tensor_layout_wire s t X) (tr_tensor_wire complex_ring) =
            d s t * tr_tensor_bits X) /\
    (!L TT U.
        tr_tensor_layout_supp L SUBSET A /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = Cx(&0))) /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(U x = Cx(&0))) /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x + U x = Cx(&0)))
        ==> val L (\x. TT x + U x) <= max (val L TT) (val L U) + pen)`;;
