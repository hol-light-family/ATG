(* ========================================================================= *)
(* The price input to sections 11-12 of the abc paper (section 9). Two       *)
(* properties of one cold price: the menu bound (the price with placewise    *)
(* choice: a tensor whose entries are bounded at every place and which, at   *)
(* each place v, is close to a tensor Y of price at most p, costs at most p  *)
(* plus a toll), and the price input for a number field (a cold price with   *)
(* the menu bound and the product formula at the identity).                  *)
(*                                                                           *)
(*   abc_height_price_menu k H        the menu bound for H                   *)
(*   abc_height_price_has_price k     the price input at the field k         *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_product_formula.ml and           *)
(* Tensor/tr_arith_place_defs.ml).                                           *)
(* - The number field is a ring k:A ring; a cold price is the value          *)
(*   function H:(real^2)layout->(idx->A)->real option (rh_cold_price k H is  *)
(*   a separate hypothesis where abc_height_price_menu is used, as for       *)
(*   rh_price_height_arch_only).                                             *)
(* - abc_height_price_menu: the layout is L:(real^2)layout (its format is    *)
(*   tr_tensor_layout_fmt L); the tensor T is TT:idx->A with values in       *)
(*   ring_carrier k on the format (a hypothesis), and so are the tensors Y   *)
(*   (a conjunct inside the existential). The set s is finite and not        *)
(*   empty, FINITE s /\ ~(s = {}), with tr_tensor_layout_supp L SUBSET s.    *)
(*   The logarithm of the size of the format is                              *)
(*   lib_rlog(&(CARD(tr_tensor_layout_fmt L))) (0 at 0: the format may be    *)
(*   empty). The rates are a:(A->real)+(A->bool)->real, with                 *)
(*   tr_arith_gauge_light k a and the mean tr_arith_gauge_mean k a; the      *)
(*   places are the v IN tr_arith_place k, with the absolute value           *)
(*   tr_arith_place_abv k v; T - Y is ring_sub k pointwise. HOL parses a     *)
(*   division before a product: the mean bound --zeta * h / &2 is            *)
(*   --zeta * (h / &2), and likewise the toll; the values are those with     *)
(*   the product first.                                                      *)
(* - abc_height_price_has_price k is the property at one field k:A ring (a   *)
(*   cold price H on k with abc_height_price_menu k H and the product        *)
(*   formula at the identity, rh_cold_price_product_formula_at k H k         *)
(*   (\x. x)). That every number field has it is the polymorphic theorem     *)
(*   ABC_HEIGHT_PRICE_EXISTS_PRICE (ABC/abc_height_price_close.ml):          *)
(*   !k:A ring. number_field k ==> abc_height_price_has_price k, for every   *)
(*   type A.                                                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_real_log.ml";;
needs "Tensor/rh_price_product_formula.ml";;
needs "Tensor/tr_arith_gauge_defs.ml";;
needs "Tensor/tr_arith_place_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The menu bound (a variant of the menu bound of the paper).                *)
(* ------------------------------------------------------------------------- *)

let abc_height_price_menu = new_definition
 `abc_height_price_menu (k:A ring)
      (H:plane_price) <=>
    !s L TT zeta h p a.
      FINITE s /\ ~(s = {}) /\ tr_tensor_layout_supp L SUBSET s /\
      (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
      &0 < zeta /\ zeta <= &1 /\ &16 <= zeta * h /\
      lib_rlog(&(CARD(tr_tensor_layout_fmt L))) <= zeta * h / &8 /\
      tr_arith_gauge_light k a /\
      tr_arith_gauge_mean k a <= --zeta * h / &2 /\
      (!v x. v IN tr_arith_place k /\ x IN tr_tensor_layout_fmt L
             ==> tr_arith_place_abv k v (TT x) <=
                 exp(tr_arith_gauge_arch v (&10 * h))) /\
      (!v. v IN tr_arith_place k
           ==> ?Y. (!x. x IN tr_tensor_layout_fmt L
                        ==> Y x IN ring_carrier k) /\
                   rh_bot_le (H L Y) (SOME p) /\
                   (!x. x IN tr_tensor_layout_fmt L
                        ==> tr_arith_place_abv k v (ring_sub k (TT x) (Y x))
                            <= exp(a v)))
      ==> rh_bot_le (H L TT)
                    (SOME(p + (tr_tensor_flat_width s + &1) * &300 / zeta))`;;

(* ------------------------------------------------------------------------- *)
(* The price input at one number field.                                      *)
(* ------------------------------------------------------------------------- *)

let abc_height_price_has_price = new_definition
 `abc_height_price_has_price (k:A ring) <=>
    ?H:plane_price.
      rh_cold_price k H /\ abc_height_price_menu k H /\
      rh_cold_price_product_formula_at k H k (\x. x)`;;
