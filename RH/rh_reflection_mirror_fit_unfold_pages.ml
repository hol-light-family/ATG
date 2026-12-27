(* ========================================================================= *)
(* The statement of the second application of the fitting argument (the      *)
(* unfolding of the ERH paper): given the twist price laws, the two pages    *)
(* unfold, over fields that are not number fields. A price on the two-page   *)
(* sites induces the given plane price on each page, puts the two tips at    *)
(* distance 2, and is at most the twist price on a chosen nonzero object.    *)
(*                                                                           *)
(* No proposition names this statement: it is the statement of the theorem   *)
(* RH_REFLECTION_MIRROR_UNFOLD_PAGES of                                      *)
(* RH/rh_reflection_mirror_fit_unfold_proof.ml, and this file binds no       *)
(* name. It loads RH/rh_reflection_mirror_twist_spec.ml for the files that   *)
(* load it, and holds the notes on the encoding of that statement.           *)
(*                                                                           *)
(* Encoding (RH/rh_reflection_mirror_twist_spec.ml): the statement is        *)
(* polymorphic in A and quantifies over rings k:A ring with field k and not  *)
(* number_field k. The prices p and q are log prices                         *)
(* (tr_schanuel_tensor_price_is_price) on real^2 and on real^2+real^2 (the   *)
(* page sites of RH/rh_reflection_mirror_pages.ml; a price on the page       *)
(* sites extends to the whole sum type); that the distance of p is the       *)
(* Euclidean one is tr_schanuel_tensor_price_price_d k p a b = dist(a,b);    *)
(* that q induces p on a page is equality of the extensional prices          *)
(* (tr_schanuel_tensor_price_price_pull k q rh_reflection_mirror_page1 = p,  *)
(* and the same for rh_reflection_mirror_page2 S); the chosen object u is an *)
(* object with support in the page sites, not                                *)
(* tr_schanuel_tensor_price_obj_zero k.                                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_mirror_twist_spec.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
