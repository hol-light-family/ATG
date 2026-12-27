(* ========================================================================= *)
(* The twist price laws (interface between the algebra of the twist, The     *)
(* price of a permutation in the ERH paper, and the geometric unfolding).    *)
(* For a log price p on the plane, a twist price t on the two pages          *)
(* vanishes at 0 and 1, is monotone under restriction, subadditive, and a    *)
(* nonzero one-page factor adds its p price (the core laws); the wire        *)
(* between the two copies of the tip costs twice its bits (the wire law).    *)
(* The diagonal sites and the mirror tensor (copies of a word at a, of its   *)
(* permutation at b, and of the permutation itself at S). The twist          *)
(* statement (existence of a twist price with the laws and the limit         *)
(* formula on diagonals) is the statement of the theorem                     *)
(* RH_REFLECTION_MIRROR_TWIST_STATEMENT of                                   *)
(* RH/rh_reflection_mirror_twist_main.ml; no constant names it.              *)
(*                                                                           *)
(*   rh_reflection_mirror_twist_core_laws k p S t   the core laws            *)
(*   rh_reflection_mirror_twist_laws k p S t        the core laws and the    *)
(*                                                  wire law                 *)
(*   rh_reflection_mirror_twist_double a b S        the diagonal sites       *)
(*   rh_reflection_mirror_twist_mirror_raw k As a b S D n                    *)
(*                                                  the mirror tensor        *)
(*   rh_reflection_mirror_twist_opt_elim b a        b at NONE, a j at SOME j *)
(*                                                                           *)
(* Encoding (RH/rh_reflection_mirror_pages.ml,                               *)
(* Tensor/rh_tensor_rate_basic.ml,                                           *)
(* Tensor/tr_schanuel_tensor_price_tensor.ml).                               *)
(* - Coefficients are a ring k:A ring (field k where used). The price p is   *)
(*   a log price on the sites real^2 (its validity is a hypothesis where     *)
(*   used, not part of the laws). The twist price is                         *)
(*   t:(real^2+real^2)layout#(idx->A)->real, and the laws quantify over      *)
(*   the objects with support in the page sites,                             *)
(*   rh_tensor_rate_objs k (rh_reflection_mirror_pages S) (the site set      *)
(*   convention of Tensor/rh_tensor_rate_basic.ml); an object y on the plane *)
(*   is y IN tr_schanuel_tensor_price_obj k. Zero, one, product, map and     *)
(*   restriction of objects are tr_schanuel_tensor_price_obj_zero,           *)
(*   _obj_one, _obj_mul, _obj_map, _obj_res. The first page is               *)
(*   rh_reflection_mirror_page1.                                             *)
(* - The wire law quantifies over the alphabets: finite nonempty sets D of   *)
(*   idx; the raw wire, the raw label and the bits are                       *)
(*   tr_schanuel_tensor_price_raw_edge, tr_schanuel_tensor_price_raw_label   *)
(*   and tr_tensor_bits.                                                     *)
(* - The diagonal sites and the mirror tensor: the index set is a finite     *)
(*   set As:B->bool of any type B with a:B->real^2; with one more index it   *)
(*   is the set NONE INSERT IMAGE SOME As of (B)option. The words of         *)
(*   length n over D are the format ixpow D n; the labels of the stamp,      *)
(*   the permutations of the n lanes, are the format                         *)
(*   rh_reflection_mirror_perms n of RH/rh_reflection_mirror_spec.ml         *)
(*   (this file loads it for these codes), decoded by                        *)
(*   rh_reflection_mirror_perm_of; the condition that the word at NONE,      *)
(*   permuted, is the word at SOME i is the equality of the letters at all   *)
(*   lanes j < n. The stamp is rh_tensor_rate_stamp k L J t S (\s. s).       *)
(* - The twist statement RH_REFLECTION_MIRROR_TWIST_STATEMENT is             *)
(*   polymorphic in A (the field type, rings k:A ring with field k and       *)
(*   FINITE (ring_carrier k)) and B (the type of the index sets As). That    *)
(*   the distance of p is the Euclidean one is                               *)
(*   tr_schanuel_tensor_price_price_d k p x y = dist(x,y); the limit is      *)
(*   ---> sequentially (real sequences); the bits of the permutations are    *)
(*   tr_tensor_bits (rh_reflection_mirror_perms n) (FACT n elements); the    *)
(*   width of S is rh_reflection_mirror_wid k p S.                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_mirror_pages.ml";;
needs "Tensor/rh_tensor_rate_basic.ml";;
needs "RH/rh_reflection_mirror_spec.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The twist price laws.                                                     *)
(* ------------------------------------------------------------------------- *)

let rh_reflection_mirror_twist_core_laws = new_definition
 `rh_reflection_mirror_twist_core_laws (k:A ring)
      (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
      (t:(real^2+real^2)layout#(idx->A)->real) <=>
    t (tr_schanuel_tensor_price_obj_zero k) = &0 /\
    t (tr_schanuel_tensor_price_obj_one k) = &0 /\
    (!x y. x IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S) /\
           y IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S) /\
           tr_schanuel_tensor_price_obj_res k x y
           ==> t y <= t x) /\
    (!x y. x IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S) /\
           y IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S)
           ==> t (tr_schanuel_tensor_price_obj_mul k x y) <= t x + t y) /\
    (!x y. x IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S) /\
           y IN tr_schanuel_tensor_price_obj k /\
           ~(x = tr_schanuel_tensor_price_obj_zero k) /\
           ~(y = tr_schanuel_tensor_price_obj_zero k)
           ==> t (tr_schanuel_tensor_price_obj_mul k x
                    (tr_schanuel_tensor_price_obj_map k
                       rh_reflection_mirror_page1 y)) = t x + p y) /\
    (!x y. x IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S) /\
           y IN tr_schanuel_tensor_price_obj k /\
           ~(x = tr_schanuel_tensor_price_obj_zero k) /\
           ~(y = tr_schanuel_tensor_price_obj_zero k)
           ==> t (tr_schanuel_tensor_price_obj_mul k x
                    (tr_schanuel_tensor_price_obj_map k
                       (rh_reflection_mirror_page2 S) y)) = t x + p y)`;;

let rh_reflection_mirror_twist_laws = new_definition
 `rh_reflection_mirror_twist_laws (k:A ring)
      (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
      (t:(real^2+real^2)layout#(idx->A)->real) <=>
    rh_reflection_mirror_twist_core_laws k p S t /\
    (!D:idx->bool.
        FINITE D /\ ~(D = {})
        ==> t (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_edge k
                    (rh_reflection_mirror_page1 rh_reflection_mirror_tip)
                    (rh_reflection_mirror_page2 S rh_reflection_mirror_tip)
                    D)) =
            &2 * tr_tensor_bits D)`;;

(* ------------------------------------------------------------------------- *)
(* Diagonal sites and the mirror tensor.                                     *)
(* ------------------------------------------------------------------------- *)

let rh_reflection_mirror_twist_opt_elim = define
 `(!(b:C) (a:B->C). rh_reflection_mirror_twist_opt_elim b a NONE = b) /\
  (!(b:C) (a:B->C) j. rh_reflection_mirror_twist_opt_elim b a (SOME j) = a j)`;;

let rh_reflection_mirror_twist_double = new_definition
 `rh_reflection_mirror_twist_double (a:B->real^2) (b:real^2)
                                    (S:real^2->bool) =
    rh_reflection_mirror_twist_opt_elim (rh_reflection_mirror_page2 S b)
      (\j. rh_reflection_mirror_page1 (a j))`;;

let rh_reflection_mirror_twist_mirror_raw = new_definition
 `rh_reflection_mirror_twist_mirror_raw (k:A ring) (As:B->bool)
      (a:B->real^2) (b:real^2) (S:real^2->bool) (D:idx->bool) (n:num) =
    rh_tensor_rate_stamp k
      (tr_tensor_layout_shared (NONE INSERT IMAGE SOME As)
         (rh_reflection_mirror_twist_opt_elim b a) (ixpow D n))
      (rh_reflection_mirror_perms n)
      (\c x. if !i j. i IN As /\ j < n
                      ==> ixapp {m:num | m < n}
                            (ixapp (NONE INSERT IMAGE SOME As) x NONE)
                            (rh_reflection_mirror_perm_of n c j) =
                          ixapp {m:num | m < n}
                            (ixapp (NONE INSERT IMAGE SOME As) x (SOME i)) j
             then ring_1 k else ring_0 k)
      S (\s:real^2. s)`;;
