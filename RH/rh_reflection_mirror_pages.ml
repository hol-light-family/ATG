(* ========================================================================= *)
(* Two copies (pages) of the plane glued along a finite set S of controls in *)
(* the closed lower half plane (Chapter on reflection by a controlled        *)
(* permutation of the ERH paper), the two inclusions, the common retraction, *)
(* the site tip = (0,1) whose two copies are to be separated maximally, the  *)
(* control assumptions, and the width of a finite site set for a log price   *)
(* of Tensor/tr_schanuel_tensor_price_basic.ml (in bits).                    *)
(*                                                                           *)
(*   rh_reflection_mirror_pages S        the sites of the two pages          *)
(*   rh_reflection_mirror_page1 x        the inclusion of the first page     *)
(*   rh_reflection_mirror_page2 S x      the inclusion of the second page    *)
(*   rh_reflection_mirror_fold_pages z   the common retraction               *)
(*   rh_reflection_mirror_tip            the site tip                        *)
(*   rh_reflection_mirror_controls S     the control assumptions             *)
(*   rh_reflection_mirror_wid k p As     the width of a finite site set      *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The sites of all page pairs are the HOL type real^2+real^2 (a site type *)
(*   cannot depend on S), and the sites of the pages for S are the site set  *)
(*   rh_reflection_mirror_pages S of the INL x and of the INR x with x not   *)
(*   in S. Following the site set convention of                              *)
(*   Tensor/rh_tensor_rate_basic.ml, layouts and objects over the pages are  *)
(*   the layouts and objects over real^2+real^2 with support in this set,    *)
(*   quantifiers over the sites of the pages range over it, and a price over *)
(*   the pages is the restriction of a price over real^2+real^2 (every price *)
(*   on the site set extends, by pulling back along a retraction onto the    *)
(*   site set).                                                              *)
(* - rh_reflection_mirror_page1 has no S argument (the site type does not    *)
(*   depend on S).                                                           *)
(* - Finite sets of points of the plane are sets of real^2;                  *)
(*   rh_reflection_mirror_controls S includes FINITE S as its first conjunct *)
(*   (as for rh_reflection_mirror_mirror_data), and its last conjunct is the *)
(*   existence of two distinct points of S. The coordinates of x are x$1 and *)
(*   x$2; the point tip = (0,1) is vector[&0; &1].                           *)
(* - rh_reflection_mirror_wid: a log price is p:(S)layout#(idx->A)->real     *)
(*   over a ring k:A ring, and the width of a set As of sites (FINITE where  *)
(*   needed) is tr_schanuel_tensor_price_price_width k p As (\i. i).         *)
(* - Helper theorems: membership in the page sites, injectivity of the       *)
(*   inclusions (RH_REFLECTION_MIRROR_PAGES), and the coordinates of tip.    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_tensor_price_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The two pages.                                                            *)
(* ------------------------------------------------------------------------- *)

let rh_reflection_mirror_pages = new_definition
 `rh_reflection_mirror_pages (S:real^2->bool) =
    IMAGE INL (:real^2) UNION IMAGE INR ((:real^2) DIFF S)
    :(real^2+real^2)->bool`;;

let rh_reflection_mirror_page1 = new_definition
 `rh_reflection_mirror_page1 (x:real^2) = (INL x):real^2+real^2`;;

let rh_reflection_mirror_page2 = new_definition
 `rh_reflection_mirror_page2 (S:real^2->bool) (x:real^2) =
    if x IN S then (INL x):real^2+real^2 else INR x`;;

let rh_reflection_mirror_fold_pages = define
 `(!x:real^2. rh_reflection_mirror_fold_pages ((INL x):real^2+real^2) = x) /\
  (!x:real^2. rh_reflection_mirror_fold_pages ((INR x):real^2+real^2) = x)`;;

let RH_REFLECTION_MIRROR_PAGES = prove
 (`!(S:real^2->bool) z x y.
        (z IN rh_reflection_mirror_pages S <=>
         (?x. z = INL x) \/ (?x. ~(x IN S) /\ z = INR x)) /\
        rh_reflection_mirror_page1 x IN rh_reflection_mirror_pages S /\
        rh_reflection_mirror_page2 S x IN rh_reflection_mirror_pages S /\
        (rh_reflection_mirror_page1 x = rh_reflection_mirror_page1 y <=> x = y) /\
        (rh_reflection_mirror_page2 S x = rh_reflection_mirror_page2 S y <=>
         x = y) /\
        (rh_reflection_mirror_page1 x = rh_reflection_mirror_page2 S y <=>
         x = y /\ y IN S)`,
  ASM_SMT_TAC[rh_reflection_mirror_pages; rh_reflection_mirror_page1;
    rh_reflection_mirror_page2; IN_IMAGE]);;

let RH_REFLECTION_MIRROR_PAGE_EQ = prove
 (`!(S:real^2->bool) x.
        x IN S ==> rh_reflection_mirror_page1 x = rh_reflection_mirror_page2 S x`,
  SIMP_TAC[rh_reflection_mirror_page1; rh_reflection_mirror_page2]);;

let RH_REFLECTION_MIRROR_PAGE2_OF_NOT_MEM = prove
 (`!(S:real^2->bool) x.
        ~(x IN S) ==> rh_reflection_mirror_page2 S x = INR x`,
  SIMP_TAC[rh_reflection_mirror_page2]);;

let RH_REFLECTION_MIRROR_FOLD_PAGE1 = prove
 (`!x:real^2.
        rh_reflection_mirror_fold_pages (rh_reflection_mirror_page1 x) = x`,
  REWRITE_TAC[rh_reflection_mirror_page1; rh_reflection_mirror_fold_pages]);;

let RH_REFLECTION_MIRROR_FOLD_PAGE2 = prove
 (`!(S:real^2->bool) x.
        rh_reflection_mirror_fold_pages (rh_reflection_mirror_page2 S x) = x`,
  ASM_SMT_TAC[rh_reflection_mirror_page2; rh_reflection_mirror_fold_pages]);;

(* ------------------------------------------------------------------------- *)
(* The tip and the controls.                                                 *)
(* ------------------------------------------------------------------------- *)

let rh_reflection_mirror_tip = new_definition
 `rh_reflection_mirror_tip = vector[&0; &1]:real^2`;;

let RH_REFLECTION_MIRROR_TIP_ZERO = prove
 (`rh_reflection_mirror_tip$1 = &0`,
  REWRITE_TAC[rh_reflection_mirror_tip; VECTOR_2]);;

let RH_REFLECTION_MIRROR_TIP_ONE = prove
 (`rh_reflection_mirror_tip$2 = &1`,
  REWRITE_TAC[rh_reflection_mirror_tip; VECTOR_2]);;

let RH_REFLECTION_MIRROR_NORM_TIP = prove
 (`norm rh_reflection_mirror_tip = &1`,
  ASM_SMT_TAC[rh_reflection_mirror_tip; vector_norm; DOT_2; VECTOR_2; SQRT_1]);;

let rh_reflection_mirror_controls = new_definition
 `rh_reflection_mirror_controls (S:real^2->bool) <=>
    FINITE S /\
    vec 0 IN S /\
    (!x. x IN S ==> x$2 <= &0) /\
    (?x y. x IN S /\ y IN S /\ ~(x = y))`;;

let RH_REFLECTION_MIRROR_CONTROLS_TIP_NOT_MEM = prove
 (`!S:real^2->bool.
        rh_reflection_mirror_controls S ==> ~(rh_reflection_mirror_tip IN S)`,
  ASM_SMT_TAC[rh_reflection_mirror_controls; RH_REFLECTION_MIRROR_TIP_ONE]);;

(* ------------------------------------------------------------------------- *)
(* Width of a finite set of sites.                                           *)
(* ------------------------------------------------------------------------- *)

let rh_reflection_mirror_wid = new_definition
 `rh_reflection_mirror_wid (k:A ring) (p:(S)layout#(idx->A)->real)
                           (As:S->bool) =
    tr_schanuel_tensor_price_price_width k p As (\i:S. i)`;;
