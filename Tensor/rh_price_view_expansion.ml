(* ========================================================================= *)
(* The layout completion of a view. The coefficients on a view V are pushed  *)
(* to the product of the local observations: a label x is encoded by its     *)
(* local classes at the sites, the layout of V relates two tuples at a site  *)
(* iff they agree there, and the tensor of the coefficients TT sums TT over  *)
(* the fibers of the encoding. Restrictions between views are those of their *)
(* layouts and tensors.                                                      *)
(*                                                                           *)
(*   rh_view_push k X f TT y   TT pushed along f, on the domain X            *)
(*   rh_view_coord V s x       the class of x at s                           *)
(*   rh_view_space V           the observation space, a set of idx codes     *)
(*   rh_view_encode V x        the encoding of x                             *)
(*   rh_view_layout V          the layout of V                               *)
(*   rh_view_expand k V TT     the tensor of TT                              *)
(*   rh_view_i_res k R V TT W U, rh_view_res k V TT W U                      *)
(*                             restrictions between views                    *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_view_defs.ml).                   *)
(* - The classes of the relation rh_view_rel V s are represented by          *)
(*   canonical representatives:                                              *)
(*   rh_view_coord V s x = @y. rh_view_rel V s x y                           *)
(*   (as tr_tensor_layout_coord of Tensor/tr_tensor_layout_basic.ml for      *)
(*   layouts); RH_VIEW_COORD_EQ_IFF: two labels of the carrier have the same *)
(*   representative iff they are related. These need no finiteness and also  *)
(*   serve for views on infinite data.                                       *)
(* - The observation space, the product over the sites of the sets of        *)
(*   classes, is coded over the finite support of V (off the support every   *)
(*   class is the whole carrier): rh_view_space V is ixpi (rh_view_supp V)   *)
(*   of the sets of representatives at the sites, and the empty set if the   *)
(*   carrier is empty (the product over all sites is then empty).            *)
(*   rh_view_encode V x = ixfun (rh_view_supp V) (\s. rh_view_coord V s x).  *)
(* - rh_view_layout V is built with tr_tensor_layout_mk on rh_view_space V   *)
(*   with the relation of agreement at the site. A layout has a finite       *)
(*   format, so its lemmas (RH_VIEW_LAYOUT, RH_VIEW_REL_LAYOUT_ENCODE)       *)
(*   assume FINITE (rh_view_carrier V).                                      *)
(* - rh_view_push takes an explicit domain X:B->bool and a ring k:A ring:    *)
(*   the ring sum over the fiber, the x IN X with f x = y (zero if the       *)
(*   support is infinite). rh_view_expand k V TT pushes TT along             *)
(*   rh_view_encode V on the carrier of V.                                   *)
(* - rh_view_i_res uses tr_tensor_layout_i_res (Tensor/rh_price_i_res.ml);   *)
(*   rh_view_res is the case of the whole ring.                              *)
(* Arithmetic priority: num (no arithmetic).                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 15 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "Tensor/rh_price_i_res.ml";;
needs "Tensor/rh_price_view_defs.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Pushing coefficients along a map.                                         *)
(* ------------------------------------------------------------------------- *)

let rh_view_push = new_definition
 `rh_view_push (k:A ring) (X:B->bool) (f:B->C) (TT:B->A) (y:C) =
    ring_sum k {x | x IN X /\ f x = y} TT`;;

(* ------------------------------------------------------------------------- *)
(* Local classes, the observation space, encoding and the layout.            *)
(* ------------------------------------------------------------------------- *)

let rh_view_coord = new_definition
 `rh_view_coord (V:(S)view) (s:S) (x:idx) = @y. rh_view_rel V s x y`;;

let RH_VIEW_COORD = prove
 (`!(V:(S)view) s x.
        x IN rh_view_carrier V
        ==> rh_view_coord V s x IN rh_view_carrier V /\
            rh_view_rel V s x (rh_view_coord V s x)`,
  ASM_SMT_TAC[rh_view_coord; RH_VIEW_REFL; RH_VIEW_REL_IN]);;

let RH_VIEW_COORD_EQ_IFF = prove
 (`!(V:(S)view) s x y.
        x IN rh_view_carrier V /\ y IN rh_view_carrier V
        ==> (rh_view_coord V s x = rh_view_coord V s y <=>
             rh_view_rel V s x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_COORD; RH_VIEW_SYMM; RH_VIEW_TRANS];
    DISCH_TAC THEN REWRITE_TAC[rh_view_coord] THEN ASM_SMT_TAC[FUN_EQ_THM;
      RH_VIEW_SYMM; RH_VIEW_TRANS]]);;

let rh_view_space = new_definition
 `rh_view_space (V:(S)view) =
    if rh_view_carrier V = {} then {}
    else ixpi (rh_view_supp V)
              (\s. IMAGE (rh_view_coord V s) (rh_view_carrier V))`;;

let rh_view_encode = new_definition
 `rh_view_encode (V:(S)view) (x:idx) =
    ixfun (rh_view_supp V) (\s. rh_view_coord V s x)`;;

let rh_view_layout = new_definition
 `rh_view_layout (V:(S)view) =
    tr_tensor_layout_mk (rh_view_space V)
      (\s x y. s IN rh_view_supp V
               ==> ixapp (rh_view_supp V) x s = ixapp (rh_view_supp V) y s)`;;

let RH_VIEW_ENCODE_IN_SPACE = prove
 (`!(V:(S)view) x.
        x IN rh_view_carrier V ==> rh_view_encode V x IN rh_view_space V`,
  ASM_SMT_TAC[rh_view_space; rh_view_encode; TR_BASIC_IXFUN_IN_IXPI;
    RH_VIEW_FINITE_SUPP; FUN_IN_IMAGE]);;

let RH_VIEW_ENCODE_APP = prove
 (`!(V:(S)view) s x.
        s IN rh_view_supp V
        ==> ixapp (rh_view_supp V) (rh_view_encode V x) s = rh_view_coord V s x`,
  SIMP_TAC[rh_view_encode; TR_BASIC_IXAPP_IXFUN; RH_VIEW_FINITE_SUPP]);;

let RH_VIEW_LAYOUT = prove
 (`!V:(S)view.
        FINITE (rh_view_carrier V)
        ==> tr_tensor_layout_fmt (rh_view_layout V) = rh_view_space V /\
            (!s x y. tr_tensor_layout_rel (rh_view_layout V) s x y <=>
                     x IN rh_view_space V /\ y IN rh_view_space V /\
                     (s IN rh_view_supp V
                      ==> ixapp (rh_view_supp V) x s =
                          ixapp (rh_view_supp V) y s))`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[rh_view_layout] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_MK THEN
  REWRITE_TAC[rh_view_space] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[NOT_IN_EMPTY; FINITE_EMPTY; TR_BASIC_FINITE_IXPI;
    RH_VIEW_FINITE_SUPP; FINITE_IMAGE] THEN
  CONJ_TAC THENL [SMT_TAC[TR_BASIC_IXPI_EXT; RH_VIEW_FINITE_SUPP]; ALL_TAC] THEN
  X_GEN_TAC `f:S->idx` THEN DISCH_TAC THEN
  EXISTS_TAC `ixfun (rh_view_supp (V:(S)view))
                (\s. ixapp (rh_view_supp V) ((f:S->idx) s) s)` THEN
  ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN; RH_VIEW_FINITE_SUPP;
    TR_BASIC_IXAPP_IN_IXPI]);;

let RH_VIEW_REL_LAYOUT_ENCODE = prove
 (`!(V:(S)view) s x y.
        FINITE (rh_view_carrier V) /\
        x IN rh_view_carrier V /\ y IN rh_view_carrier V
        ==> (tr_tensor_layout_rel (rh_view_layout V) s
               (rh_view_encode V x) (rh_view_encode V y) <=>
             rh_view_rel V s x y)`,
  ASM_SMT_TAC[RH_VIEW_LAYOUT; RH_VIEW_ENCODE_IN_SPACE; RH_VIEW_ENCODE_APP;
    RH_VIEW_COORD_EQ_IFF; RH_VIEW_REL_OF_NOT_MEM]);;

(* ------------------------------------------------------------------------- *)
(* The tensor of a view and restrictions between views.                      *)
(* ------------------------------------------------------------------------- *)

let rh_view_expand = new_definition
 `rh_view_expand (k:A ring) (V:(S)view) (TT:idx->A) =
    rh_view_push k (rh_view_carrier V) (rh_view_encode V) TT`;;

let rh_view_i_res = new_definition
 `rh_view_i_res (k:A ring) (R:A->bool) (V:(S)view) (TT:idx->A)
                (W:(S)view) (U:idx->A) <=>
    tr_tensor_layout_i_res k R (rh_view_layout V) (rh_view_expand k V TT)
      (rh_view_layout W) (rh_view_expand k W U)`;;

let rh_view_res = new_definition
 `rh_view_res (k:A ring) (V:(S)view) (TT:idx->A) (W:(S)view) (U:idx->A) <=>
    rh_view_i_res k (ring_carrier k) V TT W U`;;
