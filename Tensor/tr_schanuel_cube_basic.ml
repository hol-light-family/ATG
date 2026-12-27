(* ========================================================================= *)
(* The data of cube amplification. An outline of a planar price H (boundary  *)
(* sites placed in the plane at unit scale somewhere, a neighbourhood of the *)
(* pulled-back price on them, a reference expense beta and a size budget C), *)
(* a device (tiles placed on hidden sites, a 0/1 scaffold tensor on the      *)
(* boundary and hidden sites), the behaviour contracts of a good device      *)
(* (sparse scaffold, lower price bound on all extensions, matching upper     *)
(* bound on some extension of every boundary price near the reference, rough *)
(* bound away from it) and square-style amplification of a planar price.     *)
(* The amplification statement (for every number field with an embedding     *)
(* into C, a planar price with Euclidean wire distance and square            *)
(* amplification, matching a tight conic profile) is no proposition here:    *)
(* it is the statement of TR_SCHANUEL_CUBE_OF_ESTIMATES                      *)
(* (Tensor/rh_price_tensor_height.ml).                                       *)
(*                                                                           *)
(*   tr_schanuel_cube_sum_map f g             f on INL, g on INR             *)
(*   tr_schanuel_cube_outline k H Bs b U beta an outline of H                *)
(*   tr_schanuel_cube_device k s0 Bs N J Tl Xs tile sc                       *)
(*                                            a device                       *)
(*   tr_schanuel_cube_device_place (:B) k tile i x  x placed by the tile i   *)
(*   tr_schanuel_cube_good k H Bs U beta C s TT Ls N J Tl tile sc            *)
(*                                            the device is good             *)
(*   tr_schanuel_cube_square (:S) (:B) (:E) (:X) k H  square amplification   *)
(*                                                                           *)
(* Encoding (objects, prices and site sets as in                             *)
(* Tensor/tr_schanuel_tensor_price_basic.ml).                                *)
(* - The field is k:A ring; the objects are the x IN                         *)
(*   tr_schanuel_tensor_price_obj k, the prices the p with                   *)
(*   tr_schanuel_tensor_price_is_price k p, raw tensors the pairs (L,t).     *)
(*   The pullback of a price p along a site map f is                         *)
(*   tr_schanuel_tensor_price_price_pull k p f, its wire distance is         *)
(*   tr_schanuel_tensor_price_price_d, its width along g (g on a finite      *)
(*   set Is) is tr_schanuel_tensor_price_price_width k p Is g, its           *)
(*   exponential form is tr_schanuel_tensor_price_price_rho; the map of      *)
(*   objects along a site map is tr_schanuel_tensor_price_obj_map and the    *)
(*   object of a raw tensor is tr_schanuel_tensor_price_raw_obj.             *)
(* - The finite sets of sites are finite site sets of HOL types: the         *)
(*   boundary is a finite nonempty set Bs:B->bool, the hidden sites a finite *)
(*   set Xs:X->bool, the tiles a finite set Tl:E->bool, the test sites of    *)
(*   tr_schanuel_cube_square a finite nonempty set s0:S->bool (objects of    *)
(*   the tests supported in s0). The boundary and the hidden sites together  *)
(*   are the sum type B+X, with the boundary included by INL. Functions on   *)
(*   these sets are HOL functions whose values off the sets are irrelevant;  *)
(*   tile i maps s0 into Xs, the scaffold (a raw tensor with values in k) is *)
(*   supported in the images of Bs and Xs.                                   *)
(* - An outline is the data Bs, b, U, beta with the predicate                *)
(*   tr_schanuel_cube_outline (C is unconstrained data, an argument of       *)
(*   tr_schanuel_cube_good and of the existentials of                        *)
(*   tr_schanuel_cube_square). That U is a neighbourhood of the pulled-back  *)
(*   price, in the price topology on the boundary, is stated in the form of  *)
(*   a basic neighbourhood: for a finite set Fs of objects supported in Bs   *)
(*   and some e > 0, every price q (on the type B) with                      *)
(*   abs(q x - tr_schanuel_tensor_price_price_pull k H b x) < e on Fs lies   *)
(*   in U.                                                                   *)
(* - A device is the data N, J, Tl, Xs, tile, sc with the predicate          *)
(*   tr_schanuel_cube_device; it takes the test site set s0. That the object *)
(*   of the scaffold is not zero compares with                               *)
(*   tr_schanuel_tensor_price_obj_zero k; that the scaffold is a 0/1 tensor  *)
(*   is stated on the format.                                                *)
(* - tr_schanuel_cube_good takes the data of the outline and of the device   *)
(*   that its four conjuncts use (not b, the test site set or the hidden     *)
(*   set). The quantifiers over prices are over prices on the HOL types.     *)
(*   The size of the scaffold is the CARD of the format points with nonzero  *)
(*   value. The upper bound and the rough bound (the third and the fourth    *)
(*   conjunct) quantify over boundary prices on the sites idx (the target    *)
(*   type of the asymptotic order of                                         *)
(*   Tensor/tr_schanuel_tensor_price_basic.ml); for the upper bound the      *)
(*   sites are a finite nonempty site set t of idx with f mapping Bs into t, *)
(*   and that the extension q' restricts to p is agreement on the objects    *)
(*   supported in t; for the rough bound it is equality of prices. The site  *)
(*   map of the extension is tr_schanuel_cube_sum_map f (\x. x); sums over   *)
(*   tiles are sums over Tl, and e:E->real is relevant on Tl.                *)
(* - tr_schanuel_cube_square is stated for the finite nonempty site sets s0  *)
(*   of a type S, with phantom arguments (:S) (:B) (:E) (:X) fixing the site *)
(*   type of the tests and the types of the boundary, tile and hidden sets   *)
(*   of the existentials.                                                    *)
(* - The amplification statement, TR_SCHANUEL_CUBE_OF_ESTIMATES              *)
(*   (Tensor/rh_price_tensor_height.ml), is polymorphic in the coefficient   *)
(*   type A: for the rings k:A ring with number_field k and an embedding     *)
(*   sg:A->complex (ring_homomorphism (k,complex_ring) sg). Its square       *)
(*   amplification is tr_schanuel_cube_square for test sites in the plane,   *)
(*   with the boundary, tile and hidden types of the cube construction       *)
(*   ((real^2->num)+(real^2 option), real^2->num and real^2->num, as in      *)
(*   Tensor/tr_schanuel_cube_grid.ml); this is the form that                 *)
(*   RH_PRICE_HEIGHT_HEIGHT_OBSTRUCTION of the same file uses. The profile   *)
(*   is matched in the form rho L (\x. sg (TT x)), for layouts L with a      *)
(*   nonempty format and TT with values in the carrier on the format. In     *)
(*   the term the option type is written (real^2)option: real^2 option       *)
(*   parses as real^(2 option).                                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_tensor_price_basic.ml";;
needs "Tensor/tr_period_relations_score_sectors.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Sum maps.                                                                 *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_sum_map = new_recursive_definition sum_RECURSION
 `(!a. tr_schanuel_cube_sum_map (f:B->B') (g:X->X') (INL a) =
         (INL (f a)):B'+X') /\
  (!x. tr_schanuel_cube_sum_map (f:B->B') (g:X->X') (INR x) =
         (INR (g x)):B'+X')`;;

(* ------------------------------------------------------------------------- *)
(* Outlines and devices.                                                     *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_outline = new_definition
 `tr_schanuel_cube_outline (k:A ring) (H:(real^2)layout#(idx->A)->real)
     (Bs:B->bool) (b:B->real^2) (U:((B)layout#(idx->A)->real)->bool)
     (beta:real) <=>
    FINITE Bs /\ ~(Bs = {}) /\
    (?i j. i IN Bs /\ j IN Bs /\ dist(b i,b j) = &1) /\
    (?(Fs:(B)layout#(idx->A)->bool) e.
        FINITE Fs /\ &0 < e /\
        (!x. x IN Fs
             ==> x IN tr_schanuel_tensor_price_obj k /\
                 tr_schanuel_tensor_price_obj_supp k x SUBSET Bs) /\
        (!q. tr_schanuel_tensor_price_is_price k q /\
             (!x. x IN Fs
                  ==> abs(q x - tr_schanuel_tensor_price_price_pull k H b x) < e)
             ==> q IN U)) /\
    &0 <= beta`;;

let tr_schanuel_cube_device = new_definition
 `tr_schanuel_cube_device (k:A ring) (s0:S->bool) (Bs:B->bool) (N:num) (J:num)
     (Tl:E->bool) (Xs:X->bool) (tile:E->S->X) (sc:(B+X)layout#(idx->A)) <=>
    0 < N /\ 0 < J /\
    FINITE Tl /\ CARD Tl = N * J /\
    FINITE Xs /\
    (!i a. i IN Tl /\ a IN s0 ==> tile i a IN Xs) /\
    tr_schanuel_tensor_price_raw k sc /\
    tr_tensor_layout_supp (FST sc) SUBSET (IMAGE INL Bs UNION IMAGE INR Xs) /\
    ~(tr_schanuel_tensor_price_raw_obj k sc = tr_schanuel_tensor_price_obj_zero k) /\
    (!x. x IN tr_tensor_layout_fmt (FST sc)
         ==> SND sc x = ring_0 k \/ SND sc x = ring_1 k)`;;

let tr_schanuel_cube_device_place = new_definition
 `tr_schanuel_cube_device_place (bty:B->bool) (k:A ring) (tile:E->S->X) (i:E)
     (x:(S)layout#(idx->A)) =
    tr_schanuel_tensor_price_obj_map k ((\a. INR (tile i a)):S->B+X) x`;;

(* ------------------------------------------------------------------------- *)
(* Good devices.                                                             *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_good = new_definition
 `tr_schanuel_cube_good (k:A ring) (H:(real^2)layout#(idx->A)->real)
     (Bs:B->bool) (U:((B)layout#(idx->A)->real)->bool) (beta:real) (C:num)
     (s:S->real^2) (TT:(S)layout#(idx->A)) (Ls:(S)layout#(idx->A)->bool)
     (N:num) (J:num) (Tl:E->bool) (tile:E->S->X) (sc:(B+X)layout#(idx->A)) <=>
    CARD {x | x IN tr_tensor_layout_fmt (FST sc) /\ ~(SND sc x = ring_0 k)}
    <= 2 EXP (C * J) /\
    (!q:(B+X)layout#(idx->A)->real.
        tr_schanuel_tensor_price_is_price k q /\
        tr_schanuel_tensor_price_price_pull k q INL IN U
        ==> &J * (beta + tr_schanuel_tensor_price_price_pull k H s TT - &1) <=
            q (tr_schanuel_tensor_price_raw_obj k sc) +
            sum Tl (\i. q (tr_schanuel_cube_device_place (:B) k tile i TT))) /\
    (!(t:idx->bool) (f:B->idx) (p:(idx)layout#(idx->A)->real).
        FINITE t /\ ~(t = {}) /\ (!a. a IN Bs ==> f a IN t) /\
        tr_schanuel_tensor_price_is_price k p /\
        tr_schanuel_tensor_price_price_pull k p f IN U
        ==> ?q':(idx+X)layout#(idx->A)->real.
              tr_schanuel_tensor_price_is_price k q' /\
              (!x. x IN tr_schanuel_tensor_price_obj k /\
                   tr_schanuel_tensor_price_obj_supp k x SUBSET t
                   ==> tr_schanuel_tensor_price_price_pull k q' INL x = p x) /\
              tr_schanuel_tensor_price_price_pull k q'
                (tr_schanuel_cube_sum_map f (\x:X. x))
                (tr_schanuel_tensor_price_raw_obj k sc) <= &J * (beta + &1) /\
              ?e:E->real.
                (!i. i IN Tl ==> &0 <= e i) /\ sum Tl e <= &N * &J /\
                (!i W. i IN Tl /\ W IN Ls
                       ==> &N * tr_schanuel_tensor_price_price_pull k q'
                                  (tr_schanuel_cube_sum_map f (\x:X. x))
                                  (tr_schanuel_cube_device_place (:B) k tile i W)
                           <= tr_schanuel_tensor_price_price_pull k H s W + e i)) /\
    (!(f:B->idx) (p:(idx)layout#(idx->A)->real).
        tr_schanuel_tensor_price_is_price k p
        ==> ?q':(idx+X)layout#(idx->A)->real.
              tr_schanuel_tensor_price_is_price k q' /\
              tr_schanuel_tensor_price_price_pull k q' INL = p /\
              tr_schanuel_tensor_price_price_pull k q'
                (tr_schanuel_cube_sum_map f (\x:X. x))
                (tr_schanuel_tensor_price_raw_obj k sc) <=
              &C * &J * tr_schanuel_tensor_price_price_width k p Bs f /\
              (!i W. i IN Tl /\ W IN tr_schanuel_tensor_price_obj k
                     ==> tr_schanuel_tensor_price_price_pull k q'
                           (tr_schanuel_cube_sum_map f (\x:X. x))
                           (tr_schanuel_cube_device_place (:B) k tile i W) =
                         &0))`;;

(* ------------------------------------------------------------------------- *)
(* Square amplification.                                                     *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_square = new_definition
 `tr_schanuel_cube_square (sty:S->bool) (bty:B->bool) (ety:E->bool)
     (xty:X->bool) (k:A ring) (H:(real^2)layout#(idx->A)->real) <=>
    !(s0:S->bool) (s:S->real^2) (TT:(S)layout#(idx->A))
     (Ls:(S)layout#(idx->A)->bool).
        FINITE s0 /\ ~(s0 = {}) /\
        TT IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_supp k TT SUBSET s0 /\
        FINITE Ls /\
        (!x. x IN Ls
             ==> x IN tr_schanuel_tensor_price_obj k /\
                 tr_schanuel_tensor_price_obj_supp k x SUBSET s0)
        ==> ?(Bs:B->bool) (b:B->real^2) (U:((B)layout#(idx->A)->real)->bool)
             (beta:real) (C:num).
              tr_schanuel_cube_outline k H Bs b U beta /\
              !t. ?(N:num) (J:num) (Tl:E->bool) (Xs:X->bool) (tile:E->S->X)
                   (sc:(B+X)layout#(idx->A)).
                    tr_schanuel_cube_device k s0 Bs N J Tl Xs tile sc /\
                    t <= N /\
                    tr_schanuel_cube_good k H Bs U beta C s TT Ls
                      N J Tl tile sc`;;
