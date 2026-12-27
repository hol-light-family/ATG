(* ========================================================================= *)
(* Birth errors (of the ERH paper). States are centered label views with a   *)
(* finite nonempty label set; extensions (rh_birth_hom) pull back the        *)
(* information of the old centered view; rh_birth_square is the concrete     *)
(* pushout of two extensions (all compatible pairs of labels, both sets of   *)
(* legs); rh_birth_nominal says that in every pushout the central cold       *)
(* price grows by an amount in [b, b + e]; rh_birth_born adds surjectivity;  *)
(* rh_birth_can S e P is what can be built on S by births of total error at  *)
(* most e (a program logic).                                                 *)
(*                                                                           *)
(*   rh_birth_state S                    S is a state                        *)
(*   rh_birth_hom S Tv f                 f is an extension of S to Tv        *)
(*   rh_birth_square S Tv U V f g h i    the square of f, g, h, i            *)
(*   rh_birth_increment U V b e (:K)     the interval condition of           *)
(*                                        rh_birth_nominal for all cold      *)
(*                                        prices over fields on the type K   *)
(*   rh_birth_nominal S Tv f b e (:K) (:L)  f is nominal for b and e         *)
(*   rh_birth_born S Tv f e (:K) (:L)       f is a birth with error e        *)
(*   rh_birth_can S e P (:K) (:L)           P can be built on S with error   *)
(*                                           at most e                       *)
(*                                                                           *)
(* Encoding (views of Tensor/rh_price_view_defs.ml, prices of                *)
(* Tensor/rh_price_defs.ml and Tensor/rh_price_view_cost.ml).                *)
(* - A state is a view S:(real^2)view: its labels are the carrier            *)
(*   rh_view_carrier S (a set of idx), and rh_birth_state S says that it is  *)
(*   finite and nonempty. The center of S is rh_view_center S (no new        *)
(*   constant). The second state is named Tv (T is a HOL constant).          *)
(* - An extension of S to Tv is its projection f:idx->idx, from the labels   *)
(*   of Tv to the labels of S; rh_birth_hom S Tv f says that f maps the      *)
(*   labels of Tv to labels of S, and that rh_view_le (rh_view_comap         *)
(*   (carrier Tv) (center S) f) (center Tv). The identity extension is I     *)
(*   (RH_BIRTH_HOM_ID) and the composite of f and g (diagram order) is       *)
(*   f o g (RH_BIRTH_HOM_TRANS). Values off the carrier are irrelevant.      *)
(* - rh_birth_square includes that S, Tv, U, V are states and that f, g, h,  *)
(*   i are extensions (S to Tv by f, S to U by g, Tv to V by h, U to V by    *)
(*   i). The commutation f (h x) = g (i x) is required at ALL labels (not    *)
(*   only at the labels of V). Only the labels of V matter: a square that    *)
(*   commutes at the labels of V becomes such a square after changing h and  *)
(*   i off the carrier of V (to the values at one label of V, V being        *)
(*   nonempty); then the two composite projections of a square are equal as  *)
(*   HOL functions. The last two conditions (the compatible pairs, the       *)
(*   relations of V) are stated on the carriers.                             *)
(* - The increment b of rh_birth_nominal is meant for cold prices over all   *)
(*   fields: the files that use it compare prices over two different fields  *)
(*   with the SAME increment b (a number field price and a price over Z/q).  *)
(*   A HOL definition cannot quantify over types, so rh_birth_nominal,       *)
(*   rh_birth_born and rh_birth_can take two PHANTOM arguments               *)
(*   (kty:K->bool) (lty:L->bool), used only through their types (pass (:K)   *)
(*   and (:L)), and quantify over all fields with cold prices on the types   *)
(*   K and L (rh_cold_price k P, which includes field k). Theorems that      *)
(*   prove these predicates prove them for all K and L; theorems that use    *)
(*   them choose the two coefficient types they need, e.g. complex and int.  *)
(*   The central price of V is rh_price_center k P V.                        *)
(* - rh_birth_born includes that S and Tv are states and f an extension;     *)
(*   the surjectivity is that of f from the labels of Tv onto the labels of  *)
(*   S.                                                                      *)
(* - rh_birth_can: the property is                                           *)
(*   P:(real^2)view->(idx->idx)->(idx->A)->bool, applied to states U and     *)
(*   extensions; x:idx->A is a function on the labels of Tv and x o g is     *)
(*   the HOL composition.                                                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_view_cost.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* States and extensions.                                                    *)
(* ------------------------------------------------------------------------- *)

let rh_birth_state = new_definition
 `rh_birth_state (S:(real^2)view) <=>
    FINITE (rh_view_carrier S) /\ ~(rh_view_carrier S = {})`;;

let rh_birth_hom = new_definition
 `rh_birth_hom (S:(real^2)view) (Tv:(real^2)view) (f:idx->idx) <=>
    (!x. x IN rh_view_carrier Tv ==> f x IN rh_view_carrier S) /\
    rh_view_le (rh_view_comap (rh_view_carrier Tv) (rh_view_center S) f)
               (rh_view_center Tv)`;;

let RH_BIRTH_HOM_ID = prove
 (`!S:(real^2)view. rh_birth_hom S S I`,
  ASM_SMT_TAC[rh_birth_hom; I_THM; rh_view_le; RH_VIEW_REL_COMAP;
    RH_VIEW_REL_IN; RH_VIEW_REL_CENTER]);;

let RH_BIRTH_HOM_TRANS = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) (U:(real^2)view) f g.
        rh_birth_hom S Tv f /\ rh_birth_hom Tv U g
        ==> rh_birth_hom S U (f o g)`,
  ASM_SMT_TAC[rh_birth_hom; rh_view_le; o_THM; RH_VIEW_REL_COMAP]);;

(* ------------------------------------------------------------------------- *)
(* Free amalgamation.                                                        *)
(* ------------------------------------------------------------------------- *)

let rh_birth_square = new_definition
 `rh_birth_square (S:(real^2)view) (Tv:(real^2)view) (U:(real^2)view)
                  (V:(real^2)view) (f:idx->idx) (g:idx->idx) (h:idx->idx)
                  (i:idx->idx) <=>
    rh_birth_state S /\ rh_birth_state Tv /\ rh_birth_state U /\
    rh_birth_state V /\
    rh_birth_hom S Tv f /\ rh_birth_hom S U g /\ rh_birth_hom Tv V h /\
    rh_birth_hom U V i /\
    (!x. f (h x) = g (i x)) /\
    (!x y. x IN rh_view_carrier Tv /\ y IN rh_view_carrier U /\ f x = g y
           ==> ?z. z IN rh_view_carrier V /\ h z = x /\ i z = y) /\
    (!s x y. x IN rh_view_carrier V /\ y IN rh_view_carrier V /\
             rh_view_rel (rh_view_center Tv) s (h x) (h y) /\
             rh_view_rel (rh_view_center U) s (i x) (i y)
             ==> rh_view_rel (rh_view_center V) s x y)`;;

(* ------------------------------------------------------------------------- *)
(* Nominal increments, births, constructions.                                *)
(* ------------------------------------------------------------------------- *)

let rh_birth_increment = new_definition
 `rh_birth_increment (U:(real^2)view) (V:(real^2)view) (b:real) (e:real)
                     (kty:K->bool) <=>
    !(k:K ring) (P:(real^2)layout->(idx->K)->real option).
        rh_cold_price k P
        ==> rh_price_center k P V - rh_price_center k P U IN
            real_interval[b,b + e]`;;

let rh_birth_nominal = new_definition
 `rh_birth_nominal (S:(real^2)view) (Tv:(real^2)view) (f:idx->idx)
                   (b:real) (e:real) (kty:K->bool) (lty:L->bool) <=>
    !U V g h i.
        rh_birth_square S Tv U V f g h i
        ==> rh_birth_increment U V b e kty /\ rh_birth_increment U V b e lty`;;

let rh_birth_born = new_definition
 `rh_birth_born (S:(real^2)view) (Tv:(real^2)view) (f:idx->idx) (e:real)
                (kty:K->bool) (lty:L->bool) <=>
    rh_birth_state S /\ rh_birth_state Tv /\ rh_birth_hom S Tv f /\
    (!y. y IN rh_view_carrier S ==> ?x. x IN rh_view_carrier Tv /\ f x = y) /\
    (?b. rh_birth_nominal S Tv f b e kty lty)`;;

let rh_birth_can = new_definition
 `rh_birth_can (S:(real^2)view) (e:real)
               (P:(real^2)view->(idx->idx)->(idx->A)->bool)
               (kty:K->bool) (lty:L->bool) <=>
    ?Tv f. rh_birth_born S Tv f e kty lty /\
           ?x:idx->A. !U g. rh_birth_state U /\ rh_birth_hom Tv U g
                            ==> P U (f o g) (x o g)`;;
