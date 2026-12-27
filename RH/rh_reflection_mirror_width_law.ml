(* ========================================================================= *)
(* The width law: the tensor rate results on diagonal prices used by the     *)
(* mirror argument. Widths of finite site sets of a log price agree with     *)
(* widths indexed by any finite set, give the distance on pairs, satisfy     *)
(* the semiperimeter bound on triples, are monotone and submodular on        *)
(* intersecting sets, and on a convex planar region where the sites are      *)
(* isometric to the plane they are the flat (Gaussian mean) width (ERH       *)
(* paper).                                                                   *)
(*                                                                           *)
(*   rh_reflection_mirror_width_law_eq_width (:A) (:S) (:B)                  *)
(*   rh_reflection_mirror_width_law_pair, _triple, _mono, _submod, _flat     *)
(*                                   (:A) (:S)   (the six conjuncts)         *)
(*   rh_reflection_mirror_width_law (:A) (:S) (:B)   (the width law)         *)
(*                                                                           *)
(* Encoding (RH/rh_reflection_mirror_pages.ml).                              *)
(* - Each conjunct is a predicate polymorphic in the coefficient type A,     *)
(*   the site type S and, for rh_reflection_mirror_width_law_eq_width, the   *)
(*   index type B, with phantom arguments (:A) (:S) (:B); the width law is   *)
(*   their conjunction rh_reflection_mirror_width_law (:A) (:S) (:B). No     *)
(*   theorem takes a conjunct or the width law as a hypothesis: the width    *)
(*   law is proved for all types (RH_REFLECTION_MIRROR_MAIN_WIDTH_LAW of     *)
(*   RH/rh_reflection_mirror_mean_width.ml), the proofs that use a           *)
(*   conjunct cite that theorem, and the derived laws                        *)
(*   RH_REFLECTION_MIRROR_WIDTH_LAW_IMAGE, _PLANE_IMAGE, _PLANE and          *)
(*   _INCREMENT (diminishing increments) stand behind it in that file,       *)
(*   which this file cannot load.                                            *)
(* - A price is p with tr_schanuel_tensor_price_is_price k p (which          *)
(*   includes field k); the width of a set As:S->bool of sites is            *)
(*   rh_reflection_mirror_wid k p As, with FINITE As where needed            *)
(*   (rh_reflection_mirror_width_law_mono: for As SUBSET Bs with Bs          *)
(*   finite); the index set is Is:B->bool with FINITE Is and                 *)
(*   IMAGE f Is = As; the width of p along f is                              *)
(*   tr_schanuel_tensor_price_price_width k p Is f; the distance of p is     *)
(*   tr_schanuel_tensor_price_price_d k p; intersecting sets have            *)
(*   ~(As INTER Bs = {}); the flat width is tr_tensor_flat_width.            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_mirror_pages.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The conjuncts of the width law.                                           *)
(* ------------------------------------------------------------------------- *)

let rh_reflection_mirror_width_law_eq_width = new_definition
 `rh_reflection_mirror_width_law_eq_width (aty:A->bool) (sty:S->bool)
                                          (bty:B->bool) <=>
    !(k:A ring) (p:(S)layout#(idx->A)->real) (As:S->bool) (Is:B->bool)
     (f:B->S).
        tr_schanuel_tensor_price_is_price k p /\ FINITE Is /\ IMAGE f Is = As
        ==> rh_reflection_mirror_wid k p As =
            tr_schanuel_tensor_price_price_width k p Is f`;;

let rh_reflection_mirror_width_law_pair = new_definition
 `rh_reflection_mirror_width_law_pair (aty:A->bool) (sty:S->bool) <=>
    !(k:A ring) (p:(S)layout#(idx->A)->real) (x:S) (y:S).
        tr_schanuel_tensor_price_is_price k p
        ==> rh_reflection_mirror_wid k p {x,y} =
            tr_schanuel_tensor_price_price_d k p x y`;;

let rh_reflection_mirror_width_law_triple = new_definition
 `rh_reflection_mirror_width_law_triple (aty:A->bool) (sty:S->bool) <=>
    !(k:A ring) (p:(S)layout#(idx->A)->real) (x:S) (y:S) (z:S).
        tr_schanuel_tensor_price_is_price k p
        ==> rh_reflection_mirror_wid k p {x,y,z} <=
            (tr_schanuel_tensor_price_price_d k p x y +
             tr_schanuel_tensor_price_price_d k p y z +
             tr_schanuel_tensor_price_price_d k p z x) / &2`;;

let rh_reflection_mirror_width_law_mono = new_definition
 `rh_reflection_mirror_width_law_mono (aty:A->bool) (sty:S->bool) <=>
    !(k:A ring) (p:(S)layout#(idx->A)->real) (As:S->bool) (Bs:S->bool).
        tr_schanuel_tensor_price_is_price k p /\ FINITE Bs /\ As SUBSET Bs
        ==> rh_reflection_mirror_wid k p As <= rh_reflection_mirror_wid k p Bs`;;

let rh_reflection_mirror_width_law_submod = new_definition
 `rh_reflection_mirror_width_law_submod (aty:A->bool) (sty:S->bool) <=>
    !(k:A ring) (p:(S)layout#(idx->A)->real) (As:S->bool) (Bs:S->bool).
        tr_schanuel_tensor_price_is_price k p /\ FINITE As /\ FINITE Bs /\
        ~(As INTER Bs = {})
        ==> rh_reflection_mirror_wid k p (As UNION Bs) +
            rh_reflection_mirror_wid k p (As INTER Bs) <=
            rh_reflection_mirror_wid k p As + rh_reflection_mirror_wid k p Bs`;;

let rh_reflection_mirror_width_law_flat = new_definition
 `rh_reflection_mirror_width_law_flat (aty:A->bool) (sty:S->bool) <=>
    !(k:A ring) (p:(S)layout#(idx->A)->real) (C:real^2->bool)
     (f:real^2->S) (As:real^2->bool).
        tr_schanuel_tensor_price_is_price k p /\ convex C /\
        (!x y. x IN C /\ y IN C
               ==> tr_schanuel_tensor_price_price_d k p (f x) (f y) =
                   dist(x,y)) /\
        FINITE As /\ As SUBSET C
        ==> rh_reflection_mirror_wid k p (IMAGE f As) =
            tr_tensor_flat_width As`;;

let rh_reflection_mirror_width_law = new_definition
 `rh_reflection_mirror_width_law (aty:A->bool) (sty:S->bool)
                                 (bty:B->bool) <=>
    rh_reflection_mirror_width_law_eq_width aty sty bty /\
    rh_reflection_mirror_width_law_pair aty sty /\
    rh_reflection_mirror_width_law_triple aty sty /\
    rh_reflection_mirror_width_law_mono aty sty /\
    rh_reflection_mirror_width_law_submod aty sty /\
    rh_reflection_mirror_width_law_flat aty sty`;;
