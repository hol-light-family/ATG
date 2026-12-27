(* ========================================================================= *)
(* Identities and monotonicity for views: joins and suprema, signals held    *)
(* (rh_view_has, rh_view_copy, _copies, _atom), label changes                *)
(* (rh_view_comap) and site changes (rh_view_map), products, centering at    *)
(* the origin, separation, supports, and the compatibility of the view of a  *)
(* layout with the layout operations.                                        *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_view_defs.ml).                   *)
(* - Views have explicit carriers (sets of idx). The bottom is               *)
(*   rh_view_bot D; rh_view_join, rh_view_copies and rh_view_copy carry the  *)
(*   carrier D, rh_view_comap the carrier Y of its domain. Hypotheses relate *)
(*   the carriers where the statement needs it: rh_view_carrier W SUBSET D   *)
(*   when a view on D is compared with W; a map r into the carrier for       *)
(*   rh_view_comap.                                                          *)
(* - Index sets are finite sets J of any type B; site sets are finite sets   *)
(*   of sites.                                                               *)
(* - The supremum of views over a finite index set J is rh_view_join D J V   *)
(*   (no separate constant), with RH_VIEW_REL_JOIN of                        *)
(*   Tensor/rh_price_view_defs.ml, RH_VIEW_MAP_JOIN, and RH_VIEW_JOIN_EQ_SUP *)
(*   (used to induct on the finite set): the join over the empty set is the  *)
(*   bottom and the join over an insertion is a supremum.                    *)
(* - Centering (rh_view_center) is for sites real^N, with origin vec 0.      *)
(* - Functions held at a site are f:idx->A; injectivity of a map is          *)
(*   injectivity on the relevant carrier.                                    *)
(* - The theorems about tr_tensor_layout_view have the prefix                *)
(*   TR_TENSOR_LAYOUT_.                                                      *)
(* Arithmetic priority: num.                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 63 of the 112 theorems of this file are kept. *)

type_invention_error := false;;
needs "Tensor/rh_price_view_defs.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: carriers under the order, coordinates of codes.         *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_LE_CARRIER_LEMMA = prove
 (`!V W:(S)view.
        rh_view_le V W ==> rh_view_carrier W SUBSET rh_view_carrier V`,
  REWRITE_TAC[rh_view_le; SUBSET] THEN MESON_TAC[RH_VIEW_REFL; RH_VIEW_REL_IN]);;

let RH_VIEW_PI_IXAPP_LEMMA = prove
 (`!(J:B->bool) (V:B->(S)view) x i.
        FINITE J /\ x IN ixpi J (\i. rh_view_carrier (V i)) /\ i IN J
        ==> ixapp J x i IN rh_view_carrier (V i)`,
  ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI]);;

let RH_VIEW_IXPROD_EQ_LEMMA = prove
 (`!X Y X' Y' a b.
        a IN ixprod X Y /\ b IN ixprod X' Y' /\
        ixfst a = ixfst b /\ ixsnd a = ixsnd b
        ==> a = b`,
  MESON_TAC[TR_BASIC_IXPROD_FST_SND]);;

(* ------------------------------------------------------------------------- *)
(* Joins and suprema.                                                        *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_JOIN_EQ_SUP = prove
 (`(!D (V:B->(S)view). rh_view_join D {} V = rh_view_bot D) /\
   (!D (J:B->bool) (V:B->(S)view) i.
        FINITE J
        ==> rh_view_join D (i INSERT J) V =
            rh_view_sup (V i) (rh_view_join D J V))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_JOIN; RH_VIEW_REL_BOT; RH_VIEW_REL_SUP;
               FINITE_EMPTY; FINITE_INSERT; NOT_IN_EMPTY; IN_INSERT] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Signals held.                                                             *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_COPY_LE_IFF = prove
 (`!D (s:S) (f:idx->A) V.
        rh_view_carrier V SUBSET D
        ==> (rh_view_le (rh_view_copy D s f) V <=> rh_view_has V s f)`,
  ASM_SMT_TAC[rh_view_le; rh_view_has; RH_VIEW_REL_COPY; RH_VIEW_REL_IN]);;

let RH_VIEW_COPIES_LE_IFF = prove
 (`!D (t:S->bool) (f:idx->A) V.
        FINITE t /\ rh_view_carrier V SUBSET D
        ==> (rh_view_le (rh_view_copies D t f) V <=>
             !s. s IN t ==> rh_view_has V s f)`,
  ASM_SMT_TAC[rh_view_le; rh_view_has; RH_VIEW_REL_COPIES; RH_VIEW_REL_IN]);;

let RH_VIEW_HAS_COPY = prove
 (`!D (s:S) (f:idx->A). rh_view_has (rh_view_copy D s f) s f`,
  REWRITE_TAC[rh_view_has; RH_VIEW_REL_COPY] THEN MESON_TAC[]);;

let RH_VIEW_HAS_COPIES = prove
 (`!D (t:S->bool) s (f:idx->A).
        FINITE t /\ s IN t ==> rh_view_has (rh_view_copies D t f) s f`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rh_view_has; RH_VIEW_REL_COPIES]);;

let RH_VIEW_HAS_CONST = prove
 (`!(V:(S)view) s (a:A). rh_view_has V s (\x. a)`,
  REWRITE_TAC[rh_view_has]);;

let RH_VIEW_HAS_COPY_LE = prove
 (`!D (V:(S)view) s (f:idx->A).
        rh_view_carrier V SUBSET D /\ rh_view_has V s f
        ==> rh_view_le (rh_view_copy D s f) V`,
  MESON_TAC[RH_VIEW_COPY_LE_IFF]);;

let RH_VIEW_HAS_MONO = prove
 (`!(V:(S)view) W s (f:idx->A).
        rh_view_has V s f /\ rh_view_le V W ==> rh_view_has W s f`,
  REWRITE_TAC[rh_view_has; rh_view_le] THEN MESON_TAC[]);;

let RH_VIEW_HAS_SUP_LEFT = prove
 (`!(V:(S)view) W s (f:idx->A).
        rh_view_has V s f ==> rh_view_has (rh_view_sup V W) s f`,
  REWRITE_TAC[rh_view_has; RH_VIEW_REL_SUP] THEN MESON_TAC[]);;

let RH_VIEW_HAS_COMP = prove
 (`!(V:(S)view) s (f:idx->A) (a:A->B).
        rh_view_has V s f ==> rh_view_has V s (\x. a (f x))`,
  REWRITE_TAC[rh_view_has] THEN MESON_TAC[]);;

let RH_VIEW_HAS_COMAP = prove
 (`!(V:(S)view) s (f:idx->A) Y r.
        rh_view_has V s f ==> rh_view_has (rh_view_comap Y V r) s (\y. f (r y))`,
  REWRITE_TAC[rh_view_has; RH_VIEW_REL_COMAP] THEN MESON_TAC[]);;

let RH_VIEW_COPIES_EMPTY = prove
 (`!D (f:idx->A). rh_view_copies D ({}:S->bool) f = rh_view_bot D`,
  SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_COPIES; RH_VIEW_REL_BOT; FINITE_EMPTY;
           NOT_IN_EMPTY]);;

let RH_VIEW_COPIES_SINGLETON = prove
 (`!D (s:S) (f:idx->A). rh_view_copies D {s} f = rh_view_copy D s f`,
  SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_COPIES; RH_VIEW_REL_COPY; FINITE_SING;
           IN_SING]);;

let RH_VIEW_COPIES_UNION = prove
 (`!D (t:S->bool) u (f:idx->A).
        FINITE t /\ FINITE u
        ==> rh_view_copies D (t UNION u) f =
            rh_view_sup (rh_view_copies D t f) (rh_view_copies D u f)`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_COPIES; RH_VIEW_REL_SUP; FINITE_UNION]);;

let RH_VIEW_COPY_INJECTIVE = prove
 (`!D (s:S) (f:idx->A).
        (!x y. x IN D /\ y IN D /\ f x = f y ==> x = y)
        ==> rh_view_copy D s f = rh_view_atom s D`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_COPY; RH_VIEW_REL_ATOM]);;

let RH_VIEW_COPY_CONST = prove
 (`!D (s:S) (a:A). rh_view_copy D s (\x. a) = rh_view_bot D`,
  REWRITE_TAC[RH_VIEW_EXT; RH_VIEW_REL_COPY; RH_VIEW_REL_BOT]);;

(* ------------------------------------------------------------------------- *)
(* Label changes and site changes.                                           *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_COMAP_MONO = prove
 (`!(V:(S)view) W Y r.
        rh_view_le V W
        ==> rh_view_le (rh_view_comap Y V r) (rh_view_comap Y W r)`,
  REWRITE_TAC[rh_view_le; RH_VIEW_REL_COMAP] THEN MESON_TAC[]);;

let RH_VIEW_COMAP_ID = prove
 (`!V:(S)view. rh_view_comap (rh_view_carrier V) V (\x. x) = V`,
  REWRITE_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP] THEN MESON_TAC[RH_VIEW_REL_IN]);;

let RH_VIEW_COMAP_COMAP = prove
 (`!(V:(S)view) Y r Z q.
        (!z. z IN Z ==> q z IN Y)
        ==> rh_view_comap Z (rh_view_comap Y V r) q =
            rh_view_comap Z V (\z. r (q z))`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP]);;

let RH_VIEW_COMAP_BOT = prove
 (`!D Y r.
        (!y. y IN Y ==> r y IN D)
        ==> rh_view_comap Y (rh_view_bot D:(S)view) r = rh_view_bot Y`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP; RH_VIEW_REL_BOT]);;

let RH_VIEW_COMAP_SUP = prove
 (`!(V:(S)view) W Y r.
        rh_view_comap Y (rh_view_sup V W) r =
        rh_view_sup (rh_view_comap Y V r) (rh_view_comap Y W r)`,
  REWRITE_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP; RH_VIEW_REL_SUP] THEN MESON_TAC[]);;

let RH_VIEW_COMAP_COPY = prove
 (`!D (s:S) (f:idx->A) Y r.
        (!y. y IN Y ==> r y IN D)
        ==> rh_view_comap Y (rh_view_copy D s f) r =
            rh_view_copy Y s (\y. f (r y))`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP; RH_VIEW_REL_COPY]);;

let RH_VIEW_COMAP_COPIES = prove
 (`!D (t:S->bool) (f:idx->A) Y r.
        FINITE t /\ (!y. y IN Y ==> r y IN D)
        ==> rh_view_comap Y (rh_view_copies D t f) r =
            rh_view_copies Y t (\y. f (r y))`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP; RH_VIEW_REL_COPIES]);;

let RH_VIEW_COMAP_ATOM = prove
 (`!(s:S) D Y r.
        (!y. y IN Y ==> r y IN D)
        ==> rh_view_comap Y (rh_view_atom s D) r = rh_view_copy Y s r`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP; RH_VIEW_REL_ATOM; RH_VIEW_REL_COPY]);;

let RH_VIEW_COMAP_MAP = prove
 (`!(V:(S)view) (p:S->S') Y r.
        rh_view_comap Y (rh_view_map V p) r =
        rh_view_map (rh_view_comap Y V r) p`,
  REWRITE_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP; RH_VIEW_REL_MAP; IN_ELIM_THM] THEN
  SMT_TAC[]);;

let RH_VIEW_MAP_ID = prove
 (`!V:(S)view. rh_view_map V (\s. s) = V`,
  REWRITE_TAC[RH_VIEW_EXT; RH_VIEW_REL_MAP] THEN MESON_TAC[RH_VIEW_REL_IN]);;

let RH_VIEW_MAP_MAP = prove
 (`!(V:(S)view) (p:S->S') (q:S'->S'').
        rh_view_map (rh_view_map V p) q = rh_view_map V (\s. q (p s))`,
  REWRITE_TAC[RH_VIEW_EXT; RH_VIEW_REL_MAP] THEN MESON_TAC[]);;

let RH_VIEW_MAP_JOIN = prove
 (`!D (J:B->bool) (V:B->(S)view) (p:S->S').
        FINITE J
        ==> rh_view_map (rh_view_join D J V) p =
            rh_view_join D J (\i. rh_view_map (V i) p)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_MAP; RH_VIEW_REL_JOIN; IN_ELIM_THM] THEN
  SMT_TAC[]);;

let RH_VIEW_MAP_COPY = prove
 (`!D (s:S) (f:idx->A) (p:S->S').
        rh_view_map (rh_view_copy D s f) p = rh_view_copy D (p s) f`,
  REWRITE_TAC[RH_VIEW_EXT; RH_VIEW_REL_MAP; RH_VIEW_REL_COPY] THEN MESON_TAC[]);;

let RH_VIEW_MAP_COPIES = prove
 (`!D (t:S->bool) (f:idx->A) (p:S->S').
        FINITE t
        ==> rh_view_map (rh_view_copies D t f) p =
            rh_view_copies D (IMAGE p t) f`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_MAP; RH_VIEW_REL_COPIES; FINITE_IMAGE;
               IN_IMAGE] THEN
  SMT_TAC[]);;

let RH_VIEW_MAP_ATOM = prove
 (`!(s:S) D (p:S->S').
        rh_view_map (rh_view_atom s D) p = rh_view_atom (p s) D`,
  REWRITE_TAC[rh_view_atom; RH_VIEW_MAP_COPY]);;

(* ------------------------------------------------------------------------- *)
(* Products.                                                                 *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_MAP_PROD = prove
 (`!(V:(S)view) W (p:S->S').
        rh_view_map (rh_view_prod V W) p =
        rh_view_prod (rh_view_map V p) (rh_view_map W p)`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_MAP; RH_VIEW_REL_PROD;
    TR_BASIC_IXPROD_FST_SND]);;

let RH_VIEW_COMAP_PROD = prove
 (`!(V:(S)view) W Z r.
        (!z. z IN Z ==> r z IN ixprod (rh_view_carrier V) (rh_view_carrier W))
        ==> rh_view_comap Z (rh_view_prod V W) r =
            rh_view_sup (rh_view_comap Z V (\z. ixfst (r z)))
                        (rh_view_comap Z W (\z. ixsnd (r z)))`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP; RH_VIEW_REL_PROD; RH_VIEW_REL_SUP]);;

let RH_VIEW_MAP_PI = prove
 (`!(J:B->bool) (V:B->(S)view) (p:S->S').
        FINITE J
        ==> rh_view_map (rh_view_pi J V) p =
            rh_view_pi J (\j. rh_view_map (V j) p)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_MAP; RH_VIEW_REL_PI] THEN
  ASM_SMT_TAC[RH_VIEW_PI_IXAPP_LEMMA]);;

let RH_VIEW_MAP_POW = prove
 (`!(V:(S)view) n (p:S->S').
        rh_view_map (rh_view_pow V n) p = rh_view_pow (rh_view_map V p) n`,
  SIMP_TAC[rh_view_pow; RH_VIEW_MAP_PI; FINITE_NUMSEG_LT]);;

(* ------------------------------------------------------------------------- *)
(* Centering at the origin.                                                  *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_LE_CENTER = prove
 (`!V:(real^N)view. rh_view_le V (rh_view_center V)`,
  REWRITE_TAC[rh_view_le; RH_VIEW_REL_CENTER] THEN MESON_TAC[]);;

let RH_VIEW_HAS_CENTER_ZERO = prove
 (`!(V:(real^N)view) (f:idx->A). rh_view_has (rh_view_center V) (vec 0) f`,
  REWRITE_TAC[rh_view_has; RH_VIEW_REL_CENTER] THEN MESON_TAC[]);;

let RH_VIEW_HAS_CENTER = prove
 (`!(V:(real^N)view) s (f:idx->A).
        rh_view_has V s f ==> rh_view_has (rh_view_center V) s f`,
  REWRITE_TAC[rh_view_has; RH_VIEW_REL_CENTER] THEN MESON_TAC[]);;

let RH_VIEW_CENTER_MONO = prove
 (`!V W:(real^N)view.
        rh_view_le V W ==> rh_view_le (rh_view_center V) (rh_view_center W)`,
  REWRITE_TAC[rh_view_le; RH_VIEW_REL_CENTER] THEN MESON_TAC[]);;

let RH_VIEW_CENTER_BOT = prove
 (`!D. rh_view_center (rh_view_bot D:(real^N)view) = rh_view_atom (vec 0) D`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_CENTER; RH_VIEW_REL_BOT; RH_VIEW_REL_ATOM]);;

let RH_VIEW_CENTER_CENTER = prove
 (`!V:(real^N)view. rh_view_center (rh_view_center V) = rh_view_center V`,
  REWRITE_TAC[RH_VIEW_EXT; RH_VIEW_REL_CENTER] THEN MESON_TAC[]);;

let RH_VIEW_CENTER_SUP_LEFT = prove
 (`!V W:(real^N)view.
        rh_view_center (rh_view_sup V W) = rh_view_sup (rh_view_center V) W`,
  REWRITE_TAC[RH_VIEW_EXT; RH_VIEW_REL_CENTER; RH_VIEW_REL_SUP] THEN MESON_TAC[]);;

let RH_VIEW_MAP_CENTER = prove
 (`!(V:(real^N)view) (p:real^N->real^M).
        p (vec 0) = vec 0
        ==> rh_view_map (rh_view_center V) p = rh_view_center (rh_view_map V p)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RH_VIEW_EXT; RH_VIEW_REL_MAP; RH_VIEW_REL_CENTER] THEN
  ASM_SMT_TAC[]);;

let RH_VIEW_CENTER_PROD = prove
 (`!V W:(real^N)view.
        rh_view_center (rh_view_prod V W) =
        rh_view_prod (rh_view_center V) (rh_view_center W)`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_CENTER; RH_VIEW_REL_PROD;
    RH_VIEW_IXPROD_EQ_LEMMA]);;

let RH_VIEW_CENTER_PI = prove
 (`!(J:B->bool) (V:B->(real^N)view).
        FINITE J
        ==> rh_view_center (rh_view_pi J V) =
            rh_view_pi J (\j. rh_view_center (V j))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_CENTER; RH_VIEW_REL_PI] THEN
  ASM_SMT_TAC[TR_BASIC_IXPI_EXT]);;

(* ------------------------------------------------------------------------- *)
(* Separation.                                                               *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_SEPARATES_CENTER = prove
 (`!V:(real^N)view. rh_view_separates (rh_view_center V)`,
  REWRITE_TAC[rh_view_separates; RH_VIEW_REL_CENTER] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Supports.                                                                 *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_SUPP_COPY = prove
 (`!D (s:S) (f:idx->A). rh_view_supp (rh_view_copy D s f) SUBSET {s}`,
  REWRITE_TAC[rh_view_supp; RH_VIEW_REL_COPY; SUBSET; IN_ELIM_THM; IN_SING] THEN
  MESON_TAC[]);;

let RH_VIEW_SUPP_COPIES = prove
 (`!D (t:S->bool) (f:idx->A).
        FINITE t ==> rh_view_supp (rh_view_copies D t f) SUBSET t`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_view_supp; RH_VIEW_REL_COPIES; SUBSET; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let RH_VIEW_SUPP_ATOM = prove
 (`!(s:S) D. rh_view_supp (rh_view_atom s D) SUBSET {s}`,
  REWRITE_TAC[rh_view_atom; RH_VIEW_SUPP_COPY]);;

let RH_VIEW_SUPP_COMAP = prove
 (`!(V:(S)view) Y r. rh_view_supp (rh_view_comap Y V r) SUBSET rh_view_supp V`,
  REWRITE_TAC[rh_view_supp; RH_VIEW_REL_COMAP; SUBSET; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let RH_VIEW_SUPP_PROD = prove
 (`!V W:(S)view.
        rh_view_supp (rh_view_prod V W) SUBSET rh_view_supp V UNION rh_view_supp W`,
  REWRITE_TAC[rh_view_supp; RH_VIEW_REL_PROD; SUBSET; IN_ELIM_THM;
              IN_UNION] THEN
  SMT_TAC[TR_BASIC_IXPROD_FST_SND]);;

let RH_VIEW_SUPP_PI = prove
 (`!(J:B->bool) (V:B->(S)view).
        FINITE J
        ==> rh_view_supp (rh_view_pi J V) SUBSET
            UNIONS {rh_view_supp (V j) | j IN J}`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SIMPLE_IMAGE; UNIONS_IMAGE; rh_view_supp;
    RH_VIEW_REL_PI; SUBSET; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RH_VIEW_PI_IXAPP_LEMMA]);;

let RH_VIEW_SUPP_POW = prove
 (`!(V:(S)view) n. rh_view_supp (rh_view_pow V n) SUBSET rh_view_supp V`,
  ASM_SMT_TAC[rh_view_pow; RH_VIEW_SUPP_PI; FINITE_NUMSEG_LT; IN_UNIONS]);;

(* ------------------------------------------------------------------------- *)
(* Compatibility with the layout operations.                                 *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_LAYOUT_SEPARATES_VIEW = prove
 (`!L:(S)layout. rh_view_separates (tr_tensor_layout_view L)`,
  REWRITE_TAC[rh_view_separates; TR_TENSOR_LAYOUT_REL_VIEW] THEN
  MESON_TAC[TR_TENSOR_LAYOUT_SEPARATE; TR_TENSOR_LAYOUT_REL_IN]);;

let TR_TENSOR_LAYOUT_VIEW_ATOM = prove
 (`!(s:S) X.
        FINITE X
        ==> tr_tensor_layout_view (tr_tensor_layout_atom s X) = rh_view_atom s X`,
  SIMP_TAC[RH_VIEW_EXT; TR_TENSOR_LAYOUT_REL_VIEW; TR_TENSOR_LAYOUT_REL_ATOM;
           RH_VIEW_REL_ATOM]);;

let TR_TENSOR_LAYOUT_VIEW_SUBSINGLE = prove
 (`!X. FINITE X /\ (!x y. x IN X /\ y IN X ==> x = y)
       ==> tr_tensor_layout_view (tr_tensor_layout_subsingle X:(S)layout) =
           rh_view_bot X`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_SUBSINGLE; RH_VIEW_EXT;
    TR_TENSOR_LAYOUT_REL_VIEW; RH_VIEW_REL_BOT]);;

let TR_TENSOR_LAYOUT_VIEW_PROD = prove
 (`!L M:(S)layout.
        tr_tensor_layout_view (tr_tensor_layout_prod L M) =
        rh_view_prod (tr_tensor_layout_view L) (tr_tensor_layout_view M)`,
  REWRITE_TAC[RH_VIEW_EXT; TR_TENSOR_LAYOUT_REL_VIEW; TR_TENSOR_LAYOUT_REL_PROD;
              RH_VIEW_REL_PROD]);;

let TR_TENSOR_LAYOUT_VIEW_PI = prove
 (`!(J:B->bool) (L:B->(S)layout).
        FINITE J
        ==> tr_tensor_layout_view (tr_tensor_layout_pi J L) =
            rh_view_pi J (\i. tr_tensor_layout_view (L i))`,
  ASM_SIMP_TAC[RH_VIEW_EXT; TR_TENSOR_LAYOUT_REL_VIEW; TR_TENSOR_LAYOUT_REL_PI;
    RH_VIEW_REL_PI]);;

let TR_TENSOR_LAYOUT_VIEW_POW = prove
 (`!(L:(S)layout) n.
        tr_tensor_layout_view (tr_tensor_layout_pow L n) =
        rh_view_pow (tr_tensor_layout_view L) n`,
  SIMP_TAC[tr_tensor_layout_pow; rh_view_pow; TR_TENSOR_LAYOUT_VIEW_PI;
    FINITE_NUMSEG_LT]);;

let TR_TENSOR_LAYOUT_VIEW_MAP = prove
 (`!(L:(S)layout) (p:S->S').
        tr_tensor_layout_view (tr_tensor_layout_map L p) =
        rh_view_map (tr_tensor_layout_view L) p`,
  REWRITE_TAC[RH_VIEW_EXT; TR_TENSOR_LAYOUT_REL_VIEW; TR_TENSOR_LAYOUT_REL_MAP;
              RH_VIEW_REL_MAP]);;
