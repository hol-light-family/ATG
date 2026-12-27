(* ========================================================================= *)
(* Bare vertical taps as views: the pullback, the vertical shift and the     *)
(* raising of a tap list, and the view (system of site-local views in the    *)
(* plane) that a tap list defines.                                           *)
(*                                                                           *)
(*   beal_wp_tap_list_pull Y f t     the pullback: compose every tap with f  *)
(*   beal_wp_tap_list_shift a t      the vertical shift: heights plus a      *)
(*   beal_wp_tap_list_raise X t a    raise all taps by a constant, and       *)
(*                                   include a full tap at that height       *)
(*   beal_wp_tap_list_view X t : (real^2)view                                *)
(*                                   the view that the tap list defines      *)
(* Theorems (prefix BEAL_WP_TAP_LIST_): the typing of pull, shift, raise     *)
(* (_PULL, _SHIFT, _RAISE); pull and shift are additive (_PULL_ZERO,         *)
(* _PULL_ADD, _SHIFT_ZERO, _SHIFT_ADD); _PULL_ASK,                           *)
(* _SHIFT_ASK; _SCALE_SHIFT, _SCALE_RAISE, _SCALE_PULL; carrier and relation *)
(* of the view (_VIEW_REL); _VIEW_ZERO, _VIEW_ADD, _VIEW_ASK, _VIEW_SCALE.   *)
(*                                                                           *)
(* Encoding (that of Beal/beal_sensor_multiplexing.ml: a bare tap is the     *)
(* pair (class function, height), a tap list a multiplicity function).       *)
(* - pull and shift are maps of multisets (beal_wp_multiset_map). The        *)
(*   pullback of a tap b along f is the tap built from                       *)
(*   y |-> beal_wp_bare_tap_f b (f y) on Y (beal_wp_bare_tap_mk Y);          *)
(*   beal_wp_tap_list_pull takes the carrier Y of the result,                *)
(*   beal_wp_tap_list_raise the carrier X (it asks the identity of X).       *)
(* - A view in the plane on X is a (real^2)view with carrier X               *)
(*   (Tensor/rh_price_view_defs.ml, in the prelude); the copies are          *)
(*   rh_view_copy X a f, bottom is rh_view_bot X, the supremum is            *)
(*   rh_view_sup, the map along the scaling by g is                          *)
(*   rh_view_map V (\a. g % a), the height h is beal_cone_up h. The supremum *)
(*   of the copies of the taps of a list is rh_view_join X over the support  *)
(*   of the list (a supremum does not see multiplicities);                   *)
(*   BEAL_WP_TAP_LIST_VIEW_REL unfolds carrier and relation.                 *)
(* - Where only the finiteness of the support is used the hypothesis is      *)
(*   beal_wp_multiset t and not beal_wp_tap_list X t (X does not occur in    *)
(*   the conclusion).                                                        *)
(* - The typing of pull (BEAL_WP_TAP_LIST_PULL) holds for every f;           *)
(*   BEAL_WP_TAP_LIST_PULL_ASK has the hypothesis that f maps Y into X.      *)
(* Inputs: Beal/beal_sensor_multiplexing.ml; Tensor/rh_price_view_defs.ml    *)
(* and Tensor/rh_price_view_basic.ml (in the prelude); beal_cone_up          *)
(* (Beal/beal_cone_sector.ml).                                               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 23 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_multiplexing.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* pull, shift, raise.                                                       *)
(* ------------------------------------------------------------------------- *)

(* The pullback along f: compose every tap with f *)
let beal_wp_tap_list_pull = new_definition
 `beal_wp_tap_list_pull (Y:idx->bool) (f:idx->idx) (t:beal_wp_tap_list) =
    beal_wp_multiset_map
      (\b:beal_wp_bare_tap.
           beal_wp_bare_tap_mk Y (\y. beal_wp_bare_tap_f b (f y))
                                 (beal_wp_bare_tap_h b))
      t`;;

(* The shift by a: heights plus a *)
let beal_wp_tap_list_shift = new_definition
 `beal_wp_tap_list_shift (a:real) (t:beal_wp_tap_list) =
    beal_wp_multiset_map
      (\b:beal_wp_bare_tap. (beal_wp_bare_tap_f b,beal_wp_bare_tap_h b + a))
      t`;;

(* Raise all taps by a constant, and include a full tap at that height *)
let beal_wp_tap_list_raise = new_definition
 `beal_wp_tap_list_raise (X:idx->bool) (t:beal_wp_tap_list) (a:real) =
    beal_wp_tap_list_add (beal_wp_tap_list_ask X (\x:idx. x) a)
                         (beal_wp_tap_list_shift a t)`;;

(* Typing of pull; it holds for every f *)
let BEAL_WP_TAP_LIST_PULL = prove
 (`!Y f t. beal_wp_multiset t
           ==> beal_wp_tap_list Y (beal_wp_tap_list_pull Y f t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_wp_tap_list; beal_wp_tap_list_pull] THEN
  ASM_SMT_TAC[BEAL_WP_MULTISET_MAP; BEAL_WP_MULTISET_MEM_MAP;
    BEAL_WP_BARE_TAP_MK]);;

(* Typing of shift *)
let BEAL_WP_TAP_LIST_SHIFT = prove
 (`!X a t. beal_wp_tap_list X t
           ==> beal_wp_tap_list X (beal_wp_tap_list_shift a t)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_wp_tap_list; beal_wp_tap_list_shift] THEN
  ASM_SMT_TAC[BEAL_WP_MULTISET_MAP; BEAL_WP_MULTISET_MEM_MAP; beal_wp_bare_tap;
    beal_wp_bare_tap_f]);;

(* Typing of raise *)
let BEAL_WP_TAP_LIST_RAISE = prove
 (`!X t a. beal_wp_tap_list X t
           ==> beal_wp_tap_list X (beal_wp_tap_list_raise X t a)`,
  SIMP_TAC[beal_wp_tap_list_raise; BEAL_WP_TAP_LIST_ADD;
           BEAL_WP_TAP_LIST_ASK; BEAL_WP_TAP_LIST_SHIFT]);;

(* pull f is additive *)
let BEAL_WP_TAP_LIST_PULL_ZERO = prove
 (`!Y f. beal_wp_tap_list_pull Y f beal_wp_tap_list_zero =
         beal_wp_tap_list_zero`,
  REWRITE_TAC[beal_wp_tap_list_pull; beal_wp_tap_list_zero;
              BEAL_WP_MULTISET_MAP_ZERO]);;

let BEAL_WP_TAP_LIST_PULL_ADD = prove
 (`!Y f s t.
        beal_wp_multiset s /\ beal_wp_multiset t
        ==> beal_wp_tap_list_pull Y f (beal_wp_tap_list_add s t) =
            beal_wp_tap_list_add (beal_wp_tap_list_pull Y f s)
                                 (beal_wp_tap_list_pull Y f t)`,
  SIMP_TAC[beal_wp_tap_list_pull; beal_wp_tap_list_add;
           BEAL_WP_MULTISET_MAP_ADD]);;

(* shift a is additive *)
let BEAL_WP_TAP_LIST_SHIFT_ZERO = prove
 (`!a. beal_wp_tap_list_shift a beal_wp_tap_list_zero =
       beal_wp_tap_list_zero`,
  REWRITE_TAC[beal_wp_tap_list_shift; beal_wp_tap_list_zero;
              BEAL_WP_MULTISET_MAP_ZERO]);;

let BEAL_WP_TAP_LIST_SHIFT_ADD = prove
 (`!a s t.
        beal_wp_multiset s /\ beal_wp_multiset t
        ==> beal_wp_tap_list_shift a (beal_wp_tap_list_add s t) =
            beal_wp_tap_list_add (beal_wp_tap_list_shift a s)
                                 (beal_wp_tap_list_shift a t)`,
  SIMP_TAC[beal_wp_tap_list_shift; beal_wp_tap_list_add;
           BEAL_WP_MULTISET_MAP_ADD]);;

let BEAL_WP_TAP_LIST_PULL_ASK = prove
 (`!X Y f (g:idx->B) h.
        (!y. y IN Y ==> f y IN X)
        ==> beal_wp_tap_list_pull Y f (beal_wp_tap_list_ask X g h) =
            beal_wp_tap_list_ask Y (\y. g (f y)) h`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_tap_list_pull; beal_wp_tap_list_ask;
    BEAL_WP_MULTISET_MAP_SING; FUN_EQ_THM] THEN
  X_GEN_TAC `b:beal_wp_bare_tap` THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[BEAL_WP_BARE_TAP_MK_EQ; BEAL_WP_BARE_TAP_MK_CLAUSES;
              FUN_EQ_THM] THEN
  ASM_SMT_TAC[]);;

let BEAL_WP_TAP_LIST_SHIFT_ASK = prove
 (`!X a (f:idx->B) h.
        beal_wp_tap_list_shift a (beal_wp_tap_list_ask X f h) =
        beal_wp_tap_list_ask X f (h + a)`,
  REWRITE_TAC[beal_wp_tap_list_shift; beal_wp_tap_list_ask;
    BEAL_WP_MULTISET_MAP_SING; beal_wp_bare_tap_mk; beal_wp_bare_tap_f;
    beal_wp_bare_tap_h]);;

let BEAL_WP_TAP_LIST_SCALE_SHIFT = prove
 (`!t a g.
        beal_wp_multiset t
        ==> beal_wp_tap_list_scale g (beal_wp_tap_list_shift a t) =
            beal_wp_tap_list_shift (g * a) (beal_wp_tap_list_scale g t)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_wp_tap_list_scale; beal_wp_tap_list_shift;
    BEAL_WP_MULTISET_MAP_MAP] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[beal_wp_bare_tap_f; beal_wp_bare_tap_h]);;

let BEAL_WP_TAP_LIST_SCALE_RAISE = prove
 (`!X t a g.
        beal_wp_multiset t
        ==> beal_wp_tap_list_scale g (beal_wp_tap_list_raise X t a) =
            beal_wp_tap_list_raise X (beal_wp_tap_list_scale g t) (g * a)`,
  ASM_SMT_TAC[beal_wp_tap_list_raise; BEAL_WP_TAP_LIST_ASK;
    BEAL_WP_TAP_LIST_MULTISET; beal_wp_tap_list_shift; BEAL_WP_MULTISET_MAP;
    BEAL_WP_TAP_LIST_SCALE_ADD; BEAL_WP_TAP_LIST_SCALE_ASK;
    BEAL_WP_TAP_LIST_SCALE_SHIFT]);;

let BEAL_WP_TAP_LIST_SCALE_PULL = prove
 (`!Y f t g.
        beal_wp_multiset t
        ==> beal_wp_tap_list_scale g (beal_wp_tap_list_pull Y f t) =
            beal_wp_tap_list_pull Y f (beal_wp_tap_list_scale g t)`,
  ASM_SIMP_TAC[beal_wp_tap_list_scale; beal_wp_tap_list_pull;
    BEAL_WP_MULTISET_MAP_MAP; beal_wp_bare_tap_mk; beal_wp_bare_tap_f;
    beal_wp_bare_tap_h]);;

(* ------------------------------------------------------------------------- *)
(* The view of a tap list.                                                   *)
(* ------------------------------------------------------------------------- *)

(* The view: the supremum of the copies of the taps at their heights *)
let beal_wp_tap_list_view = new_definition
 `beal_wp_tap_list_view (X:idx->bool) (t:beal_wp_tap_list) =
    (rh_view_join X {b | ~(t b = 0)}
       (\b. rh_view_copy X (beal_cone_up (beal_wp_bare_tap_h b))
                           (beal_wp_bare_tap_f b))
     :(real^2)view)`;;

(* Carrier and relation of the view *)
let BEAL_WP_TAP_LIST_VIEW_REL = prove
 (`!X t.
        beal_wp_multiset t
        ==> rh_view_carrier (beal_wp_tap_list_view X t) = X /\
            (!s x y.
                rh_view_rel (beal_wp_tap_list_view X t) s x y <=>
                x IN X /\ y IN X /\
                (!b. ~(t b = 0) /\ s = beal_cone_up (beal_wp_bare_tap_h b)
                     ==> beal_wp_bare_tap_f b x = beal_wp_bare_tap_f b y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_wp_multiset] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[beal_wp_tap_list_view; RH_VIEW_REL_JOIN; RH_VIEW_REL_COPY;
               IN_ELIM_THM] THEN
  CONJ_TAC THENL [SET_TAC[]; MESON_TAC[]]);;

let BEAL_WP_TAP_LIST_VIEW_ZERO = prove
 (`!X. beal_wp_tap_list_view X beal_wp_tap_list_zero = rh_view_bot X`,
  REWRITE_TAC[beal_wp_tap_list_view; beal_wp_tap_list_zero; EMPTY_GSPEC;
              RH_VIEW_JOIN_EQ_SUP]);;

let BEAL_WP_TAP_LIST_VIEW_ADD = prove
 (`!X s t.
        beal_wp_multiset s /\ beal_wp_multiset t
        ==> beal_wp_tap_list_view X (beal_wp_tap_list_add s t) =
            rh_view_sup (beal_wp_tap_list_view X s)
                        (beal_wp_tap_list_view X t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_wp_multiset (beal_wp_tap_list_add s t)` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_wp_tap_list_add; BEAL_WP_MULTISET_ADD];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_SUP; BEAL_WP_TAP_LIST_VIEW_REL;
    beal_wp_tap_list_add]);;

let BEAL_WP_TAP_LIST_VIEW_ASK = prove
 (`!X (f:idx->B) h.
        beal_wp_tap_list_view X (beal_wp_tap_list_ask X f h) =
        rh_view_copy X (beal_cone_up h) f`,
  REPEAT GEN_TAC THEN
  MP_TAC(MATCH_MP BEAL_WP_TAP_LIST_MULTISET
   (SPEC_ALL BEAL_WP_TAP_LIST_ASK)) THEN
  SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_COPY; BEAL_WP_TAP_LIST_VIEW_REL] THEN
  ASM_SMT_TAC[beal_wp_tap_list_ask;
    BEAL_WP_BARE_TAP_MK_CLAUSES; FUN_EQ_THM]);;

let BEAL_WP_TAP_LIST_VIEW_SCALE = prove
 (`!X t g.
        beal_wp_multiset t
        ==> beal_wp_tap_list_view X (beal_wp_tap_list_scale g t) =
            rh_view_map (beal_wp_tap_list_view X t) (\a. g % a)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_MAP; BEAL_WP_TAP_LIST_VIEW_REL;
    beal_wp_tap_list_scale; BEAL_WP_MULTISET_MAP; BEAL_WP_MULTISET_MEM_MAP;
    beal_wp_bare_tap_f; beal_wp_bare_tap_h] THEN
  ASM_SMT_TAC[BEAL_CONE_UP_MUL]);;

type_invention_error := false;;
