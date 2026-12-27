(* ========================================================================= *)
(* A lower bound by reflection: the tap view of a trial slides to its        *)
(* reflection in the origin, and the cost at the midpoint (all taps at the   *)
(* origin) is zero; so minus the price of the reflected trial is a lower     *)
(* bound of the price of the trial (used for the boundedness of the prices   *)
(* in the empirical product formula).                                        *)
(*                                                                           *)
(*   BEAL_GAUSS_SLIDE_VIEW           the bodies of the images of a view      *)
(*                                   under two maps slide to the body of the *)
(*                                   image under their interpolation         *)
(*   BEAL_GAUSS_TRIAL_VIEW_LE_PRICE  the cost of the tap view of a trial is  *)
(*                                   at most the price of the trial          *)
(*   BEAL_GAUSS_TRIAL_MIRROR         the lower bound by reflection           *)
(*                                                                           *)
(* Encoding (views: Tensor/rh_price_view_defs.ml; bodies of views,           *)
(* beal_cone_body_slide, cost: Beal/beal_cone_tap.ml,                        *)
(* Beal/beal_cone_price.ml; trials and their prices:                         *)
(* Beal/beal_gauss_trial.ml, Beal/beal_gauss_valid.ml).                      *)
(* - A price model is L:beal_pm with beal_cone_price_model L; a view on X is *)
(*   V with rh_view_carrier V = X; its image under f:real^2->real^2 is       *)
(*   rh_view_map V f; the interpolation of f and g is                        *)
(*   \x. (&1 - t) % f x + t % g x; the slide is beal_cone_body_slide L t X.  *)
(* - A price is p:beal_pmb, its price model is p itself; the cost of the tap *)
(*   view in the environment of the trial is                                 *)
(*   beal_cone_body_cost p X (beal_cone_body_view p X (tap tt)) (env tt);    *)
(*   the reflected trial is beal_gauss_trial_scale tt (-- &1).               *)
(* - The cost laws: the proofs of BEAL_GAUSS_TRIAL_VIEW_LE_PRICE and         *)
(*   BEAL_GAUSS_TRIAL_MIRROR use BEAL_CONE_COSTS_COST_MONO                   *)
(*   (Beal/beal_cone_costs_b.ml) and the laws BEAL_CONE_COSTS_COST_SLIDE,    *)
(*   BEAL_CONE_COSTS_COST_TAP_ZERO of Beal/beal_cone.ml.                     *)
(* - The typing is explicit: the price model, FINITE X, the carrier of the   *)
(*   view, FINITE nu, ~(X = {}), the trial, the arena.                       *)
(* - The coordinate of a view at a site is rh_view_coord                     *)
(*   (Tensor/rh_price_view_expansion.ml).                                    *)
(* Inputs: Beal/beal_gauss_scale.ml (through it Beal/beal_gauss_valid.ml:    *)
(* beal_gauss_trial_body, BEAL_GAUSS_TRIAL_BODY_SEP, beal_gauss_trial_price, *)
(* and Beal/beal_gauss_trial.ml: beal_gauss_trial_scale), Beal/beal_cone.ml  *)
(* (the cost laws), Beal/beal_cone_costs_b.ml                                *)
(* (BEAL_CONE_COSTS_COST_MONO).                                              *)
(* Lemmas of the proofs: BEAL_GAUSS_MIRROR_VIEW_JOIN, _TAP_SEP, _MAP_ZERO.   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_gauss_scale.ml";;
needs "Beal/beal_cone.ml";;
needs "Beal/beal_cone_costs_b.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* A view is the join of the copies of its coordinates at the sites of its   *)
(* support (for BEAL_GAUSS_SLIDE_VIEW)                                       *)
let BEAL_GAUSS_MIRROR_VIEW_JOIN = prove
 (`!V:(S)view.
        V = rh_view_join (rh_view_carrier V) (rh_view_supp V)
              (\a. rh_view_copy (rh_view_carrier V) a (rh_view_coord V a))`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_JOIN; RH_VIEW_FINITE_SUPP;
    RH_VIEW_REL_COPY; RH_VIEW_REL_IN; RH_VIEW_COORD_EQ_IFF;
    RH_VIEW_REL_OF_NOT_MEM]);;

(* The bodies of the images of a view under two maps of the plane slide to   *)
(* the body of the image under their interpolation                           *)
let BEAL_GAUSS_SLIDE_VIEW = prove
 (`!(L:beal_pm) X (V:(real^2)view) f g t.
        beal_cone_price_model L /\ FINITE X /\ rh_view_carrier V = X
        ==> beal_cone_body_slide L t X
              (beal_cone_body_view L X (rh_view_map V f))
              (beal_cone_body_view L X (rh_view_map V g))
              (beal_cone_body_view L X
                 (rh_view_map V (\x. (&1 - t) % f x + t % g x)))`,
  ASM_SMT_TAC[BEAL_GAUSS_MIRROR_VIEW_JOIN; RH_VIEW_MAP_JOIN; RH_VIEW_FINITE_SUPP;
    RH_VIEW_MAP_COPY; BEAL_CONE_BODY_VIEW_JOIN; RH_VIEW_REL_COPY;
    beal_cone_body_tap; BEAL_CONE_BODY_SLIDE_SUM; BEAL_CONE_BODY_SLIDE_TAP]);;

(* The tap view of a trial separates                                         *)
let BEAL_GAUSS_MIRROR_TAP_SEP = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial).
        beal_gauss_trial ka nu X tt
        ==> rh_view_separates (beal_gauss_trial_tap tt)`,
  ASM_SMT_TAC[rh_view_separates; BEAL_GAUSS_TRIAL_SEP; RH_VIEW_REL_IN;
    BEAL_GAUSS_TRIAL_TAP]);;

let BEAL_GAUSS_TRIAL_VIEW_LE_PRICE = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial) a (p:beal_pmb) w.
        FINITE nu /\ FINITE X /\ ~(X = {}) /\ beal_gauss_trial ka nu X tt /\
        beal_cone_price_model p /\
        beal_gauss_arena ka (beal_cone_pm_ring p) a
        ==> beal_cone_body_cost p X
              (beal_cone_body_view p X (beal_gauss_trial_tap tt))
              (beal_gauss_trial_env tt) <=
            beal_gauss_trial_price ka nu tt a p w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_TRIAL_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_TRIAL_TAP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_TRIAL_ENV) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_TRIAL_FIN_S) THEN
  ASM_SMT_TAC[BEAL_GAUSS_MIRROR_TAP_SEP; beal_gauss_trial_price;
    BEAL_CONE_COSTS_COST_MONO; BEAL_CONE_BODY_VIEW; BEAL_CONE_BODY_SEP_VIEW;
    BEAL_GAUSS_TRIAL_BODY; BEAL_GAUSS_TRIAL_BODY_SEP; beal_gauss_trial_body;
    BEAL_CONE_BODY_LE_ADD; BEAL_CONE_BODY_SUM; BEAL_CONE_LEG_AT_SITE;
    BEAL_GAUSS_TRIAL_LEG]);;

(* The image of a separating view under the constant map 0 is the copy of    *)
(* the identity at the origin (for BEAL_GAUSS_TRIAL_MIRROR)                  *)
let BEAL_GAUSS_MIRROR_MAP_ZERO = prove
 (`!V:(real^2)view.
        rh_view_separates V
        ==> rh_view_map V (\a:real^2. (vec 0):real^2) =
            rh_view_copy (rh_view_carrier V) (vec 0) (\x:idx. x)`,
  ASM_SMT_TAC[rh_view_separates; RH_VIEW_EXT; RH_VIEW_REL_MAP; RH_VIEW_REL_COPY;
    RH_VIEW_REFL]);;

let BEAL_GAUSS_TRIAL_MIRROR = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial) a (p:beal_pmb) w.
        FINITE nu /\ FINITE X /\ ~(X = {}) /\ beal_gauss_trial ka nu X tt /\
        beal_cone_price_model p /\
        beal_gauss_arena ka (beal_cone_pm_ring p) a
        ==> --(beal_gauss_trial_price ka nu (beal_gauss_trial_scale tt (-- &1))
                                      a p w) <=
            beal_gauss_trial_price ka nu tt a p w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_TRIAL_TAP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_TRIAL_ENV) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_MIRROR_TAP_SEP) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `-- &1` o MATCH_MP BEAL_GAUSS_TRIAL_SCALE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_MIRROR_TAP_SEP o check (free_in
    `beal_gauss_trial_scale (tt:beal_gtrial) (-- &1)` o concl)) THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_TRIAL_VIEW_LE_PRICE) THEN
  MP_TAC(ISPECL
   [`ka:A ring`; `nu:idx->bool`; `X:idx->bool`;
    `beal_gauss_trial_scale (tt:beal_gtrial) (-- &1)`;
    `a:beal_arena`; `p:beal_pmb`; `w:idx->real`]
   BEAL_GAUSS_TRIAL_VIEW_LE_PRICE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`p:beal_pmb`; `X:idx->bool`; `beal_gauss_trial_tap (tt:beal_gtrial)`;
    `\x:real^2. x`; `\a:real^2. -- &1 % a`; `&1 / &2`]
   BEAL_GAUSS_SLIDE_VIEW) THEN
  ASM_REWRITE_TAC[RH_VIEW_MAP_ID] THEN
  SUBGOAL_THEN
   `(\x:real^2. (&1 - &1 / &2) % x + &1 / &2 % (-- &1 % x)) =
    (\x. (vec 0):real^2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_GAUSS_MIRROR_MAP_ZERO; beal_cone_body_tap;
    BEAL_CONE_COSTS_COST_SLIDE; BEAL_CONE_COSTS_COST_TAP_ZERO;
    BEAL_CONE_BODY_SEP_TAP; BEAL_CONE_BODY_SEP_VIEW; RH_VIEW_REL_MAP;
    BEAL_GAUSS_TRIAL_SCALE_CLAUSES]);;

type_invention_error := false;;
