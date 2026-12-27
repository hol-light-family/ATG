(* ========================================================================= *)
(* The width increment across reflected pages (ERH paper). For a price on    *)
(* the two pages inducing the plane price on each page with extremal tip     *)
(* separation 2, the width of the first-page copy of K1 with the reveal      *)
(* site on page two is at least the flat width of K1 plus the mixed          *)
(* increment of the axis site (RH_REFLECTION_MIRROR_MIXED_LE; by the         *)
(* isometric strip chart, the flat law and submodularity in the CAT(0) hull  *)
(* of the price).                                                            *)
(*                                                                           *)
(*   rh_reflection_mirror_reveal_site   the reveal site (-1,1)               *)
(*   rh_reflection_mirror_reflected     the point (-1,-1)                    *)
(*   rh_reflection_mirror_axis_site tc  the axis site (tc - 1, 0)            *)
(*   rh_reflection_mirror_mixed tc K0 K1   the mixed increment of the axis   *)
(*           site: its flat width increment over K1 minus that over K0 with  *)
(*           the point (-1,-1)                                               *)
(*                                                                           *)
(* Encoding (RH/rh_reflection_mirror_data.ml,                                *)
(* RH/rh_reflection_mirror_strip.ml, RH/rh_reflection_mirror_width_law.ml,   *)
(* Tensor/rh_tensor_rate_price_laws.ml).                                     *)
(* - The cutoff is tc; the holding sets and the controls are sets of real^2  *)
(*   (finite by rh_reflection_mirror_mirror_data); the flat width is         *)
(*   tr_tensor_flat_width.                                                   *)
(* - RH_REFLECTION_MIRROR_MIXED_LE: p and q are log prices on real^2 and on  *)
(*   real^2+real^2 (see RH/rh_reflection_mirror_pages.ml for the page        *)
(*   sites); that the distance of p is the Euclidean one is                  *)
(*   tr_schanuel_tensor_price_price_d k p a b = dist(a,b); that q induces p  *)
(*   on the first page is equality of the extensional prices                 *)
(*   tr_schanuel_tensor_price_price_pull k q rh_reflection_mirror_page1 and  *)
(*   p; the first-page copy of K1 is IMAGE rh_reflection_mirror_page1 K1.    *)
(* - No statement has the hull law or a law of widths as a hypothesis. The   *)
(*   proof of RH_REFLECTION_MIRROR_MIXED_LE cites the hull law               *)
(*   RH_TENSOR_RATE_PRICE_HULL of RH/rh_tensor_rate_convexity.ml (which      *)
(*   this file also needs) for its conjunct rh_tensor_rate_price_hull_hull,  *)
(*   at the hull type of the sites real^2+real^2; the proof names that type  *)
(*   in full. It also cites RH_REFLECTION_MIRROR_WIDTH_LAW_IMAGE of          *)
(*   RH/rh_reflection_mirror_mean_width.ml (which this file loads). The      *)
(*   proof of RH_REFLECTION_MIRROR_CROSS_MIXED_LE_OF_ISOMETRY cites the      *)
(*   width law RH_REFLECTION_MIRROR_MAIN_WIDTH_LAW of the same file (for its *)
(*   conjuncts rh_reflection_mirror_width_law_mono and                       *)
(*   rh_reflection_mirror_width_law_flat) and the laws derived from it       *)
(*   there, RH_REFLECTION_MIRROR_WIDTH_LAW_INCREMENT and                     *)
(*   RH_REFLECTION_MIRROR_WIDTH_LAW_PLANE_IMAGE.                             *)
(* - RH_REFLECTION_MIRROR_CROSS_MIXED_LE_OF_ISOMETRY is internal to the      *)
(*   proof.                                                                  *)
(* - RH_REFLECTION_MIRROR_REFL_Y_REFLECTED: rh_reflection_mirror_refl_y      *)
(*   takes the point (-1,-1) to the reveal site.                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_mirror_strip.ml";;
needs "RH/rh_reflection_mirror_data.ml";;
needs "RH/rh_reflection_mirror_width_law.ml";;
needs "Tensor/rh_tensor_rate_price_laws.ml";;
needs "RH/rh_reflection_mirror_mean_width.ml";;
needs "RH/rh_tensor_rate_convexity.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_reflection_mirror_reveal_site = new_definition
 `rh_reflection_mirror_reveal_site = vector[-- &1; &1]:real^2`;;

let rh_reflection_mirror_reflected = new_definition
 `rh_reflection_mirror_reflected = vector[-- &1; -- &1]:real^2`;;

let RH_REFLECTION_MIRROR_REFL_Y_REFLECTED = prove
 (`rh_reflection_mirror_refl_y rh_reflection_mirror_reflected =
   rh_reflection_mirror_reveal_site`,
  ASM_SMT_TAC[rh_reflection_mirror_refl_y; rh_reflection_mirror_reflected;
    rh_reflection_mirror_reveal_site; VECTOR_2]);;

let rh_reflection_mirror_axis_site = new_definition
 `rh_reflection_mirror_axis_site (tc:real) = vector[tc - &1; &0]:real^2`;;

let rh_reflection_mirror_mixed = new_definition
 `rh_reflection_mirror_mixed (tc:real) (K0:real^2->bool) (K1:real^2->bool) =
    tr_tensor_flat_width (rh_reflection_mirror_axis_site tc INSERT K1) -
    tr_tensor_flat_width K1 -
    (tr_tensor_flat_width
       (rh_reflection_mirror_axis_site tc INSERT
        (rh_reflection_mirror_reflected INSERT K0)) -
     tr_tensor_flat_width (rh_reflection_mirror_reflected INSERT K0))`;;

let RH_REFLECTION_MIRROR_MIRROR_DATA_CONTROLS = prove
 (`!tc K0 K1 (S:real^2->bool).
        rh_reflection_mirror_mirror_data tc K0 K1 S
        ==> rh_reflection_mirror_controls S`,
  REPEAT GEN_TAC THEN
  ASM_SMT_TAC[rh_reflection_mirror_mirror_data; rh_reflection_mirror_controls;
    VECTOR_2]);;

(* The isometric form of RH_REFLECTION_MIRROR_MIXED_LE: f and g are          *)
(* isometric copies of the plane in the hull, agreeing on S, with tip        *)
(* separation 2.                                                             *)
let RH_REFLECTION_MIRROR_CROSS_MIXED_LE_OF_ISOMETRY = prove
 (`!(k:A ring) tc K0 K1 (S:real^2->bool) (m:T metric) (r:(T)layout#(idx->A)->real)
    (f:real^2->T) (g:real^2->T).
     rh_reflection_mirror_mirror_data tc K0 K1 S /\
     tr_schanuel_cat_space m /\ tr_schanuel_tensor_price_is_price k r /\
     (!a b. a IN mspace m /\ b IN mspace m
            ==> tr_schanuel_tensor_price_price_d k r a b = mdist m (a,b)) /\
     (!x. f x IN mspace m) /\ (!x y. mdist m (f x,f y) = dist(x,y)) /\
     (!x. g x IN mspace m) /\ (!x y. mdist m (g x,g y) = dist(x,y)) /\
     (!x. x IN S ==> f x = g x) /\
     mdist m (f rh_reflection_mirror_tip,g rh_reflection_mirror_tip) = &2
     ==> rh_reflection_mirror_mixed tc K0 K1 + tr_tensor_flat_width K1 <=
         rh_reflection_mirror_wid k r
           (g rh_reflection_mirror_reveal_site INSERT IMAGE f K1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [rh_reflection_mirror_mirror_data]) THEN
  MP_TAC(ISPECL [`m:T metric`; `f:real^2->T`; `g:real^2->T`; `a:real`; `b:real`]
    RH_REFLECTION_MIRROR_STRIP_CHART) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `chart:real^2->T` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `rh_reflection_mirror_reflected IN rh_reflection_mirror_vertical a b /\
    rh_reflection_mirror_axis_site tc IN rh_reflection_mirror_vertical a b /\
    K0 SUBSET rh_reflection_mirror_vertical a b`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rh_reflection_mirror_vertical; IN_ELIM_THM; SUBSET;
                rh_reflection_mirror_reflected; rh_reflection_mirror_axis_site;
                VECTOR_2] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!As. FINITE As /\ As SUBSET rh_reflection_mirror_vertical a b
         ==> rh_reflection_mirror_wid (k:A ring) r (IMAGE (chart:real^2->T) As) =
             tr_tensor_flat_width As`
  (LABEL_TAC "chartw") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `r:(T)layout#(idx->A)->real`;
      `rh_reflection_mirror_vertical a b`; `chart:real^2->T`; `As:real^2->bool`]
      (REWRITE_RULE[rh_reflection_mirror_width_law_flat]
        (el 5 (CONJUNCTS(REWRITE_RULE[rh_reflection_mirror_width_law]
          (INST_TYPE [`:T`,`:S`] RH_REFLECTION_MIRROR_MAIN_WIDTH_LAW)))))) THEN
    ASM_SIMP_TAC[RH_REFLECTION_MIRROR_CONVEX_VERTICAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!As. FINITE As
         ==> rh_reflection_mirror_wid (k:A ring) r (IMAGE (f:real^2->T) As) =
             tr_tensor_flat_width As`
  (LABEL_TAC "fw") THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_WIDTH_LAW_PLANE_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(chart:real^2->T) rh_reflection_mirror_reflected =
                g rh_reflection_mirror_reveal_site /\
                chart (rh_reflection_mirror_axis_site tc) =
                f (rh_reflection_mirror_axis_site tc) /\
                IMAGE chart K0 = IMAGE f K0`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_REFL_Y_REFLECTED; rh_reflection_mirror_reflected;
     VECTOR_2; rh_reflection_mirror_axis_site; IMAGE_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[rh_reflection_mirror_mixed] THEN
  ABBREV_TAC `D = (f:real^2->T) (rh_reflection_mirror_axis_site tc)` THEN
  ABBREV_TAC `V = (g:real^2->T) rh_reflection_mirror_reveal_site` THEN
  REMOVE_THEN "fw" (fun th ->
    MP_TAC(SPEC `rh_reflection_mirror_axis_site tc INSERT K1` th) THEN
    MP_TAC(SPEC `K1:real^2->bool` th)) THEN
  REMOVE_THEN "chartw" (fun th ->
    MP_TAC(SPEC `rh_reflection_mirror_axis_site tc INSERT
                 (rh_reflection_mirror_reflected INSERT K0)` th) THEN
    MP_TAC(SPEC `rh_reflection_mirror_reflected INSERT K0` th)) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; INSERT_SUBSET; IMAGE_CLAUSES] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(T)layout#(idx->A)->real`;
    `V INSERT IMAGE (f:real^2->T) K0`; `V INSERT IMAGE (f:real^2->T) K1`; `D:T`]
    RH_REFLECTION_MIRROR_WIDTH_LAW_INCREMENT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; NOT_INSERT_EMPTY] THEN
    MATCH_MP_TAC(SET_RULE
      `s SUBSET t ==> ((v:T) INSERT IMAGE (f:real^2->T) s) SUBSET
                      (v INSERT IMAGE f t)`) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `r:(T)layout#(idx->A)->real`;
    `D INSERT IMAGE (f:real^2->T) K1`; `D INSERT V INSERT IMAGE (f:real^2->T) K1`]
    (REWRITE_RULE[rh_reflection_mirror_width_law_mono]
      (el 3 (CONJUNCTS(REWRITE_RULE[rh_reflection_mirror_width_law]
        (INST_TYPE [`:T`,`:S`] RH_REFLECTION_MIRROR_MAIN_WIDTH_LAW)))))) THEN
  ASM_SMT_TAC[FINITE_INSERT; FINITE_IMAGE]);;

let RH_REFLECTION_MIRROR_MIXED_LE = prove
 (`!(k:A ring) tc K0 K1 (S:real^2->bool) (p:(real^2)layout#(idx->A)->real)
    (q:(real^2+real^2)layout#(idx->A)->real).
        rh_reflection_mirror_mirror_data tc K0 K1 S /\
        tr_schanuel_tensor_price_is_price k p /\
        (!a b. tr_schanuel_tensor_price_price_d k p a b = dist(a,b)) /\
        tr_schanuel_tensor_price_is_price k q /\
        tr_schanuel_tensor_price_price_pull k q rh_reflection_mirror_page1 = p /\
        tr_schanuel_tensor_price_price_pull k q (rh_reflection_mirror_page2 S) =
        p /\
        tr_schanuel_tensor_price_price_d k q
          (rh_reflection_mirror_page1 rh_reflection_mirror_tip)
          (rh_reflection_mirror_page2 S rh_reflection_mirror_tip) = &2
        ==> rh_reflection_mirror_mixed tc K0 K1 + tr_tensor_flat_width K1 <=
            rh_reflection_mirror_wid k q
              (rh_reflection_mirror_page2 S rh_reflection_mirror_reveal_site
               INSERT IMAGE rh_reflection_mirror_page1 K1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `q:(real^2+real^2)layout#(idx->A)->real`]
    (REWRITE_RULE[rh_tensor_rate_price_hull_hull]
      (CONJUNCT1(REWRITE_RULE[rh_tensor_rate_price_hull]
        (INST_TYPE [`:real^2+real^2`,`:S`] RH_TENSOR_RATE_PRICE_HULL))))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `m:((((real^2+real^2->bool)#num)->
        ((real^2+real^2)tr_schanuel_cube_geodesic_term->bool))->bool)metric`
   (X_CHOOSE_THEN
     `r:((((real^2+real^2->bool)#num)->
          ((real^2+real^2)tr_schanuel_cube_geodesic_term->bool))->bool)layout#
        (idx->A)->real`
    (X_CHOOSE_THEN
      `i:real^2+real^2->
         (((real^2+real^2->bool)#num)->
          ((real^2+real^2)tr_schanuel_cube_geodesic_term->bool))->bool`
      STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!a b. mdist m
           ((i:real^2+real^2->
               (((real^2+real^2->bool)#num)->
                ((real^2+real^2)tr_schanuel_cube_geodesic_term->bool))->bool)
            a,i b) =
          tr_schanuel_tensor_price_price_d (k:A ring) q a b`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. FINITE X
        ==> rh_reflection_mirror_wid (k:A ring) q X =
            rh_reflection_mirror_wid k r
             (IMAGE
               (i:real^2+real^2->
                 (((real^2+real^2->bool)#num)->
                  ((real^2+real^2)tr_schanuel_cube_geodesic_term->bool))->bool)
               X)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_WIDTH_LAW_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (K1:real^2->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `rh_reflection_mirror_mirror_data tc K0 K1 (S:real^2->bool)` THEN
    SIMP_TAC[rh_reflection_mirror_mirror_data];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; IMAGE_CLAUSES; GSYM IMAGE_o] THEN
  MP_TAC(ISPECL
   [`(i:real^2+real^2->
        (((real^2+real^2->bool)#num)->
         ((real^2+real^2)tr_schanuel_cube_geodesic_term->bool))->bool) o
     rh_reflection_mirror_page1`;
    `(i:real^2+real^2->
        (((real^2+real^2->bool)#num)->
         ((real^2+real^2)tr_schanuel_cube_geodesic_term->bool))->bool) o
     rh_reflection_mirror_page2 S`]
    (GENL [`f:real^2->T`; `g:real^2->T`]
      (SPEC_ALL RH_REFLECTION_MIRROR_CROSS_MIXED_LE_OF_ISOMETRY))) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL;
    RH_REFLECTION_MIRROR_PAGE_EQ]);;
