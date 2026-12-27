(* ========================================================================= *)
(* The inner laboratory series of a local model, the leg of weighted power   *)
(* queries, the query device (a tap at the floor a and the power leg at the  *)
(* site c) as a probe, the scalar query and the scalar capacity (the         *)
(* potential).                                                               *)
(*                                                                           *)
(*   beal_lm_series Lm                the series                             *)
(*                                    (beal_lm_u,(\i. beal_lm_pm Lm))        *)
(*   beal_lm_power_leg Lm X S u x     the sum over the coordinates d of the  *)
(*                                    power legs of u^(w d) * x d z          *)
(*   beal_lm_query_leg Lm S s i       the leg of weighted power queries      *)
(*   beal_lm_query_body Lm S a c s i  the query device: the tap at a plus    *)
(*                                    the query leg at the site c            *)
(*   beal_lm_query Lm si S a c s      the query device as a probe            *)
(*                                    (unfolded: BEAL_LM_QUERY_DEF)          *)
(*   beal_lm_ask Lm si a c s          the scalar query                       *)
(*   beal_lm_pot Lm si h s            the scalar capacity (the potential)    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A local model is Lm:beal_lm with beal_lm_local_model p Lm               *)
(*   (Beal/beal_local_model.ml); the index type is (B)beal_lm_iota, with the *)
(*   net beal_lm_u, and the laboratory is beal_lm_pm Lm. The series of the   *)
(*   probe calculus over this index type and this field is the pair          *)
(*   beal_lm_series Lm : ((B)beal_lm_iota)net#((B)beal_lm_iota->beal_pmb)    *)
(*   (the type abbreviations beal_series, beal_pc_world, beal_val,           *)
(*   beal_probe are over the type variables A, I: here A is B and I is       *)
(*   (B)beal_lm_iota, so a world of the series is a variable                 *)
(*   W:(B,(B)beal_lm_iota)beal_pc_world).                                    *)
(* - A shape is a code (Beal/beal_profile_shape.ml). The carrier of the      *)
(*   shape S over the ring beal_lm_r Lm i is                                 *)
(*   beal_prof_shape_x S (beal_lm_r Lm i), a finite set of idx, and the      *)
(*   family of groups of a query is                                          *)
(*   \i. beal_prof_shape_xgroup S (beal_lm_r Lm i). The coordinates are      *)
(*   indexed by {d | d < beal_prof_shape_dim S}; the coordinate d of x in    *)
(*   the carrier is beal_prof_shape_vec S (beal_lm_r Lm i) x d.              *)
(* - beal_lm_ask is the query of the shape Beal_shape_id, a probe on the     *)
(*   rings beal_lm_r Lm i; its family of groups is written                   *)
(*   \i. ring_additive_group (beal_lm_r Lm i) in every statement (it is the  *)
(*   family of the query at Beal_shape_id: BEAL_LM_ASK_GROUPS_EQ, from       *)
(*   BEAL_PROF_SHAPE_ID_X).                                                  *)
(* - beal_lm_power_leg: X is the carrier of the leg; x:num->idx->B is used   *)
(*   at d below the dimension and z in X only (BEAL_LM_POWER_LEG_CONGR). The *)
(*   sum of legs is beal_cone_leg_sum, the power leg beal_cone_leg_power of  *)
(*   Beal/beal_degree_power.ml; u^(w d) * x d z is written with ring_mul and *)
(*   ring_pow of the field beal_cone_pm_ring (beal_lm_pm Lm), the weight w d *)
(*   being beal_prof_shape_w S d.                                            *)
(* - beal_lm_query_body: the tap of the identity at a is                     *)
(*   beal_cone_body_tap .. a (\x. x), the leg M at the site c is             *)
(*   beal_cone_leg_at_site .. M c, the sum of bodies is beal_cone_body_add.  *)
(* - beal_lm_query: the probe of a family of bodies is                       *)
(*   beal_pc_probe_of_body; the family of bodies is                          *)
(*   beal_lm_query_body Lm S a c s : (B)beal_lm_iota->beal_body.             *)
(* - beal_lm_pot: the standard part is beal_asym_st beal_lm_u applied to the *)
(*   representative of the capacity (beal_asym_st is invariant under         *)
(*   beal_asym_eq: BEAL_ASYM_ST of Beal/beal_asymptotic.ml); the floor is    *)
(*   vec 0 and the site is beal_cone_up h.                                   *)
(* Typing theorems: BEAL_LM_SERIES_CLAUSES (the components of the series),   *)
(* BEAL_LM_SERIES (it is a series), BEAL_LM_QUERY_GROUPS, BEAL_LM_ASK_GROUPS *)
(* (the families of groups are finite abelian groups),                       *)
(* BEAL_LM_ASK_GROUPS_EQ, BEAL_LM_POWER_LEG, BEAL_LM_POWER_LEG_CONGR,        *)
(* BEAL_LM_QUERY_LEG (legs), BEAL_LM_QUERY_BODY (a body), BEAL_LM_QUERY,     *)
(* BEAL_LM_ASK (probes); the last two from BEAL_PC_PROBE_OF_BODY of          *)
(* Beal/beal_probe_calculus_tensor_action.ml, and BEAL_LM_QUERY_GROUPS from  *)
(* BEAL_PROF_SHAPE_XGROUP.                                                   *)
(* Inputs: Beal/beal_local_model.ml, Beal/beal_profile_shape.ml (it loads    *)
(* Beal/beal_lib_witt.ml), Beal/beal_probe_calculus_tensor_action.ml (with   *)
(* it Beal/beal_probe_calculus_definitions.ml, the public constants of the   *)
(* probe calculus), Beal/beal_degree_power.ml (beal_cone_pm_scl,             *)
(* beal_cone_leg_power, beal_cone_leg_sum); through them                     *)
(* Beal/beal_cone_tap.ml, Beal/beal_cone_at_site.ml and                      *)
(* Beal/beal_asymptotic.ml.                                                  *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_local_model.ml";;
needs "Beal/beal_profile_shape.ml";;
needs "Beal/beal_probe_calculus_tensor_action.ml";;
needs "Beal/beal_degree_power.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

let beal_lm_series = new_definition
 `beal_lm_series (Lm:beal_lm) =
    (beal_lm_u:((B)beal_lm_iota)net),(\i:(B)beal_lm_iota. beal_lm_pm Lm)`;;

let beal_lm_power_leg = new_definition
 `beal_lm_power_leg (Lm:beal_lm) (X:idx->bool) (S:beal_shape) (u:B)
                    (x:num->idx->B) =
    beal_cone_leg_sum (beal_lm_pm Lm) X {d | d < beal_prof_shape_dim S}
      (\d. beal_cone_leg_power (beal_lm_pm Lm) X
             (\z. ring_mul (beal_cone_pm_ring (beal_lm_pm Lm))
                    (ring_pow (beal_cone_pm_ring (beal_lm_pm Lm)) u
                              (beal_prof_shape_w S d))
                    (x d z)))`;;

let beal_lm_query_leg = new_definition
 `beal_lm_query_leg (Lm:beal_lm) (S:beal_shape) (s:real)
                    (i:(B)beal_lm_iota) =
    beal_lm_power_leg Lm (beal_prof_shape_x S (beal_lm_r Lm i)) S
      (beal_cone_pm_scl (beal_lm_pm Lm) s)
      (\d x. beal_lm_lift Lm i
               (beal_prof_shape_vec S (beal_lm_r Lm i) x d))`;;

let beal_lm_query_body = new_definition
 `beal_lm_query_body (Lm:beal_lm) (S:beal_shape) (a:real^2) (c:real^2)
                     (s:real) (i:(B)beal_lm_iota) =
    beal_cone_body_add (beal_lm_pm Lm)
      (beal_prof_shape_x S (beal_lm_r Lm i))
      (beal_cone_body_tap (beal_lm_pm Lm)
         (beal_prof_shape_x S (beal_lm_r Lm i)) a (\x:idx. x))
      (beal_cone_leg_at_site (beal_lm_pm Lm)
         (beal_prof_shape_x S (beal_lm_r Lm i))
         (beal_lm_query_leg Lm S s i) c)`;;

let beal_lm_query = new_definition
 `beal_lm_query (Lm:beal_lm) (si:beal_sector) (S:beal_shape) (a:real^2)
                (c:real^2) (s:real) =
    beal_pc_probe_of_body (beal_lm_series Lm) si
      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
      (beal_lm_query_body Lm S a c s)`;;

let beal_lm_ask = new_definition
 `beal_lm_ask (Lm:beal_lm) (si:beal_sector) (a:real^2) (c:real^2) (s:real) =
    beal_lm_query Lm si Beal_shape_id a c s`;;

let beal_lm_pot = new_definition
 `beal_lm_pot (Lm:beal_lm) (si:beal_sector) (h:real) (s:real) =
    beal_asym_st (beal_lm_u:((B)beal_lm_iota)net)
      (beal_pc_probe_cap (beal_lm_series Lm) si
         (\i. ring_additive_group (beal_lm_r Lm i))
         (beal_lm_ask Lm si (vec 0) (beal_cone_up h) s) (vec 0))`;;

(* ------------------------------------------------------------------------- *)
(* Typing, and the unfolding BEAL_LM_QUERY_DEF.                              *)
(* ------------------------------------------------------------------------- *)

(* the series: components and typing *)
let BEAL_LM_SERIES_CLAUSES = prove
 (`!(Lm:beal_lm).
        FST (beal_lm_series Lm) = beal_lm_u /\
        (!i. SND (beal_lm_series Lm) i = beal_lm_pm Lm)`,
  REWRITE_TAC[beal_lm_series]);;

let BEAL_LM_SERIES = prove
 (`!p (Lm:beal_lm).
        beal_lm_local_model p Lm ==> beal_pc_series (beal_lm_series Lm)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_lm_series; BEAL_PC_SERIES_PAIR; BEAL_LM_U] THEN
  ASM_MESON_TAC[BEAL_LM_PM]);;

(* the groups of the queries are finite abelian groups                       *)
let BEAL_LM_QUERY_GROUPS = prove
 (`!p (Lm:beal_lm) S.
        beal_lm_local_model p Lm
        ==> beal_pc_groups (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pc_groups] THEN
  X_GEN_TAC `i:(B)beal_lm_iota` THEN
  REWRITE_TAC[BEAL_PROF_SHAPE_XGROUP] THEN
  MATCH_MP_TAC BEAL_PROF_SHAPE_X_FINITE THEN
  ASM_MESON_TAC[BEAL_LM_FINITE]);;

(* at Beal_shape_id: the additive groups and the carriers of the rings *)
let BEAL_LM_ASK_GROUPS_EQ = prove
 (`!(Lm:beal_lm).
        (\i. beal_prof_shape_xgroup Beal_shape_id (beal_lm_r Lm i)) =
        (\i. ring_additive_group (beal_lm_r Lm i)) /\
        (!i. beal_prof_shape_x Beal_shape_id (beal_lm_r Lm i) =
             ring_carrier (beal_lm_r Lm i))`,
  REWRITE_TAC[BEAL_PROF_SHAPE_ID_X]);;

let BEAL_LM_ASK_GROUPS = prove
 (`!p (Lm:beal_lm).
        beal_lm_local_model p Lm
        ==> beal_pc_groups (\i. ring_additive_group (beal_lm_r Lm i))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `Beal_shape_id` o MATCH_MP BEAL_LM_QUERY_GROUPS) THEN
  REWRITE_TAC[BEAL_LM_ASK_GROUPS_EQ]);;

(* typing of beal_lm_power_leg, for every u and x *)
let BEAL_LM_POWER_LEG = prove
 (`!(Lm:beal_lm) X S u x.
        beal_cone_price_model (beal_lm_pm Lm) /\ FINITE X
        ==> beal_cone_leg (beal_lm_pm Lm) X (beal_lm_power_leg Lm X S u x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_power_leg] THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SUM THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_CONE_LEG_POWER THEN ASM_REWRITE_TAC[]);;

(* the power leg depends on the coordinates below the dimension, on X *)
let BEAL_LM_POWER_LEG_CONGR = prove
 (`!(Lm:beal_lm) X S u x y.
        beal_cone_price_model (beal_lm_pm Lm) /\ FINITE X /\
        (!d z. d < beal_prof_shape_dim S /\ z IN X ==> x d z = y d z)
        ==> beal_lm_power_leg Lm X S u x = beal_lm_power_leg Lm X S u y`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_lm_power_leg; beal_cone_leg_sum; beal_cone_leg_monoid] THEN
  MATCH_MP_TAC BEAL_CONE_CSUM_EQ THEN
  REWRITE_TAC[GSYM beal_cone_leg_monoid] THEN
  ASM_SIMP_TAC[BEAL_CONE_LEG_MONOID; IN_ELIM_THM] THEN
  X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_CONE_LEG_POWER_CONGR THEN ASM_SIMP_TAC[]);;

let BEAL_LM_QUERY_LEG = prove
 (`!p (Lm:beal_lm) S s i.
        beal_lm_local_model p Lm
        ==> beal_cone_leg (beal_lm_pm Lm)
              (beal_prof_shape_x S (beal_lm_r Lm i))
              (beal_lm_query_leg Lm S s i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_query_leg] THEN
  MATCH_MP_TAC BEAL_LM_POWER_LEG THEN
  ASM_MESON_TAC[BEAL_LM_PM; BEAL_PROF_SHAPE_X_FINITE; BEAL_LM_FINITE]);;

let BEAL_LM_QUERY_BODY = prove
 (`!p (Lm:beal_lm) S a c s i.
        beal_lm_local_model p Lm
        ==> beal_cone_body (beal_lm_pm Lm)
              (beal_prof_shape_x S (beal_lm_r Lm i))
              (beal_lm_query_body Lm S a c s i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_query_body] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  MATCH_MP_TAC BEAL_CONE_BODY_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_BODY_TAP THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[BEAL_PROF_SHAPE_X_FINITE; BEAL_LM_FINITE];
    MATCH_MP_TAC BEAL_CONE_LEG_AT_SITE THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[BEAL_LM_QUERY_LEG]]);;

let BEAL_LM_QUERY_DEF = prove
 (`!(Lm:beal_lm) si S a c s.
        beal_lm_query Lm si S a c s =
        beal_pc_probe_of_body (beal_lm_series Lm) si
          (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
          (beal_lm_query_body Lm S a c s)`,
  REWRITE_TAC[beal_lm_query]);;

(* typing of query *)
let BEAL_LM_QUERY = prove
 (`!p (Lm:beal_lm) si S a c s.
        beal_lm_local_model p Lm
        ==> beal_pc_probe (beal_lm_series Lm) si
              (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
              (beal_lm_query Lm si S a c s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_query] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_OF_BODY THEN
  REWRITE_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_PROF_SHAPE_XGROUP] THEN
  ASM_SMT_TAC[BEAL_LM_SERIES; BEAL_LM_QUERY_GROUPS; BEAL_LM_QUERY_BODY]);;

(* typing of ask *)
let BEAL_LM_ASK = prove
 (`!p (Lm:beal_lm) si a c s.
        beal_lm_local_model p Lm
        ==> beal_pc_probe (beal_lm_series Lm) si
              (\i. ring_additive_group (beal_lm_r Lm i))
              (beal_lm_ask Lm si a c s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPECL [`si:beal_sector`; `Beal_shape_id`; `a:real^2`;
    `c:real^2`; `s:real`] o MATCH_MP BEAL_LM_QUERY) THEN
  REWRITE_TAC[beal_lm_ask; BEAL_LM_ASK_GROUPS_EQ]);;

type_invention_error := false;;

(* The type beal_val for the series of a local model.                        *)
new_type_abbrev("beal_lm_value",
  `:B beal_lm_iota->(B,B beal_lm_iota)beal_pc_samples->idx`);;
