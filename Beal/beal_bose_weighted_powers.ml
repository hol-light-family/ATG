(* ========================================================================= *)
(* Weighted powers: the power leg of chosen lifts of a family of elements    *)
(* of a shape over the stage subring (beal_lm_bose_impl_weighted), its       *)
(* monotonicity in the scale, and its behaviour under the additive, unary    *)
(* and bilinear operations of shapes, proved through the subring of a        *)
(* closed leg.                                                               *)
(*                                                                           *)
(*   beal_lm_bose_impl_stage Lm i           the stage subring as a ring      *)
(*   beal_lm_bose_impl_select Lm i S x      the chosen lift, coordinate by   *)
(*                                          coordinate                       *)
(*   beal_lm_bose_impl_obs Lm S u x d       the scaled observation, one      *)
(*                                          coordinate                       *)
(*   beal_lm_bose_impl_weighted Lm E S u x  the power leg of chosen lifts    *)
(*   beal_lm_bose_impl_presents Lm E S u x x'                                *)
(*                                          x' presents the scaled family    *)
(*                                          in the subring of a closed leg   *)
(* The statements (all BEAL_LM_BOSE_IMPL_...):                               *)
(*   _STAGE, _SELECT, _PI_SELECT                                             *)
(*       the stage ring; select: typing, reduction                           *)
(*   _INT_OBS                                                                *)
(*       the observations are integral                                       *)
(*   _WEIGHTED, _WEIGHTED_EQ, _QUERY_LEG_EQ                                  *)
(*       weighted is a leg, a sum of power legs; the query leg is weighted   *)
(*   _SETTING                                                                *)
(*       the typing facts of a local model as one conjunction (the series,   *)
(*       the price model, the carriers, the queries, select, weighted, the   *)
(*       scale elements): assumed once in a proof, they discharge the side   *)
(*       conditions                                                          *)
(*   _WEIGHTED_ID, _CLOSED_WEIGHTED, _LE_TAP,                                *)
(*   BEAL_BOSE_WEIGHTED_POWERS_COMPONENT                                     *)
(*       the shape id; weighted is closed, below the tap, above the power    *)
(*       leg of each coordinate                                              *)
(*   _AT_SITE_SUM, _COMAP_WEIGHTED                                           *)
(*       a sum of legs at a site; reindexing of weighted                     *)
(*   _WEIGHTED_MONO, _WEIGHTED_CONGR, _WEIGHTED_SCALE                        *)
(*       the scale: monotone in its absolute value, which alone matters;     *)
(*       scaling of the vectors                                              *)
(*   _LE_OF_PRESENTS, _PRESENTS_OF_LE                                        *)
(*       if the scaled family is presented in the subring of a closed leg    *)
(*       M then weighted is below M, and conversely                          *)
(*   _WEIGHTED_NEG_LE, _WEIGHTED_ADD_LE, _WEIGHTED_UNARY_LE,                 *)
(*   _WEIGHTED_BILIN_LE, _LE_WEIGHTED_UNARY                                  *)
(*       negation, addition, unary and bilinear maps of shapes               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The stage subring beal_lm_s Lm i, used as a ring, is                    *)
(*   beal_lm_bose_impl_stage Lm i = subring_generated k (beal_lm_s Lm i) :   *)
(*   B ring, k the field of the price model; its carrier is beal_lm_s Lm i   *)
(*   and beal_lm_pi Lm i is a ring homomorphism from it to beal_lm_r Lm i    *)
(*   (BEAL_LM_BOSE_IMPL_STAGE).                                              *)
(* - An element of the shape S over the stage ring is a coordinate vector    *)
(*   x:num->B in group_carrier (beal_prof_shape_group S                      *)
(*   (beal_lm_bose_impl_stage Lm i)) (the coordinates are in beal_lm_s Lm i, *)
(*   zero from the dimension on: BEAL_PROF_SHAPE_CARRIER); its coordinate d  *)
(*   is x d; negation, addition, scaling and the maps of shapes are the      *)
(*   operations of the shape over the stage ring. An element of the shape    *)
(*   over beal_lm_r Lm i is an element of the CARRIER                        *)
(*   beal_prof_shape_x S (beal_lm_r Lm i) (a code, the argument of the legs  *)
(*   and probes of Beal/beal_bose_query.ml) with the coordinate vector       *)
(*   beal_prof_shape_vec S (beal_lm_r Lm i) x. So an equation between a      *)
(*   reduced stage vector y and an element x of the carrier is               *)
(*   beal_prof_shape_map S (beal_lm_pi Lm i) y =                             *)
(*   beal_prof_shape_vec S (beal_lm_r Lm i) x.                               *)
(* - The index sets are finite sets E, E' of idx (carriers of legs); a       *)
(*   family of stage vectors is x:idx->num->B typed on E.                    *)
(* - That u has absolute value at most 1 is u IN beal_cone_pm_int            *)
(*   (beal_lm_pm Lm) (it carries the typing of u, as in                      *)
(*   Beal/beal_degree_power.ml); the order of legs is SUBSET, their sum is   *)
(*   beal_cone_leg_add, the finite sum beal_cone_leg_sum.                    *)
(* - beal_lm_bose_impl_weighted: the carrier E is an argument; the index i   *)
(*   of the stage of x does not occur in the definition.                     *)
(* - The witness section. The subring of a closed leg M is                   *)
(*   beal_cone_leg_closed_subring (beal_lm_pm Lm) E M of                     *)
(*   Beal/beal_degree_power_a.ml, a ring of type (idx->B)ring whose elements *)
(*   are the members of M that are EXTENSIONAL on E; a vector over it is     *)
(*   x':num->idx->B in the carrier of the shape over that ring; the          *)
(*   evaluation homomorphism at e is \f. f e. beal_lm_bose_impl_presents     *)
(*   does not mention M (the typing of x' is a hypothesis of the two         *)
(*   statements that use it).                                                *)
(* - That a unary map g reflects is beal_prof_shape_unary_reflects (:B) m n  *)
(*   S S' g (the proof applies it at the stage ring, of type B ring); the    *)
(*   second and third shapes are S', S''.                                    *)
(* - Typing: where no bound on u, v is asked they are in the carrier of the  *)
(*   field; the vectors are typed on E.                                      *)
(* - BEAL_LM_BOSE_IMPL_WEIGHTED_EQ holds for all arguments (by unfolding);   *)
(*   _CLOSED_WEIGHTED, _LE_TAP and BEAL_BOSE_WEIGHTED_POWERS_COMPONENT hold  *)
(*   for every u and x (the power leg of an observation that is not integral *)
(*   is the zero leg) and are stated so.                                     *)
(* - BEAL_LM_BOSE_IMPL_WEIGHTED_ID: an element of the stage subring is a     *)
(*   vector of the shape Beal_shape_id (dimension 1); the statement is       *)
(*   about its coordinate 0.                                                 *)
(* - BEAL_LM_BOSE_IMPL_AT_SITE_SUM has the statement of                      *)
(*   BEAL_CONE_LEG_PLACE_SUM (Beal/beal_degree_leg_sum.ml) at the price      *)
(*   model of Lm.                                                            *)
(* Inputs: Beal/beal_bose_query.ml (through it Beal/beal_local_model.ml,     *)
(* Beal/beal_profile_shape.ml, Beal/beal_degree_power.ml);                   *)
(* Beal/beal_degree_leg_sum.ml (BEAL_CONE_LEG_PLACE_SUM,                     *)
(* BEAL_CONE_LEG_COMAP_SUM: the proofs of BEAL_LM_BOSE_IMPL_AT_SITE_SUM      *)
(* and _COMAP_WEIGHTED).                                                     *)
(* Used in Beal/beal_bose_shears.ml, Beal/beal_bose_floor.ml,                *)
(* Beal/beal_bose_coordinate.ml, Beal/beal_bose_laws.ml.                     *)
(* Support lemmas of the proofs (prefix BEAL_BOSE_WEIGHTED_POWERS_):         *)
(* _SUM_EQ, _SUM_SING (sums of legs), _AV_POW, _AV_POS (the absolute         *)
(* value), _STAGE_COORD, _STAGE_CARRIER (a stage vector is a vector over     *)
(* the field), _OBS_EQ, _COMPONENT, _MAP_ID, _EVAL (the evaluation           *)
(* homomorphism of the subring of a closed leg), _STAGE_INV, _STAGE_MUL,     *)
(* _STAGE_UNARY, _STAGE_BILIN (the operations of a shape over the stage      *)
(* ring are those over the field), _SCALE_IN, _UNARY_IN, _BILIN_IN           *)
(* (typing). The proofs about an arbitrary shape use only the lemmas of      *)
(* Beal/beal_profile_shape.ml that hold for every shape.                     *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)
(* Pruned for this repository: 45 of the 47 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_bose_query.ml";;
needs "Beal/beal_degree_leg_sum.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The stage ring; select.                                                   *)
(* ------------------------------------------------------------------------- *)

(* the stage subring beal_lm_s Lm i as a ring *)
let beal_lm_bose_impl_stage = new_definition
 `beal_lm_bose_impl_stage (Lm:beal_lm) (i:(B)beal_lm_iota) =
    subring_generated (beal_cone_pm_ring (beal_lm_pm Lm)) (beal_lm_s Lm i)`;;

(* select: the chosen lift, coordinate by coordinate *)
let beal_lm_bose_impl_select = new_definition
 `beal_lm_bose_impl_select (Lm:beal_lm) (i:(B)beal_lm_iota) (S:beal_shape)
                           (x:idx) =
    beal_prof_shape_mk S (beal_lm_bose_impl_stage Lm i)
      (\d. beal_lm_lift Lm i (beal_prof_shape_vec S (beal_lm_r Lm i) x d))`;;

(* the stage ring *)
let BEAL_LM_BOSE_IMPL_STAGE = prove
 (`!p (Lm:beal_lm) i.
        beal_lm_local_model p Lm
        ==> ring_carrier (beal_lm_bose_impl_stage Lm i) = beal_lm_s Lm i /\
            ring_homomorphism ((beal_lm_bose_impl_stage Lm i),beal_lm_r Lm i) (beal_lm_pi Lm i) /\
            ring_homomorphism ((beal_lm_bose_impl_stage Lm i),(beal_cone_pm_ring (beal_lm_pm Lm))) (\x. x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[beal_lm_bose_impl_stage] THEN
  ASM_SMT_TAC[BEAL_LM_S_CARRIER; BEAL_LM_PI; RING_HOMOMORPHISM_ID;
                RING_HOMOMORPHISM_FROM_SUBRING_GENERATED]);;

(* typing of select *)
let BEAL_LM_BOSE_IMPL_SELECT = prove
 (`!p (Lm:beal_lm) i S x.
        beal_lm_local_model p Lm /\ x IN (beal_prof_shape_x S (beal_lm_r Lm i))
        ==> beal_lm_bose_impl_select Lm i S x IN
            (group_carrier (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_bose_impl_select] THEN
  MP_TAC(ISPECL
   [`S:beal_shape`; `beal_lm_bose_impl_stage (Lm:beal_lm) i`;
    `\d. beal_lm_lift (Lm:beal_lm) i
           (beal_prof_shape_vec S (beal_lm_r Lm i) x d)`]
   BEAL_PROF_SHAPE_MK) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_LM_BOSE_IMPL_STAGE th]) THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_LM_LIFT_MEM THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_PROF_SHAPE_VEC_IN_CARRIER THEN ASM_REWRITE_TAC[]);;

let BEAL_LM_BOSE_IMPL_PI_SELECT = prove
 (`!p (Lm:beal_lm) i S x.
        beal_lm_local_model p Lm /\ x IN (beal_prof_shape_x S (beal_lm_r Lm i))
        ==> beal_prof_shape_map S (beal_lm_pi Lm i)
              (beal_lm_bose_impl_select Lm i S x) =
            beal_prof_shape_vec S (beal_lm_r Lm i) x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; BEAL_PROF_SHAPE_COORD_MAP] THEN
  X_GEN_TAC `d:num` THEN
  REWRITE_TAC[beal_lm_bose_impl_select; beal_prof_shape_mk] THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:(B)beal_lm_iota` o
    MATCH_MP BEAL_LM_BOSE_IMPL_STAGE) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_PROF_SHAPE_CODE_VEC) THEN
  ASM_REWRITE_TAC[BEAL_PROF_SHAPE_CARRIER] THEN STRIP_TAC THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN
     `beal_lm_lift (Lm:beal_lm) i
        (beal_prof_shape_vec S (beal_lm_r Lm i) x d) IN beal_lm_s Lm i`
    ASSUME_TAC THENL
     [MATCH_MP_TAC BEAL_LM_LIFT_MEM THEN EXISTS_TAC `p:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP BEAL_LM_RED_OF_MEM) THEN
    MATCH_MP_TAC BEAL_LM_RED_LIFT THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `beal_prof_shape_vec S (beal_lm_r (Lm:beal_lm) i) x d =
      ring_0 (beal_lm_r Lm i)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[GSYM NOT_LT];
      ALL_TAC] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0]]);;

(* ------------------------------------------------------------------------- *)
(* Scaled observations; the power leg of chosen lifts.                       *)
(* ------------------------------------------------------------------------- *)

(* obs: scaled observation, one coordinate *)
let beal_lm_bose_impl_obs = new_definition
 `beal_lm_bose_impl_obs (Lm:beal_lm) (S:beal_shape) (u:B) (x:num->B)
                        (d:num) =
    ring_mul (beal_cone_pm_ring (beal_lm_pm Lm))
      (ring_pow (beal_cone_pm_ring (beal_lm_pm Lm)) u (beal_prof_shape_w S d))
      (x d)`;;

let BEAL_LM_BOSE_IMPL_INT_OBS = prove
 (`!p (Lm:beal_lm) i S u x d.
        beal_lm_local_model p Lm /\ u IN beal_cone_pm_int (beal_lm_pm Lm) /\
        x IN (group_carrier (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i)))
        ==> beal_lm_bose_impl_obs Lm S u x d IN beal_cone_pm_int (beal_lm_pm Lm)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_PROF_SHAPE_CARRIER] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_PM_INT_SUBRING) THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:(B)beal_lm_iota` o
    MATCH_MP BEAL_LM_BOSE_IMPL_STAGE) THEN
  STRIP_TAC THEN REWRITE_TAC[beal_lm_bose_impl_obs] THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[BEAL_CONE_PM_MEM_INT] THEN
    SUBGOAL_THEN `(x:num->B) d IN beal_lm_s Lm i` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[BEAL_LM_S_SUBRING; subring_of; SUBSET];
      ASM_SMT_TAC[BEAL_LM_AV_LE_ONE_OF_MEM]]]);;

(* weighted: power leg of chosen lifts *)
let beal_lm_bose_impl_weighted = new_definition
 `beal_lm_bose_impl_weighted (Lm:beal_lm) (E:idx->bool) (S:beal_shape) (u:B)
                             (x:idx->num->B) =
    beal_lm_power_leg Lm E S u (\d e. x e d)`;;

(* typing of weighted, for every u and x *)
let BEAL_LM_BOSE_IMPL_WEIGHTED = prove
 (`!p (Lm:beal_lm) E S u x.
        beal_lm_local_model p Lm /\ FINITE E
        ==> beal_cone_leg (beal_lm_pm Lm) E (beal_lm_bose_impl_weighted Lm E S u x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_bose_impl_weighted] THEN
  MATCH_MP_TAC BEAL_LM_POWER_LEG THEN ASM_MESON_TAC[BEAL_LM_PM]);;

(* the typing facts of a local model, as one conjunction *)
let BEAL_LM_BOSE_IMPL_SETTING = prove
 (`!p (Lm:beal_lm).
        beal_lm_local_model p Lm
        ==> beal_pc_series (beal_lm_series Lm) /\
            beal_cone_price_model (beal_lm_pm Lm) /\
            (!S i. FINITE (beal_prof_shape_x S (beal_lm_r Lm i))) /\
            (!S. beal_pc_groups (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))) /\
            (!si S a c s.
                beal_pc_probe (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                  (beal_lm_query Lm si S a c s)) /\
            (!i. ring_homomorphism
                   (beal_lm_bose_impl_stage Lm i,beal_lm_r Lm i)
                   (beal_lm_pi Lm i)) /\
            (!i S x. x IN beal_prof_shape_x S (beal_lm_r Lm i)
                     ==> beal_lm_bose_impl_select Lm i S x IN
                         group_carrier
                          (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i))) /\
            (!i S x. x IN beal_prof_shape_x S (beal_lm_r Lm i)
                     ==> beal_prof_shape_map S (beal_lm_pi Lm i)
                           (beal_lm_bose_impl_select Lm i S x) =
                         beal_prof_shape_vec S (beal_lm_r Lm i) x) /\
            (!E S u x. FINITE E
                       ==> beal_cone_leg (beal_lm_pm Lm) E
                             (beal_lm_bose_impl_weighted Lm E S u x)) /\
            (!E S u x c. FINITE E
                         ==> beal_cone_body (beal_lm_pm Lm) E
                               (beal_cone_leg_at_site (beal_lm_pm Lm) E
                                  (beal_lm_bose_impl_weighted Lm E S u x) c)) /\
            (!t. beal_cone_pm_scl (beal_lm_pm Lm) t IN
                 ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm))) /\
            (!t. beal_cone_pm_av (beal_lm_pm Lm)
                   (beal_cone_pm_scl (beal_lm_pm Lm) t) = exp(--t)) /\
            (!t. &0 <= t
                 ==> beal_cone_pm_scl (beal_lm_pm Lm) t IN
                     beal_cone_pm_int (beal_lm_pm Lm))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  ASM_SIMP_TAC[BEAL_LM_SERIES; BEAL_LM_QUERY_GROUPS; BEAL_LM_QUERY;
               BEAL_LM_BOSE_IMPL_STAGE;
               BEAL_LM_BOSE_IMPL_SELECT; BEAL_LM_BOSE_IMPL_PI_SELECT;
               BEAL_LM_BOSE_IMPL_WEIGHTED; BEAL_CONE_LEG_AT_SITE;
               BEAL_CONE_PM_SCL; BEAL_CONE_PM_AV_SCL;
               BEAL_CONE_PM_SCL_MEM_INT; BEAL_PROF_SHAPE_X_FINITE;
               BEAL_LM_FINITE]);;

(* weighted as a sum of power legs (by unfolding) *)
let BEAL_LM_BOSE_IMPL_WEIGHTED_EQ = prove
 (`!(Lm:beal_lm) E S u x.
        beal_lm_bose_impl_weighted Lm E S u x =
        beal_cone_leg_sum (beal_lm_pm Lm) E {d | d < beal_prof_shape_dim S}
          (\d. beal_cone_leg_power (beal_lm_pm Lm) E
                 (\e. beal_lm_bose_impl_obs Lm S u (x e) d))`,
  REWRITE_TAC[beal_lm_bose_impl_weighted; beal_lm_power_leg;
              beal_lm_bose_impl_obs]);;

let BEAL_LM_BOSE_IMPL_QUERY_LEG_EQ = prove
 (`!p (Lm:beal_lm) S s i.
        beal_lm_local_model p Lm
        ==> beal_lm_query_leg Lm S s i =
            beal_lm_bose_impl_weighted Lm (beal_prof_shape_x S (beal_lm_r Lm i)) S
              (beal_cone_pm_scl (beal_lm_pm Lm) s) (beal_lm_bose_impl_select Lm i S)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_lm_query_leg; beal_lm_bose_impl_weighted] THEN
  MATCH_MP_TAC BEAL_LM_POWER_LEG_CONGR THEN
  SIMP_TAC[beal_lm_bose_impl_select; beal_prof_shape_mk] THEN
  ASM_MESON_TAC[BEAL_LM_PM; BEAL_PROF_SHAPE_X_FINITE; BEAL_LM_FINITE]);;

(* ------------------------------------------------------------------------- *)
(* Support lemmas of the proofs.                                             *)
(* ------------------------------------------------------------------------- *)

(* sums of legs with equal terms; the sum over one index *)
let BEAL_BOSE_WEIGHTED_POWERS_SUM_EQ = prove
 (`!(L:beal_pm) X (s:I->bool) M N.
        beal_cone_price_model L /\ (!i. i IN s ==> M i = N i)
        ==> beal_cone_leg_sum L X s M = beal_cone_leg_sum L X s N`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cone_leg_sum; beal_cone_leg_monoid] THEN
  MATCH_MP_TAC BEAL_CONE_CSUM_EQ THEN
  REWRITE_TAC[GSYM beal_cone_leg_monoid] THEN
  ASM_SIMP_TAC[BEAL_CONE_LEG_MONOID]);;

let BEAL_BOSE_WEIGHTED_POWERS_SUM_SING = prove
 (`!(L:beal_pm) X (M:I->beal_leg) i.
        beal_cone_price_model L /\ beal_cone_leg L X (M i)
        ==> beal_cone_leg_sum L X {i} M = M i`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cone_leg_sum; beal_cone_leg_monoid] THEN
  MATCH_MP_TAC BEAL_CONE_CSUM_SING THEN
  REWRITE_TAC[GSYM beal_cone_leg_monoid; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[BEAL_CONE_LEG_MONOID]);;

(* the absolute value of a power; it is nonnegative *)
let BEAL_BOSE_WEIGHTED_POWERS_AV_POW = prove
 (`!(L:beal_pm) u (n:num).
        beal_cone_price_model L /\ u IN ring_carrier (beal_cone_pm_ring L)
        ==> beal_cone_pm_av L (ring_pow (beal_cone_pm_ring L) u n) =
            beal_cone_pm_av L u pow n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_POW THEN
  ASM_MESON_TAC[BEAL_CONE_PM_ULTRA; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE;
                BEAL_CONE_PM_FIELD; FIELD_NONTRIVIAL]);;

let BEAL_BOSE_WEIGHTED_POWERS_AV_POS = prove
 (`!(L:beal_pm) u.
        beal_cone_price_model L /\ u IN ring_carrier (beal_cone_pm_ring L)
        ==> &0 <= beal_cone_pm_av L u`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN
  ASM_MESON_TAC[BEAL_CONE_PM_ULTRA; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]);;

(* a stage vector: its coordinates are in the stage subring and in the field *)
let BEAL_BOSE_WEIGHTED_POWERS_STAGE_COORD = prove
 (`!p (Lm:beal_lm) i S x d.
        beal_lm_local_model p Lm /\
        x IN group_carrier
              (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i))
        ==> x d IN beal_lm_s Lm i /\
            x d IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm)) /\
            (beal_prof_shape_dim S <= d
             ==> x d = ring_0 (beal_cone_pm_ring (beal_lm_pm Lm)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_PROF_SHAPE_CARRIER] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:(B)beal_lm_iota` o
    MATCH_MP BEAL_LM_BOSE_IMPL_STAGE) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:(B)beal_lm_iota` o
    MATCH_MP BEAL_LM_S_SUBRING) THEN
  REWRITE_TAC[subring_of; SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:num->B) d IN beal_lm_s Lm i` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:num->B) d = ring_0 (beal_lm_bose_impl_stage (Lm:beal_lm) i)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[beal_lm_bose_impl_stage; SUBRING_GENERATED]);;

let BEAL_BOSE_WEIGHTED_POWERS_STAGE_CARRIER = prove
 (`!p (Lm:beal_lm) i S x.
        beal_lm_local_model p Lm /\
        x IN group_carrier
              (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i))
        ==> x IN group_carrier
              (beal_prof_shape_group S (beal_cone_pm_ring (beal_lm_pm Lm)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_PROF_SHAPE_CARRIER] THEN
  ASM_SMT_TAC[BEAL_BOSE_WEIGHTED_POWERS_STAGE_COORD]);;

(* two weighted legs with the same observations on E are equal *)
let BEAL_BOSE_WEIGHTED_POWERS_OBS_EQ = prove
 (`!p (Lm:beal_lm) E S u v x y.
        beal_lm_local_model p Lm /\
        (!d e. d < beal_prof_shape_dim S /\ e IN E
               ==> beal_lm_bose_impl_obs Lm S u (x e) d =
                   beal_lm_bose_impl_obs Lm S v (y e) d)
        ==> beal_lm_bose_impl_weighted Lm E S u x =
            beal_lm_bose_impl_weighted Lm E S v y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  REWRITE_TAC[BEAL_LM_BOSE_IMPL_WEIGHTED_EQ] THEN
  MATCH_MP_TAC BEAL_BOSE_WEIGHTED_POWERS_SUM_EQ THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_CONE_LEG_POWER_CONGR THEN ASM_SIMP_TAC[]);;

(* Weighted is above the power leg of each coordinate                        *)
let BEAL_BOSE_WEIGHTED_POWERS_COMPONENT = prove
 (`!p (Lm:beal_lm) E S u x d.
        beal_lm_local_model p Lm /\ FINITE E /\ d < beal_prof_shape_dim S
        ==> beal_cone_leg_power (beal_lm_pm Lm) E
              (\e. beal_lm_bose_impl_obs Lm S u (x e) d) SUBSET
            beal_lm_bose_impl_weighted Lm E S u x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  REWRITE_TAC[BEAL_LM_BOSE_IMPL_WEIGHTED_EQ] THEN
  MP_TAC(ISPECL
   [`beal_lm_pm (Lm:beal_lm)`; `E:idx->bool`;
    `{d:num | d < beal_prof_shape_dim S}`;
    `\d:num. beal_cone_leg_power (beal_lm_pm (Lm:beal_lm)) E
           (\e. beal_lm_bose_impl_obs Lm S u (x e) d)`; `d:num`]
   BEAL_CONE_LEG_SINGLE_LE_SUM) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; BEAL_CONE_LEG_POWER]);;

(* for the shape id the leg is the power leg of u * x (x e 0 is the element  *)
(* of the stage subring)                                                     *)
let BEAL_LM_BOSE_IMPL_WEIGHTED_ID = prove
 (`!p (Lm:beal_lm) E u x.
        beal_lm_local_model p Lm /\ FINITE E /\ u IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm))
        ==> beal_lm_bose_impl_weighted Lm E Beal_shape_id u x =
            beal_cone_leg_power (beal_lm_pm Lm) E
              (\e. ring_mul (beal_cone_pm_ring (beal_lm_pm Lm)) u (x e 0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  REWRITE_TAC[BEAL_LM_BOSE_IMPL_WEIGHTED_EQ; BEAL_PROF_SHAPE_ID] THEN
  SUBGOAL_THEN `{d:num | d < 1} = {0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_lm_pm (Lm:beal_lm)`; `E:idx->bool`;
    `\d. beal_cone_leg_power (beal_lm_pm (Lm:beal_lm)) E
           (\e. beal_lm_bose_impl_obs Lm Beal_shape_id u (x e) d)`; `0`]
   BEAL_BOSE_WEIGHTED_POWERS_SUM_SING) THEN
  ASM_SIMP_TAC[BEAL_CONE_LEG_POWER] THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[beal_lm_bose_impl_obs; BEAL_PROF_SHAPE_ID; RING_POW_1]);;

(* weighted is closed (for every u and x) *)
let BEAL_LM_BOSE_IMPL_CLOSED_WEIGHTED = prove
 (`!p (Lm:beal_lm) E S u x.
        beal_lm_local_model p Lm /\ FINITE E
        ==> beal_cone_leg_closed (beal_lm_pm Lm) E
              (beal_lm_bose_impl_weighted Lm E S u x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  REWRITE_TAC[BEAL_LM_BOSE_IMPL_WEIGHTED_EQ] THEN
  MATCH_MP_TAC BEAL_CONE_LEG_CLOSED_SUM THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; BEAL_CONE_LEG_POWER;
               BEAL_CONE_LEG_CLOSED_POWER]);;

(* weighted is below the tap (for every u and x) *)
let BEAL_LM_BOSE_IMPL_LE_TAP = prove
 (`!p (Lm:beal_lm) E S u x.
        beal_lm_local_model p Lm /\ FINITE E
        ==> beal_lm_bose_impl_weighted Lm E S u x SUBSET
            beal_cone_leg_tap (beal_lm_pm Lm) E (\e:idx. e)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  REWRITE_TAC[BEAL_LM_BOSE_IMPL_WEIGHTED_EQ] THEN
  MATCH_MP_TAC BEAL_CONE_LEG_CLOSED_SUM_LE THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; BEAL_CONE_LEG_POWER; BEAL_CONE_LEG_TAP;
               BEAL_CONE_LEG_CLOSED_TAP] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CONE_LEG_POWER_LE_TAP THEN
  ASM_SIMP_TAC[]);;

(* the statement of BEAL_CONE_LEG_PLACE_SUM at the price model of Lm *)
let BEAL_LM_BOSE_IMPL_AT_SITE_SUM = prove
 (`!p (Lm:beal_lm) E (s:D->bool) f c.
        beal_lm_local_model p Lm /\ FINITE s /\
        (!d. d IN s ==> beal_cone_leg (beal_lm_pm Lm) E (f d))
        ==> beal_cone_leg_at_site (beal_lm_pm Lm) E
              (beal_cone_leg_sum (beal_lm_pm Lm) E s f) c =
            beal_cone_body_sum (beal_lm_pm Lm) E s
              (\d. beal_cone_leg_at_site (beal_lm_pm Lm) E (f d) c)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CONE_LEG_PLACE_SUM THEN
  ASM_MESON_TAC[BEAL_LM_PM]);;

let BEAL_LM_BOSE_IMPL_COMAP_WEIGHTED = prove
 (`!p (Lm:beal_lm) i E E' S u x f.
        beal_lm_local_model p Lm /\ FINITE E /\ FINITE E' /\
        (!y. y IN E' ==> f y IN E) /\
        u IN beal_cone_pm_int (beal_lm_pm Lm) /\
        (!e. e IN E ==> x e IN (group_carrier (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i))))
        ==> beal_cone_leg_comap (beal_lm_pm Lm) E'
              (beal_lm_bose_impl_weighted Lm E S u x) f =
            beal_lm_bose_impl_weighted Lm E' S u (\y. x (f y))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  REWRITE_TAC[BEAL_LM_BOSE_IMPL_WEIGHTED_EQ] THEN
  MP_TAC(ISPECL
   [`beal_lm_pm (Lm:beal_lm)`; `E:idx->bool`; `E':idx->bool`;
    `{d:num | d < beal_prof_shape_dim S}`;
    `\d:num. beal_cone_leg_power (beal_lm_pm (Lm:beal_lm)) E
           (\e. beal_lm_bose_impl_obs Lm S u (x e) d)`; `f:idx->idx`]
   BEAL_CONE_LEG_COMAP_SUM) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; BEAL_CONE_LEG_POWER] THEN
  DISCH_THEN(K ALL_TAC) THEN
  MATCH_MP_TAC BEAL_BOSE_WEIGHTED_POWERS_SUM_EQ THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_lm_pm (Lm:beal_lm)`; `E:idx->bool`; `E':idx->bool`;
    `\e:idx. beal_lm_bose_impl_obs (Lm:beal_lm) S u (x e) d`; `f:idx->idx`]
   BEAL_CONE_LEG_COMAP_POWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_INT_OBS THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `i:(B)beal_lm_iota`] THEN ASM_SIMP_TAC[]);;

let BEAL_LM_BOSE_IMPL_WEIGHTED_MONO = prove
 (`!p (Lm:beal_lm) i E S u v x.
        beal_lm_local_model p Lm /\ FINITE E /\
        u IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm)) /\
        v IN beal_cone_pm_int (beal_lm_pm Lm) /\
        beal_cone_pm_av (beal_lm_pm Lm) u <= beal_cone_pm_av (beal_lm_pm Lm) v /\
        (!e. e IN E ==> x e IN (group_carrier (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i))))
        ==> beal_lm_bose_impl_weighted Lm E S u x SUBSET
            beal_lm_bose_impl_weighted Lm E S v x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  GEN_REWRITE_TAC LAND_CONV [BEAL_LM_BOSE_IMPL_WEIGHTED_EQ] THEN
  MATCH_MP_TAC BEAL_CONE_LEG_CLOSED_SUM_LE THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; BEAL_CONE_LEG_POWER; IN_ELIM_THM] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[BEAL_LM_BOSE_IMPL_WEIGHTED]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_LM_BOSE_IMPL_CLOSED_WEIGHTED]; ALL_TAC] THEN
  X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC
   `beal_cone_leg_power (beal_lm_pm (Lm:beal_lm)) E
      (\e. beal_lm_bose_impl_obs Lm S v (x e) d)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC BEAL_BOSE_WEIGHTED_POWERS_COMPONENT THEN ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN
   `v IN ring_carrier (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_CONE_PM_MEM_INT]; ALL_TAC] THEN
  REWRITE_TAC[beal_lm_bose_impl_obs] THEN
  MP_TAC(ISPECL
   [`beal_lm_pm (Lm:beal_lm)`; `E:idx->bool`; `\e:idx. (x:idx->num->B) e d`;
    `ring_pow (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) u
              (beal_prof_shape_w S d)`;
    `ring_pow (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) v
              (beal_prof_shape_w S d)`]
   BEAL_CONE_LEG_POWER_SMUL_LE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_POW; BEAL_BOSE_WEIGHTED_POWERS_AV_POW] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_BOSE_WEIGHTED_POWERS_STAGE_COORD];
    MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_SIMP_TAC[BEAL_BOSE_WEIGHTED_POWERS_AV_POS];
    X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `S:beal_shape`; `v:B`;
      `(x:idx->num->B) e`; `d:num`] BEAL_LM_BOSE_IMPL_INT_OBS) THEN
    ASM_SIMP_TAC[beal_lm_bose_impl_obs]]);;

let BEAL_LM_BOSE_IMPL_WEIGHTED_CONGR = prove
 (`!p (Lm:beal_lm) i E S u v x.
        beal_lm_local_model p Lm /\ FINITE E /\
        u IN beal_cone_pm_int (beal_lm_pm Lm) /\
        v IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm)) /\
        beal_cone_pm_av (beal_lm_pm Lm) u = beal_cone_pm_av (beal_lm_pm Lm) v /\
        (!e. e IN E ==> x e IN (group_carrier (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i))))
        ==> beal_lm_bose_impl_weighted Lm E S u x =
            beal_lm_bose_impl_weighted Lm E S v x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `u IN ring_carrier (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) /\
    v IN beal_cone_pm_int (beal_lm_pm Lm)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `u IN beal_cone_pm_int (beal_lm_pm (Lm:beal_lm))` THEN
    ASM_REWRITE_TAC[BEAL_CONE_PM_MEM_INT] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_WEIGHTED_MONO THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `i:(B)beal_lm_iota`] THEN
  ASM_REWRITE_TAC[REAL_LE_REFL]);;

let BEAL_LM_BOSE_IMPL_WEIGHTED_SCALE = prove
 (`!p (Lm:beal_lm) i E S u v x.
        beal_lm_local_model p Lm /\ FINITE E /\
        u IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm)) /\ v IN beal_lm_s Lm i /\
        (!e. e IN E ==> x e IN (group_carrier (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i))))
        ==> beal_lm_bose_impl_weighted Lm E S u
              (\e. beal_prof_shape_scale S (beal_lm_bose_impl_stage Lm i) v (x e)) =
            beal_lm_bose_impl_weighted Lm E S
              (ring_mul (beal_cone_pm_ring (beal_lm_pm Lm)) u v) x`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_BOSE_WEIGHTED_POWERS_OBS_EQ THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`d:num`; `e:idx`] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_lm_bose_impl_obs; BEAL_PROF_SHAPE_COORD_SCALE;
              beal_lm_bose_impl_stage; RING_POW_SUBRING_GENERATED;
              CONJUNCT2 SUBRING_GENERATED] THEN
  SUBGOAL_THEN
   `(x:idx->num->B) e d IN
    ring_carrier (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) /\
    v IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_BOSE_WEIGHTED_POWERS_STAGE_COORD];
      ASM_SMT_TAC[BEAL_LM_S_SUBRING; subring_of; SUBSET]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_POW; RING_MUL_ASSOC; RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* Support lemmas of the witness section.                                    *)
(* ------------------------------------------------------------------------- *)

(* the map of the identity is the identity (BEAL_PROF_SHAPE_COORD_MAP) *)
let BEAL_BOSE_WEIGHTED_POWERS_MAP_ID = prove
 (`!S (x:num->C). beal_prof_shape_map S (\y:C. y) x = x`,
  REWRITE_TAC[FUN_EQ_THM; BEAL_PROF_SHAPE_COORD_MAP]);;

(* the evaluation at e on the subring of a closed leg *)
let BEAL_BOSE_WEIGHTED_POWERS_EVAL = prove
 (`!(L:beal_pm) E M e.
        e IN E
        ==> ring_homomorphism
              (beal_cone_leg_closed_subring L E M,beal_cone_pm_ring L)
              (\f:idx->A. f e)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cone_leg_closed_subring] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
  MP_TAC(ISPECL [`\x:idx. beal_cone_pm_ring (L:beal_pm)`; `E:idx->bool`;
                 `e:idx`] RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
  ASM_REWRITE_TAC[]);;

(* the operations of a shape over the stage ring are those over the field *)
let BEAL_BOSE_WEIGHTED_POWERS_STAGE_INV = prove
 (`!p (Lm:beal_lm) i S x.
        beal_lm_local_model p Lm /\
        x IN group_carrier
              (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i))
        ==> group_inv (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i))
                      x =
            group_inv (beal_prof_shape_group S
                         (beal_cone_pm_ring (beal_lm_pm Lm))) x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:(B)beal_lm_iota` o
    MATCH_MP BEAL_LM_BOSE_IMPL_STAGE) THEN
  DISCH_THEN(MP_TAC o SPEC `S:beal_shape` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_PROF_SHAPE_MAP) o
    CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o SPEC `x:num->B` o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[BEAL_BOSE_WEIGHTED_POWERS_MAP_ID]);;

let BEAL_BOSE_WEIGHTED_POWERS_STAGE_MUL = prove
 (`!p (Lm:beal_lm) i S x y.
        beal_lm_local_model p Lm /\
        x IN group_carrier
              (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i)) /\
        y IN group_carrier
              (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i))
        ==> group_mul (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i))
                      x y =
            group_mul (beal_prof_shape_group S
                         (beal_cone_pm_ring (beal_lm_pm Lm))) x y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:(B)beal_lm_iota` o
    MATCH_MP BEAL_LM_BOSE_IMPL_STAGE) THEN
  DISCH_THEN(MP_TAC o SPEC `S:beal_shape` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_PROF_SHAPE_MAP) o
    CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o SPECL [`x:num->B`; `y:num->B`] o
    MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[BEAL_BOSE_WEIGHTED_POWERS_MAP_ID]);;

let BEAL_BOSE_WEIGHTED_POWERS_STAGE_UNARY = prove
 (`!p (Lm:beal_lm) i S S' (m:num) (n:num) g x.
        beal_lm_local_model p Lm /\ beal_prof_shape_unary m n S S' g /\
        x IN group_carrier
              (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i))
        ==> beal_prof_shape_unary_f g (beal_lm_bose_impl_stage Lm i) x =
            beal_prof_shape_unary_f g (beal_cone_pm_ring (beal_lm_pm Lm)) x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:(B)beal_lm_iota` o
    MATCH_MP BEAL_LM_BOSE_IMPL_STAGE) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `S:beal_shape`; `S':beal_shape`; `g:beal_shape_unary`;
    `beal_lm_bose_impl_stage (Lm:beal_lm) i`;
    `beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))`; `\y:B. y`; `x:num->B`]
   BEAL_PROF_SHAPE_UNARY_MAP_F) THEN
  ASM_REWRITE_TAC[BEAL_BOSE_WEIGHTED_POWERS_MAP_ID]);;

let BEAL_BOSE_WEIGHTED_POWERS_STAGE_BILIN = prove
 (`!p (Lm:beal_lm) i S S' S'' g x y.
        beal_lm_local_model p Lm /\ beal_prof_shape_bilin S S' S'' g /\
        x IN group_carrier
              (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i)) /\
        y IN group_carrier
              (beal_prof_shape_group S' (beal_lm_bose_impl_stage Lm i))
        ==> beal_prof_shape_bilin_f g (beal_lm_bose_impl_stage Lm i) x y =
            beal_prof_shape_bilin_f g (beal_cone_pm_ring (beal_lm_pm Lm)) x y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:(B)beal_lm_iota` o
    MATCH_MP BEAL_LM_BOSE_IMPL_STAGE) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`S:beal_shape`; `S':beal_shape`; `S'':beal_shape`; `g:beal_shape_bilin`;
    `beal_lm_bose_impl_stage (Lm:beal_lm) i`;
    `beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))`; `\y:B. y`; `x:num->B`;
    `y:num->B`]
   BEAL_PROF_SHAPE_BILIN_MAP_F) THEN
  ASM_REWRITE_TAC[BEAL_BOSE_WEIGHTED_POWERS_MAP_ID]);;

(* typing of scale, of unary and of bilinear maps *)
let BEAL_BOSE_WEIGHTED_POWERS_SCALE_IN = prove
 (`!S (r:C ring) c x.
        c IN ring_carrier r /\ x IN group_carrier (beal_prof_shape_group S r)
        ==> beal_prof_shape_scale S r c x IN
            group_carrier (beal_prof_shape_group S r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:beal_shape`; `r:C ring`; `c:C`] BEAL_PROF_SHAPE_SCALE) THEN
  ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

let BEAL_BOSE_WEIGHTED_POWERS_UNARY_IN = prove
 (`!(m:num) (n:num) S S' g (r:C ring) x.
        beal_prof_shape_unary m n S S' g /\
        x IN group_carrier (beal_prof_shape_group S r)
        ==> beal_prof_shape_unary_f g r x IN
            group_carrier (beal_prof_shape_group S' r)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`r:C ring`] o MATCH_MP BEAL_PROF_SHAPE_UNARY_F) THEN
  ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

let BEAL_BOSE_WEIGHTED_POWERS_BILIN_IN = prove
 (`!S S' S'' g (r:C ring) x y.
        beal_prof_shape_bilin S S' S'' g /\
        x IN group_carrier (beal_prof_shape_group S r) /\
        y IN group_carrier (beal_prof_shape_group S' r)
        ==> beal_prof_shape_bilin_f g r x y IN
            group_carrier (beal_prof_shape_group S'' r)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`r:C ring`] o MATCH_MP BEAL_PROF_SHAPE_BILIN_F) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:num->C` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The witness section: presentation in the subring of a closed leg.         *)
(* ------------------------------------------------------------------------- *)

(* presents: x', a vector over the subring of a closed leg, presents the     *)
(* scaled family (the evaluation at e is \f. f e)                            *)
let beal_lm_bose_impl_presents = new_definition
 `beal_lm_bose_impl_presents (Lm:beal_lm) (E:idx->bool) (S:beal_shape) (u:B)
                             (x:idx->num->B) (x':num->idx->B) <=>
    !e. e IN E
        ==> beal_prof_shape_map S (\f:idx->B. f e) x' =
            beal_prof_shape_scale S (beal_cone_pm_ring (beal_lm_pm Lm)) u (x e)`;;

let BEAL_LM_BOSE_IMPL_LE_OF_PRESENTS = prove
 (`!p (Lm:beal_lm) i E S M u x x'.
        beal_lm_local_model p Lm /\ FINITE E /\
        beal_cone_leg (beal_lm_pm Lm) E M /\ beal_cone_leg_closed (beal_lm_pm Lm) E M /\
        u IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm)) /\
        (!e. e IN E ==> x e IN (group_carrier (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i)))) /\
        x' IN group_carrier
               (beal_prof_shape_group S
                  (beal_cone_leg_closed_subring (beal_lm_pm Lm) E M)) /\
        beal_lm_bose_impl_presents Lm E S u x x'
        ==> beal_lm_bose_impl_weighted Lm E S u x SUBSET M`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  REWRITE_TAC[BEAL_LM_BOSE_IMPL_WEIGHTED_EQ] THEN
  MATCH_MP_TAC BEAL_CONE_LEG_CLOSED_SUM_LE THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; BEAL_CONE_LEG_POWER; IN_ELIM_THM] THEN
  X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_CONE_LEG_CLOSED_POWER_LE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPANS_LEG_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_pm (Lm:beal_lm)`; `E:idx->bool`; `(x':num->idx->B) d`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `x' IN group_carrier
             (beal_prof_shape_group S
                (beal_cone_leg_closed_subring (beal_lm_pm (Lm:beal_lm)) E M))` THEN
    REWRITE_TAC[BEAL_PROF_SHAPE_CARRIER] THEN
    DISCH_THEN(MP_TAC o SPEC `d:num` o CONJUNCT1) THEN
    ASM_SIMP_TAC[BEAL_CONE_LEG_CLOSED_MEM_SUBALGEBRA];
    X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `beal_lm_bose_impl_presents (Lm:beal_lm) E S u x x'` THEN
    REWRITE_TAC[beal_lm_bose_impl_presents] THEN
    DISCH_THEN(MP_TAC o SPEC `e:idx`) THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; BEAL_PROF_SHAPE_COORD_MAP;
                    BEAL_PROF_SHAPE_COORD_SCALE] THEN
    DISCH_THEN(MP_TAC o SPEC `d:num`) THEN
    REWRITE_TAC[beal_lm_bose_impl_obs] THEN MESON_TAC[]]);;

let BEAL_LM_BOSE_IMPL_PRESENTS_OF_LE = prove
 (`!p (Lm:beal_lm) i E S M u x.
        beal_lm_local_model p Lm /\ FINITE E /\
        beal_cone_leg (beal_lm_pm Lm) E M /\ beal_cone_leg_closed (beal_lm_pm Lm) E M /\
        u IN beal_cone_pm_int (beal_lm_pm Lm) /\
        (!e. e IN E ==> x e IN (group_carrier (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i)))) /\
        beal_lm_bose_impl_weighted Lm E S u x SUBSET M
        ==> ?x'. x' IN group_carrier
                        (beal_prof_shape_group S
                           (beal_cone_leg_closed_subring (beal_lm_pm Lm) E M)) /\
                 beal_lm_bose_impl_presents Lm E S u x x'`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  ABBREV_TAC
   `r = beal_cone_leg_closed_subring (beal_lm_pm (Lm:beal_lm)) E M` THEN
  EXISTS_TAC
   `beal_prof_shape_mk S (r:(idx->B)ring)
      (\d. RESTRICTION E
             (\e. beal_lm_bose_impl_obs (Lm:beal_lm) S u (x e) d))` THEN
  MP_TAC(ISPECL
   [`S:beal_shape`; `r:(idx->B)ring`;
    `\d. RESTRICTION E
           (\e:idx. beal_lm_bose_impl_obs (Lm:beal_lm) S u (x e) d)`]
   BEAL_PROF_SHAPE_MK) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `d:num` THEN DISCH_TAC THEN EXPAND_TAC "r" THEN
    ASM_SIMP_TAC[BEAL_CONE_LEG_CLOSED_MEM_SUBRING] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    MP_TAC(ISPECL
     [`p:num`; `Lm:beal_lm`; `E:idx->bool`; `S:beal_shape`; `u:B`;
      `x:idx->num->B`; `d:num`] BEAL_BOSE_WEIGHTED_POWERS_COMPONENT) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC BEAL_CONE_LEG_MEM_POWER THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_LM_BOSE_IMPL_INT_OBS THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `i:(B)beal_lm_iota`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[beal_lm_bose_impl_presents] THEN
  X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; BEAL_PROF_SHAPE_COORD_MAP;
              BEAL_PROF_SHAPE_COORD_SCALE] THEN
  X_GEN_TAC `d:num` THEN
  ASM_CASES_TAC `d < beal_prof_shape_dim S` THENL
   [ASM_SIMP_TAC[RESTRICTION; beal_lm_bose_impl_obs]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NOT_LT]) THEN
  UNDISCH_TAC
   `beal_prof_shape_mk S (r:(idx->B)ring)
      (\d. RESTRICTION E
             (\e. beal_lm_bose_impl_obs (Lm:beal_lm) S u (x e) d)) IN
    group_carrier (beal_prof_shape_group S r)` THEN
  REWRITE_TAC[BEAL_PROF_SHAPE_CARRIER] THEN
  DISCH_THEN(MP_TAC o SPEC `d:num` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXPAND_TAC "r" THEN
  REWRITE_TAC[beal_cone_leg_closed_subring; SUBRING_GENERATED;
              PRODUCT_RING] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `S:beal_shape`;
    `(x:idx->num->B) e`; `d:num`] BEAL_BOSE_WEIGHTED_POWERS_STAGE_COORD) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_RZERO THEN
  MATCH_MP_TAC RING_POW THEN ASM_SMT_TAC[BEAL_CONE_PM_MEM_INT]);;

let BEAL_LM_BOSE_IMPL_WEIGHTED_NEG_LE = prove
 (`!p (Lm:beal_lm) i E S u x.
        beal_lm_local_model p Lm /\ FINITE E /\
        u IN beal_cone_pm_int (beal_lm_pm Lm) /\
        (!e. e IN E ==> x e IN (group_carrier (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i))))
        ==> beal_lm_bose_impl_weighted Lm E S u
              (\e. group_inv (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i)) (x e)) SUBSET
            beal_lm_bose_impl_weighted Lm E S u x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  SUBGOAL_THEN
   `u IN ring_carrier (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm)))`
  ASSUME_TAC THENL [ASM_MESON_TAC[BEAL_CONE_PM_MEM_INT]; ALL_TAC] THEN
  ABBREV_TAC `M = beal_lm_bose_impl_weighted (Lm:beal_lm) E S u x` THEN
  SUBGOAL_THEN
   `beal_cone_leg (beal_lm_pm (Lm:beal_lm)) E M /\
    beal_cone_leg_closed (beal_lm_pm Lm) E M`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN
    ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_WEIGHTED;
                  BEAL_LM_BOSE_IMPL_CLOSED_WEIGHTED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `E:idx->bool`;
    `S:beal_shape`; `M:(idx->B)->bool`; `u:B`; `x:idx->num->B`]
   BEAL_LM_BOSE_IMPL_PRESENTS_OF_LE) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  ABBREV_TAC
   `r = beal_cone_leg_closed_subring (beal_lm_pm (Lm:beal_lm)) E M` THEN
  DISCH_THEN(X_CHOOSE_THEN `x':num->idx->B` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_LE_OF_PRESENTS THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `i:(B)beal_lm_iota`;
    `group_inv (beal_prof_shape_group S (r:(idx->B)ring)) x'`] THEN
  ASM_SIMP_TAC[GROUP_INV] THEN
  UNDISCH_TAC `beal_lm_bose_impl_presents (Lm:beal_lm) E S u x x'` THEN
  REWRITE_TAC[beal_lm_bose_impl_presents] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `e:idx` THEN
  ASM_CASES_TAC `(e:idx) IN E` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`S:beal_shape`; `r:(idx->B)ring`;
    `beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))`; `\f:idx->B. f e`]
   BEAL_PROF_SHAPE_MAP) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "r" THEN MATCH_MP_TAC BEAL_BOSE_WEIGHTED_POWERS_EVAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x':num->idx->B` o
    MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `S:beal_shape`;
    `(x:idx->num->B) e`] BEAL_BOSE_WEIGHTED_POWERS_STAGE_INV) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`S:beal_shape`] o MATCH_MP BEAL_PROF_SHAPE_SCALE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(x:idx->num->B) e` o
    MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC BEAL_BOSE_WEIGHTED_POWERS_STAGE_CARRIER THEN
    ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

let BEAL_LM_BOSE_IMPL_WEIGHTED_ADD_LE = prove
 (`!p (Lm:beal_lm) i E S u x y.
        beal_lm_local_model p Lm /\ FINITE E /\
        u IN beal_cone_pm_int (beal_lm_pm Lm) /\
        (!e. e IN E ==> x e IN (group_carrier (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i)))) /\
        (!e. e IN E ==> y e IN (group_carrier (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i))))
        ==> beal_lm_bose_impl_weighted Lm E S u
              (\e. group_mul (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i)) (x e) (y e)) SUBSET
            beal_cone_leg_add (beal_lm_pm Lm) E
              (beal_lm_bose_impl_weighted Lm E S u x)
              (beal_lm_bose_impl_weighted Lm E S u y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  SUBGOAL_THEN
   `u IN ring_carrier (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm)))`
  ASSUME_TAC THENL [ASM_MESON_TAC[BEAL_CONE_PM_MEM_INT]; ALL_TAC] THEN
  ABBREV_TAC
   `M = beal_cone_leg_add (beal_lm_pm (Lm:beal_lm)) E
          (beal_lm_bose_impl_weighted Lm E S u x)
          (beal_lm_bose_impl_weighted Lm E S u y)` THEN
  SUBGOAL_THEN
   `beal_cone_leg (beal_lm_pm (Lm:beal_lm)) E M /\
    beal_cone_leg_closed (beal_lm_pm Lm) E M /\
    beal_lm_bose_impl_weighted Lm E S u x SUBSET M /\
    beal_lm_bose_impl_weighted Lm E S u y SUBSET M`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_CONE_LEG_ADD;
      MATCH_MP_TAC BEAL_CONE_LEG_CLOSED_ADD;
      MATCH_MP_TAC BEAL_CONE_LEG_LE_ADD_LEFT;
      MATCH_MP_TAC BEAL_CONE_LEG_LE_ADD_RIGHT] THEN
    ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_WEIGHTED;
                  BEAL_LM_BOSE_IMPL_CLOSED_WEIGHTED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `E:idx->bool`;
    `S:beal_shape`; `M:(idx->B)->bool`; `u:B`; `x:idx->num->B`]
   BEAL_LM_BOSE_IMPL_PRESENTS_OF_LE) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `E:idx->bool`;
    `S:beal_shape`; `M:(idx->B)->bool`; `u:B`; `y:idx->num->B`]
   BEAL_LM_BOSE_IMPL_PRESENTS_OF_LE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `r = beal_cone_leg_closed_subring (beal_lm_pm (Lm:beal_lm)) E M` THEN
  DISCH_THEN(X_CHOOSE_THEN `y':num->idx->B` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `x':num->idx->B` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_LE_OF_PRESENTS THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `i:(B)beal_lm_iota`;
    `group_mul (beal_prof_shape_group S (r:(idx->B)ring)) x' y'`] THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN
  UNDISCH_TAC `beal_lm_bose_impl_presents (Lm:beal_lm) E S u x x'` THEN
  UNDISCH_TAC `beal_lm_bose_impl_presents (Lm:beal_lm) E S u y y'` THEN
  REWRITE_TAC[beal_lm_bose_impl_presents; IMP_IMP; AND_FORALL_THM] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `e:idx` THEN
  ASM_CASES_TAC `(e:idx) IN E` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`S:beal_shape`; `r:(idx->B)ring`;
    `beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))`; `\f:idx->B. f e`]
   BEAL_PROF_SHAPE_MAP) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "r" THEN MATCH_MP_TAC BEAL_BOSE_WEIGHTED_POWERS_EVAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`x':num->idx->B`; `y':num->idx->B`] o
    MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `S:beal_shape`;
    `(x:idx->num->B) e`; `(y:idx->num->B) e`]
   BEAL_BOSE_WEIGHTED_POWERS_STAGE_MUL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`S:beal_shape`] o MATCH_MP BEAL_PROF_SHAPE_SCALE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`(x:idx->num->B) e`; `(y:idx->num->B) e`] o
    MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC BEAL_BOSE_WEIGHTED_POWERS_STAGE_CARRIER THEN
    ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

let BEAL_LM_BOSE_IMPL_WEIGHTED_UNARY_LE = prove
 (`!p (Lm:beal_lm) i E S S' (m:num) (n:num) g u x.
        beal_lm_local_model p Lm /\ FINITE E /\
        beal_prof_shape_unary m n S S' g /\
        u IN beal_cone_pm_int (beal_lm_pm Lm) /\
        (!e. e IN E ==> x e IN (group_carrier (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i))))
        ==> beal_lm_bose_impl_weighted Lm E S' (ring_pow (beal_cone_pm_ring (beal_lm_pm Lm)) u n)
              (\e. beal_prof_shape_unary_f g (beal_lm_bose_impl_stage Lm i) (x e)) SUBSET
            beal_lm_bose_impl_weighted Lm E S (ring_pow (beal_cone_pm_ring (beal_lm_pm Lm)) u m) x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  SUBGOAL_THEN
   `u IN ring_carrier (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_CONE_PM_MEM_INT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) u m IN
    beal_cone_pm_int (beal_lm_pm Lm)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_POW THEN
    ASM_SIMP_TAC[BEAL_CONE_PM_INT_SUBRING];
    ALL_TAC] THEN
  ABBREV_TAC
   `M = beal_lm_bose_impl_weighted (Lm:beal_lm) E S
          (ring_pow (beal_cone_pm_ring (beal_lm_pm Lm)) u m) x` THEN
  SUBGOAL_THEN
   `beal_cone_leg (beal_lm_pm (Lm:beal_lm)) E M /\
    beal_cone_leg_closed (beal_lm_pm Lm) E M`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN
    ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_WEIGHTED;
                  BEAL_LM_BOSE_IMPL_CLOSED_WEIGHTED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `E:idx->bool`;
    `S:beal_shape`; `M:(idx->B)->bool`;
    `ring_pow (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) u m`;
    `x:idx->num->B`]
   BEAL_LM_BOSE_IMPL_PRESENTS_OF_LE) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  ABBREV_TAC
   `r = beal_cone_leg_closed_subring (beal_lm_pm (Lm:beal_lm)) E M` THEN
  DISCH_THEN(X_CHOOSE_THEN `x':num->idx->B` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_LE_OF_PRESENTS THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `i:(B)beal_lm_iota`;
    `beal_prof_shape_unary_f g (r:(idx->B)ring) x'`] THEN
  ASM_SIMP_TAC[RING_POW] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_BOSE_WEIGHTED_POWERS_UNARY_IN THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC BEAL_BOSE_WEIGHTED_POWERS_UNARY_IN THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `beal_lm_bose_impl_presents (Lm:beal_lm) E S
      (ring_pow (beal_cone_pm_ring (beal_lm_pm Lm)) u m) x x'` THEN
  REWRITE_TAC[beal_lm_bose_impl_presents] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `e:idx` THEN
  ASM_CASES_TAC `(e:idx) IN E` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `S:beal_shape`; `S':beal_shape`; `g:beal_shape_unary`;
    `r:(idx->B)ring`; `beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))`;
    `\f:idx->B. f e`; `x':num->idx->B`]
   BEAL_PROF_SHAPE_UNARY_MAP_F) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [EXPAND_TAC "r" THEN MATCH_MP_TAC BEAL_BOSE_WEIGHTED_POWERS_EVAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `S:beal_shape`;
    `S':beal_shape`; `m:num`; `n:num`; `g:beal_shape_unary`;
    `(x:idx->num->B) e`] BEAL_BOSE_WEIGHTED_POWERS_STAGE_UNARY) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  MATCH_MP_TAC BEAL_PROF_SHAPE_UNARY_F_SCALE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_BOSE_WEIGHTED_POWERS_STAGE_CARRIER THEN
  ASM_SMT_TAC[]);;

let BEAL_LM_BOSE_IMPL_WEIGHTED_BILIN_LE = prove
 (`!p (Lm:beal_lm) i E S S' S'' g u v x y.
        beal_lm_local_model p Lm /\ FINITE E /\
        beal_prof_shape_bilin S S' S'' g /\
        u IN beal_cone_pm_int (beal_lm_pm Lm) /\ v IN beal_cone_pm_int (beal_lm_pm Lm) /\
        (!e. e IN E ==> x e IN (group_carrier (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i)))) /\
        (!e. e IN E ==> y e IN (group_carrier (beal_prof_shape_group S' (beal_lm_bose_impl_stage Lm i))))
        ==> beal_lm_bose_impl_weighted Lm E S'' (ring_mul (beal_cone_pm_ring (beal_lm_pm Lm)) u v)
              (\e. beal_prof_shape_bilin_f g (beal_lm_bose_impl_stage Lm i) (x e) (y e)) SUBSET
            beal_cone_leg_add (beal_lm_pm Lm) E
              (beal_lm_bose_impl_weighted Lm E S u x)
              (beal_lm_bose_impl_weighted Lm E S' v y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  SUBGOAL_THEN
   `u IN ring_carrier (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) /\
    v IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_CONE_PM_MEM_INT]; ALL_TAC] THEN
  ABBREV_TAC
   `M = beal_cone_leg_add (beal_lm_pm (Lm:beal_lm)) E
          (beal_lm_bose_impl_weighted Lm E S u x)
          (beal_lm_bose_impl_weighted Lm E S' v y)` THEN
  SUBGOAL_THEN
   `beal_cone_leg (beal_lm_pm (Lm:beal_lm)) E M /\
    beal_cone_leg_closed (beal_lm_pm Lm) E M /\
    beal_lm_bose_impl_weighted Lm E S u x SUBSET M /\
    beal_lm_bose_impl_weighted Lm E S' v y SUBSET M`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_CONE_LEG_ADD;
      MATCH_MP_TAC BEAL_CONE_LEG_CLOSED_ADD;
      MATCH_MP_TAC BEAL_CONE_LEG_LE_ADD_LEFT;
      MATCH_MP_TAC BEAL_CONE_LEG_LE_ADD_RIGHT] THEN
    ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_WEIGHTED;
                  BEAL_LM_BOSE_IMPL_CLOSED_WEIGHTED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `E:idx->bool`;
    `S:beal_shape`; `M:(idx->B)->bool`; `u:B`; `x:idx->num->B`]
   BEAL_LM_BOSE_IMPL_PRESENTS_OF_LE) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `E:idx->bool`;
    `S':beal_shape`; `M:(idx->B)->bool`; `v:B`; `y:idx->num->B`]
   BEAL_LM_BOSE_IMPL_PRESENTS_OF_LE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `r = beal_cone_leg_closed_subring (beal_lm_pm (Lm:beal_lm)) E M` THEN
  DISCH_THEN(X_CHOOSE_THEN `y':num->idx->B` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `x':num->idx->B` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_LE_OF_PRESENTS THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `i:(B)beal_lm_iota`;
    `beal_prof_shape_bilin_f g (r:(idx->B)ring) x' y'`] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_BOSE_WEIGHTED_POWERS_BILIN_IN THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC BEAL_BOSE_WEIGHTED_POWERS_BILIN_IN THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `beal_lm_bose_impl_presents (Lm:beal_lm) E S u x x'` THEN
  UNDISCH_TAC `beal_lm_bose_impl_presents (Lm:beal_lm) E S' v y y'` THEN
  REWRITE_TAC[beal_lm_bose_impl_presents; IMP_IMP; AND_FORALL_THM] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `e:idx` THEN
  ASM_CASES_TAC `(e:idx) IN E` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`S:beal_shape`; `S':beal_shape`; `S'':beal_shape`; `g:beal_shape_bilin`;
    `r:(idx->B)ring`; `beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))`;
    `\f:idx->B. f e`; `x':num->idx->B`; `y':num->idx->B`]
   BEAL_PROF_SHAPE_BILIN_MAP_F) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [EXPAND_TAC "r" THEN MATCH_MP_TAC BEAL_BOSE_WEIGHTED_POWERS_EVAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(x:idx->num->B) e IN
    group_carrier (beal_prof_shape_group S
                     (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm)))) /\
    (y:idx->num->B) e IN
    group_carrier (beal_prof_shape_group S'
                     (beal_cone_pm_ring (beal_lm_pm Lm)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC BEAL_BOSE_WEIGHTED_POWERS_STAGE_CARRIER THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `S:beal_shape`;
    `S':beal_shape`; `S'':beal_shape`; `g:beal_shape_bilin`;
    `(x:idx->num->B) e`; `(y:idx->num->B) e`]
   BEAL_BOSE_WEIGHTED_POWERS_STAGE_BILIN) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL
   [`S:beal_shape`; `S':beal_shape`; `S'':beal_shape`; `g:beal_shape_bilin`;
    `beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))`; `u:B`;
    `(x:idx->num->B) e`;
    `beal_prof_shape_scale S' (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm)))
       v ((y:idx->num->B) e)`]
   BEAL_PROF_SHAPE_BILIN_SCALE_L) THEN
  ASM_SIMP_TAC[BEAL_BOSE_WEIGHTED_POWERS_SCALE_IN] THEN
  DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL
   [`S:beal_shape`; `S':beal_shape`; `S'':beal_shape`; `g:beal_shape_bilin`;
    `beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))`; `v:B`;
    `(x:idx->num->B) e`; `(y:idx->num->B) e`]
   BEAL_PROF_SHAPE_BILIN_SCALE_R) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC BEAL_PROF_SHAPE_SCALE_MUL_APPLY THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_BOSE_WEIGHTED_POWERS_BILIN_IN THEN ASM_SMT_TAC[]);;

let BEAL_LM_BOSE_IMPL_LE_WEIGHTED_UNARY = prove
 (`!p (Lm:beal_lm) i E S S' (m:num) (n:num) g u x.
        beal_lm_local_model p Lm /\ FINITE E /\
        beal_prof_shape_unary m n S S' g /\
        beal_prof_shape_unary_reflects (:B) m n S S' g /\
        u IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm)) /\
        (!e. e IN E ==> x e IN (group_carrier (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i))))
        ==> beal_lm_bose_impl_weighted Lm E S (ring_pow (beal_cone_pm_ring (beal_lm_pm Lm)) u m) x SUBSET
            beal_lm_bose_impl_weighted Lm E S' (ring_pow (beal_cone_pm_ring (beal_lm_pm Lm)) u n)
              (\e. beal_prof_shape_unary_f g (beal_lm_bose_impl_stage Lm i) (x e))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  GEN_REWRITE_TAC LAND_CONV [BEAL_LM_BOSE_IMPL_WEIGHTED_EQ] THEN
  MATCH_MP_TAC BEAL_CONE_LEG_CLOSED_SUM_LE THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; BEAL_CONE_LEG_POWER; IN_ELIM_THM] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_WEIGHTED]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_CLOSED_WEIGHTED]; ALL_TAC] THEN
  X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  UNDISCH_TAC `beal_prof_shape_unary_reflects (:B) m n S S' g` THEN
  REWRITE_TAC[beal_prof_shape_unary_reflects] THEN
  DISCH_THEN(MP_TAC o SPEC `d:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `E:idx->bool`; `S':beal_shape`;
    `ring_pow (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) u n`;
    `\e:idx. beal_prof_shape_unary_f g (beal_lm_bose_impl_stage (Lm:beal_lm) i)
               ((x:idx->num->B) e)`; `j:num`]
   BEAL_BOSE_WEIGHTED_POWERS_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(SET_RULE
   `(s:(idx->B)->bool) = t ==> t SUBSET u ==> s SUBSET u`) THEN
  MATCH_MP_TAC BEAL_CONE_LEG_POWER_CONGR THEN
  X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_lm_bose_impl_obs] THEN
  ASM_SIMP_TAC[RING_POW_POW]);;

type_invention_error := false;;
