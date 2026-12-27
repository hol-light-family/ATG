(* ========================================================================= *)
(* Scaling trials: two bodies over two prices on the same field that have a  *)
(* common generating family (beal_gauss_match_body); for a price and its     *)
(* dilation by g the ordinary prices and the cone prices of matching bodies  *)
(* differ by the dilation of the sites and the factor 1/g                    *)
(* (BEAL_GAUSS_MATCH_BODY_ORD_SCALE, _COST_SCALE);                           *)
(* hence the scaling law of the price of a trial                             *)
(* (BEAL_GAUSS_TRIAL_PRICE_SCALE). Sums of matching bodies match             *)
(* (BEAL_GAUSS_MATCH_BODY_ADD, _SUM), and so do the bodies at a site of two  *)
(* legs with a common generating family and the bodies of a view (_LEG,      *)
(* _VIEW).                                                                   *)
(*                                                                           *)
(* Encoding (bodies, legs, views, costs: the cone files; prices and their    *)
(* dilation: Beal/beal_gauss_price_at.ml; trials: Beal/beal_gauss_trial.ml,  *)
(* Beal/beal_gauss_valid.ml).                                                *)
(* - A price is p:beal_pmb with beal_cone_price_model p, and its price model *)
(*   is p itself; its dilation by g is beal_cone_pm_scale p g with the       *)
(*   hypothesis &0 < g (it has the ring of p: BEAL_CONE_PM_SCALE_RING).      *)
(*   Bodies and families over B have the types beal_body, beal_fam at the    *)
(*   type variable B, written out.                                           *)
(* - beal_gauss_match_body takes the two prices and the carrier X first.     *)
(*   Where the common family is built with the ring operations               *)
(*   (BEAL_GAUSS_MATCH_BODY_ADD, _SUM, _VIEW) the statements have            *)
(*   beal_cone_pm_ring p = beal_cone_pm_ring q.                              *)
(* - The dilation of the sites of a body is                                  *)
(*   beal_cone_body_map p X c (\a. g % a), of a view                         *)
(*   rh_view_map V (\a. g % a), of the weights \j. g * w j; 1/g is inv g.    *)
(* - BEAL_GAUSS_MATCH_BODY_SUM: the index set is a finite set J:C->bool.     *)
(*   _LEG: the index set J of the common generating family of the two legs   *)
(*   is a finite set J:idx->bool (the format of the atom family,             *)
(*   BEAL_CONE_LEG_GEN_AT_SITE); the legs are M, N.                          *)
(* - An environment on X is E:beal_env with beal_cone_env_carrier E = X.     *)
(* - The cost laws: BEAL_GAUSS_MATCH_BODY_ORD_SCALE and _COST_SCALE use      *)
(*   BEAL_CONE_COSTS_ORD_EQ and BEAL_CONE_COSTS_TENDSTO_COST of              *)
(*   Beal/beal_cone.ml (the needs line below); BEAL_GAUSS_TRIAL_PRICE_SCALE  *)
(*   follows from _COST_SCALE.                                               *)
(* - The typing is explicit (price models, bodies, legs, FINITE X,           *)
(*   ~(X = {}), the carriers of the view and of the environment, the trial,  *)
(*   the arena). BEAL_GAUSS_MATCH_BODY_VIEW has no typing hypothesis but the *)
(*   equality of the rings.                                                  *)
(* Inputs: Beal/beal_gauss_valid.ml (beal_gauss_trial_body,                  *)
(* BEAL_GAUSS_TRIAL_BODY_SEP, beal_gauss_trial_price; through it             *)
(* Beal/beal_gauss_trial.ml: BEAL_GAUSS_TRIAL_GEN_LEG,                       *)
(* beal_gauss_trial_scale), Beal/beal_cone_costs.ml and                      *)
(* Beal/beal_cone_costs_b.ml, Beal/beal_cone.ml (the cost laws);             *)
(* Tensor/tr_tensor_layout_basic.ml through the prelude.                     *)
(* Lemmas of the proofs: BEAL_GAUSS_SCALE_LIM_DILATE (a limit at infinity    *)
(* along r -> g r) and BEAL_GAUSS_SCALE_BACKS_MAP (the dilation of the backs *)
(* at scale r is the backs at scale g r).                                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 11 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_gauss_valid.ml";;
needs "Beal/beal_cone_costs.ml";;
needs "Beal/beal_cone.ml";;
needs "Beal/beal_cone_costs_b.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Matching bodies.                                                          *)
(* ------------------------------------------------------------------------- *)

(* Matching bodies: two bodies can use the same generating family before     *)
(* re-placement                                                              *)
let beal_gauss_match_body = new_definition
 `beal_gauss_match_body (p:beal_pmb) (q:beal_pmb) (X:idx->bool)
                        (b:(real^2)layout#(idx->idx->B)->bool)
                        (c:(real^2)layout#(idx->idx->B)->bool) <=>
    ?t. beal_cone_body_gen p X b t /\ beal_cone_body_gen q X c t`;;

let BEAL_GAUSS_MATCH_BODY_ADD = prove
 (`!(p:beal_pmb) (q:beal_pmb) X b b' c c'.
        beal_cone_price_model p /\ beal_cone_price_model q /\
        beal_cone_pm_ring p = beal_cone_pm_ring q /\
        beal_cone_body p X b /\ beal_cone_body p X b' /\
        beal_cone_body q X c /\ beal_cone_body q X c' /\
        beal_gauss_match_body p q X b c /\ beal_gauss_match_body p q X b' c'
        ==> beal_gauss_match_body p q X (beal_cone_body_add p X b b')
                                        (beal_cone_body_add q X c c')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_gauss_match_body] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `t':(real^2)layout#(idx->idx->B)`
    STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `t:(real^2)layout#(idx->idx->B)`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `beal_cone_fam_tmul (beal_cone_pm_ring (p:beal_pmb))
      (t:(real^2)layout#(idx->idx->B)) t'` THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_GEN_ADD]);;

let BEAL_GAUSS_MATCH_BODY_SUM = prove
 (`!(p:beal_pmb) (q:beal_pmb) X (J:C->bool) b c.
        beal_cone_price_model p /\ beal_cone_price_model q /\
        beal_cone_pm_ring p = beal_cone_pm_ring q /\ FINITE J /\
        (!j. j IN J
             ==> beal_cone_body p X (b j) /\ beal_cone_body q X (c j) /\
                 beal_gauss_match_body p q X (b j) (c j))
        ==> beal_gauss_match_body p q X (beal_cone_body_sum p X J b)
                                        (beal_cone_body_sum q X J c)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`J:C->bool`,`J:C->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_SUM_CLAUSES; beal_gauss_match_body;
      BEAL_CONE_BODY_ZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FORALL_IN_INSERT; BEAL_CONE_BODY_SUM_CLAUSES;
    BEAL_GAUSS_MATCH_BODY_ADD; BEAL_CONE_BODY_SUM]);;

let BEAL_GAUSS_MATCH_BODY_LEG = prove
 (`!(p:beal_pmb) (q:beal_pmb) X (J:idx->bool) M N f a.
        beal_cone_price_model p /\ beal_cone_price_model q /\
        beal_cone_leg p X M /\ beal_cone_leg q X N /\ FINITE J /\
        beal_cone_leg_gen p X M J f /\ beal_cone_leg_gen q X N J f
        ==> beal_gauss_match_body p q X (beal_cone_leg_at_site p X M a)
                                        (beal_cone_leg_at_site q X N a)`,
  ASM_SMT_TAC[beal_gauss_match_body; BEAL_CONE_LEG_GEN_AT_SITE]);;

(* Only the equality of the rings is needed *)
let BEAL_GAUSS_MATCH_BODY_VIEW = prove
 (`!(p:beal_pmb) (q:beal_pmb) X V.
        beal_cone_pm_ring p = beal_cone_pm_ring q
        ==> beal_gauss_match_body p q X (beal_cone_body_view p X V)
                                        (beal_cone_body_view q X V)`,
  ASM_SMT_TAC[beal_gauss_match_body; BEAL_CONE_BODY_VIEW_GEN]);;

(* ------------------------------------------------------------------------- *)
(* The dilation of a price (the theorems that use the cost laws).            *)
(* ------------------------------------------------------------------------- *)

let BEAL_GAUSS_MATCH_BODY_ORD_SCALE = prove
 (`!(p:beal_pmb) X b c g.
        beal_cone_price_model p /\ FINITE X /\ &0 < g /\
        beal_cone_body (beal_cone_pm_scale p g) X b /\ beal_cone_body p X c /\
        beal_gauss_match_body (beal_cone_pm_scale p g) p X b c
        ==> beal_cone_body_ord (beal_cone_pm_scale p g) X b =
            inv g * beal_cone_body_ord p X
                      (beal_cone_body_map p X c (\a. g % a))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_gauss_match_body] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `t:(real^2)layout#(idx->idx->B)`
    STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[BEAL_CONE_COSTS_ORD_EQ; BEAL_CONE_PM_SCALE] THEN
  MP_TAC(ISPECL [`p:beal_pmb`; `X:idx->bool`;
                 `beal_cone_body_map (p:beal_pmb) X c (\a:real^2. g % a)`;
                 `beal_cone_fam_map (t:(real^2)layout#(idx->idx->B))
                                    (\a:real^2. g % a)`]
                BEAL_CONE_COSTS_ORD_EQ) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_MAP; BEAL_CONE_BODY_GEN_MAP;
    BEAL_CONE_PM_SCALE_REAL; BEAL_CONE_PM_SCALE_RING; beal_cone_fam_map;
    beal_cone_fam_lay; beal_cone_fam_total; beal_cone_fam_coeff]);;

(* A limit at infinity along a dilation of the variable                      *)
let BEAL_GAUSS_SCALE_LIM_DILATE = prove
 (`!f l g. &0 < g /\ (f ---> l) at_posinfinity
           ==> ((\r. f (g * r)) ---> l) at_posinfinity`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REALLIM_AT_POSINFINITY] THEN
  STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN EXISTS_TAC `b / g` THEN
  ASM_SMT_TAC[real_ge; REAL_LE_LDIV_EQ]);;

(* The dilation of the backs at scale r is the backs at scale g r (for       *)
(* BEAL_GAUSS_MATCH_BODY_COST_SCALE)                                         *)
let BEAL_GAUSS_SCALE_BACKS_MAP = prove
 (`!R r g. rh_view_map (beal_cone_rows_backs R r) (\a:real^2. g % a) =
           beal_cone_rows_backs R (g * r)`,
  REWRITE_TAC[beal_cone_rows_backs; RH_VIEW_MAP_MAP; VECTOR_MUL_ASSOC]);;

let BEAL_GAUSS_MATCH_BODY_COST_SCALE = prove
 (`!(p:beal_pmb) X b c g E.
        beal_cone_price_model p /\ FINITE X /\ ~(X = {}) /\ &0 < g /\
        beal_cone_body (beal_cone_pm_scale p g) X b /\ beal_cone_body p X c /\
        beal_gauss_match_body (beal_cone_pm_scale p g) p X b c /\
        beal_cone_body_sep (beal_cone_pm_scale p g) X b /\
        beal_cone_body_sep p X c /\ beal_cone_env_carrier E = X
        ==> beal_cone_body_cost (beal_cone_pm_scale p g) X b E =
            inv g * beal_cone_body_cost p X
                      (beal_cone_body_map p X c (\a. g % a)) E`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `E:beal_env` BEAL_CONE_ENV_ROWS_EXISTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `R:beal_rows` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `beal_cone_rows_carrier R = X` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_ROWS_ENV]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `E:beal_env`)) THEN
  MATCH_MP_TAC(ISPEC `at_posinfinity` REALLIM_UNIQUE) THEN
  EXISTS_TAC
   `\r. beal_cone_body_ord (beal_cone_pm_scale (p:beal_pmb) g) X
          (beal_cone_body_backed (beal_cone_pm_scale p g) X b R r) -
        r * beal_cone_rows_base R` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_AT_POSINFINITY] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_COSTS_TENDSTO_COST; BEAL_CONE_PM_SCALE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\r. beal_cone_body_ord (beal_cone_pm_scale (p:beal_pmb) g) X
          (beal_cone_body_backed (beal_cone_pm_scale p g) X b R r) -
        r * beal_cone_rows_base R) =
    (\r. inv g *
         (\s. beal_cone_body_ord p X
                (beal_cone_body_backed p X
                   (beal_cone_body_map p X c (\a. g % a)) R s) -
              s * beal_cone_rows_base R) (g * r))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `r:real` THEN
    MP_TAC(ISPECL
     [`p:beal_pmb`; `X:idx->bool`;
      `beal_cone_body_backed (beal_cone_pm_scale (p:beal_pmb) g) X b R r`;
      `beal_cone_body_backed (p:beal_pmb) X c R r`; `g:real`]
     BEAL_GAUSS_MATCH_BODY_ORD_SCALE) THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_BACKED; BEAL_CONE_PM_SCALE] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[beal_cone_body_backed; BEAL_GAUSS_MATCH_BODY_ADD;
       BEAL_CONE_BODY_VIEW; BEAL_CONE_ROWS_BACKS; BEAL_CONE_PM_SCALE_RING;
       BEAL_GAUSS_MATCH_BODY_VIEW; BEAL_CONE_PM_SCALE];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[beal_cone_body_backed; BEAL_CONE_BODY_ADD_MAP;
      BEAL_CONE_BODY_VIEW; BEAL_CONE_ROWS_BACKS; BEAL_CONE_BODY_MAP_VIEW;
      BEAL_GAUSS_SCALE_BACKS_MAP] THEN
    UNDISCH_TAC `&0 < g` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_LMUL THEN
  ASM_SIMP_TAC[BEAL_GAUSS_SCALE_LIM_DILATE; BEAL_CONE_COSTS_TENDSTO_COST;
    BEAL_CONE_BODY_MAP; BEAL_CONE_BODY_SEP_MAP]);;

let BEAL_GAUSS_TRIAL_PRICE_SCALE = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial) a (p:beal_pmb) w g.
        FINITE nu /\ FINITE X /\ ~(X = {}) /\ beal_gauss_trial ka nu X tt /\
        beal_cone_price_model p /\
        beal_gauss_arena ka (beal_cone_pm_ring p) a /\ &0 < g
        ==> beal_gauss_trial_price ka nu tt (beal_gauss_arena_scale a g)
                                   (beal_cone_pm_scale p g) w =
            inv g * beal_gauss_trial_price ka nu (beal_gauss_trial_scale tt g)
                                           a p (\j. g * w j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_cone_price_model (beal_cone_pm_scale (p:beal_pmb) g)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[BEAL_CONE_PM_SCALE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_gauss_arena (ka:A ring)
      (beal_cone_pm_ring (beal_cone_pm_scale (p:beal_pmb) g))
      (beal_gauss_arena_scale a g)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_PM_SCALE_RING; BEAL_GAUSS_ARENA_SCALE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_TRIAL_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_TRIAL_TAP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_TRIAL_ENV) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_TRIAL_FIN_S) THEN
  ASM_REWRITE_TAC[beal_gauss_trial_price; BEAL_GAUSS_TRIAL_SCALE_CLAUSES] THEN
  MP_TAC(ISPECL
   [`p:beal_pmb`; `X:idx->bool`;
    `beal_gauss_trial_body (ka:A ring) nu tt (beal_gauss_arena_scale a g)
                           (beal_cone_pm_scale (p:beal_pmb) g) w`;
    `beal_gauss_trial_body (ka:A ring) nu tt a (p:beal_pmb) (\j. g * w j)`;
    `g:real`; `beal_gauss_trial_env (tt:beal_gtrial)`]
   BEAL_GAUSS_MATCH_BODY_COST_SCALE) THEN
  ASM_SIMP_TAC[BEAL_GAUSS_TRIAL_BODY; BEAL_GAUSS_TRIAL_BODY_SEP] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[beal_gauss_trial_body] THEN
    MATCH_MP_TAC BEAL_GAUSS_MATCH_BODY_ADD THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_VIEW; BEAL_CONE_PM_SCALE_RING;
                 BEAL_CONE_BODY_SUM; BEAL_CONE_LEG_AT_SITE;
                 BEAL_GAUSS_TRIAL_LEG] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_GAUSS_MATCH_BODY_VIEW; BEAL_CONE_PM_SCALE_RING];
      ALL_TAC] THEN
    MATCH_MP_TAC BEAL_GAUSS_MATCH_BODY_SUM THEN
    ASM_SIMP_TAC[BEAL_CONE_PM_SCALE_RING; BEAL_CONE_LEG_AT_SITE;
                 BEAL_GAUSS_TRIAL_LEG] THEN
    X_GEN_TAC `s:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_GAUSS_MATCH_BODY_LEG THEN
    MAP_EVERY EXISTS_TAC
     [`beal_gauss_trial_idx (tt:beal_gtrial) s`;
      `\i x. beal_gauss_arena_eval (ka:A ring) (beal_cone_pm_ring (p:beal_pmb))
               nu a (\j. g * w j) (beal_gauss_trial_coeff tt s i x)`] THEN
    ASM_SIMP_TAC[BEAL_GAUSS_TRIAL_LEG; BEAL_GAUSS_TRIAL_FIN_IDX] THEN
    CONJ_TAC THENL
     [MP_TAC(INST
       [`beal_gauss_arena_scale (a:beal_arena) g`,`a:beal_arena`;
        `beal_cone_pm_scale (p:beal_pmb) g`,`p:beal_pmb`]
       (SPEC_ALL BEAL_GAUSS_TRIAL_GEN_LEG)) THEN
      ASM_REWRITE_TAC[BEAL_CONE_PM_SCALE_RING; BEAL_GAUSS_ARENA_SCALE_EVAL];
      ASM_SMT_TAC[BEAL_GAUSS_TRIAL_GEN_LEG]];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[beal_gauss_trial_body; BEAL_GAUSS_TRIAL_SCALE_CLAUSES;
    BEAL_CONE_BODY_ADD_MAP; BEAL_CONE_BODY_VIEW; BEAL_CONE_BODY_MAP_VIEW;
    BEAL_GAUSS_TENSOR_TRIALS_SUM_BODY] THEN
  AP_TERM_TAC THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_SUM_MAP; BEAL_CONE_LEG_AT_SITE;
               BEAL_GAUSS_TRIAL_LEG] THEN
  MATCH_MP_TAC BEAL_CONE_PRICE_SUM_CONGR THEN
  ASM_SIMP_TAC[BEAL_CONE_LEG_MAP_AT_SITE; BEAL_GAUSS_TRIAL_LEG;
    beal_gauss_trial_leg; BEAL_GAUSS_TRIAL_SCALE_CLAUSES]);;

type_invention_error := false;;
