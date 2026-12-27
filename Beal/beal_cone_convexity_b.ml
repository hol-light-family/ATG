(* ========================================================================= *)
(* Convexity of the stage, part b (part a: Beal/beal_cone_convexity.ml): the *)
(* stage r |-> ord (b backed at r) - r * base is antitone                    *)
(* (BEAL_CONE_COSTS_STAGE_ANTITONE). The theorem uses the cost laws          *)
(* BEAL_CONE_COSTS_ORD_SLIDE and BEAL_CONE_COSTS_TENDSTO_COST of             *)
(* Beal/beal_cone.ml, and that file needs part a (through                    *)
(* Beal/beal_cone_limit.ml), so the theorem stands in this separate file. It *)
(* is not one of the laws, although its name begins like theirs.             *)
(*                                                                           *)
(* Encoding: as Beal/beal_cone.ml and Beal/beal_cone_convexity.ml. Antitone  *)
(* is written out for f = \r. ord (b backed at r) - r * base:                *)
(* !r r'. r <= r' ==> f r' <= f r (the form in which                         *)
(* Beal/beal_gauss_dominance.ml applies it: to two scales r <= r').          *)
(* Inputs: Beal/beal_cone_convexity.ml (part a:                              *)
(* BEAL_CONE_ANTITONE_OF_CONVEX_BDD, BEAL_CONE_BODY_STAGE_CONVEX_OF_SLIDE);  *)
(* Beal/beal_cone.ml (the two laws); Beal/beal_cone_costs.ml,                *)
(* Beal/beal_cone_costs_b.ml (nothing of the latter is used).                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_costs.ml";;
needs "Beal/beal_cone_convexity.ml";;
needs "Beal/beal_cone.ml";;
needs "Beal/beal_cone_costs_b.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_CONE_COSTS_STAGE_ANTITONE = prove
 (`!(L:beal_pm) X b R.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        beal_cone_body_sep L X b
        ==> !r r'. r <= r'
                   ==> beal_cone_body_ord L X
                         (beal_cone_body_backed L X b R r') -
                       r' * beal_cone_rows_base R <=
                       beal_cone_body_ord L X
                         (beal_cone_body_backed L X b R r) -
                       r * beal_cone_rows_base R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_CONE_ANTITONE_OF_CONVEX_BDD THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_STAGE_CONVEX_OF_SLIDE;
     BEAL_CONE_COSTS_ORD_SLIDE];
    MP_TAC(SPEC_ALL BEAL_CONE_COSTS_TENDSTO_COST) THEN
    ASM_REWRITE_TAC[tendsto_real] THEN
    DISCH_THEN(MP_TAC o SPEC `&1`) THEN REWRITE_TAC[REAL_LT_01] THEN
    DISCH_TAC THEN
    EXISTS_TAC
     `beal_cone_body_cost (L:beal_pm) X b (beal_cone_rows_env R) + &1` THEN
    ASM_SMT_TAC[EVENTUALLY_MONO]]);;

type_invention_error := false;;
