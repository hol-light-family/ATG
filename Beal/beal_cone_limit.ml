(* ========================================================================= *)
(* The cone price as a limit. The stage of a body is antitone in the scale   *)
(* (convex and bounded above), so it tends to its infimum, in every          *)
(* presentation of the environment: the rear formula. From it: monotonicity, *)
(* convexity along slides, the price of full taps (the sectorial widths),    *)
(* translation (the drift), products.                                        *)
(*                                                                           *)
(* The file has no definition. Ten of its theorems are the proofs of laws of *)
(* Beal/beal_cone.ml: BEAL_CONE_PROOF_TENDSTO_COST, _COST_ISO, _COST_SLIDE,  *)
(* _COST_ATOM, _COST_TAP_ZERO, _DRIFT, _DRIFT_MIX, _COST_SHIFT, _COST_PROD,  *)
(* _COST_PI. Each is stated in the form of the law BEAL_CONE_COSTS_... of    *)
(* the same name: same variables, same hypotheses in the same order, same    *)
(* conclusion, so that the law is proved there by MATCH_ACCEPT_TAC; with one *)
(* exception, where the statement here has fewer hypotheses than the law:    *)
(*   BEAL_CONE_PROOF_DRIFT_MIX      has no hypothesis (the law has a finite  *)
(*                                  nonempty carrier).                       *)
(* For it the law follows by REWRITE_TAC with the theorem.                   *)
(* BEAL_CONE_PROOF_COST_MONO has the statement of BEAL_CONE_COSTS_COST_MONO  *)
(* of Beal/beal_cone_costs_b.ml; both follow from the two comparisons        *)
(* BEAL_CONE_BODY_FRAME_LE_COST and BEAL_CONE_BODY_FRAME_LE_OF_LE, which     *)
(* stand here (the first by REALLIM_LE from BEAL_CONE_BODY_FRAME_LE_STAGE).  *)
(* This file does not need Beal/beal_cone.ml and uses no law: of the         *)
(* convexity files it needs Beal/beal_cone_convexity.ml only.                *)
(*                                                                           *)
(* Encoding (that of Beal/beal_cone.ml).                                     *)
(* - Limits at infinity are (f ---> l) at_posinfinity; antitone is written   *)
(*   out: !r r'. r <= r' ==> f r' <= f r.                                    *)
(* - In BEAL_CONE_PROOF_TENDSTO_COST the stage is written                    *)
(*   out as in the law, \r. ord (b backed at r) - r * base                   *)
(*   (BEAL_CONE_PROOF_STAGE of Beal/beal_cone_back.ml converts);             *)
(*   BEAL_CONE_PROOF_STAGE_ANTI keeps the constant beal_cone_proof_stage.    *)
(* - An environment A on X is beal_cone_env_carrier A = X; rows R on X are   *)
(*   beal_cone_rows R /\ beal_cone_rows_carrier R = X, with the environment  *)
(*   beal_cone_rows_env R; the atom, the product and the pi of environments  *)
(*   are beal_cone_env_atom, _prod, _pi; the pi of rows is                   *)
(*   beal_cone_rows_pi K R over a finite set K of idx.                       *)
(* - The sectorial width at S of the tag of the index i is                   *)
(*   beal_cone_sector_w (beal_cone_rows_tag R i) S; the logarithm of a       *)
(*   cardinality is lib_rlog(&(CARD ..)).                                    *)
(* - BEAL_CONE_PROOF_BACKED_PI: the index set is a finite set K of idx (that *)
(*   of beal_cone_rows_pi), the family of carriers X is explicit and the     *)
(*   product is ixpi K X with the coordinates \x. ixapp K x i, as in the law *)
(*   BEAL_CONE_COSTS_COST_PI.                                                *)
(* Inputs: Beal/beal_cone_back.ml (BEAL_CONE_PROOF_STAGE, _STAGE_ISO,        *)
(* _ORD_STD, _ORD_BACKED_TAPS, _BACK_SUM; through it Beal/beal_cone_rear.ml, *)
(* Beal/beal_cone_mix.ml, Beal/beal_cone_frame.ml: _EXISTS_FRAME,            *)
(* _FRAME_SHIFT, Beal/beal_cone_ordinary.ml: _ORD_MONO, _ORD_PROD, _ORD_PI); *)
(* Beal/beal_cone_convexity.ml (BEAL_CONE_ANTITONE_OF_CONVEX_BDD,            *)
(* BEAL_CONE_BODY_STAGE_CONVEX_OF_SLIDE; through it Beal/beal_cone_costs.ml: *)
(* BEAL_CONE_BODY_FRAME_LE_STAGE); Beal/beal_cone_slide.ml                   *)
(* (BEAL_CONE_PROOF_SLIDE_ORD).                                              *)
(* Proofs. BEAL_CONE_PROOF_TENDSTO_COST: an antitone function bounded below  *)
(* converges at_posinfinity (BEAL_CONE_LIMIT_ANTITONE_CONVERGES, to the      *)
(* infimum of its values), the stage in the chosen presentation of the       *)
(* environment is eventually the same (BEAL_CONE_PROOF_STAGE_ISO along the   *)
(* identity), and BEAL_CONE_BODY_COST_UNIQUE for the chosen limit.           *)
(* _COST_ISO, BEAL_CONE_BODY_FRAME_LE_COST, _COST_SLIDE, _COST_TAPS,         *)
(* _COST_PROD, _COST_PI: uniqueness and comparison of limits                 *)
(* (REALLIM_UNIQUE, REALLIM_LE, REALLIM_UBOUND,                              *)
(* REALLIM_TRANSFORM_EVENTUALLY, REALLIM_SUM); _COST_TAPS uses the limit of  *)
(* the width increments against the rear sites,                              *)
(* BEAL_CONE_PROOF_WIDTH_TAIL_SUB. _COST_SHIFT_LE: the function              *)
(* x |-> cost (b shifted by x % a) - x * drift is convex (_COST_SLIDE) and   *)
(* bounded above (BEAL_CONE_PROOF_EXISTS_FRAME, _FRAME_SHIFT,                *)
(* _TENDSTO_DELTA), so antitone (BEAL_CONE_ANTITONE_OF_CONVEX_BDD).          *)
(* _COST_PROD, _BACKED_PI, _COST_PI: the index set of the product            *)
(* presentation is ixsum, that of the pi presentation ixsigma; the sums of   *)
(* bodies and of reals over them split (BEAL_CONE_LIMIT_SUM_IXSUM,           *)
(* _SUM_IXSIGMA, _RSUM_IXSUM, _RSUM_IXSIGMA), the tags, alphabets and        *)
(* coordinates at ixinl i, ixinr j, ixpair k i are those of the factors      *)
(* (_ROWS_PROD_COMPONENTS, _COORD_PROD, _ROWS_PI_COMPONENTS, _COORD_PI), so  *)
(* that the backs of a product are the sum of the pulled back backs of the   *)
(* factors (_BACKS_PROD, _BACKS_PI) and the bases add (_BASE_PROD,           *)
(* _BASE_PI). For the pi presentation the carrier ixpi K X is that of        *)
(* beal_cone_rows_pi K R by TR_BASIC_IXPI_EQ (the carriers agree on K).      *)
(* The other lemmas with the prefix BEAL_CONE_LIMIT_: _IS_ISO_REFL,          *)
(* _DRIFT_SMUL, _SUM_UNION, _SUM_IMAGE, _SUM_BODY (a finite or infinite sum  *)
(* of bodies is a body), _ADD4; and the tactic BEAL_CONE_LIMIT_ROWS_TAC (an  *)
(* environment of the goal is replaced by the environment of chosen rows,    *)
(* BEAL_CONE_ENV_ROWS_EXISTS).                                               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 38 of the 39 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_back.ml";;
needs "Beal/beal_cone_convexity.ml";;
needs "Beal/beal_cone_slide.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The rear formula.                                                         *)
(* ------------------------------------------------------------------------- *)

(* The corrected stage is convex and bounded above on the positive ray, so   *)
(* it is antitone                                                            *)
let BEAL_CONE_PROOF_STAGE_ANTI = prove
 (`!(L:beal_pm) X R b.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        beal_cone_body L X b
        ==> !r r'. r <= r'
                   ==> beal_cone_proof_stage L X b R r' <=
                       beal_cone_proof_stage L X b R r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[beal_cone_proof_stage] THEN
  MATCH_MP_TAC BEAL_CONE_ANTITONE_OF_CONVEX_BDD THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_STAGE_CONVEX_OF_SLIDE; BEAL_CONE_PROOF_SLIDE_ORD];
    ALL_TAC] THEN
  MP_TAC(INST
   [`beal_cone_body_tap (L:beal_pm) X (vec 0) (\x:idx. x)`,`c:beal_body`]
   (SPEC_ALL BEAL_CONE_PROOF_EXISTS_FRAME)) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_TAP; BEAL_CONE_BODY_SEP_TAP] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:real`) THEN EXISTS_TAC `d:real` THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `&0` THEN
  X_GEN_TAC `r:real` THEN REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
  MP_TAC(INST
   [`beal_cone_body_tap (L:beal_pm) X (vec 0) (\x:idx. x)`,`c:beal_body`]
   (SPEC_ALL BEAL_CONE_BODY_FRAME_LE_STAGE)) THEN
  ASM_SIMP_TAC[BEAL_CONE_PROOF_ORD_STD; BEAL_CONE_BODY_TAP] THEN
  REAL_ARITH_TAC);;

let BEAL_CONE_LIMIT_ANTITONE_CONVERGES = prove
 (`!f:real->real.
        (!x y. x <= y ==> f y <= f x) /\ (?m. !x. m <= f x)
        ==> ?l. (f ---> l) at_posinfinity`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_TAC `m:real`)) THEN
  MP_TAC(ISPEC `IMAGE (f:real->real) (:real)` INF) THEN
  REWRITE_TAC[FORALL_IN_IMAGE; IN_UNIV; IMAGE_EQ_EMPTY; UNIV_NOT_EMPTY] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `l = inf (IMAGE (f:real->real) (:real))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "glb")) THEN
  EXISTS_TAC `l:real` THEN REWRITE_TAC[REALLIM_AT_POSINFINITY; real_ge] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?x0. (f:real->real) x0 < l + e` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `x0:real` THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `l <= (f:real->real) x /\ f x <= f x0` MP_TAC THENL
   [ASM_SIMP_TAC[]; ASM_REAL_ARITH_TAC]);;

let BEAL_CONE_LIMIT_IS_ISO_REFL = prove
 (`!A. beal_cone_env_is_iso A A (\x:idx. x)`,
  REWRITE_TAC[beal_cone_env_is_iso; BIJ; INJ; SURJ] THEN MESON_TAC[]);;

(* The rear formula with actual limit in every presentation (proof of the    *)
(* law BEAL_CONE_COSTS_TENDSTO_COST)                                         *)
let BEAL_CONE_PROOF_TENDSTO_COST = prove
 (`!(L:beal_pm) X b R.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        beal_cone_body_sep L X b
        ==> ((\r. beal_cone_body_ord L X (beal_cone_body_backed L X b R r) -
                  r * beal_cone_rows_base R)
             ---> beal_cone_body_cost L X b (beal_cone_rows_env R))
            at_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`; `b:beal_body`;
                 `beal_cone_body_tap (L:beal_pm) X (vec 0) (\x:idx. x)`]
    BEAL_CONE_PROOF_EXISTS_FRAME) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_TAP] THEN DISCH_THEN(X_CHOOSE_TAC `d:real`) THEN
  MP_TAC(SPEC_ALL BEAL_CONE_PROOF_STAGE_ANTI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!r. &0 <= r ==> --d <= beal_cone_proof_stage (L:beal_pm) X b R r`
  ASSUME_TAC THENL
   [X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    REWRITE_TAC[beal_cone_proof_stage] THEN
    MP_TAC(ISPECL
     [`L:beal_pm`; `X:idx->bool`;
      `beal_cone_body_tap (L:beal_pm) X (vec 0) (\x:idx. x)`; `b:beal_body`;
      `d:real`; `R:beal_rows`; `r:real`] BEAL_CONE_BODY_FRAME_LE_STAGE) THEN
    ASM_SIMP_TAC[BEAL_CONE_PROOF_ORD_STD; BEAL_CONE_BODY_TAP] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!r. --d <= beal_cone_proof_stage (L:beal_pm) X b R r`
  ASSUME_TAC THENL
   [X_GEN_TAC `r:real` THEN ASM_CASES_TAC `&0 <= r` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `beal_cone_proof_stage (L:beal_pm) X b R (&0)` THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `beal_cone_proof_stage (L:beal_pm) X b R`
    BEAL_CONE_LIMIT_ANTITONE_CONVERGES) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `l:real`) THEN
  REWRITE_TAC[GSYM BEAL_CONE_PROOF_STAGE] THEN
  SUBGOAL_THEN
   `beal_cone_body_cost (L:beal_pm) X b (beal_cone_rows_env R) = l`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  MATCH_MP_TAC BEAL_CONE_BODY_COST_UNIQUE THEN
  ABBREV_TAC `R' = beal_cone_env_rows (beal_cone_rows_env R)` THEN
  MP_TAC(SPEC `beal_cone_rows_env R` BEAL_CONE_ENVIRONMENT_ROWS) THEN
  MP_TAC(SPEC `beal_cone_rows_env R` BEAL_CONE_ENV_ROWS_ENV) THEN
  ASM_SIMP_TAC[BEAL_CONE_ROWS_ENV] THEN STRIP_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM BEAL_CONE_PROOF_STAGE] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `beal_cone_proof_stage (L:beal_pm) X b R` THEN
  ASM_REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `&0` THEN
  ASM_SMT_TAC[BEAL_CONE_PROOF_STAGE_ISO; BEAL_CONE_BODY_COMAP_ID;
    BEAL_CONE_LIMIT_IS_ISO_REFL]);;

(* Rows R with beal_cone_rows_env R = A are chosen and put for A everywhere  *)
let BEAL_CONE_LIMIT_ROWS_TAC R A =
  X_CHOOSE_THEN R (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))
   (SPEC A BEAL_CONE_ENV_ROWS_EXISTS);;

(* Proof of the law BEAL_CONE_COSTS_COST_ISO *)
let BEAL_CONE_PROOF_COST_ISO = prove
 (`!(L:beal_pm) X Y A B e b.
        beal_cone_price_model L /\ FINITE X /\ FINITE Y /\
        ~(X = {}) /\ ~(Y = {}) /\
        beal_cone_env_carrier A = X /\ beal_cone_env_carrier B = Y /\
        beal_cone_body L Y b /\
        beal_cone_env_is_iso A B e /\ beal_cone_body_sep L Y b
        ==> beal_cone_body_cost L X (beal_cone_body_comap L Y X b e) A =
            beal_cone_body_cost L Y b B`,
  REPEAT GEN_TAC THEN
  BEAL_CONE_LIMIT_ROWS_TAC `R:beal_rows` `A:beal_env` THEN
  BEAL_CONE_LIMIT_ROWS_TAC `R':beal_rows` `B:beal_env` THEN
  ASM_SIMP_TAC[BEAL_CONE_ROWS_ENV] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `at_posinfinity:real net` REALLIM_UNIQUE) THEN
  EXISTS_TAC `beal_cone_proof_stage (L:beal_pm) Y b R'` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_AT_POSINFINITY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
    EXISTS_TAC
     `beal_cone_proof_stage (L:beal_pm) X (beal_cone_body_comap L Y X b e) R` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `&0` THEN
      ASM_SMT_TAC[BEAL_CONE_PROOF_STAGE_ISO];
      ASM_SMT_TAC[BEAL_CONE_PROOF_STAGE; BEAL_CONE_PROOF_TENDSTO_COST;
        BEAL_CONE_BODY_COMAP; BEAL_CONE_BODY_SEP_COMAP; beal_cone_env_is_iso;
        BEAL_CONE_ROWS_ENV; BIJ; INJ]];
    ASM_SMT_TAC[BEAL_CONE_PROOF_STAGE; BEAL_CONE_PROOF_TENDSTO_COST]]);;

let BEAL_CONE_PROOF_TENDSTO_DELTA = prove
 (`!(L:beal_pm) X b c R.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\ beal_cone_body L X c /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        beal_cone_body_sep L X b /\ beal_cone_body_sep L X c
        ==> ((\r. beal_cone_body_ord L X (beal_cone_body_backed L X b R r) -
                  beal_cone_body_ord L X (beal_cone_body_backed L X c R r))
             ---> beal_cone_body_cost L X b (beal_cone_rows_env R) -
                  beal_cone_body_cost L X c (beal_cone_rows_env R))
            at_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`; `c:beal_body`; `R:beal_rows`]
    BEAL_CONE_PROOF_TENDSTO_COST) THEN
  MP_TAC(SPEC_ALL BEAL_CONE_PROOF_TENDSTO_COST) THEN
  ASM_REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(MP_TAC o MATCH_MP REALLIM_SUB) THEN
  REWRITE_TAC[REAL_ARITH `(a - x) - (b - x):real = a - b`]);;

(* The comparison of bodies in all separated contexts gives the comparison   *)
(* of the cone prices; b SUBSET c gives the comparison with d = 0            *)
let BEAL_CONE_BODY_FRAME_LE_OF_LE = prove
 (`!(L:beal_pm) X b c.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body L X c /\ b SUBSET c
        ==> beal_cone_body_frame_le L X b c (&0)`,
  ASM_SMT_TAC[beal_cone_body_frame_le; REAL_ADD_RID; BEAL_CONE_PROOF_ORD_MONO;
    BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_COMAP; BEAL_CONE_BODY_SEP_ADD_RIGHT;
    BEAL_CONE_BODY_ADD_MONO; BEAL_CONE_BODY_COMAP_MONO;
      BEAL_CONE_BODY_ADD_SYM]);;

let BEAL_CONE_BODY_FRAME_LE_COST = prove
 (`!(L:beal_pm) X b c d A.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\ beal_cone_body L X c /\
        beal_cone_env_carrier A = X /\
        beal_cone_body_frame_le L X b c d /\
        beal_cone_body_sep L X b /\ beal_cone_body_sep L X c
        ==> beal_cone_body_cost L X b A <= beal_cone_body_cost L X c A + d`,
  REPEAT GEN_TAC THEN
  BEAL_CONE_LIMIT_ROWS_TAC `R:beal_rows` `A:beal_env` THEN
  ASM_SIMP_TAC[BEAL_CONE_ROWS_ENV] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `at_posinfinity:(real)net` REALLIM_LE) THEN
  MAP_EVERY EXISTS_TAC
   [`\r. beal_cone_body_ord (L:beal_pm) X (beal_cone_body_backed L X b R r) -
         r * beal_cone_rows_base R`;
    `\r. (beal_cone_body_ord (L:beal_pm) X (beal_cone_body_backed L X c R r) -
          r * beal_cone_rows_base R) + d`] THEN
  REWRITE_TAC[TRIVIAL_LIMIT_AT_POSINFINITY] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_PROOF_TENDSTO_COST THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[REALLIM_ADD; REALLIM_CONST; BEAL_CONE_PROOF_TENDSTO_COST];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `r:real` THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL BEAL_CONE_BODY_FRAME_LE_STAGE) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let BEAL_CONE_PROOF_COST_MONO = prove
 (`!(L:beal_pm) X b c A.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\ beal_cone_body L X c /\
        beal_cone_env_carrier A = X /\
        beal_cone_body_sep L X b /\ beal_cone_body_sep L X c /\ b SUBSET c
        ==> beal_cone_body_cost L X b A <= beal_cone_body_cost L X c A`,
  ASM_SMT_TAC[BEAL_CONE_BODY_FRAME_LE_COST; BEAL_CONE_BODY_FRAME_LE_OF_LE]);;

(* Proof of the law BEAL_CONE_COSTS_COST_SLIDE *)
let BEAL_CONE_PROOF_COST_SLIDE = prove
 (`!(L:beal_pm) X t b0 b1 bm A.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_env_carrier A = X /\
        beal_cone_body_slide L t X b0 b1 bm /\ &0 <= t /\ t <= &1 /\
        beal_cone_body_sep L X b0 /\ beal_cone_body_sep L X b1 /\
        beal_cone_body_sep L X bm
        ==> beal_cone_body_cost L X bm A <=
            (&1 - t) * beal_cone_body_cost L X b0 A +
            t * beal_cone_body_cost L X b1 A`,
  REPEAT GEN_TAC THEN
  BEAL_CONE_LIMIT_ROWS_TAC `R:beal_rows` `A:beal_env` THEN
  ASM_SIMP_TAC[BEAL_CONE_ROWS_ENV] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `at_posinfinity:real net` REALLIM_LE) THEN
  MAP_EVERY EXISTS_TAC
   [`\r. beal_cone_body_ord (L:beal_pm) X (beal_cone_body_backed L X bm R r) -
         r * beal_cone_rows_base R`;
    `\r. (&1 - t) *
         (beal_cone_body_ord (L:beal_pm) X (beal_cone_body_backed L X b0 R r) -
          r * beal_cone_rows_base R) +
         t *
         (beal_cone_body_ord (L:beal_pm) X (beal_cone_body_backed L X b1 R r) -
          r * beal_cone_rows_base R)`] THEN
  ASM_SIMP_TAC[BEAL_CONE_PROOF_TENDSTO_COST; TRIVIAL_LIMIT_AT_POSINFINITY;
    BEAL_CONE_BODY_SLIDE_BODY] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REALLIM_ADD THEN CONJ_TAC THEN MATCH_MP_TAC REALLIM_LMUL THEN
    ASM_SIMP_TAC[BEAL_CONE_PROOF_TENDSTO_COST; BEAL_CONE_BODY_SLIDE_BODY];
    ALL_TAC] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `r:real` THEN
  REWRITE_TAC[beal_cone_body_backed] THEN
  MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`; `t:real`;
     `beal_cone_body_add (L:beal_pm) X b0
        (beal_cone_body_view L X (beal_cone_rows_backs R r))`;
     `beal_cone_body_add (L:beal_pm) X b1
        (beal_cone_body_view L X (beal_cone_rows_backs R r))`;
     `beal_cone_body_add (L:beal_pm) X bm
        (beal_cone_body_view L X (beal_cone_rows_backs R r))`]
     BEAL_CONE_PROOF_SLIDE_ORD) THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_SLIDE_ADD; BEAL_CONE_BODY_SLIDE_REFL; BEAL_CONE_BODY_VIEW;
    BEAL_CONE_ROWS_BACKS]);;

(* ------------------------------------------------------------------------- *)
(* Full taps, atoms, the drift.                                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_PROOF_COST_TAPS = prove
 (`!(L:beal_pm) X R S.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        FINITE S /\ ~(S = {})
        ==> beal_cone_body_cost L X
              (beal_cone_body_taps L X S (\x:idx. x)) (beal_cone_rows_env R) =
            sum (beal_cone_rows_index R)
              (\i. beal_cone_sector_w (beal_cone_rows_tag R i) S *
                   lib_rlog(&(CARD(beal_cone_rows_alpha R i))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(beal_cone_rows_index R)` ASSUME_TAC THENL
   [ASM_MESON_TAC[beal_cone_rows]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `at_posinfinity:real net` REALLIM_UNIQUE) THEN
  EXISTS_TAC
   `\r. beal_cone_body_ord (L:beal_pm) X
          (beal_cone_body_backed L X (beal_cone_body_taps L X S (\x:idx. x)) R r) -
        r * beal_cone_rows_base R` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_AT_POSINFINITY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_PROOF_TENDSTO_COST THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_TAPS; BEAL_CONE_BODY_SEP_TAPS];
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\r. sum (beal_cone_rows_index R)
          (\i. (tr_tensor_flat_width
                  (S UNION beal_cone_proof_tail (beal_cone_rows_tag R i) r) -
                tr_tensor_flat_width
                  ({vec 0} UNION beal_cone_proof_tail (beal_cone_rows_tag R i) r)) *
               lib_rlog(&(CARD(beal_cone_rows_alpha R i))))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `&0` THEN
    ASM_SMT_TAC[BEAL_CONE_PROOF_ORD_STD; BEAL_CONE_BODY_TAPS_SINGLETON;
      BEAL_CONE_PROOF_ORD_BACKED_TAPS; FINITE_SING; SUM_SUB; SUM_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC REALLIM_RMUL THEN
  ASM_SMT_TAC[BEAL_CONE_PROOF_WIDTH_TAIL_SUB; FINITE_SING; BEAL_CONE_SECTOR_W_SINGLETON;
    BEAL_CONE_SECTOR_DOT_ZERO]);;

(* Proof of the law BEAL_CONE_COSTS_COST_ATOM *)
let BEAL_CONE_PROOF_COST_ATOM = prove
 (`!(L:beal_pm) X si S.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        FINITE S /\ ~(S = {})
        ==> beal_cone_body_cost L X
              (beal_cone_body_taps L X S (\x:idx. x))
              (beal_cone_env_atom si X) =
            beal_cone_sector_w si S * lib_rlog(&(CARD X))`,
  ASM_SMT_TAC[BEAL_CONE_PROOF_COST_TAPS; BEAL_CONE_ROWS_ATOM; BEAL_CONE_ROWS_ENV_ATOM;
    beal_cone_rows_atom; beal_cone_rows_index; beal_cone_rows_tag; beal_cone_rows_alpha;
    SUM_SING]);;

let BEAL_CONE_PROOF_COST_TAP = prove
 (`!(L:beal_pm) X R a.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X
        ==> beal_cone_body_cost L X
              (beal_cone_body_tap L X a (\x:idx. x)) (beal_cone_rows_env R) =
            beal_cone_rows_drift R a`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM BEAL_CONE_BODY_TAPS_SINGLETON;
    BEAL_CONE_PROOF_COST_TAPS; FINITE_SING; NOT_INSERT_EMPTY; beal_cone_rows_drift;
    BEAL_CONE_SECTOR_W_SINGLETON]);;

(* Proof of the law BEAL_CONE_COSTS_COST_TAP_ZERO *)
let BEAL_CONE_PROOF_COST_TAP_ZERO = prove
 (`!(L:beal_pm) X A.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_env_carrier A = X
        ==> beal_cone_body_cost L X
              (beal_cone_body_tap L X (vec 0) (\x:idx. x)) A = &0`,
  REPEAT GEN_TAC THEN
  BEAL_CONE_LIMIT_ROWS_TAC `R:beal_rows` `A:beal_env` THEN
  ASM_SIMP_TAC[BEAL_CONE_ROWS_ENV; BEAL_CONE_PROOF_COST_TAP; beal_cone_rows_drift;
    BEAL_CONE_SECTOR_DOT_ZERO; REAL_MUL_LZERO; SUM_0]);;

(* Proof of the law BEAL_CONE_COSTS_DRIFT (L occurs in the hypothesis only)  *)
let BEAL_CONE_PROOF_DRIFT = prove
 (`!(L:beal_pm) R a.
        beal_cone_price_model L /\
        FINITE (beal_cone_rows_carrier R) /\
        ~(beal_cone_rows_carrier R = {}) /\ beal_cone_rows R
        ==> beal_cone_env_drift (beal_cone_rows_env R) a =
            beal_cone_rows_drift R a`,
  ASM_SMT_TAC[BEAL_CONE_ENV_ROWS_ENV; beal_cone_env_drift; BEAL_CONE_ROWS_ENV;
    BEAL_CONE_PROOF_COST_TAP]);;

(* Proof of the law BEAL_CONE_COSTS_DRIFT_MIX, without its hypotheses        *)
let BEAL_CONE_PROOF_DRIFT_MIX = prove
 (`!A s t a p.
        beal_cone_env_drift A (s % a + t % p) =
        s * beal_cone_env_drift A a + t * beal_cone_env_drift A p`,
  ASM_SMT_TAC[beal_cone_env_drift; beal_cone_rows_drift; BEAL_CONE_SECTOR_DOT_ADD;
    BEAL_CONE_SECTOR_DOT_SMUL; BEAL_CONE_ENV_ROWS_ENV; beal_cone_rows; SUM_LMUL;
    SUM_ADD; SUM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Translation.                                                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_LIMIT_DRIFT_SMUL = prove
 (`!R x a. beal_cone_rows_drift R (x % a) = x * beal_cone_rows_drift R a`,
  REWRITE_TAC[beal_cone_rows_drift; BEAL_CONE_SECTOR_DOT_SMUL;
              GSYM SUM_LMUL; REAL_MUL_ASSOC]);;

let BEAL_CONE_PROOF_COST_SHIFT_LE = prove
 (`!(L:beal_pm) X b R a.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        beal_cone_body_sep L X b
        ==> beal_cone_body_cost L X (beal_cone_body_shift L X b a)
              (beal_cone_rows_env R) <=
            beal_cone_body_cost L X b (beal_cone_rows_env R) +
            beal_cone_rows_drift R a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. beal_cone_body (L:beal_pm) X (beal_cone_body_shift L X b p) /\
        beal_cone_body_sep L X (beal_cone_body_shift L X b p)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_SEP_SHIFT; beal_cone_body_shift; BEAL_CONE_BODY_MAP];
    ALL_TAC] THEN
  MP_TAC(ISPEC
   `\x. beal_cone_body_cost (L:beal_pm) X (beal_cone_body_shift L X b (x % a))
          (beal_cone_rows_env R) - x * beal_cone_rows_drift R a`
   BEAL_CONE_ANTITONE_OF_CONVEX_BDD) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[real_convex_on; IN_UNIV] THEN
      REPEAT GEN_TAC THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `u = &1 - v` SUBST_ALL_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`; `v:real`;
         `beal_cone_body_shift (L:beal_pm) X b (x % a)`;
         `beal_cone_body_shift (L:beal_pm) X b (y % a)`;
         `beal_cone_body_shift (L:beal_pm) X b
            ((&1 - v) % (x % a) + v % (y % a))`;
         `beal_cone_rows_env R`] BEAL_CONE_PROOF_COST_SLIDE) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[BEAL_CONE_ROWS_ENV; BEAL_CONE_BODY_SLIDE_SHIFT;
         BEAL_CONE_BODY_SLIDE_REFL];
        ALL_TAC] THEN
      REWRITE_TAC[VECTOR_ARITH
       `((&1 - v) * x + v * y) % (a:real^2) =
        (&1 - v) % (x % a) + v % (y % a)`] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`;
                   `beal_cone_body_tap (L:beal_pm) X (vec 0) (\x:idx. x)`;
                   `b:beal_body`] BEAL_CONE_PROOF_EXISTS_FRAME) THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_TAP; BEAL_CONE_BODY_SEP_TAP] THEN
    DISCH_THEN(X_CHOOSE_TAC `d:real`) THEN EXISTS_TAC `d:real` THEN
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `x:real` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`; `b:beal_body`;
                   `beal_cone_body_tap (L:beal_pm) X (vec 0) (\x:idx. x)`;
                   `d:real`; `x % a:real^2`] BEAL_CONE_PROOF_FRAME_SHIFT) THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_TAP; BEAL_CONE_BODY_SHIFT_TAP;
                 VECTOR_ADD_LID] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`; `R:beal_rows`; `x % a:real^2`]
      BEAL_CONE_PROOF_COST_TAP) THEN
    ASM_REWRITE_TAC[BEAL_CONE_LIMIT_DRIFT_SMUL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(ISPEC `at_posinfinity:real net` REALLIM_UBOUND) THEN
    EXISTS_TAC
     `\r. beal_cone_body_ord (L:beal_pm) X
            (beal_cone_body_backed L X (beal_cone_body_shift L X b (x % a)) R r) -
          beal_cone_body_ord L X
            (beal_cone_body_backed L X
               (beal_cone_body_tap L X (x % a) (\x:idx. x)) R r)` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_AT_POSINFINITY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_CONE_PROOF_TENDSTO_DELTA THEN
      ASM_SIMP_TAC[BEAL_CONE_BODY_TAP; BEAL_CONE_BODY_SEP_TAP];
      MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `r:real` THEN
      ASM_SIMP_TAC[REAL_ARITH `a - b <= d <=> a <= b + d`;
        BEAL_CONE_BODY_FRAME_LE_STAGE; BEAL_CONE_BODY_TAP]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`&0`; `&1`]) THEN
  ASM_SMT_TAC[VECTOR_MUL_LID; VECTOR_MUL_LZERO; BEAL_CONE_BODY_SHIFT_ZERO]);;

(* Proof of the law BEAL_CONE_COSTS_COST_SHIFT *)
let BEAL_CONE_PROOF_COST_SHIFT = prove
 (`!(L:beal_pm) X b A a.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\ beal_cone_env_carrier A = X /\
        beal_cone_body_sep L X b
        ==> beal_cone_body_cost L X (beal_cone_body_shift L X b a) A =
            beal_cone_body_cost L X b A + beal_cone_env_drift A a`,
  REPEAT GEN_TAC THEN
  BEAL_CONE_LIMIT_ROWS_TAC `R:beal_rows` `A:beal_env` THEN
  ASM_SIMP_TAC[BEAL_CONE_ROWS_ENV] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_CONE_PROOF_DRIFT; GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_PROOF_COST_SHIFT_LE THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `beal_cone_body (L:beal_pm) X (beal_cone_body_shift L X b a)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[beal_cone_body_shift; BEAL_CONE_BODY_MAP]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`L:beal_pm`; `X:idx->bool`; `beal_cone_body_shift (L:beal_pm) X b a`;
      `R:beal_rows`; `--a:real^2`] BEAL_CONE_PROOF_COST_SHIFT_LE) THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_SEP_SHIFT; BEAL_CONE_BODY_SHIFT_SHIFT;
                 VECTOR_ADD_RINV; BEAL_CONE_BODY_SHIFT_ZERO] THEN
    REWRITE_TAC[beal_cone_rows_drift; BEAL_CONE_SECTOR_DOT_NEG;
                REAL_MUL_LNEG; SUM_NEG] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Products.                                                                 *)
(* ------------------------------------------------------------------------- *)

(* Lemmas: sums of bodies and of reals over a union, an injective image, a   *)
(* sum and a sigma of index sets; the components of the product presentation *)
let BEAL_CONE_LIMIT_SUM_UNION = prove
 (`!(L:beal_pm) X (s:K->bool) t v.
        beal_cone_price_model L /\ FINITE s /\ FINITE t /\ DISJOINT s t
        ==> beal_cone_body_sum L X (s UNION t) v =
            beal_cone_body_add L X (beal_cone_body_sum L X s v)
                                   (beal_cone_body_sum L X t v)`,
  ASM_SMT_TAC[beal_cone_body_sum; beal_cone_body_monoid; BEAL_CONE_CSUM_UNION;
    BEAL_CONE_BODY_MONOID]);;

let BEAL_CONE_LIMIT_SUM_IMAGE = prove
 (`!(L:beal_pm) X (g:J->K) s v.
        beal_cone_price_model L /\
        (!x y. x IN s /\ y IN s /\ g x = g y ==> x = y)
        ==> beal_cone_body_sum L X (IMAGE g s) v =
            beal_cone_body_sum L X s (\x. v (g x))`,
  ASM_SMT_TAC[beal_cone_body_sum; beal_cone_body_monoid; BEAL_CONE_CSUM_IMAGE;
    BEAL_CONE_BODY_MONOID]);;

let BEAL_CONE_LIMIT_SUM_BODY = prove
 (`!(L:beal_pm) X (s:K->bool) v.
        beal_cone_price_model L
        ==> beal_cone_body L X (beal_cone_body_sum L X s v)`,
  ASM_SMT_TAC[BEAL_CONE_CSUM_IN; beal_cone_body_monoid; BEAL_CONE_BODY_MONOID;
    beal_cone_body_sum]);;

let BEAL_CONE_LIMIT_SUM_IXSUM = prove
 (`!(L:beal_pm) X J1 J2 v.
        beal_cone_price_model L /\ FINITE J1 /\ FINITE J2
        ==> beal_cone_body_sum L X (ixsum J1 J2) v =
            beal_cone_body_add L X
              (beal_cone_body_sum L X J1 (\i. v (ixinl i)))
              (beal_cone_body_sum L X J2 (\j. v (ixinr j)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ixsum] THEN
  MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`; `IMAGE ixinl (J1:idx->bool)`;
                 `IMAGE ixinr (J2:idx->bool)`; `v:idx->beal_body`]
    BEAL_CONE_LIMIT_SUM_UNION) THEN
  ASM_SMT_TAC[FINITE_IMAGE; DISJOINT; IN_IMAGE;
    TR_BASIC_IXSUM_INJ; BEAL_CONE_LIMIT_SUM_IMAGE]);;

let BEAL_CONE_LIMIT_SUM_IXSIGMA = prove
 (`!(L:beal_pm) X K J v.
        beal_cone_price_model L /\ FINITE K /\ (!k. k IN K ==> FINITE (J k))
        ==> beal_cone_body_sum L X (ixsigma K J) v =
            beal_cone_body_sum L X K
              (\k. beal_cone_body_sum L X (J k) (\i. v (ixpair k i)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`K:idx->bool`,`K:idx->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [SUBGOAL_THEN `ixsigma {} (J:idx->idx->bool) = {}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; TR_BASIC_IN_IXSIGMA; NOT_IN_EMPTY];
      ASM_SIMP_TAC[BEAL_CONE_BODY_SUM_CLAUSES]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`k:idx`; `K:idx->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ixsigma (k INSERT K) (J:idx->idx->bool) =
    IMAGE (ixpair k) (J k) UNION ixsigma K J`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; TR_BASIC_IN_IXSIGMA; IN_UNION; IN_IMAGE;
                IN_INSERT] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`;
                 `IMAGE (ixpair k) ((J:idx->idx->bool) k)`;
                 `ixsigma K (J:idx->idx->bool)`; `v:idx->beal_body`]
    BEAL_CONE_LIMIT_SUM_UNION) THEN
  ASM_SMT_TAC[FINITE_IMAGE; TR_BASIC_FINITE_IXSIGMA; DISJOINT; IN_IMAGE;
    TR_BASIC_IN_IXSIGMA; TR_BASIC_IXPAIR;
    BEAL_CONE_BODY_SUM_CLAUSES; BEAL_CONE_LIMIT_SUM_BODY; BEAL_CONE_LIMIT_SUM_IMAGE]);;

let BEAL_CONE_LIMIT_RSUM_IXSUM = prove
 (`!J1 J2 (f:idx->real).
        FINITE J1 /\ FINITE J2
        ==> sum (ixsum J1 J2) f =
            sum J1 (\i. f (ixinl i)) + sum J2 (\j. f (ixinr j))`,
  REWRITE_TAC[TR_TENSOR_SUM_IXSUM_LEMMA]);;

let BEAL_CONE_LIMIT_RSUM_IXSIGMA = prove
 (`!K J (f:idx->real).
        FINITE K /\ (!k. k IN K ==> FINITE (J k))
        ==> sum (ixsigma K J) f =
            sum K (\k. sum (J k) (\i. f (ixpair k i)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SUM_SUM_PRODUCT] THEN
  SUBGOAL_THEN
   `ixsigma K J =
    IMAGE (\(a,b). ixpair a b) {a,b | a IN K /\ b IN (J:idx->idx->bool) a}`
  SUBST1_TAC THENL
   [REWRITE_TAC[ixsigma; EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_THM;
                PAIR_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[SUM_IMAGE; FORALL_PAIR_THM; TR_BASIC_IXPAIR] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM]);;

let BEAL_CONE_LIMIT_ROWS_PROD_COMPONENTS = prove
 (`!R S. beal_cone_rows_index (beal_cone_rows_prod R S) =
         ixsum (beal_cone_rows_index R) (beal_cone_rows_index S) /\
         beal_cone_rows_tag (beal_cone_rows_prod R S) =
         ixcase (beal_cone_rows_tag R) (beal_cone_rows_tag S) /\
         beal_cone_rows_alpha (beal_cone_rows_prod R S) =
         ixcase (beal_cone_rows_alpha R) (beal_cone_rows_alpha S)`,
  REWRITE_TAC[beal_cone_rows_prod; beal_cone_rows_index; beal_cone_rows_tag;
              beal_cone_rows_alpha]);;

let BEAL_CONE_LIMIT_COORD_PROD = prove
 (`!R S. FINITE (beal_cone_rows_index R) /\ FINITE (beal_cone_rows_index S)
         ==> (!i. i IN beal_cone_rows_index R
                  ==> beal_cone_proof_coord (beal_cone_rows_prod R S) (ixinl i) =
                      (\p. beal_cone_proof_coord R i (ixfst p))) /\
             (!j. j IN beal_cone_rows_index S
                  ==> beal_cone_proof_coord (beal_cone_rows_prod R S) (ixinr j) =
                      (\p. beal_cone_proof_coord S j (ixsnd p)))`,
  ASM_SMT_TAC[beal_cone_proof_coord; beal_cone_rows_prod;
    beal_cone_rows_index; beal_cone_rows_equiv; BEAL_CONE_ENVIRONMENT_IXAPP_IXSUM]);;

let BEAL_CONE_LIMIT_BASE_PROD = prove
 (`!R S. beal_cone_rows R /\ beal_cone_rows S
         ==> beal_cone_rows_base (beal_cone_rows_prod R S) =
             beal_cone_rows_base R + beal_cone_rows_base S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_rows] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[beal_cone_rows_base; BEAL_CONE_LIMIT_ROWS_PROD_COMPONENTS;
    BEAL_CONE_LIMIT_RSUM_IXSUM; TR_BASIC_IXCASE]);;

let BEAL_CONE_LIMIT_BACKS_PROD = prove
 (`!(L:beal_pm) X Y R S r.
        beal_cone_price_model L /\ FINITE X /\ FINITE Y /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        beal_cone_rows S /\ beal_cone_rows_carrier S = Y
        ==> beal_cone_body_view L (ixprod X Y)
              (beal_cone_rows_backs (beal_cone_rows_prod R S) r) =
            beal_cone_body_add L (ixprod X Y)
              (beal_cone_body_comap L X (ixprod X Y)
                 (beal_cone_body_view L X (beal_cone_rows_backs R r)) ixfst)
              (beal_cone_body_comap L Y (ixprod X Y)
                 (beal_cone_body_view L Y (beal_cone_rows_backs S r)) ixsnd)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(beal_cone_rows_index R) /\ FINITE(beal_cone_rows_index S)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[beal_cone_rows]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CONE_PROOF_BACK_SUM; BEAL_CONE_ROWS_PROD;
    BEAL_CONE_LIMIT_ROWS_PROD_COMPONENTS; BEAL_CONE_LIMIT_SUM_IXSUM;
    TR_BASIC_IXCASE; BEAL_CONE_SEPARATION_IXPROD] THEN
  BINOP_TAC THEN ASM_SMT_TAC[BEAL_CONE_BODY_COMAP_SUM; BEAL_CONE_BODY_TAPS;
    BEAL_CONE_PROOF_TAIL_FINITE; BEAL_CONE_PRICE_SUM_CONGR; BEAL_CONE_BODY_COMAP_TAPS;
    BEAL_CONE_LIMIT_COORD_PROD; BEAL_CONE_SEPARATION_IXPROD]);;

let BEAL_CONE_LIMIT_ADD4 = prove
 (`!(L:beal_pm) X a c w1 w2.
        beal_cone_price_model L /\ beal_cone_body L X a /\
        beal_cone_body L X c /\ beal_cone_body L X w1 /\ beal_cone_body L X w2
        ==> beal_cone_body_add L X (beal_cone_body_add L X a c)
                                   (beal_cone_body_add L X w1 w2) =
            beal_cone_body_add L X (beal_cone_body_add L X a w1)
                                   (beal_cone_body_add L X c w2)`,
  ASM_SMT_TAC[BEAL_CONE_BODY_ADD_ASSOC; BEAL_CONE_BODY_ADD;
    BEAL_CONE_SEPARATION_ADD_RCOMM]);;

(* Proof of the law BEAL_CONE_COSTS_COST_PROD *)
let BEAL_CONE_PROOF_COST_PROD = prove
 (`!(L:beal_pm) X Y b c A B.
        beal_cone_price_model L /\ FINITE X /\ FINITE Y /\
        ~(X = {}) /\ ~(Y = {}) /\
        beal_cone_body L X b /\ beal_cone_body L Y c /\
        beal_cone_env_carrier A = X /\ beal_cone_env_carrier B = Y /\
        beal_cone_body_sep L X b /\ beal_cone_body_sep L Y c
        ==> beal_cone_body_cost L (ixprod X Y)
              (beal_cone_body_add L (ixprod X Y)
                 (beal_cone_body_comap L X (ixprod X Y) b ixfst)
                 (beal_cone_body_comap L Y (ixprod X Y) c ixsnd))
              (beal_cone_env_prod A B) =
            beal_cone_body_cost L X b A + beal_cone_body_cost L Y c B`,
  REPEAT GEN_TAC THEN
  BEAL_CONE_LIMIT_ROWS_TAC `R:beal_rows` `A:beal_env` THEN
  BEAL_CONE_LIMIT_ROWS_TAC `S:beal_rows` `B:beal_env` THEN
  ASM_SIMP_TAC[BEAL_CONE_ROWS_ENV; GSYM BEAL_CONE_ROWS_ENV_PROD] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CONE_SEPARATION_IXPROD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `at_posinfinity:real net` REALLIM_UNIQUE) THEN
  EXISTS_TAC
   `\r. beal_cone_body_ord (L:beal_pm) (ixprod X Y)
          (beal_cone_body_backed L (ixprod X Y)
             (beal_cone_body_add L (ixprod X Y)
                (beal_cone_body_comap L X (ixprod X Y) b ixfst)
                (beal_cone_body_comap L Y (ixprod X Y) c ixsnd))
             (beal_cone_rows_prod R S) r) -
        r * beal_cone_rows_base (beal_cone_rows_prod R S)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_AT_POSINFINITY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_PROOF_TENDSTO_COST THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_SEP_PROD;
      BEAL_CONE_SEPARATION_PROD_BODIES; BEAL_CONE_ROWS_PROD; TR_BASIC_IXPROD_EQ_EMPTY];
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\r. (beal_cone_body_ord (L:beal_pm) X (beal_cone_body_backed L X b R r) -
         r * beal_cone_rows_base R) +
        (beal_cone_body_ord L Y (beal_cone_body_backed L Y c S r) -
         r * beal_cone_rows_base S)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC REALLIM_ADD THEN ASM_SMT_TAC[BEAL_CONE_PROOF_TENDSTO_COST]] THEN
  ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_CONE_LIMIT_BASE_PROD; BEAL_CONE_BODY_VIEW;
    BEAL_CONE_ROWS_BACKS; beal_cone_body_backed; BEAL_CONE_LIMIT_BACKS_PROD;
    BEAL_CONE_BODY_COMAP_ADD; BEAL_CONE_LIMIT_ADD4; BEAL_CONE_BODY_COMAP;
    BEAL_CONE_PROOF_ORD_PROD; BEAL_CONE_BODY_BACKED; BEAL_CONE_BODY_SEP_BACKED]);;

(* Lemmas: the components of the pi presentation                             *)
let BEAL_CONE_LIMIT_ROWS_PI_COMPONENTS = prove
 (`!K R. beal_cone_rows_index (beal_cone_rows_pi K R) =
         ixsigma K (\k. beal_cone_rows_index (R k)) /\
         beal_cone_rows_tag (beal_cone_rows_pi K R) =
         (\p. beal_cone_rows_tag (R (ixfst p)) (ixsnd p)) /\
         beal_cone_rows_alpha (beal_cone_rows_pi K R) =
         (\p. beal_cone_rows_alpha (R (ixfst p)) (ixsnd p))`,
  REWRITE_TAC[beal_cone_rows_pi; beal_cone_rows_index; beal_cone_rows_tag;
              beal_cone_rows_alpha]);;

let BEAL_CONE_LIMIT_COORD_PI = prove
 (`!K R. FINITE K /\ (!k. k IN K ==> FINITE (beal_cone_rows_index (R k)))
         ==> !k i. k IN K /\ i IN beal_cone_rows_index (R k)
                   ==> beal_cone_proof_coord (beal_cone_rows_pi K R)
                         (ixpair k i) =
                       (\x. beal_cone_proof_coord (R k) i (ixapp K x k))`,
  ASM_SIMP_TAC[FUN_EQ_THM; beal_cone_proof_coord; beal_cone_rows_pi;
    beal_cone_rows_index; beal_cone_rows_equiv; TR_BASIC_IXAPP_IXFUN;
    TR_BASIC_FINITE_IXSIGMA; TR_BASIC_IXPAIR_IN_IXSIGMA; TR_BASIC_IXPAIR]);;

let BEAL_CONE_LIMIT_BACKS_PI = prove
 (`!(L:beal_pm) K X R r.
        beal_cone_price_model L /\ FINITE K /\
        (!i. i IN K ==> FINITE (X i)) /\
        (!i. i IN K
             ==> beal_cone_rows (R i) /\ beal_cone_rows_carrier (R i) = X i)
        ==> beal_cone_body_view L (ixpi K X)
              (beal_cone_rows_backs (beal_cone_rows_pi K R) r) =
            beal_cone_body_sum L (ixpi K X) K
              (\k. beal_cone_body_comap L (X k) (ixpi K X)
                     (beal_cone_body_view L (X k) (beal_cone_rows_backs (R k) r))
                     (\x. ixapp K x k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_cone_rows (beal_cone_rows_pi K R) /\
    beal_cone_rows_carrier (beal_cone_rows_pi K R) = ixpi K X`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_ROWS_PI; TR_BASIC_IXPI_EQ];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_CONE_PROOF_BACK_SUM; BEAL_CONE_LIMIT_ROWS_PI_COMPONENTS;
    BEAL_CONE_LIMIT_SUM_IXSIGMA; TR_BASIC_IXPAIR; BEAL_CONE_PRICE_SUM_CONGR;
    BEAL_CONE_BODY_COMAP_SUM; BEAL_CONE_BODY_TAPS; BEAL_CONE_PROOF_TAIL_FINITE;
    BEAL_CONE_BODY_COMAP_TAPS; BEAL_CONE_LIMIT_COORD_PI; TR_BASIC_IXAPP_IN_IXPI;
      beal_cone_rows; TR_BASIC_FINITE_IXPI]);;

let BEAL_CONE_PROOF_BACKED_PI = prove
 (`!(L:beal_pm) K X R b r.
        beal_cone_price_model L /\ FINITE K /\
        (!i. i IN K ==> FINITE (X i)) /\
        (!i. i IN K
             ==> beal_cone_rows (R i) /\ beal_cone_rows_carrier (R i) = X i) /\
        (!i. i IN K ==> beal_cone_body L (X i) (b i))
        ==> beal_cone_body_backed L (ixpi K X)
              (beal_cone_body_sum L (ixpi K X) K
                 (\i. beal_cone_body_comap L (X i) (ixpi K X) (b i)
                        (\x. ixapp K x i)))
              (beal_cone_rows_pi K R) r =
            beal_cone_body_sum L (ixpi K X) K
              (\i. beal_cone_body_comap L (X i) (ixpi K X)
                     (beal_cone_body_backed L (X i) (b i) (R i) r)
                     (\x. ixapp K x i))`,
  ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; BEAL_CONE_BODY_VIEW; BEAL_CONE_ROWS_BACKS;
    beal_cone_body_backed; BEAL_CONE_LIMIT_BACKS_PI; BEAL_CONE_BACK_SUM_ADD;
    BEAL_CONE_BODY_COMAP; BEAL_CONE_PRICE_SUM_CONGR; BEAL_CONE_BODY_COMAP_ADD]);;

let BEAL_CONE_LIMIT_BASE_PI = prove
 (`!K R. FINITE K /\ (!k. k IN K ==> beal_cone_rows (R k))
         ==> beal_cone_rows_base (beal_cone_rows_pi K R) =
             sum K (\k. beal_cone_rows_base (R k))`,
  ASM_SIMP_TAC[beal_cone_rows; beal_cone_rows_base; BEAL_CONE_LIMIT_ROWS_PI_COMPONENTS;
    BEAL_CONE_LIMIT_RSUM_IXSIGMA; TR_BASIC_IXPAIR]);;

(* Proof of the law BEAL_CONE_COSTS_COST_PI *)
let BEAL_CONE_PROOF_COST_PI = prove
 (`!(L:beal_pm) K X b A.
        beal_cone_price_model L /\ FINITE K /\
        (!i. i IN K ==> FINITE (X i) /\ ~(X i = {})) /\
        (!i. i IN K ==> beal_cone_body L (X i) (b i)) /\
        (!i. i IN K ==> beal_cone_env_carrier (A i) = X i) /\
        (!i. i IN K ==> beal_cone_body_sep L (X i) (b i))
        ==> beal_cone_body_cost L (ixpi K X)
              (beal_cone_body_sum L (ixpi K X) K
                 (\i. beal_cone_body_comap L (X i) (ixpi K X) (b i)
                        (\x. ixapp K x i)))
              (beal_cone_env_pi K A) =
            sum K (\i. beal_cone_body_cost L (X i) (b i) (A i))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `R = \i:idx. beal_cone_env_rows ((A:idx->beal_env) i)` THEN
  SUBGOAL_THEN
   `(!i:idx. beal_cone_rows (R i) /\ beal_cone_rows_env (R i) = A i) /\
    (!i:idx. i IN K ==> beal_cone_rows_carrier (R i) = X i)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN
    ASM_SIMP_TAC[BEAL_CONE_ENV_ROWS_ENV; BEAL_CONE_ENVIRONMENT_ROWS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_env_pi K (A:idx->beal_env) =
    beal_cone_rows_env (beal_cone_rows_pi K R)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_ROWS_ENV_PI; ETA_AX]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_rows (beal_cone_rows_pi K R) /\
    beal_cone_rows_carrier (beal_cone_rows_pi K R) = ixpi K X`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_ROWS_PI; TR_BASIC_IXPI_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `at_posinfinity:real net` REALLIM_UNIQUE) THEN
  EXISTS_TAC
   `\r. beal_cone_body_ord (L:beal_pm) (ixpi K X)
          (beal_cone_body_backed L (ixpi K X)
             (beal_cone_body_sum L (ixpi K X) K
                (\i. beal_cone_body_comap L (X i) (ixpi K X) (b i)
                       (\x. ixapp K x i)))
             (beal_cone_rows_pi K R) r) -
        r * beal_cone_rows_base (beal_cone_rows_pi K R)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_AT_POSINFINITY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_PROOF_TENDSTO_COST THEN
    ASM_SMT_TAC[BEAL_CONE_LIMIT_SUM_BODY; BEAL_CONE_BODY_SEP_PI; TR_BASIC_FINITE_IXPI;
      TR_BASIC_IXPI_EQ_EMPTY];
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\r. sum K (\i:idx.
          beal_cone_body_ord (L:beal_pm) (X i)
            (beal_cone_body_backed L (X i) (b i) (R i) r) -
          r * beal_cone_rows_base (R i))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[ALWAYS_EVENTUALLY; BEAL_CONE_PROOF_BACKED_PI; BEAL_CONE_PROOF_ORD_PI;
      BEAL_CONE_BODY_BACKED; BEAL_CONE_BODY_SEP_BACKED; BEAL_CONE_LIMIT_BASE_PI;
      SUM_SUB; SUM_LMUL];
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_SUM THEN ASM_SMT_TAC[BEAL_CONE_PROOF_TENDSTO_COST]);;

type_invention_error := false;;
