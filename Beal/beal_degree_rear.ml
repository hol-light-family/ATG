(* ========================================================================= *)
(* The scene of a stage of a local model with a rear of size r (the          *)
(* assignments of the inputs are the tuples of residues, the observations    *)
(* the chosen lifts, the context the view of the backs of the rows of the    *)
(* input sectors), its symmetry under the mixers with entries in the stage   *)
(* subring (from the permutation that an integral isometry induces on the    *)
(* residues), the front body and its cost in the environment of the inputs,  *)
(* the limit of the order of the body of the scene as the rear grows         *)
(* (BEAL_DEG_REAR_TENDSTO), and the cost of the raw legs as the sum of the   *)
(* costs of the single inputs (BEAL_DEG_REAR_COST_RAW).                      *)
(* Not to be confused with Beal/beal_cone_rear.ml.                           *)
(*                                                                           *)
(*   beal_deg_rear_rows Lm k I' S           the rows: one row for every      *)
(*                                          input, with the sector S i and   *)
(*                                          the residues                     *)
(*   beal_deg_rear_scene Lm k I' S d h r    the scene of the stage k with a  *)
(*                                          rear of size r                   *)
(*   beal_deg_rear_front Lm k J I' d h M    the front body                   *)
(*   beal_deg_rear_cost Lm k J I' S d h M   its cost in the environment of   *)
(*                                          the inputs                       *)
(*   beal_deg_rear_one_body Lm k J d h s    the body of a single input       *)
(* Theorems: BEAL_DEG_REAR_ACTION, _SYMMETRY, _TENDSTO, _COST_RAW.           *)
(*                                                                           *)
(* Encoding (that of Beal/beal_degree_degree_bound.ml for the local model    *)
(* and the index sets, of Beal/beal_degree_block.ml for scenes).             *)
(* - A local model is Lm:beal_lm with beal_lm_local_model p Lm (that B is a  *)
(*   field of characteristic 0 is part of it); a stage is                    *)
(*   k:(B)beal_lm_iota; the price model of Lm is beal_lm_pm Lm; the residues *)
(*   of the stage k are the set ring_carrier (beal_lm_r Lm k); the stage     *)
(*   subring is beal_lm_s Lm k.                                              *)
(* - The index set of the inputs is a finite set I':idx->bool of idx (as in  *)
(*   Beal/beal_degree_degree_bound.ml: it is the index set of the rows and   *)
(*   of beal_cone_env_pi); the index set of the lines is a finite set        *)
(*   J:U->bool of any type U. The assignments are the codes in               *)
(*   ixpi I' (\i. ring_carrier (beal_lm_r Lm k)); the component i of x is    *)
(*   ixapp I' x i. The scene is a beal_scene at the field B, the lines U and *)
(*   the inputs idx (the tuple type is written by the constants).            *)
(* - beal_deg_rear_rows is the 5-tuple of beal_rows with the index set I',   *)
(*   the tags S, the residues as the values of every variable and the        *)
(*   identity as bijection (the carrier is the set of codes of the tuples);  *)
(*   BEAL_DEG_REAR_ROWS (the rows are valid, with that carrier) and          *)
(*   BEAL_DEG_REAR_ROWS_ENV (their environment is beal_cone_env_pi of the    *)
(*   atoms beal_cone_env_atom (S i) (ring_carrier (beal_lm_r Lm k)), which   *)
(*   beal_deg_rear_cost names).                                              *)
(* - BEAL_DEG_REAR_ACTION: the invertible matrix G, the isometries           *)
(*   (beal_deg_iso) and the vectors are as in                                *)
(*   Beal/beal_degree_ordinary_determinant.ml; the n-tuples of residues are  *)
(*   ixpow (ring_carrier (beal_lm_r Lm k)) n; the lifts of x are the vector  *)
(*   \s. beal_lm_lift Lm k (ixapp {r | r < n} x s); the permutation e is     *)
(*   BIJ e .. ..; the threshold is beal_lm_threshold p Lm k.                 *)
(* - The limit as the rear grows is (.. ---> c) at_posinfinity, the form of  *)
(*   the law BEAL_CONE_COSTS_TENDSTO_COST.                                   *)
(* - That the scores are nonnegative is &0 <= s i j for i IN I' and j IN J.  *)
(* - beal_deg_rear_front, _cost, _one_body take the index sets J and I'      *)
(*   after the model; r is not an argument of them (BEAL_DEG_REAR_COST_RAW   *)
(*   holds for every r).                                                     *)
(* - BEAL_DEG_REAR_TENDSTO has the typing of the legs M j for j IN J.        *)
(* Further statements: BEAL_DEG_REAR_SCENE (the scene is a scene:            *)
(* beal_deg_scene); BEAL_DEG_REAR_COST_MULTI, BEAL_DEG_REAR_ONE_BODY_COST,   *)
(* BEAL_DEG_REAR_RAW_PLAIN: the links to the vocabulary of                   *)
(* Beal/beal_degree_degree_bound.ml, all three by unfolding:                 *)
(* beal_deg_multi_cost at the index z is beal_deg_rear_cost of the stage z,  *)
(* beal_deg_one_cost at z is the cost of beal_deg_rear_one_body at the       *)
(* scores s j / b, and the raw legs of the scene at the scores s i j / b are *)
(* beal_deg_plain L b I' s z; BEAL_DEG_REAR_GOOD_GAIN (see below).           *)
(* Inputs: Beal/beal_degree_degree_bound.ml (beal_deg_multi_cost,            *)
(* beal_deg_one_cost, beal_deg_plain; through it the local models of         *)
(* Beal/beal_local_model.ml), Beal/beal_degree_ordinary_determinant.ml       *)
(* (BEAL_DEG_CLOSE_MUL, beal_deg_scene_symmetry; through it the scenes of    *)
(* Beal/beal_degree_block.ml and Beal/beal_degree_gain.ml: BEAL_DEG_TAP_PI,  *)
(* BEAL_DEG_SCENE_COPIES_BASE), Beal/beal_degree_support_sums.ml (sums of    *)
(* bodies). The cost laws: BEAL_DEG_REAR_TENDSTO and                         *)
(* BEAL_DEG_REAR_COST_RAW use the laws BEAL_CONE_COSTS_TENDSTO_COST and      *)
(* BEAL_CONE_COSTS_COST_PI, so the file needs Beal/beal_cone.ml.             *)
(* The proofs. BEAL_DEG_REAR_TENDSTO: from the law                           *)
(* BEAL_CONE_COSTS_TENDSTO_COST with BEAL_DEG_REAR_ROWS_ENV and the monoid   *)
(* laws of bodies. BEAL_DEG_REAR_GOOD_GAIN: BEAL_DEG_SCENE_GOOD_GAIN at the  *)
(* scene of a stage, from BEAL_DEG_REAR_SYMMETRY, BEAL_DEG_LOAD_NET and the  *)
(* theorems BEAL_LM_... of a local model; the bonus is in the unfolded form  *)
(* of beal_deg_bonus and the logarithm is lib_rlog, as in                    *)
(* beal_deg_trial_logp; it is a lemma for the proof of BEAL_DEG_TRIAL_GAIN   *)
(* of Beal/beal_degree_exposed_determinant.ml.                               *)
(* BEAL_DEG_REAR_ACTION: the map x |-> the residues of G times the lifts of  *)
(* x, as a code ixfun; it is injective by BEAL_DEG_CLOSE_MUL for the inverse *)
(* matrix (BEAL_DEG_ISO_INV, BEAL_DEG_REAR_APPLY_INV) and                    *)
(* BEAL_LM_RED_EQ_IFF, hence bijective on the finite set of tuples           *)
(* (SURJECTIVE_IFF_INJECTIVE). BEAL_DEG_REAR_SYMMETRY: the permutations of   *)
(* BEAL_DEG_REAR_ACTION for every input are Skolemized and made one          *)
(* permutation of the tuples of assignments that acts on every column        *)
(* (BEAL_DEG_REAR_COLUMNS: the conjugate by the transposition of codes       *)
(* TR_PERIOD_RELATIONS_SCORE_BASIC_TRANSPOSE_BIJ, a bijection since it is    *)
(* injective on a finite set); the inequality of the copies of the base is   *)
(* BEAL_DEG_SCENE_COPIES_BASE and BEAL_DEG_REAR_COPIES_SYMMETRY (for any     *)
(* view: BEAL_CONE_BODY_TAP_MONO and BEAL_CONE_BODY_VIEW_MONO), where the    *)
(* relation of the view of the backs is unfolded (RH_VIEW_REL_MAP, _JOIN,    *)
(* _COPIES).                                                                 *)
(* BEAL_DEG_REAR_COST_RAW: the law BEAL_CONE_COSTS_COST_PI at the            *)
(* single-input bodies, then comap of beal_deg_rear_one_body along a         *)
(* coordinate, BEAL_DEG_TAP_PI, BEAL_CONE_LEG_COMAP_POWER and the            *)
(* interchange of the two sums (BEAL_DEG_SUMS_COMAP_AT_SITES,                *)
(* BEAL_DEG_SUMS_AT_SITES_SWAP). Auxiliary lemmas: BEAL_DEG_REAR_APPLY_INV,  *)
(* BEAL_DEG_REAR_APPLY_MEM, BEAL_DEG_REAR_COLUMNS,                           *)
(* BEAL_DEG_REAR_COPIES_SYMMETRY.                                            *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_degree_degree_bound.ml";;
needs "Beal/beal_degree_ordinary_determinant.ml";;
needs "Beal/beal_cone.ml";;
needs "Beal/beal_degree_support_sums.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The scene of a stage of a local model.                                    *)
(* ------------------------------------------------------------------------- *)

(* Lemmas for BEAL_DEG_REAR_ACTION: the inverse matrix undoes the product    *)
(* with the matrix; the product of a matrix and a vector over a subring      *)
(* stays in the subring                                                      *)
let BEAL_DEG_REAR_APPLY_INV = prove
 (`!(r:A ring) (n:num) G v (i:num).
        G IN group_carrier (rmatrix_general_linear_group r {j:num | j < n}) /\
        (!j. j < n ==> v j IN ring_carrier r) /\ i < n
        ==> rmatrix_apply r {j:num | j < n} {j:num | j < n}
              (rmatrix_inv r {j:num | j < n} G)
              (rmatrix_apply r {j:num | j < n} {j:num | j < n} G v) i = v i`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(G:num->num->A) IN rmatrix r {j:num | j < n} {j:num | j < n} /\
    ring_unit r (ring_det r {j:num | j < n} G)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RMATRIX_GENERAL_LINEAR_GROUP; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rmatrix_apply r {j:num | j < n} {j:num | j < n} (G:num->num->A) v =
    rmatrix_apply r {j:num | j < n} {j:num | j < n} G
      (RESTRICTION {j:num | j < n} v)`
  SUBST1_TAC THENL
   [REWRITE_TAC[rmatrix_apply] THEN AP_TERM_TAC THEN ASM_SMT_TAC[RING_SUM_EQ; RESTRICTION];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RMATRIX_APPLY_MUL; FINITE_NUMSEG_LT; RMATRIX_INV; RVECTOR_RESTRICTION;
    IN_ELIM_THM; RMATRIX_MUL_LINV; RMATRIX_APPLY_1; RESTRICTION]);;

let BEAL_DEG_REAR_APPLY_MEM = prove
 (`!(r:A ring) h (n:num) G v (i:num).
        h subring_of r /\
        (!a b. a < n /\ b < n ==> G a b IN h) /\
        (!b. b < n ==> v b IN h) /\ i < n
        ==> rmatrix_apply r {j:num | j < n} {j:num | j < n} G v i IN h`,
  ASM_SMT_TAC[RMATRIX_APPLY_COMPONENT; IN_SUBRING_SUM; IN_SUBRING_MUL]);;

(* An integral isometry with entries in the stage subring permutes the       *)
(* tuples of residues, up to the threshold                                   *)
let BEAL_DEG_REAR_ACTION = prove
 (`!p (Lm:beal_lm) k (n:num) G.
        beal_lm_local_model p Lm /\
        G IN group_carrier
               (rmatrix_general_linear_group
                  (beal_cone_pm_ring (beal_lm_pm Lm)) {j:num | j < n}) /\
        beal_deg_iso (beal_cone_pm_ring (beal_lm_pm Lm))
                     (beal_cone_pm_av (beal_lm_pm Lm)) {j:num | j < n} G /\
        (!(r:num) (s:num). r < n /\ s < n ==> G r s IN beal_lm_s Lm k)
        ==> ?e. BIJ e (ixpow (ring_carrier (beal_lm_r Lm k)) n)
                      (ixpow (ring_carrier (beal_lm_r Lm k)) n) /\
                !x (r:num).
                    x IN ixpow (ring_carrier (beal_lm_r Lm k)) n /\ r < n
                    ==> beal_cone_pm_av (beal_lm_pm Lm)
                          (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm))
                             (rmatrix_apply (beal_cone_pm_ring (beal_lm_pm Lm))
                                {j:num | j < n} {j:num | j < n} G
                                (\s. beal_lm_lift Lm k
                                       (ixapp {r:num | r < n} x s)) r)
                             (beal_lm_lift Lm k
                                (ixapp {r:num | r < n} (e x) r))) <=
                        beal_lm_threshold p Lm k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_DEG_TENSOR_FLEX o
    MATCH_MP BEAL_LM_PM) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `k:(B)beal_lm_iota`]
    BEAL_LM_S_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a:B. a IN beal_lm_s Lm k
          ==> a IN ring_carrier (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (ixpow (ring_carrier (beal_lm_r (Lm:beal_lm) k)) n)` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXPOW; BEAL_LM_FINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x (s:num). x IN (ixpow (ring_carrier (beal_lm_r (Lm:beal_lm) k)) n) /\ s < n
                ==> ixapp {r:num | r < n} x s IN (ring_carrier (beal_lm_r (Lm:beal_lm) k)) /\
                    beal_lm_lift Lm k (ixapp {r:num | r < n} x s) IN beal_lm_s Lm k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_PRICE_POWER_IXPOW_APP; BEAL_LM_LIFT_MEM];
    ALL_TAC] THEN
  ABBREV_TAC
   `z = \x:idx. rmatrix_apply (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm)))
                  {r:num | r < n} {r:num | r < n} (G:num->num->B)
                  (\s:num. beal_lm_lift Lm k (ixapp {r:num | r < n} x s))` THEN
  SUBGOAL_THEN
   `!x. rmatrix_apply (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm)))
          {r:num | r < n} {r:num | r < n} (G:num->num->B)
          (\s:num. beal_lm_lift Lm k (ixapp {r:num | r < n} x s)) = z x`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x (r:num). x IN ixpow (ring_carrier (beal_lm_r (Lm:beal_lm) k)) n /\ r < n
                ==> (z:idx->num->B) x r IN beal_lm_s Lm k`
  ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SMT_TAC[BEAL_DEG_REAR_APPLY_MEM]; ALL_TAC] THEN
  EXISTS_TAC
   `\x:idx. ixfun {r:num | r < n}
              (\r:num. beal_lm_red (Lm:beal_lm) k ((z:idx->num->B) x r))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x. x IN ixpow (ring_carrier (beal_lm_r (Lm:beal_lm) k)) n
        ==> ixfun {r:num | r < n} (\r:num. beal_lm_red Lm k ((z:idx->num->B) x r)) IN
            ixpow (ring_carrier (beal_lm_r Lm k)) n /\
            !r. r < n
                ==> ixapp {r:num | r < n}
                      (ixfun {r:num | r < n} (\r:num. beal_lm_red Lm k (z x r))) r =
                    beal_lm_red Lm k (z x r)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM; ixpow; TR_BASIC_IXFUN_IN_IXPI;
      BEAL_LM_RED];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[BEAL_LM_RED_EQ_IFF; BEAL_LM_RED_LIFT]] THEN
  SUBGOAL_THEN
   `!x y. x IN ixpow (ring_carrier (beal_lm_r (Lm:beal_lm) k)) n /\
          y IN ixpow (ring_carrier (beal_lm_r Lm k)) n /\
          ixfun {r:num | r < n} (\r:num. beal_lm_red Lm k ((z:idx->num->B) x r)) =
          ixfun {r:num | r < n} (\r:num. beal_lm_red Lm k (z y r))
          ==> x = y`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`{r:num | r < n}`; `\i:num. ring_carrier (beal_lm_r (Lm:beal_lm) k)`;
      `\i:num. ring_carrier (beal_lm_r (Lm:beal_lm) k)`; `x:idx`; `y:idx`]
     TR_BASIC_IXPI_EXT) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; GSYM ixpow; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!t:num. t < n
              ==> beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))
                    (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm))
                       ((z:idx->num->B) x t) (z y t)) <=
                  beal_lm_threshold p Lm k`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[BEAL_LM_RED_EQ_IFF];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))`;
      `beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))`; `n:num`;
      `rmatrix_inv (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) {r:num | r < n}
         (G:num->num->B)`;
      `(z:idx->num->B) x`; `(z:idx->num->B) y`;
      `beal_lm_threshold p (Lm:beal_lm) k`; `r:num`]
     BEAL_DEG_CLOSE_MUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN ASM_SMT_TAC[GROUP_INV; RMATRIX_GENERAL_LINEAR_GROUP; FINITE_NUMSEG_LT;
       BEAL_DEG_ISO_INV; BEAL_LM_THRESHOLD_POS];
      ALL_TAC] THEN
    EXPAND_TAC "z" THEN ASM_SIMP_TAC[BEAL_DEG_REAR_APPLY_INV] THEN
    ASM_SMT_TAC[BEAL_LM_RED_EQ_IFF; BEAL_LM_RED_LIFT];
    ALL_TAC] THEN
  POP_ASSUM(fun einj ->
  ASM_SIMP_TAC[BIJ; INJ; SURJ] THEN
  MP_TAC(ISPECL
   [`ixpow (ring_carrier (beal_lm_r (Lm:beal_lm) k)) n`;
    `\x:idx. ixfun {r:num | r < n}
               (\r:num. beal_lm_red (Lm:beal_lm) k ((z:idx->num->B) x r))`]
   SURJECTIVE_IFF_INJECTIVE) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; einj] THEN ASM_SIMP_TAC[]));;

(* The rows: one row for every input, with the sector S i and the residues *)
let beal_deg_rear_rows = new_definition
 `beal_deg_rear_rows (Lm:beal_lm) (k:(B)beal_lm_iota) (I':idx->bool)
                     (S:idx->beal_sector) =
    ((ixpi I' (\i. ring_carrier (beal_lm_r Lm k)),
      I',
      (\i:idx. ring_carrier (beal_lm_r Lm k)),
      S,
      (\x:idx. x)):beal_rows)`;;

(* The rows are valid, on the tuples of residues *)
let BEAL_DEG_REAR_ROWS = prove
 (`!(Lm:beal_lm) k (I':idx->bool) S.
        FINITE I'
        ==> beal_cone_rows (beal_deg_rear_rows Lm k I' S) /\
            beal_cone_rows_carrier (beal_deg_rear_rows Lm k I' S) =
            ixpi I' (\i. ring_carrier (beal_lm_r Lm k))`,
  SIMP_TAC[beal_cone_rows; beal_deg_rear_rows; beal_cone_rows_carrier;
           beal_cone_rows_index; beal_cone_rows_alpha; beal_cone_rows_equiv;
           BIJ; INJ; SURJ] THEN
  MESON_TAC[]);;

(* The environment of the rows is the product of the atoms *)
let BEAL_DEG_REAR_ROWS_ENV = prove
 (`!(Lm:beal_lm) k (I':idx->bool) S.
        FINITE I'
        ==> beal_cone_rows_env (beal_deg_rear_rows Lm k I' S) =
            beal_cone_env_pi I'
              (\i. beal_cone_env_atom (S i) (ring_carrier (beal_lm_r Lm k)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_CONE_ENV_EXT; BEAL_CONE_ROWS_ENV; BEAL_CONE_ENV_PI;
    BEAL_CONE_ENV_ATOM; BEAL_DEG_REAR_ROWS] THEN
  REWRITE_TAC[beal_cone_rows_rel] THEN
  ASM_SMT_TAC[beal_deg_rear_rows; beal_cone_rows_index; beal_cone_rows_tag; beal_cone_rows_equiv;
    TR_BASIC_IXAPP_IN_IXPI; BEAL_DEG_REAR_ROWS]);;

let beal_deg_rear_scene = new_definition
 `beal_deg_rear_scene (Lm:beal_lm) (k:(B)beal_lm_iota) (I':idx->bool)
                      (S:idx->beal_sector) (d:real^2) (h:U->real^2) (r:real) =
    (beal_cone_body_view (beal_lm_pm Lm)
       (ixpi I' (\i. ring_carrier (beal_lm_r Lm k)))
       (beal_cone_rows_backs (beal_deg_rear_rows Lm k I' S) r),
     h,
     (\(i:idx) (x:idx). beal_lm_lift Lm k (ixapp I' x i)),
     d)`;;

(* Typing of the scene: beal_deg_scene *)
let BEAL_DEG_REAR_SCENE = prove
 (`!p (Lm:beal_lm) k (I':idx->bool) S d (h:U->real^2) r.
        beal_lm_local_model p Lm /\ FINITE I'
        ==> beal_deg_scene (beal_lm_pm Lm)
              (ixpi I' (\i. ring_carrier (beal_lm_r Lm k))) I'
              (beal_deg_rear_scene Lm k I' S d h r)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_deg_scene; beal_deg_rear_scene; BEAL_DEG_SCENE_MK] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_VIEW; BEAL_CONE_ROWS_BACKS; BEAL_LM_PM; BEAL_DEG_INPUTS_FINITE;
      BEAL_DEG_REAR_ROWS];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_cone_pm_int; IN_ELIM_THM] THEN
  ASM_SMT_TAC[BEAL_LM_LIFT_MEM; BEAL_LM_LIFT_AV; BEAL_LM_S_SUBRING; subring_of;
    TR_BASIC_IXAPP_IN_IXPI]);;

(* The columnwise action of permutations of the n-tuples over a finite set C *)
(* on the n-tuples of assignments: for permutations g i of ixpow C n there   *)
(* is a permutation e of ixpow (ixpi I' (\i. C)) n such that the column i of *)
(* e x (the tuple over t < n of the components i) is g i of the column i of  *)
(* x; equal columns of e x and e y come from equal columns of x and y. From  *)
(* the transposition of codes TR_PERIOD_RELATIONS_SCORE_BASIC_TRANSPOSE_BIJ  *)
let BEAL_DEG_REAR_COLUMNS = prove
 (`!(I':idx->bool) (C:idx->bool) (n:num) (g:idx->idx->idx).
        FINITE I' /\ FINITE C /\
        (!i. i IN I' ==> BIJ (g i) (ixpow C n) (ixpow C n))
        ==> ?e. BIJ e (ixpow (ixpi I' (\i. C)) n) (ixpow (ixpi I' (\i. C)) n) /\
                (!x i. x IN ixpow (ixpi I' (\i. C)) n /\ i IN I'
                       ==> ?u. u IN ixpow C n /\
                               !t. t < n
                                   ==> ixapp {r | r < n} u t =
                                       ixapp I' (ixapp {r | r < n} x t) i /\
                                       ixapp I' (ixapp {r | r < n} (e x) t) i =
                                       ixapp {r | r < n} (g i u) t) /\
                (!x y i. x IN ixpow (ixpi I' (\i. C)) n /\
                         y IN ixpow (ixpi I' (\i. C)) n /\ i IN I' /\
                         (!t. t < n
                              ==> ixapp I' (ixapp {r | r < n} (e x) t) i =
                                  ixapp I' (ixapp {r | r < n} (e y) t) i)
                         ==> !t. t < n
                                 ==> ixapp I' (ixapp {r | r < n} x t) i =
                                     ixapp I' (ixapp {r | r < n} y t) i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`I':idx->bool`; `\i:idx. (C:idx->bool)`; `n:num`]
    TR_PERIOD_RELATIONS_SCORE_BASIC_TRANSPOSE_BIJ) THEN
  ASM_REWRITE_TAC[GSYM ixpow] THEN
  ABBREV_TAC
   `c = \x. ixfun (I':idx->bool)
              (\i. ixfun {k:num | k < n} (\k. ixapp I' (ixapp {k:num | k < n} x k) i))` THEN
  DISCH_THEN(LABEL_TAC "c") THEN
  SUBGOAL_THEN
   `!x i. x IN ixpow (ixpi (I':idx->bool) (\i. C)) n /\ i IN I'
          ==> ixapp I' ((c:idx->idx) x) i IN ixpow C n /\
              !t. t < n
                  ==> ixapp {r | r < n} (ixapp I' (c x) i) t =
                      ixapp I' (ixapp {r | r < n} x t) i`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; BIJ; INJ];
      EXPAND_TAC "c" THEN
      ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?e. !x. x IN ixpow (ixpi (I':idx->bool) (\i. C)) n
            ==> e x IN ixpow (ixpi I' (\i. C)) n /\
                (c:idx->idx) (e x) = ixfun I' (\i. g i (ixapp I' (c x) i))`
  (X_CHOOSE_TAC `e:idx->idx`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ixfun (I':idx->bool) (\i. (g:idx->idx->idx) i (ixapp I' ((c:idx->idx) x) i)) IN
      ixpi I' (\i. ixpow C n)`
    MP_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; BIJ; INJ];
      USE_THEN "c" MP_TAC THEN REWRITE_TAC[BIJ; SURJ] THEN MESON_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `e:idx->idx` THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BIJ; INJ; SURJ] THEN
    MP_TAC(ISPECL [`ixpow (ixpi (I':idx->bool) (\i. C:idx->bool)) n`; `e:idx->idx`]
      SURJECTIVE_IFF_INJECTIVE) THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; TR_BASIC_FINITE_IXPOW;
                 TR_BASIC_FINITE_IXPI] THEN
    DISCH_THEN(K ALL_TAC) THEN ASM_SMT_TAC[TR_BASIC_IXPI_EXT; BIJ; INJ; TR_BASIC_IXAPP_IXFUN];
    ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`{r:num | r < n}`; `\t:num. (C:idx->bool)`; `\t:num. (C:idx->bool)`;
                   `ixapp (I':idx->bool) ((c:idx->idx) ((e:idx->idx) x)) i`;
                   `ixapp (I':idx->bool) ((c:idx->idx) ((e:idx->idx) y)) i`] TR_BASIC_IXPI_EXT) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; GSYM ixpow; IN_ELIM_THM] THEN
    ASM_SMT_TAC[BIJ; INJ; TR_BASIC_IXAPP_IXFUN]]);;

(* The copies of a view with the tap at the floor are symmetric under a      *)
(* permutation e of the n-tuples that reflects the relations of the view     *)
(* componentwise (BEAL_CONE_BODY_VIEW_JOIN, BEAL_CONE_BODY_COMAP_VIEW,       *)
(* BEAL_CONE_BODY_VIEW_MONO and BEAL_CONE_BODY_TAP_MONO)                     *)
let BEAL_DEG_REAR_COPIES_SYMMETRY = prove
 (`!(L:beal_pm) X V d (n:num) e.
        beal_cone_price_model L /\ FINITE X /\ rh_view_carrier V = X /\
        BIJ e (ixpow X n) (ixpow X n) /\
        (!s x y. x IN ixpow X n /\ y IN ixpow X n /\
                 (!t. t < n
                      ==> rh_view_rel V s (ixapp {r | r < n} (e x) t)
                                          (ixapp {r | r < n} (e y) t))
                 ==> !t. t < n
                         ==> rh_view_rel V s (ixapp {r | r < n} x t)
                                             (ixapp {r | r < n} y t))
        ==> beal_cone_body_add L (ixpow X n)
              (beal_deg_copies L X (beal_cone_body_view L X V) n)
              (beal_cone_body_tap L (ixpow X n) d (\x. x)) SUBSET
            beal_cone_body_comap L (ixpow X n) (ixpow X n)
              (beal_cone_body_add L (ixpow X n)
                 (beal_deg_copies L X (beal_cone_body_view L X V) n)
                 (beal_cone_body_tap L (ixpow X n) d (\x. x))) e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE (ixpow (X:idx->bool) n) /\
    (!x. x IN ixpow X n ==> (e:idx->idx) x IN ixpow X n) /\
    (!(t:num) y. t < n /\ y IN ixpow X n ==> ixapp {r | r < n} y t IN X)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW; TR_TENSOR_PRICE_POWER_IXPOW_APP] THEN
    ASM_SMT_TAC[BIJ; INJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_deg_copies (L:beal_pm) X (beal_cone_body_view L X (V:(real^2)view)) n =
    beal_cone_body_view L (ixpow X n)
      (rh_view_join (ixpow X n) {r:num | r < n}
         (\t. rh_view_comap (ixpow X n) V (\x:idx. ixapp {r:num | r < n} x t))) /\
    rh_view_carrier
      (rh_view_join (ixpow X n) {r:num | r < n}
         (\t. rh_view_comap (ixpow X n) V (\x:idx. ixapp {r:num | r < n} x t))) =
    ixpow X n`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!t:num. t < n
              ==> rh_view_carrier
                    (rh_view_comap (ixpow X n) (V:(real^2)view)
                       (\x:idx. ixapp {r:num | r < n} x t)) = ixpow X n`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RH_VIEW_REL_COMAP] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_CONE_BODY_VIEW_JOIN; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ASM_SMT_TAC[beal_deg_copies; BEAL_CONE_PRICE_SUM_CONGR;
        BEAL_CONE_BODY_COMAP_VIEW];
      SIMP_TAC[RH_VIEW_REL_JOIN; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `rh_view_carrier
      (rh_view_comap (ixpow X n)
         (rh_view_join (ixpow X n) {r:num | r < n}
            (\t. rh_view_comap (ixpow X n) (V:(real^2)view) (\x:idx. ixapp {r:num | r < n} x t)))
         e) = ixpow X n`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RH_VIEW_REL_COMAP] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP_ADD; BEAL_CONE_BODY_COMAP_TAP;
               BEAL_CONE_BODY_COMAP_VIEW; BEAL_CONE_BODY_VIEW; BEAL_CONE_BODY_TAP] THEN
  MATCH_MP_TAC BEAL_CONE_SEPARATION_ADD_MONO2 THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_VIEW; BEAL_CONE_BODY_TAP] THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[BEAL_CONE_BODY_TAP_MONO; BIJ; INJ]] THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_VIEW_MONO; rh_view_le; RH_VIEW_REL_COMAP; RH_VIEW_REL_JOIN;
    FINITE_NUMSEG_LT; IN_ELIM_THM]);;

let BEAL_DEG_REAR_SYMMETRY = prove
 (`!p (Lm:beal_lm) k (I':idx->bool) S d (h:U->real^2) r q.
        beal_lm_local_model p Lm /\ FINITE I' /\
        beal_lm_threshold p Lm k <= exp(--q)
        ==> beal_deg_scene_symmetry (beal_lm_pm Lm)
              (ixpi I' (\i. ring_carrier (beal_lm_r Lm k))) I'
              (beal_deg_rear_scene Lm k I' S d h r) q (beal_lm_s Lm k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_deg_scene_symmetry] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BEAL_DEG_IN_MIXERS; beal_deg_mixes] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `k:(B)beal_lm_iota`; `I':idx->bool`]
    BEAL_DEG_INPUTS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (ring_carrier (beal_lm_r (Lm:beal_lm) k))` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_FINITE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?g:idx->idx->idx.
        !i. i IN I'
            ==> BIJ (g i) (ixpow (ring_carrier (beal_lm_r (Lm:beal_lm) k)) n) (ixpow (ring_carrier
                (beal_lm_r (Lm:beal_lm) k)) n) /\
                !x (t:num).
                    x IN (ixpow (ring_carrier (beal_lm_r (Lm:beal_lm) k)) n) /\ t < n
                    ==> (beal_cone_pm_av (beal_lm_pm (Lm:beal_lm)))
                          (ring_sub (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm)))
                             (rmatrix_apply (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) {r:num |
                                 r < n} {r:num | r < n}
                                ((G:idx->num->num->B) i)
                                (\s. beal_lm_lift Lm k (ixapp {r:num | r < n} x s)) t)
                             (beal_lm_lift Lm k (ixapp {r:num | r < n} (g i x) t))) <=
                        beal_lm_threshold p Lm k`
  (X_CHOOSE_THEN `g:idx->idx->idx` (LABEL_TAC "g")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    ASM_SMT_TAC[BEAL_DEG_REAR_ACTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I':idx->bool`; `ring_carrier (beal_lm_r (Lm:beal_lm) k)`; `n:num`;
    `g:idx->idx->idx`] BEAL_DEG_REAR_COLUMNS) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:idx->idx` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "col") ASSUME_TAC))) THEN
  EXISTS_TAC `e:idx->idx` THEN ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`x:idx`; `i:idx`; `t:num`] THEN STRIP_TAC THEN
    REWRITE_TAC[beal_deg_scene_data; beal_deg_rear_scene;
                BEAL_DEG_SCENE_MK] THEN
    TRANS_TAC REAL_LE_TRANS `beal_lm_threshold p (Lm:beal_lm) k` THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "col" (MP_TAC o SPECL [`x:idx`; `i:idx`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:idx` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "g" (MP_TAC o SPEC `i:idx`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`u:idx`; `t:num`] o CONJUNCT2) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC BEAL_DEG_SYMMETRY_APPLY_CONGR THEN
    ASM_SIMP_TAC[IN_ELIM_THM]] THEN
  MP_TAC(SPEC_ALL BEAL_DEG_REAR_SCENE) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_DEG_SCENE_COPIES_BASE; beal_deg_rear_scene; BEAL_DEG_SCENE_MK] THEN
  MATCH_MP_TAC BEAL_DEG_REAR_COPIES_SYMMETRY THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `!(t:num) y. t < n /\
                y IN ixpow (ixpi (I':idx->bool) (\i. ring_carrier (beal_lm_r (Lm:beal_lm) k))) n
                ==> ixapp {r:num | r < n} y t IN ixpi I' (\i. ring_carrier (beal_lm_r Lm k))`
  ASSUME_TAC THENL [SIMP_TAC[TR_TENSOR_PRICE_POWER_IXPOW_APP]; ALL_TAC] THEN
  SIMP_TAC[beal_cone_rows_backs; RH_VIEW_REL_MAP; beal_deg_rear_rows; beal_cone_rows_carrier;
    beal_cone_rows_index; beal_cone_rows_tag; beal_cone_rows_equiv; RH_VIEW_REL_JOIN;
    ASSUME `FINITE (I':idx->bool)`; RH_VIEW_REL_COPIES; BEAL_CONE_SECTOR_REAR_FINITE;
    IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The front, its cost, and the single inputs.                               *)
(* ------------------------------------------------------------------------- *)

let beal_deg_rear_front = new_definition
 `beal_deg_rear_front (Lm:beal_lm) (k:(B)beal_lm_iota) (J:U->bool)
                      (I':idx->bool) (d:real^2) (h:U->real^2)
                      (M:U->(idx->B)->bool) =
    beal_cone_body_add (beal_lm_pm Lm)
      (ixpi I' (\i. ring_carrier (beal_lm_r Lm k)))
      (beal_cone_body_tap (beal_lm_pm Lm)
         (ixpi I' (\i. ring_carrier (beal_lm_r Lm k))) d (\x:idx. x))
      (beal_cone_body_sum (beal_lm_pm Lm)
         (ixpi I' (\i. ring_carrier (beal_lm_r Lm k))) J
         (\j. beal_cone_leg_at_site (beal_lm_pm Lm)
                (ixpi I' (\i. ring_carrier (beal_lm_r Lm k))) (M j) (h j)))`;;

let beal_deg_rear_cost = new_definition
 `beal_deg_rear_cost (Lm:beal_lm) (k:(B)beal_lm_iota) (J:U->bool)
                     (I':idx->bool) (S:idx->beal_sector) (d:real^2)
                     (h:U->real^2) (M:U->(idx->B)->bool) =
    beal_cone_body_cost (beal_lm_pm Lm)
      (ixpi I' (\i. ring_carrier (beal_lm_r Lm k)))
      (beal_deg_rear_front Lm k J I' d h M)
      (beal_cone_env_pi I'
         (\i. beal_cone_env_atom (S i) (ring_carrier (beal_lm_r Lm k))))`;;

(* beal_deg_multi_cost at the index z is the cost of the stage z *)
let BEAL_DEG_REAR_COST_MULTI = prove
 (`!(L:W->beal_lm) (J:U->bool) (I':idx->bool) S d h
    (M:W#(B)beal_lm_iota->U->(idx->B)->bool) z.
        beal_deg_multi_cost L J I' S d h M z =
        beal_deg_rear_cost (L (FST z)) (SND z) J I' S d h (M z)`,
  REWRITE_TAC[beal_deg_multi_cost; beal_deg_rear_cost; beal_deg_rear_front]);;

let BEAL_DEG_REAR_TENDSTO = prove
 (`!p (Lm:beal_lm) k (J:U->bool) (I':idx->bool) S d h M.
        beal_lm_local_model p Lm /\ FINITE I' /\ FINITE J /\
        (!j. j IN J
             ==> beal_cone_leg (beal_lm_pm Lm)
                   (ixpi I' (\i. ring_carrier (beal_lm_r Lm k))) (M j))
        ==> ((\r. beal_cone_body_ord (beal_lm_pm Lm)
                    (ixpi I' (\i. ring_carrier (beal_lm_r Lm k)))
                    (beal_deg_scene_body (beal_lm_pm Lm)
                       (ixpi I' (\i. ring_carrier (beal_lm_r Lm k))) J
                       (beal_deg_rear_scene Lm k I' S d h r) M) -
                  r * beal_cone_rows_base (beal_deg_rear_rows Lm k I' S))
             ---> beal_deg_rear_cost Lm k J I' S d h M) at_posinfinity`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `k:(B)beal_lm_iota`; `I':idx->bool`]
    BEAL_DEG_INPUTS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_DEG_REAR_ROWS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_lm_pm (Lm:beal_lm)`;
    `ixpi (I':idx->bool) (\i. ring_carrier (beal_lm_r (Lm:beal_lm) k))`;
    `beal_deg_rear_front (Lm:beal_lm) k (J:U->bool) I' d h M`;
    `beal_deg_rear_rows (Lm:beal_lm) k I' S`]
   BEAL_CONE_COSTS_TENDSTO_COST) THEN
  ASM_SIMP_TAC[BEAL_DEG_REAR_ROWS_ENV; GSYM beal_deg_rear_cost] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[beal_deg_rear_front; BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_SEP_ADD_RIGHT;
     BEAL_CONE_BODY_SEP_TAP; BEAL_CONE_BODY_TAP; BEAL_CONE_BODY_SUM; BEAL_CONE_LEG_AT_SITE];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ABS_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[beal_cone_body_backed; beal_deg_scene_body; beal_deg_scene_base;
              beal_deg_rear_scene; BEAL_DEG_SCENE_MK; beal_deg_rear_front] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_VIEW; BEAL_CONE_ROWS_BACKS; BEAL_CONE_BODY_ADD_SYM;
    BEAL_CONE_BODY_ADD_ASSOC; BEAL_CONE_BODY_TAP; BEAL_CONE_BODY_SUM; BEAL_CONE_LEG_AT_SITE]);;

let beal_deg_rear_one_body = new_definition
 `beal_deg_rear_one_body (Lm:beal_lm) (k:(B)beal_lm_iota) (J:U->bool)
                         (d:real^2) (h:U->real^2) (s:U->real) =
    beal_cone_body_add (beal_lm_pm Lm) (ring_carrier (beal_lm_r Lm k))
      (beal_cone_body_tap (beal_lm_pm Lm) (ring_carrier (beal_lm_r Lm k))
                          d (\x:idx. x))
      (beal_cone_body_sum (beal_lm_pm Lm) (ring_carrier (beal_lm_r Lm k)) J
         (\j. beal_cone_leg_at_site (beal_lm_pm Lm)
                (ring_carrier (beal_lm_r Lm k))
                (beal_cone_leg_power (beal_lm_pm Lm)
                   (ring_carrier (beal_lm_r Lm k))
                   (\x. ring_mul (beal_cone_pm_ring (beal_lm_pm Lm))
                          (beal_cone_pm_scl (beal_lm_pm Lm) (s j))
                          (beal_lm_lift Lm k x)))
                (h j)))`;;

(* beal_deg_one_cost at the index z is the cost of beal_deg_rear_one_body at *)
(* the scores divided by the zoom                                            *)
let BEAL_DEG_REAR_ONE_BODY_COST = prove
 (`!(L:W->beal_lm) b (J:U->bool) S d h s (z:W#(B)beal_lm_iota).
        beal_deg_one_cost L b J S d h s z =
        beal_cone_body_cost (beal_lm_pm (L (FST z)))
          (ring_carrier (beal_lm_r (L (FST z)) (SND z)))
          (beal_deg_rear_one_body (L (FST z)) (SND z) J d h
             (\j. s j / b (FST z)))
          (beal_cone_env_atom S
             (ring_carrier (beal_lm_r (L (FST z)) (SND z))))`,
  REWRITE_TAC[beal_deg_one_cost; beal_deg_rear_one_body]);;

(* The raw legs of the scene at the scores divided by the zoom are the plain *)
(* legs                                                                      *)
let BEAL_DEG_REAR_RAW_PLAIN = prove
 (`!(L:W->beal_lm) b (I':idx->bool) S d (h:U->real^2) r s
    (z:W#(B)beal_lm_iota).
        beal_deg_scene_raw (beal_lm_pm (L (FST z)))
          (ixpi I' (\i. ring_carrier (beal_lm_r (L (FST z)) (SND z)))) I'
          (beal_deg_rear_scene (L (FST z)) (SND z) I' S d h r)
          (\i j. s i j / b (FST z)) =
        beal_deg_plain L b I' s z`,
  REWRITE_TAC[FUN_EQ_THM; beal_deg_scene_raw; beal_deg_plain;
              beal_deg_scene_input; beal_deg_val_at; beal_deg_rear_scene;
              BEAL_DEG_SCENE_MK]);;

let BEAL_DEG_REAR_COST_RAW = prove
 (`!p (Lm:beal_lm) k (J:U->bool) (I':idx->bool) S d h r s.
        beal_lm_local_model p Lm /\ FINITE I' /\ FINITE J /\
        (!i j. i IN I' /\ j IN J ==> &0 <= s i j)
        ==> beal_deg_rear_cost Lm k J I' S d h
              (beal_deg_scene_raw (beal_lm_pm Lm)
                 (ixpi I' (\i. ring_carrier (beal_lm_r Lm k))) I'
                 (beal_deg_rear_scene Lm k I' S d h r) s) =
            sum I' (\i. beal_cone_body_cost (beal_lm_pm Lm)
                          (ring_carrier (beal_lm_r Lm k))
                          (beal_deg_rear_one_body Lm k J d h (s i))
                          (beal_cone_env_atom (S i)
                             (ring_carrier (beal_lm_r Lm k))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `k:(B)beal_lm_iota`; `I':idx->bool`]
    BEAL_DEG_INPUTS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (ring_carrier (beal_lm_r (Lm:beal_lm) k)) /\ ~((ring_carrier (beal_lm_r
      (Lm:beal_lm) k)) = {})` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_CARRIER_NONEMPTY] THEN ASM_MESON_TAC[BEAL_LM_FINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. i IN I' /\ x IN (ixpi (I':idx->bool) (\i. (ring_carrier (beal_lm_r (Lm:beal_lm) k)))) ==>
       ixapp I' x i IN (ring_carrier (beal_lm_r (Lm:beal_lm) k))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j x. i IN I' /\ j IN (J:U->bool) /\ x IN (ring_carrier (beal_lm_r (Lm:beal_lm) k))
            ==> ring_mul (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) (beal_cone_pm_scl
                (beal_lm_pm (Lm:beal_lm)) ((s:idx->U->real) i j))
                             (beal_lm_lift Lm k x) IN beal_cone_pm_int (beal_lm_pm (Lm:beal_lm))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_PM_INT_SUBRING; subring_of; BEAL_CONE_PM_SCL_MEM_INT;
      BEAL_CONE_PM_MEM_INT; BEAL_LM_LIFT_MEM; BEAL_LM_S_SUBRING; BEAL_LM_LIFT_AV];
    ALL_TAC] THEN
  REWRITE_TAC[beal_deg_rear_cost] THEN
  W(MP_TAC o PART_MATCH (rand o rand) BEAL_CONE_COSTS_COST_PI o rand o snd) THEN
  ASM_REWRITE_TAC[BEAL_CONE_ENV_ATOM] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[beal_deg_rear_one_body; BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_TAP;
      BEAL_CONE_BODY_SEP_ADD_RIGHT; BEAL_CONE_BODY_SEP_TAP; BEAL_CONE_LIMIT_SUM_BODY];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `beal_cone_body_sum (beal_lm_pm (Lm:beal_lm)) (ixpi (I':idx->bool) (\i. (ring_carrier (beal_lm_r
       (Lm:beal_lm) k)))) (I':idx->bool)
      (\i. beal_cone_body_add (beal_lm_pm (Lm:beal_lm)) (ixpi (I':idx->bool) (\i. (ring_carrier
          (beal_lm_r (Lm:beal_lm) k))))
             (beal_cone_body_tap (beal_lm_pm (Lm:beal_lm)) (ixpi (I':idx->bool) (\i. (ring_carrier
                 (beal_lm_r (Lm:beal_lm) k)))) d (\x:idx. ixapp I' x i))
             (beal_cone_body_sum (beal_lm_pm (Lm:beal_lm)) (ixpi (I':idx->bool) (\i. (ring_carrier
                 (beal_lm_r (Lm:beal_lm) k)))) (J:U->bool)
                (\j. beal_cone_leg_at_site (beal_lm_pm (Lm:beal_lm)) (ixpi (I':idx->bool) (\i.
                    (ring_carrier (beal_lm_r (Lm:beal_lm) k))))
                       (beal_cone_leg_power (beal_lm_pm (Lm:beal_lm)) (ixpi (I':idx->bool) (\i.
                           (ring_carrier (beal_lm_r (Lm:beal_lm) k))))
                          (beal_deg_scene_input (beal_lm_pm (Lm:beal_lm)) (beal_deg_rear_scene
                              (Lm:beal_lm) k (I':idx->bool) S d (h:U->real^2) r) s j i))
                       (h j))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_PRICE_SUM_CONGR THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[beal_deg_rear_one_body; BEAL_CONE_BODY_COMAP_ADD; BEAL_CONE_BODY_COMAP_TAP;
      BEAL_CONE_BODY_TAP; BEAL_CONE_LIMIT_SUM_BODY] THEN
    AP_TERM_TAC THEN
    ASM_SIMP_TAC[BEAL_DEG_SUMS_COMAP_AT_SITES; BEAL_CONE_LEG_POWER] THEN
    MATCH_MP_TAC BEAL_CONE_PRICE_SUM_CONGR THEN ASM_SIMP_TAC[BEAL_CONE_LEG_COMAP_POWER;
      beal_deg_scene_input; beal_deg_rear_scene; BEAL_DEG_SCENE_MK];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CONE_BACK_SUM_ADD; BEAL_CONE_BODY_TAP; BEAL_CONE_LIMIT_SUM_BODY;
    beal_deg_rear_front; beal_deg_scene_raw] THEN
  BINOP_TAC THENL
   [ASM_SMT_TAC[BEAL_DEG_TAP_PI];
    MATCH_MP_TAC BEAL_DEG_SUMS_AT_SITES_SWAP THEN
    ASM_SIMP_TAC[BEAL_CONE_LEG_POWER]]);;

(* ------------------------------------------------------------------------- *)
(* The determinant estimate at a stage.                                      *)
(* ------------------------------------------------------------------------- *)

(* The ordinary determinant estimate at the scene of a stage of a local      *)
(* model (a step of the proof of BEAL_DEG_TRIAL_GAIN)                        *)
let BEAL_DEG_REAR_GOOD_GAIN = prove
 (`!p (Lm:beal_lm) k (I':idx->bool) (J:U->bool) S d h r s (n:num) D q e a t
    M g.
        beal_lm_local_model p Lm /\ FINITE I' /\ FINITE J /\ ~(n = 0) /\
        beal_deg_scene_good (beal_lm_pm Lm)
          (ixpi I' (\i. ring_carrier (beal_lm_r Lm k))) I' J
          (beal_deg_rear_scene Lm k I' S d h r) s e n D /\
        &0 < q /\ beal_lm_threshold p Lm k <= exp(--q) /\
        &0 < a /\
        (?x. x IN beal_lm_s Lm k /\
             beal_cone_pm_av (beal_lm_pm Lm) x = exp(--a)) /\
        &0 < t /\
        (!j. j IN J
             ==> beal_cone_leg (beal_lm_pm Lm)
                   (ixpi I' (\i. ring_carrier (beal_lm_r Lm k))) (M j)) /\
        (!j kk. j IN J
                ==> (\x. ring_mul (beal_cone_pm_ring (beal_lm_pm Lm))
                           (beal_cone_pm_scl (beal_lm_pm Lm) (--(g j kk)))
                           (ring_product (beal_cone_pm_ring (beal_lm_pm Lm)) I'
                              (\i. ring_pow (beal_cone_pm_ring (beal_lm_pm Lm))
                                     (ring_mul
                                        (beal_cone_pm_ring (beal_lm_pm Lm))
                                        (beal_cone_pm_scl (beal_lm_pm Lm)
                                                          (s i j))
                                        (beal_lm_lift Lm k (ixapp I' x i)))
                                     (kk i)))) IN M j) /\
        (!j kk kk'. j IN J /\ (!i. i IN I' ==> kk i <= kk' i)
                    ==> beal_deg_net I' s g j kk <= beal_deg_net I' s g j kk')
        ==> beal_cone_body_ord (beal_lm_pm Lm)
              (ixpi I' (\i. ring_carrier (beal_lm_r Lm k)))
              (beal_deg_scene_body (beal_lm_pm Lm)
                 (ixpi I' (\i. ring_carrier (beal_lm_r Lm k))) J
                 (beal_deg_rear_scene Lm k I' S d h r)
                 (beal_deg_scene_raw (beal_lm_pm Lm)
                    (ixpi I' (\i. ring_carrier (beal_lm_r Lm k))) I'
                    (beal_deg_rear_scene Lm k I' S d h r) s)) -
            e +
            sum J (\j. beal_deg_mean I' (D j) n (g j) -
                       beal_deg_scene_loss I' n (D j) a t
                         (lib_rlog
                            (beal_cone_pm_av (beal_lm_pm Lm)
                               (ring_of_num
                                  (beal_cone_pm_ring (beal_lm_pm Lm)) p)))) <=
            beal_cone_body_ord (beal_lm_pm Lm)
              (ixpi I' (\i. ring_carrier (beal_lm_r Lm k)))
              (beal_deg_scene_body (beal_lm_pm Lm)
                 (ixpi I' (\i. ring_carrier (beal_lm_r Lm k))) J
                 (beal_deg_rear_scene Lm k I' S d h r) M) +
            beal_deg_scene_budget I' J d h q`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `k:(B)beal_lm_iota`; `I':idx->bool`]
    BEAL_DEG_INPUTS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_DEG_REAR_SCENE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_lm_pm (Lm:beal_lm)`;
    `ixpi (I':idx->bool) (\i. ring_carrier (beal_lm_r (Lm:beal_lm) k))`;
    `I':idx->bool`; `J:U->bool`;
    `beal_deg_rear_scene (Lm:beal_lm) k I' S d (h:U->real^2) r`;
    `s:idx->U->real`; `n:num`; `D:U->idx->num`; `q:real`; `e:real`; `a:real`;
    `t:real`; `beal_lm_s (Lm:beal_lm) k`; `p:num`;
    `M:U->(idx->B)->bool`; `g:U->(idx->num)->real`]
   BEAL_DEG_SCENE_GOOD_GAIN) THEN
  ASM_SIMP_TAC[LIB_RLOG_POS; BEAL_LM_AV_P_POS; beal_deg_rear_scene; BEAL_DEG_SCENE_MK] THEN
  REWRITE_TAC[GSYM beal_deg_rear_scene] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_CHAR_ZERO];
    ASM_SMT_TAC[BEAL_LM_S_SUBRING];
    ASM_SMT_TAC[BEAL_LM_S_LE_O; BEAL_LM_O_LE_INT];
    ASM_SIMP_TAC[BEAL_DEG_REAR_SYMMETRY];
    ASM_SMT_TAC[BEAL_LM_PRIME];
    ASM_SMT_TAC[BEAL_LM_AV_P_LT];
    X_GEN_TAC `j:U` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`beal_lm_pm (Lm:beal_lm)`;
      `ixpi (I':idx->bool) (\i. ring_carrier (beal_lm_r (Lm:beal_lm) k))`;
      `I':idx->bool`; `(M:U->(idx->B)->bool) j`;
      `\(i:idx) (x:idx). beal_lm_lift (Lm:beal_lm) k (ixapp (I':idx->bool) x i)`;
      `s:idx->U->real`; `g:U->(idx->num)->real`; `j:U`] BEAL_DEG_LOAD_NET) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`beal_lm_pm (Lm:beal_lm)`;
        `ixpi (I':idx->bool) (\i. ring_carrier (beal_lm_r (Lm:beal_lm) k))`;
        `I':idx->bool`;
        `beal_deg_rear_scene (Lm:beal_lm) k I' S d (h:U->real^2) r`;
        `i:idx`; `x:idx`] BEAL_DEG_SCENE_INT) THEN
      ASM_SIMP_TAC[beal_deg_rear_scene; BEAL_DEG_SCENE_MK];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]]);;

type_invention_error := false;;
