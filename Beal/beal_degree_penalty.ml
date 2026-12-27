(* ========================================================================= *)
(* The penalty bound, the law of this file: the pricing-penalty inequality,  *)
(* a closed proposition quantified over all arena fields, families of local  *)
(* models and families of finite assignment sets.                            *)
(*                                                                           *)
(* There is no HOL constant for the law: it is the theorem                   *)
(*   BEAL_DEG_PENALTY_THEORY_BOUND                                           *)
(* of this file, closed, with all the typing as hypotheses. Every file that  *)
(* uses the penalty bound has the line needs Beal/beal_degree_penalty.ml.    *)
(*                                                                           *)
(* The law is proved from BEAL_DEG_TRIAL_GAIN                                *)
(* (Beal/beal_degree_exposed_determinant.ml), BEAL_DEG_EXPOSED               *)
(* (Beal/beal_degree_exposed.ml), BEAL_DEG_PENALTY_TRANSFER                  *)
(* (Beal/beal_degree_transfer.ml) and the lemmas BEAL_DEG_PENALTY_MODEL_INT, *)
(* _PERM, _CONCLUDE, _ENV of this file, which stand before the law.          *)
(*                                                                           *)
(*   beal_deg_penalty_model Lm s i   the fresh model input                   *)
(*   BEAL_DEG_PENALTY_MODEL_INT      it is in beal_cone_pm_int (its absolute *)
(*                                   value is at most 1); typing: _MODEL     *)
(*   BEAL_DEG_PENALTY_PERM           the approximate translation action      *)
(*   BEAL_DEG_PENALTY_CONCLUDE       from the model inequality to the        *)
(*                                   inequality along u                      *)
(*   BEAL_DEG_PENALTY_ENV            the environment of the one input        *)
(*   BEAL_DEG_PENALTY_THEORY_BOUND   the law                                 *)
(*                                                                           *)
(* Encoding: that of Beal/beal_degree_degree_bound.ml (its header).          *)
(* - u, L, b, rate as there: lib_ultrafilter u, !w. beal_lm_local_model p (L *)
(*   w), beal_deg_rate p u L b.                                              *)
(* - The finite nonempty assignment sets are X:W->idx->bool with             *)
(*   FINITE (X w) /\ ~(X w = {}) for all w; the environments are             *)
(*   A:W->beal_env with beal_cone_env_carrier (A w) = X w; the bodies are c  *)
(*   with beal_cone_body (beal_lm_pm (L w)) (X w) (c w) (a body over the     *)
(*   field B); the power argument is Z:W->idx->B with values in the carrier  *)
(*   of the field on X w.                                                    *)
(* - The bound is G:real#real->real; its continuity at (0,t) is written out  *)
(*   for the maximum metric of the product: for every e > 0 there is dl > 0  *)
(*   with abs(G (x,y) - G (&0,t)) < e whenever abs x < dl and abs(y - t) <   *)
(*   dl.                                                                     *)
(* - The last hypothesis is along u; in it the statement for all x is for    *)
(*   x IN X w; that pen w is monotone is                                     *)
(*   !m n. m <= n ==> pen w m <= pen w n; the statement for all n and k is   *)
(*   for ~(n = 0); the expectation over the weak compositions of pen w at    *)
(*   the part 0 is beal_wc_expect n k (\v. pen w (beal_wc_val n v 0))        *)
(*   (Beal/beal_lib_wc.ml); 1 / b w and k / n / b w are real divisions (0 at *)
(*   b w = 0).                                                               *)
(* - The series without penalty has the penalty \n. &0; the sites are        *)
(*   beal_cone_up d and beal_cone_up h; the three summands of the body on    *)
(*   the right are associated to the left; the inequality is beal_asym_le u  *)
(*   between representatives W->real, the constant added at the indices.     *)
(* - The lemmas. The index set of the one fresh input is the one-point set   *)
(*   {ixunit} of idx (the index set of the rows of an atom in                *)
(*   Beal/beal_cone_environment.ml): the assignments of the one input are    *)
(*   the codes in ixpi {ixunit} (\k. ring_carrier (beal_lm_r Lm i)), and the *)
(*   value of an assignment v is ixapp {ixunit} v ixunit. The index set of   *)
(*   the one line is the one-point set {one} of the type 1 (BEAL_DEG_EXPOSED *)
(*   holds at every one-point set).                                          *)
(* - beal_deg_penalty_model Lm s i is the observation that sends a code v to *)
(*   the scalar beal_cone_pm_scl .. s times beal_lm_lift Lm i of the value   *)
(*   of v; its values are in B.                                              *)
(* - BEAL_DEG_PENALTY_PERM: the permutations are sg:B->idx->idx with         *)
(*   BIJ (sg t) Y Y on the set Y of the codes, for every t:B; eventually in  *)
(*   the stage is eventually .. beal_lm_u; the hypothesis on z carries its   *)
(*   typing (z x in the carrier of the field for x IN X).                    *)
(* - BEAL_DEG_PENALTY_CONCLUDE: the quantities along the flattened           *)
(*   ultrafilter are representatives a:W#(B)beal_lm_iota->real; the model    *)
(*   inequality is                                                           *)
(*   beal_asym_le (beal_deg_flat u) (\z. --t) (\z. a z - b z); that the      *)
(*   error vanishes is (err ---> &0) u; the eventual inequality along u and  *)
(*   beal_lm_u is a nested eventually.                                       *)
(* - BEAL_DEG_PENALTY_ENV: the product environment over the one input is     *)
(*   beal_cone_env_pi {ixunit} (\k. beal_cone_env_atom S Y), the atom on the *)
(*   assignments is the atom on ixpi {ixunit} (\k. Y); the equality of       *)
(*   environments is HOL equality (BEAL_CONE_ENV_EXT).                       *)
(* - That the absolute value of the model input is at most 1 is stated with  *)
(*   its typing, as membership in beal_cone_pm_int                           *)
(*   (BEAL_DEG_PENALTY_MODEL_INT: the form of the hypotheses of              *)
(*   BEAL_DEG_PENALTY_TRANSFER).                                             *)
(* Lemmas of the proof: BEAL_DEG_PENALTY_IXAPP_UNIT, _IXPI_UNIT, _SUM_UNIT,  *)
(* _CARD_UNIT (the codes of the functions on the one-point index set),       *)
(* _BIJ_SUB (subtraction of a constant is a permutation of the codes),       *)
(* _BODY_SUM_SING (a sum of bodies over a one-point set: it is               *)
(* BEAL_BOSE_UNIVERSALITY_BODY_SUM_SING of Beal/beal_bose_universality.ml),  *)
(* _MODEL_INT, _MODEL (the typing of the model input),                       *)
(* _TRIAL (the trial of the law is a trial), _LEGS (the typing of its        *)
(* legs), _VAL_AT, _PLAIN, _MULTI_COST (the scaled lift, the plain legs and  *)
(* the multi-input price at one input and one line), _BONUS (the bonus of    *)
(* the trial), _MEAN (beal_deg_mean at one input is the expectation over     *)
(* the weak compositions), _GAIN (the model inequality, with the two prices  *)
(* of the trial written out on the atom).                                    *)
(* Inputs: Beal/beal_degree_degree_bound.ml (beal_deg_rate, beal_deg_flat,   *)
(* beal_deg_multi_cost, beal_deg_plain, beal_deg_bonus; through it           *)
(* Beal/beal_degree_power.ml: beal_cone_leg_series;                          *)
(* Beal/beal_degree_power_a.ml: the scalars beal_cone_pm_scl;                *)
(* Beal/beal_cone_price.ml and the files that it needs:                      *)
(* beal_cone_body_cost, beal_cone_body_tap, beal_cone_leg_at_site,           *)
(* beal_cone_body_sep, beal_cone_env_typed; Beal/beal_lib_wc.ml;             *)
(* Beal/beal_local_model.ml: beal_lm_red, beal_lm_lift, beal_lm_threshold),  *)
(* Beal/beal_degree_exposed.ml (BEAL_DEG_EXPOSED),                           *)
(* Beal/beal_degree_transfer.ml (BEAL_DEG_PENALTY_TRANSFER),                 *)
(* Beal/beal_degree_exposed_determinant.ml (beal_deg_trial,                  *)
(* BEAL_DEG_TRIAL_GAIN; through it beal_deg_net of Beal/beal_degree_gain.ml  *)
(* and beal_deg_mean of Beal/beal_degree_ordinary_determinant.ml),           *)
(* Beal/beal_bose_cost.ml (BEAL_BOSE_COST_TENDSTO_AT_TOP, through the        *)
(* transfer file). The cost laws of Beal/beal_cone.ml and the Bose laws of   *)
(* Beal/beal_bose_existence.ml enter through BEAL_DEG_TRIAL_GAIN,            *)
(* BEAL_DEG_PENALTY_TRANSFER and BEAL_DEG_EXPOSED only.                      *)
(* No file that this file needs may use the penalty bound.                   *)
(* Proofs (up, mass, series, model, scl stand for beal_cone_up,              *)
(* beal_cone_sector_mass, beal_cone_leg_series, beal_deg_penalty_model,      *)
(* beal_cone_pm_scl). BEAL_DEG_PENALTY_PERM: the quotients z x / scl s are   *)
(* lab scalars (BEAL_LM_MEM_O_OF_LT), so eventually in the stage ring        *)
(* (BEAL_LM_EVENTUALLY_MEM_S, on the finite X), and eventually the threshold *)
(* is below exp(-b) (BEAL_LM_TENDSTO_THRESHOLD); the permutation subtracts   *)
(* the residue of t / scl s, and the estimate is BEAL_LM_RED_EQ_IFF with     *)
(* BEAL_LM_RED_SUB, BEAL_LM_RED_LIFT and one field identity.                 *)
(* BEAL_DEG_PENALTY_CONCLUDE: directly from the definitions of beal_asym_le  *)
(* and of the tensor (BEAL_DEG_EVENTUALLY_FLAT), with half of the slack for  *)
(* the model inequality and half for the error. BEAL_DEG_PENALTY_ENV:        *)
(* BEAL_CONE_ENV_EXT, BEAL_CONE_ENV_PI, BEAL_CONE_ENV_ATOM. The law:         *)
(* BEAL_DEG_TRIAL_GAIN at the tuple                                          *)
(* (u,L,b,(\i. S),up d,(\j. up h),(\i j. s),(\i j. t)) with                  *)
(* t = (h - d) * mass S / s, the index sets {ixunit} and {one}, the legs     *)
(* \z j. series (model (L (FST z)) (s / b (FST z)) (SND z)) (pen (FST z)),   *)
(* the gains \w j k. --pen w (k ixunit) and the bound                        *)
(* \j q. --G (FST q,SND q ixunit) (BEAL_DEG_PENALTY_GAIN: its hypotheses are *)
(* the trial with BEAL_DEG_EXPOSED, the e, dl continuity of G, the bonus by  *)
(* BEAL_CONE_LEG_GEN_SERIES, the monotonicity of the net penalty, and the    *)
(* bound against the mean by BEAL_DEG_PENALTY_MEAN); then                    *)
(* BEAL_DEG_PENALTY_CONCLUDE with the error wire                             *)
(* beal_bose_cost (dist (up d) (up h)) (b w), which tends to 0               *)
(* (BEAL_BOSE_COST_TENDSTO_AT_TOP along the rate), and at almost all stages  *)
(* BEAL_DEG_PENALTY_PERM and BEAL_DEG_PENALTY_TRANSFER at X w, the codes of  *)
(* the one input, the model input and the permutation.                       *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 22 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_degree_degree_bound.ml";;
needs "Beal/beal_degree_exposed.ml";;
needs "Beal/beal_degree_transfer.ml";;
needs "Beal/beal_degree_exposed_determinant.ml";;
needs "Beal/beal_cone.ml";;                  (* the cost laws *)
needs "Beal/beal_bose_existence.ml";;        (* the Bose laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The one-point index set {ixunit} and one-point sums: facts on the codes   *)
(* of Tensor/tr_basic.ml and on the monoids of legs and bodies.              *)
(* ------------------------------------------------------------------------- *)

(* The value of an assignment of the one input *)
let BEAL_DEG_PENALTY_IXAPP_UNIT = prove
 (`!(C:idx->bool) v.
        v IN ixpi {ixunit} (\k:idx. C) ==> ixapp {ixunit} v ixunit IN C`,
  ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; FINITE_SING]);;

(* The assignments of the one input are the codes of the constant functions  *)
let BEAL_DEG_PENALTY_IXPI_UNIT = prove
 (`!A:idx->idx->bool.
        ixpi {ixunit} A =
        IMAGE (\x. ixfun {ixunit} (\k:idx. x)) (A ixunit)`,
  GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE; TR_BASIC_IN_IXPI; IN_SING] THEN
  ASM_SMT_TAC[TR_BASIC_IXFUN_EQ; FINITE_SING]);;

(* Sums and cardinals over the assignments of the one input                  *)
let BEAL_DEG_PENALTY_SUM_UNIT = prove
 (`!(A:idx->idx->bool) (f:idx->real).
        sum (ixpi {ixunit} A) (\m. f (ixapp {ixunit} m ixunit)) =
        sum (A ixunit) f`,
  ASM_SMT_TAC[BEAL_DEG_PENALTY_IXPI_UNIT; SUM_IMAGE; TR_BASIC_IXFUN_EQ;
    FINITE_SING; SUM_EQ; o_THM; TR_BASIC_IXAPP_IXFUN]);;

let BEAL_DEG_PENALTY_CARD_UNIT = prove
 (`!A:idx->idx->bool.
        FINITE (A ixunit) ==> CARD (ixpi {ixunit} A) = CARD (A ixunit)`,
  ASM_SMT_TAC[BEAL_DEG_PENALTY_IXPI_UNIT; CARD_IMAGE_INJ; TR_BASIC_IXFUN_EQ;
    FINITE_SING]);;

(* Subtraction of a constant is a permutation of the assignments of the one  *)
(* input                                                                     *)
let BEAL_DEG_PENALTY_BIJ_SUB = prove
 (`!(r:(idx)ring) c.
        c IN ring_carrier r
        ==> BIJ (\v. ixfun {ixunit}
                       (\k:idx. ring_sub r (ixapp {ixunit} v ixunit) c))
                (ixpi {ixunit} (\k:idx. ring_carrier r))
                (ixpi {ixunit} (\k:idx. ring_carrier r))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BIJ; INJ; SURJ; TR_BASIC_IXFUN_IN_IXPI;
    FINITE_SING; IN_SING; TR_BASIC_IXFUN_EQ; RING_SUB;
    BEAL_DEG_PENALTY_IXAPP_UNIT] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`v:idx`; `w:idx`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`{ixunit}`; `\k:idx. ring_carrier (r:(idx)ring)`;
      `\k:idx. ring_carrier (r:(idx)ring)`; `v:idx`; `w:idx`]
     TR_BASIC_IXPI_EXT) THEN
    ASM_REWRITE_TAC[FINITE_SING; IN_SING] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `j:idx` THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ixunit` o check (is_forall o concl)) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_sub r a c = ring_sub r a' c ==> a = (a':idx)`) THEN
    ASM_SIMP_TAC[BEAL_DEG_PENALTY_IXAPP_UNIT];
    X_GEN_TAC `w:idx` THEN DISCH_TAC THEN
    EXISTS_TAC
     `ixfun {ixunit}
        (\k:idx. ring_add (r:(idx)ring) (ixapp {ixunit} w ixunit) c)` THEN
    SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; FINITE_SING; IN_SING;
             TR_BASIC_IXAPP_IXFUN] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_DEG_PENALTY_IXAPP_UNIT) THEN
    ASM_SIMP_TAC[RING_ADD] THEN
    MP_TAC(ISPECL [`{ixunit}`; `\k:idx. ring_carrier (r:(idx)ring)`;
                   `w:idx`] TR_BASIC_IXFUN_IXAPP) THEN
    ASM_REWRITE_TAC[FINITE_SING] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ; FINITE_SING; IN_SING;
      RING_RULE `ring_sub r (ring_add r a c) c = (a:idx)`]]);;

let BEAL_DEG_PENALTY_BODY_SUM_SING = prove
 (`!(L:beal_pm) X (b:K->beal_body) a.
        beal_cone_price_model L /\ beal_cone_body L X (b a)
        ==> beal_cone_body_sum L X {a} b = b a`,
  MATCH_ACCEPT_TAC BEAL_BOSE_UNIVERSALITY_BODY_SUM_SING);;

(* ------------------------------------------------------------------------- *)
(* The fresh model input, the approximate translation action, the passage    *)
(* from the model inequality to the inequality along u, the environment of   *)
(* the one input.                                                            *)
(* ------------------------------------------------------------------------- *)

(* The model input: the scaled lift of the one fresh input, as an            *)
(* observation on the assignments of the one input                           *)
let beal_deg_penalty_model = new_definition
 `beal_deg_penalty_model (Lm:beal_lm) (s:real) (i:(B)beal_lm_iota) =
    \v:idx. ring_mul (beal_cone_pm_ring (beal_lm_pm Lm))
              (beal_cone_pm_scl (beal_lm_pm Lm) s)
              (beal_lm_lift Lm i (ixapp {ixunit} v ixunit))`;;

(* The model input is integral *)
let BEAL_DEG_PENALTY_MODEL_INT = prove
 (`!p (Lm:beal_lm) s i v.
        beal_lm_local_model p Lm /\ &0 <= s /\
        v IN ixpi {ixunit} (\k:idx. ring_carrier (beal_lm_r Lm i))
        ==> beal_deg_penalty_model Lm s i v IN
            beal_cone_pm_int (beal_lm_pm Lm)`,
  ASM_SMT_TAC[beal_deg_penalty_model; BEAL_LM_PM; BEAL_CONE_PM_INT_SUBRING;
    subring_of; BEAL_CONE_PM_SCL_MEM_INT; BEAL_CONE_PM_MEM_INT;
    BEAL_DEG_PENALTY_IXAPP_UNIT; BEAL_LM_LIFT_MEM; BEAL_LM_S_SUBRING;
    BEAL_LM_LIFT_AV]);;

(* Typing of the model input *)
let BEAL_DEG_PENALTY_MODEL = prove
 (`!p (Lm:beal_lm) s i v.
        beal_lm_local_model p Lm /\
        v IN ixpi {ixunit} (\k:idx. ring_carrier (beal_lm_r Lm i))
        ==> beal_deg_penalty_model Lm s i v IN
            ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm))`,
  ASM_SMT_TAC[beal_deg_penalty_model; RING_MUL; BEAL_CONE_PM_SCL; BEAL_LM_PM;
    BEAL_DEG_PENALTY_IXAPP_UNIT; BEAL_LM_LIFT_MEM; BEAL_LM_S_SUBRING;
    subring_of]);;

(* Approximate translation action in the fresh model. For targets z x of     *)
(* absolute value below that of the scalar of the model, eventually in the   *)
(* stage i the translation by z x is realized on the model input, up to      *)
(* exp(-b), by a permutation of the assignments (the subtraction of the      *)
(* residue of z x divided by the scalar)                                     *)
let BEAL_DEG_PENALTY_PERM = prove
 (`!p (Lm:beal_lm) s b X (z:idx->B).
        beal_lm_local_model p Lm /\ &0 <= s /\ FINITE X /\
        (!x. x IN X
             ==> z x IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm)) /\
                 beal_cone_pm_av (beal_lm_pm Lm) (z x) < exp(--s))
        ==> eventually
              (\i. ?sg:B->idx->idx.
                     (!t. BIJ (sg t)
                            (ixpi {ixunit}
                               (\k:idx. ring_carrier (beal_lm_r Lm i)))
                            (ixpi {ixunit}
                               (\k:idx. ring_carrier (beal_lm_r Lm i)))) /\
                     (!x v. x IN X /\
                            v IN ixpi {ixunit}
                                   (\k:idx. ring_carrier (beal_lm_r Lm i))
                            ==> beal_cone_pm_av (beal_lm_pm Lm)
                                  (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm))
                                     (ring_sub
                                        (beal_cone_pm_ring (beal_lm_pm Lm))
                                        (beal_deg_penalty_model Lm s i v)
                                        (z x))
                                     (beal_deg_penalty_model Lm s i
                                        (sg (z x) v)))
                                <= exp(--b)))
              beal_lm_u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_deg_penalty_model] THEN
  SUBGOAL_THEN `beal_cone_price_model (beal_lm_pm (Lm:beal_lm))` ASSUME_TAC
  THENL [ASM_MESON_TAC[BEAL_LM_PM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`beal_lm_pm (Lm:beal_lm)`; `s:real`] BEAL_CONE_PM_SCL) THEN
  MP_TAC(ISPECL [`beal_lm_pm (Lm:beal_lm)`; `s:real`] BEAL_CONE_PM_AV_SCL) THEN
  MP_TAC(ISPECL [`beal_lm_pm (Lm:beal_lm)`; `s:real`]
    BEAL_CONE_PM_SCL_NE_ZERO) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CONE_PM_ULTRA) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CONE_PM_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `k = beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))` THEN
  ABBREV_TAC `av = beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))` THEN
  ABBREV_TAC `u = beal_cone_pm_scl (beal_lm_pm (Lm:beal_lm)) s` THEN
  DISCH_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  REPEAT DISCH_TAC THEN
  (* the quotients z x / u are lab scalars, eventually in the stage ring *)
  SUBGOAL_THEN
   `!x. x IN X ==> ring_div k ((z:idx->B) x) u IN beal_lm_o (Lm:beal_lm)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_LM_MEM_O_OF_LT; RING_DIV;
     ABSOLUTE_VALUE_DIV; REAL_LT_LDIV_EQ; REAL_EXP_POS_LT; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually
      (\i. (!x. x IN X
                ==> ring_div k ((z:idx->B) x) u IN beal_lm_s (Lm:beal_lm) i) /\
           beal_lm_threshold p Lm i <= exp(--b))
      beal_lm_u`
  MP_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AND] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_PCI_EVENTUALLY_FORALL; BEAL_LM_EVENTUALLY_MEM_S];
      ASM_SMT_TAC[BEAL_LM_TENDSTO_THRESHOLD; tendsto_real; REAL_EXP_POS_LT;
        EVENTUALLY_MONO]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:(B)beal_lm_iota` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the permutation: subtract the residue of t / u *)
  EXISTS_TAC
   `\(t:B) (v:idx).
       ixfun {ixunit}
         (\k':idx. ring_sub (beal_lm_r (Lm:beal_lm) i)
                    (ixapp {ixunit} v ixunit)
                    (beal_lm_red Lm i (ring_div k t u)))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_DEG_PENALTY_BIJ_SUB; BEAL_LM_RED];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_SING; IN_SING] THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP BEAL_DEG_PENALTY_IXAPP_UNIT) THEN
  ABBREV_TAC `a0 = ixapp {ixunit} v ixunit` THEN
  ABBREV_TAC `q = ring_div k ((z:idx->B) x) u` THEN
  SUBGOAL_THEN
   `(q:B) IN beal_lm_s (Lm:beal_lm) i /\ (z:idx->B) x IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_LM_S_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `beal_lm_s (Lm:beal_lm) i SUBSET ring_carrier (k:B ring)`
  ASSUME_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `q:B`]
    BEAL_LM_RED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `a = beal_lm_lift (Lm:beal_lm) i a0` THEN
  ABBREV_TAC
   `a1 = beal_lm_lift (Lm:beal_lm) i
           (ring_sub (beal_lm_r Lm i) a0 (beal_lm_red Lm i q))` THEN
  SUBGOAL_THEN
   `(a:B) IN beal_lm_s (Lm:beal_lm) i /\ (a1:B) IN beal_lm_s Lm i /\
    beal_lm_red Lm i a = a0 /\
    beal_lm_red Lm i a1 = ring_sub (beal_lm_r Lm i) a0 (beal_lm_red Lm i q)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_LIFT_MEM; BEAL_LM_RED_LIFT; RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:B) IN ring_carrier k /\ a1 IN ring_carrier k /\ q IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  (* the residues of a - q and of a1 agree *)
  SUBGOAL_THEN
   `av (ring_sub k (ring_sub k a q) a1:B) <=
    beal_lm_threshold p (Lm:beal_lm) i`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_RED_EQ_IFF; IN_SUBRING_SUB; BEAL_LM_RED_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_sub k (ring_mul k u a) ((z:idx->B) x)) (ring_mul k u a1) =
    ring_mul k u (ring_sub k (ring_sub k a q) a1)`
  SUBST1_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[ring_div] THEN
    MP_TAC(ISPECL [`k:B ring`; `u:B`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul k u ui = ring_1 k
      ==> ring_sub k (ring_sub k (ring_mul k u a) zx) (ring_mul k u a1) =
          ring_mul k u
            (ring_sub k (ring_sub k a (ring_mul k zx ui)) (a1:B))`) THEN
    ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_SUB] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `beal_lm_threshold p (Lm:beal_lm) i` THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `(av:B->real) (ring_sub k (ring_sub k a q) a1)` THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_EXP_0; REAL_EXP_MONO_LE; ABSOLUTE_VALUE_POS;
    RING_SUB]);;

(* From the model inequality along the flattened ultrafilter and the actual  *)
(* inequality with a vanishing error at almost all stages, the inequality    *)
(* along u                                                                   *)
let BEAL_DEG_PENALTY_CONCLUDE = prove
 (`!(u:(W)net) c d (a:W#(B)beal_lm_iota->real) b t err.
        lib_ultrafilter u /\
        beal_asym_le (beal_deg_flat u) (\z. --t) (\z. a z - b z) /\
        (err ---> &0) u /\
        eventually
          (\w. eventually
                 (\i. c w + a (w,i) <= d w + b (w,i) + err w) beal_lm_u) u
        ==> beal_asym_le u c (\w. d w + t)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_asym_le; BEAL_DEG_EVENTUALLY_FLAT; tendsto_real;
              REAL_SUB_RZERO] THEN
  STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `e / &2` o
    check (is_forall o concl))) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    fst(strip_comb(concl th)) = `eventually:(W->bool)->(W)net->bool`)) THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  ASM_SMT_TAC[EVENTUALLY_AND; EVENTUALLY_HAPPENS;
    lib_ultrafilter; BEAL_LM_U]);;

(* The environment of the assignments of the one input is the atom           *)
let BEAL_DEG_PENALTY_ENV = prove
 (`!S Y. beal_cone_env_pi {ixunit} (\k:idx. beal_cone_env_atom S Y) =
         beal_cone_env_atom S (ixpi {ixunit} (\k:idx. Y))`,
  REPEAT GEN_TAC THEN SIMP_TAC[BEAL_CONE_ENV_EXT; BEAL_CONE_ENV_PI;
    FINITE_SING; BEAL_CONE_ENV_ATOM; IN_SING] THEN
  ASM_SMT_TAC[BEAL_DEG_PENALTY_IXAPP_UNIT;
    TR_BASIC_IXPI_EXT; FINITE_SING]);;

(* ------------------------------------------------------------------------- *)
(* The trial of the law: one input, one line, its legs, prices and bonus,    *)
(* and the model inequality.                                                 *)
(* ------------------------------------------------------------------------- *)

(* The trial is a trial (by BEAL_DEG_EXPOSED)                                *)
let BEAL_DEG_PENALTY_TRIAL = prove
 (`!p (u:(W)net) (L:W->beal_lm) b S d h s (j:U).
        lib_ultrafilter u /\ (!w. beal_lm_local_model p (L w)) /\
        beal_deg_rate p u L b /\ d < h /\ &0 < s
        ==> beal_deg_trial p {ixunit} {j}
              (u,L,b,(\i:idx. S),beal_cone_up d,(\j:U. beal_cone_up h),
               (\(i:idx) (j:U). s),
               (\(i:idx) (j:U). (h - d) * beal_cone_sector_mass S / s))`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_deg_trial; BEAL_DEG_TRIAL_MK] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_DEG_EXPOSED THEN
  ASM_SMT_TAC[beal_deg_rate]);;

(* The legs of the trial: the penalized series of the model input            *)
let BEAL_DEG_PENALTY_LEGS = prove
 (`!p (L:W->beal_lm) b (J:U->bool) s pen.
        (!w. beal_lm_local_model p (L w))
        ==> beal_deg_legs L J {ixunit}
              (\(z:W#(B)beal_lm_iota) (j:U).
                  beal_cone_leg_series (beal_lm_pm (L (FST z)))
                    (ixpi {ixunit}
                       (\k:idx. ring_carrier (beal_lm_r (L (FST z)) (SND z))))
                    (beal_deg_penalty_model (L (FST z)) (s / b (FST z))
                                            (SND z))
                    (pen (FST z)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_deg_legs] THEN
  ASM_SMT_TAC[BEAL_CONE_LEG_SERIES; BEAL_DEG_INPUTS_FINITE; FINITE_SING;
    BEAL_LM_PM; BEAL_DEG_PENALTY_MODEL]);;

(* The scaled lift of the one input of the trial is the model input          *)
let BEAL_DEG_PENALTY_VAL_AT = prove
 (`!(L:W->beal_lm) b s (z:W#(B)beal_lm_iota) (j:U).
        beal_deg_val_at L b {ixunit} (\(i:idx) (j:U). s) z j ixunit =
        beal_deg_penalty_model (L (FST z)) (s / b (FST z)) (SND z)`,
  REWRITE_TAC[beal_deg_val_at; beal_deg_penalty_model]);;

(* The plain legs of the trial are the power legs of the model input         *)
let BEAL_DEG_PENALTY_PLAIN = prove
 (`!p (L:W->beal_lm) b s (z:W#(B)beal_lm_iota) (j:U).
        (!w. beal_lm_local_model p (L w))
        ==> beal_deg_plain L b {ixunit} (\(i:idx) (j:U). s) z j =
            beal_cone_leg_power (beal_lm_pm (L (FST z)))
              (ixpi {ixunit}
                 (\k:idx. ring_carrier (beal_lm_r (L (FST z)) (SND z))))
              (beal_deg_penalty_model (L (FST z)) (s / b (FST z)) (SND z))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_deg_plain] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_BOSE_WEIGHTED_POWERS_SUM_SING o
    lhand o snd) THEN
  ASM_SMT_TAC[BEAL_DEG_PENALTY_VAL_AT; BEAL_LM_PM; BEAL_CONE_LEG_POWER;
    BEAL_DEG_INPUTS_FINITE; FINITE_SING]);;

(* The multi-input price at one line and one input                           *)
let BEAL_DEG_PENALTY_MULTI_COST = prove
 (`!p (L:W->beal_lm) (j:U) S d a
    (M:W#(B)beal_lm_iota->U->(idx->B)->bool) z.
        (!w. beal_lm_local_model p (L w)) /\
        beal_cone_leg (beal_lm_pm (L (FST z)))
          (ixpi {ixunit}
             (\k:idx. ring_carrier (beal_lm_r (L (FST z)) (SND z))))
          (M z j)
        ==> beal_deg_multi_cost L {j} {ixunit} (\i:idx. S) d (\j:U. a) M z =
            beal_cone_body_cost (beal_lm_pm (L (FST z)))
              (ixpi {ixunit}
                 (\k:idx. ring_carrier (beal_lm_r (L (FST z)) (SND z))))
              (beal_cone_body_add (beal_lm_pm (L (FST z)))
                 (ixpi {ixunit}
                    (\k:idx. ring_carrier (beal_lm_r (L (FST z)) (SND z))))
                 (beal_cone_body_tap (beal_lm_pm (L (FST z)))
                    (ixpi {ixunit}
                       (\k:idx. ring_carrier (beal_lm_r (L (FST z)) (SND z))))
                    d (\x:idx. x))
                 (beal_cone_leg_at_site (beal_lm_pm (L (FST z)))
                    (ixpi {ixunit}
                       (\k:idx. ring_carrier (beal_lm_r (L (FST z)) (SND z))))
                    (M z j) a))
              (beal_cone_env_atom S
                 (ixpi {ixunit}
                    (\k:idx. ring_carrier (beal_lm_r (L (FST z)) (SND z)))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_deg_multi_cost; BEAL_DEG_PENALTY_ENV] THEN
  ASM_SMT_TAC[BEAL_DEG_PENALTY_BODY_SUM_SING; BEAL_LM_PM;
    BEAL_CONE_LEG_AT_SITE]);;

(* The bonus of the trial: the monomials of the model input with the gains   *)
(* -pen are in the penalized series (by BEAL_CONE_LEG_GEN_SERIES)            *)
let BEAL_DEG_PENALTY_BONUS = prove
 (`!p (u:(W)net) (L:W->beal_lm) b (J:U->bool) s pen.
        (!w. beal_lm_local_model p (L w)) /\
        eventually
          (\w. &0 <= s / b w /\ pen w 0 = &0 /\
               (!(m:num) (n:num). m <= n ==> pen w m <= pen w n)) u
        ==> beal_deg_bonus u L b J {ixunit} (\(i:idx) (j:U). s)
              (\(z:W#(B)beal_lm_iota) (j:U).
                  beal_cone_leg_series (beal_lm_pm (L (FST z)))
                    (ixpi {ixunit}
                       (\k:idx. ring_carrier (beal_lm_r (L (FST z)) (SND z))))
                    (beal_deg_penalty_model (L (FST z)) (s / b (FST z))
                                            (SND z))
                    (pen (FST z)))
              (\w (j:U) (k:idx->num). --(pen w (k ixunit)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_deg_bonus; BEAL_DEG_EVENTUALLY_FLAT; REAL_NEG_NEG] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    fst(strip_comb(concl th)) = `eventually:(W->bool)->(W)net->bool`)) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `w:W` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:(B)beal_lm_iota` THEN
  REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `beal_cone_price_model (beal_lm_pm ((L:W->beal_lm) w))`
  ASSUME_TAC THENL [ASM_MESON_TAC[BEAL_LM_PM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `(L:W->beal_lm) w`; `i:(B)beal_lm_iota`; `{ixunit}`]
   BEAL_DEG_INPUTS_FINITE) THEN
  ASM_REWRITE_TAC[FINITE_SING] THEN STRIP_TAC THEN
  ABBREV_TAC
   `Y = ixpi {ixunit}
          (\k:idx. ring_carrier (beal_lm_r ((L:W->beal_lm) w)
                                           (i:(B)beal_lm_iota)))` THEN
  ABBREV_TAC
   `y = beal_deg_penalty_model ((L:W->beal_lm) w) (s / b w)
                               (i:(B)beal_lm_iota)` THEN
  SUBGOAL_THEN
   `(!x. x IN Y
         ==> (y:idx->B) x IN
             beal_cone_pm_int (beal_lm_pm ((L:W->beal_lm) w))) /\
    (!x. x IN Y
         ==> (y:idx->B) x IN
             ring_carrier (beal_cone_pm_ring (beal_lm_pm ((L:W->beal_lm) w))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_DEG_PENALTY_MODEL_INT; BEAL_DEG_PENALTY_MODEL];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPANS_LEG_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_pm ((L:W->beal_lm) w)`; `Y:idx->bool`;
    `\x:idx. ring_mul (beal_cone_pm_ring (beal_lm_pm ((L:W->beal_lm) w)))
               (beal_cone_pm_scl (beal_lm_pm (L w))
                                 ((pen:W->num->real) w (k ixunit)))
               (ring_pow (beal_cone_pm_ring (beal_lm_pm (L w)))
                         ((y:idx->B) x) (k ixunit))`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_LEG_SERIES THEN ASM_SIMP_TAC[];
    ASM_SMT_TAC[BEAL_CONE_LEG_GEN_SERIES; BEAL_CONE_LEG_GEN_MEM;
      IN_UNIV];
    ASM_SIMP_TAC[RING_PRODUCT_SING; BEAL_DEG_PENALTY_VAL_AT; RING_POW]]);;

(* The uniform-composition mean at the one input is the expectation over the *)
(* weak compositions                                                         *)
let BEAL_DEG_PENALTY_MEAN = prove
 (`!(d:idx->num) (n:num) (pen:num->real).
        beal_deg_mean {ixunit} d n (\k. --(pen (k ixunit))) =
        --(beal_wc_expect n (d ixunit) (\v. pen (beal_wc_val n v 0)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_deg_mean; beal_deg_keys; beal_deg_parts;
              beal_wc_expect] THEN
  MP_TAC(ISPECL [`\i:idx. beal_wc n (d i)`;
                 `\v:idx. --((pen:num->real) (beal_wc_val n v 0))`]
    BEAL_DEG_PENALTY_SUM_UNIT) THEN
  ASM_SMT_TAC[BEAL_DEG_PENALTY_CARD_UNIT; BEAL_WC_FINITE; SUM_NEG; real_div]);;

(* The model inequality: BEAL_DEG_TRIAL_GAIN at the trial of one input and   *)
(* one line, with the penalized series of the model input as legs, the gains *)
(* -pen and the bound -G; the costs of the trial are written out             *)
let BEAL_DEG_PENALTY_GAIN = prove
 (`!p (u:(W)net) (L:W->beal_lm) b S d h s pen (G:real#real->real).
        lib_ultrafilter u /\ (!w. beal_lm_local_model p (L w)) /\
        beal_deg_rate p u L b /\ d < h /\ &0 < s /\
        (!e. &0 < e
             ==> ?dl. &0 < dl /\
                      !x y. abs x < dl /\
                            abs(y - (h - d) * beal_cone_sector_mass S / s) < dl
                            ==> abs(G (x,y) -
                                    G (&0,
                                       (h - d) * beal_cone_sector_mass S / s))
                                < e) /\
        eventually
          (\w. pen w 0 = &0 /\
               (!(m:num) (n:num). m <= n ==> pen w m <= pen w n) /\
               (!(n:num) (k:num).
                      ~(n = 0)
                      ==> beal_wc_expect n k
                            (\v. pen w (beal_wc_val n v 0)) <=
                          G (&1 / b w,&k / &n / b w))) u
        ==> beal_asym_le (beal_deg_flat u)
              (\z:W#(B)beal_lm_iota.
                 --(G (&0,(h - d) * beal_cone_sector_mass S / s)))
              (\z. beal_cone_body_cost (beal_lm_pm (L (FST z)))
                     (ixpi {ixunit}
                        (\k:idx. ring_carrier (beal_lm_r (L (FST z)) (SND z))))
                     (beal_cone_body_add (beal_lm_pm (L (FST z)))
                        (ixpi {ixunit}
                           (\k:idx. ring_carrier
                                      (beal_lm_r (L (FST z)) (SND z))))
                        (beal_cone_body_tap (beal_lm_pm (L (FST z)))
                           (ixpi {ixunit}
                              (\k:idx. ring_carrier
                                         (beal_lm_r (L (FST z)) (SND z))))
                           (beal_cone_up d) (\x:idx. x))
                        (beal_cone_leg_at_site (beal_lm_pm (L (FST z)))
                           (ixpi {ixunit}
                              (\k:idx. ring_carrier
                                         (beal_lm_r (L (FST z)) (SND z))))
                           (beal_cone_leg_series (beal_lm_pm (L (FST z)))
                              (ixpi {ixunit}
                                 (\k:idx. ring_carrier
                                            (beal_lm_r (L (FST z)) (SND z))))
                              (beal_deg_penalty_model (L (FST z))
                                 (s / b (FST z)) (SND z))
                              (pen (FST z)))
                           (beal_cone_up h)))
                     (beal_cone_env_atom S
                        (ixpi {ixunit}
                           (\k:idx. ring_carrier
                                      (beal_lm_r (L (FST z)) (SND z))))) -
                   beal_cone_body_cost (beal_lm_pm (L (FST z)))
                     (ixpi {ixunit}
                        (\k:idx. ring_carrier (beal_lm_r (L (FST z)) (SND z))))
                     (beal_cone_body_add (beal_lm_pm (L (FST z)))
                        (ixpi {ixunit}
                           (\k:idx. ring_carrier
                                      (beal_lm_r (L (FST z)) (SND z))))
                        (beal_cone_body_tap (beal_lm_pm (L (FST z)))
                           (ixpi {ixunit}
                              (\k:idx. ring_carrier
                                         (beal_lm_r (L (FST z)) (SND z))))
                           (beal_cone_up d) (\x:idx. x))
                        (beal_cone_leg_at_site (beal_lm_pm (L (FST z)))
                           (ixpi {ixunit}
                              (\k:idx. ring_carrier
                                         (beal_lm_r (L (FST z)) (SND z))))
                           (beal_cone_leg_power (beal_lm_pm (L (FST z)))
                              (ixpi {ixunit}
                                 (\k:idx. ring_carrier
                                            (beal_lm_r (L (FST z)) (SND z))))
                              (beal_deg_penalty_model (L (FST z))
                                 (s / b (FST z)) (SND z)))
                           (beal_cone_up h)))
                     (beal_cone_env_atom S
                        (ixpi {ixunit}
                           (\k:idx. ring_carrier
                                      (beal_lm_r (L (FST z)) (SND z))))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_DEG_RATE_POS) THEN
  (* the trial and its legs; the index type of the one line is the type 1 *)
  MP_TAC(ISPECL
   [`p:num`; `u:(W)net`; `L:W->beal_lm`; `b:W->real`; `S:beal_sector`;
    `d:real`; `h:real`; `s:real`; `one`] BEAL_DEG_PENALTY_TRIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `L:W->beal_lm`; `b:W->real`; `{one}`; `s:real`;
    `pen:W->num->real`] BEAL_DEG_PENALTY_LEGS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `{ixunit}`; `{one}`;
    `(u:(W)net),(L:W->beal_lm),(b:W->real),(\i:idx. (S:beal_sector)),
     beal_cone_up d,(\j:1. beal_cone_up h),(\(i:idx) (j:1). (s:real)),
     (\(i:idx) (j:1). (h - d) * beal_cone_sector_mass S / s)`;
    `\(z:W#(B)beal_lm_iota) (j:1).
        beal_cone_leg_series (beal_lm_pm ((L:W->beal_lm) (FST z)))
          (ixpi {ixunit}
             (\k:idx. ring_carrier (beal_lm_r (L (FST z)) (SND z))))
          (beal_deg_penalty_model (L (FST z)) (s / b (FST z)) (SND z))
          ((pen:W->num->real) (FST z))`;
    `\(w:W) (j:1) (k:idx->num). --((pen:W->num->real) w (k ixunit))`;
    `\(j:1) (q:real#(idx->real)).
        --((G:real#real->real) (FST q,SND q ixunit))`]
   BEAL_DEG_TRIAL_GAIN) THEN
  ASM_REWRITE_TAC[FINITE_SING; BEAL_DEG_TRIAL_MK] THEN
  MATCH_MP_TAC(TAUT `(c1 ==> c2) /\ a ==> (a ==> c1) ==> c2`) THEN
  CONJ_TAC THENL
   [(* the costs of the trial are the costs on the atom *)
    REWRITE_TAC[SUM_SING] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    ABS_TAC THEN
    REWRITE_TAC[beal_deg_trial_cost; beal_deg_trial_raw;
                BEAL_DEG_TRIAL_MK] THEN
    BINOP_TAC THENL
     [MATCH_MP_TAC BEAL_DEG_PENALTY_MULTI_COST THEN EXISTS_TAC `p:num` THEN
      ASM_SMT_TAC[beal_deg_legs; IN_SING];
      MP_TAC(ISPECL
       [`p:num`; `L:W->beal_lm`; `one`; `S:beal_sector`; `beal_cone_up d`;
        `beal_cone_up h`;
        `beal_deg_plain (L:W->beal_lm) b {ixunit} (\(i:idx) (j:1). (s:real)):
         W#(B)beal_lm_iota->1->(idx->B)->bool`;
        `z:W#(B)beal_lm_iota`] BEAL_DEG_PENALTY_MULTI_COST) THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP BEAL_DEG_PENALTY_PLAIN th]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC BEAL_CONE_LEG_POWER THEN
      MP_TAC(ISPECL
       [`p:num`; `(L:W->beal_lm) (FST(z:W#(B)beal_lm_iota))`;
        `SND(z:W#(B)beal_lm_iota)`; `{ixunit}`] BEAL_DEG_INPUTS_FINITE) THEN
      ASM_SMT_TAC[FINITE_SING; BEAL_LM_PM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually
      (\w:W. &0 < b w /\ pen w 0 = &0 /\
             (!(m:num) (n:num). m <= n ==> pen w m <= pen w n) /\
             (!(n:num) (k:num).
                    ~(n = 0)
                    ==> beal_wc_expect n k
                          (\v. pen w (beal_wc_val n v 0)) <=
                        (G:real#real->real) (&1 / b w,&k / &n / b w))) u`
  (LABEL_TAC "ev") THENL
   [ASM_SIMP_TAC[EVENTUALLY_AND];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* the continuity of the bound *)
    ASM_SMT_TAC[IN_SING];
    (* the bonus *)
    MATCH_MP_TAC BEAL_DEG_PENALTY_BONUS THEN EXISTS_TAC `p:num` THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; REAL_LE_DIV];
    ALL_TAC] THEN
  (* the net penalty is monotone and the bound is below the mean *)
  REMOVE_THEN "ev" MP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `w:W` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `j:1` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[beal_deg_trial_scores; BEAL_DEG_TRIAL_MK; beal_deg_net;
    SUM_SING; BEAL_DEG_PENALTY_MEAN; IN_SING; FORALL_UNWIND_THM2;
    REAL_LE_NEG2] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `a <= a' /\ p <= p' ==> a - --p <= a' - --p'`) THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_DIV]);;

(* ------------------------------------------------------------------------- *)
(* The law.                                                                  *)
(* ------------------------------------------------------------------------- *)

(* The pricing-penalty inequality. Applies to an arbitrary context under the *)
(* typedness and strict valuation hypotheses on the power argument Z. The    *)
(* conclusion charges the weak composition loss bound G (continuous at the   *)
(* required point only) and charges for the floor tap by including that tap  *)
(* on the right.                                                             *)
let BEAL_DEG_PENALTY_THEORY_BOUND = prove
 (`!p (u:(W)net) (L:W->beal_lm) b (X:W->idx->bool) A c S (Z:W->idx->B)
    d h s pen (G:real#real->real).
        lib_ultrafilter u /\ (!w. beal_lm_local_model p (L w)) /\
        beal_deg_rate p u L b /\
        (!w. FINITE (X w) /\ ~(X w = {})) /\
        (!w. beal_cone_env_carrier (A w) = X w) /\
        (!w. beal_cone_body (beal_lm_pm (L w)) (X w) (c w)) /\
        (!w x. x IN X w
               ==> Z w x IN
                   ring_carrier (beal_cone_pm_ring (beal_lm_pm (L w)))) /\
        d < h /\ &0 < s /\
        (!e. &0 < e
             ==> ?dl. &0 < dl /\
                      !x y. abs x < dl /\
                            abs(y - (h - d) * beal_cone_sector_mass S / s) < dl
                            ==> abs(G (x,y) -
                                    G (&0,
                                       (h - d) * beal_cone_sector_mass S / s))
                                < e) /\
        eventually
          (\w. beal_cone_body_sep (beal_lm_pm (L w)) (X w) (c w) /\
               beal_cone_env_typed (A w) S (Z w) /\
               (!x. x IN X w
                    ==> beal_cone_pm_av (beal_lm_pm (L w)) (Z w x) <
                        exp(--(s / b w))) /\
               pen w 0 = &0 /\
               (!m n. m <= n ==> pen w m <= pen w n) /\
               (!n k. ~(n = 0)
                      ==> beal_wc_expect n k
                            (\v. pen w (beal_wc_val n v 0)) <=
                          G (&1 / b w,&k / &n / b w))) u
        ==> beal_asym_le u
              (\w. beal_cone_body_cost (beal_lm_pm (L w)) (X w)
                     (beal_cone_body_add (beal_lm_pm (L w)) (X w) (c w)
                        (beal_cone_leg_at_site (beal_lm_pm (L w)) (X w)
                           (beal_cone_leg_series (beal_lm_pm (L w)) (X w)
                                                 (Z w) (\n. &0))
                           (beal_cone_up h)))
                     (A w))
              (\w. beal_cone_body_cost (beal_lm_pm (L w)) (X w)
                     (beal_cone_body_add (beal_lm_pm (L w)) (X w)
                        (beal_cone_body_add (beal_lm_pm (L w)) (X w) (c w)
                           (beal_cone_leg_at_site (beal_lm_pm (L w)) (X w)
                              (beal_cone_leg_series (beal_lm_pm (L w)) (X w)
                                                    (Z w) (pen w))
                              (beal_cone_up h)))
                        (beal_cone_body_tap (beal_lm_pm (L w)) (X w)
                                            (beal_cone_up d) (Z w)))
                     (A w) +
                   G (&0,(h - d) * beal_cone_sector_mass S / s))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(LABEL_TAC "pos" o MATCH_MP BEAL_DEG_RATE_POS) THEN
  (* the model inequality along the flattened ultrafilter *)
  MP_TAC(SPEC_ALL BEAL_DEG_PENALTY_GAIN) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_MONO];
    ALL_TAC] THEN
  (* the conclusion, with the error wire of BEAL_DEG_PENALTY_TRANSFER *)
  DISCH_THEN(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
   (ONCE_REWRITE_RULE[TAUT `p /\ q /\ r <=> q /\ p /\ r`]
     BEAL_DEG_PENALTY_CONCLUDE))) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  EXISTS_TAC
   `\w:W. beal_bose_cost (dist(beal_cone_up d,beal_cone_up h)) (b w)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_LM_BOSE_IMPL_LE_LIMIT_POT_COMP THEN
    REWRITE_TAC[BEAL_BOSE_COST_TENDSTO_AT_TOP] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [beal_deg_rate]);
    ALL_TAC] THEN
  (* the actual inequality at almost all stages: BEAL_DEG_PENALTY_PERM and  *)
  (* BEAL_DEG_PENALTY_TRANSFER from the model input to the target Z w       *)
  REMOVE_THEN "pos" MP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    fst(strip_comb(concl th)) = `eventually:(W->bool)->(W)net->bool`)) THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `w:W` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= s / (b:W->real) w` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `(L:W->beal_lm) w`; `s / (b:W->real) w`; `(b:W->real) w`;
    `(X:W->idx->bool) w`; `(Z:W->idx->B) w`] BEAL_DEG_PENALTY_PERM) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:(B)beal_lm_iota` THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:B->idx->idx` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC BEAL_DEG_PENALTY_TRANSFER THEN
  EXISTS_TAC `sg:B->idx->idx` THEN
  ASM_SIMP_TAC[BEAL_DEG_INPUTS_FINITE; FINITE_SING] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_PM];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[BEAL_CONE_PM_MEM_INT] THEN
    TRANS_TAC REAL_LE_TRANS `exp(--(s / (b:W->real) w))` THEN
    ASM_SMT_TAC[REAL_EXP_0; REAL_EXP_MONO_LE];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_DEG_PENALTY_MODEL_INT]]);;

type_invention_error := false;;
