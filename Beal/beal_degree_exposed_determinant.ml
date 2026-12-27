(* ========================================================================= *)
(* The multi-input price of the plain legs is the sum of the single-input    *)
(* prices (BEAL_DEG_COST_PLAIN); a trial (a family of local models with a    *)
(* rate, positive scores s and exposures a of the single inputs), its        *)
(* samples (model, stage, rear size) with the ultrafilter                    *)
(* beal_deg_trial_full, reports of good blocks (beal_deg_trial_valid,        *)
(* BEAL_DEG_TRIAL_VALID), the limit of the block degrees per copy and zoom,  *)
(* which is the exposure (BEAL_DEG_TRIAL_VALID_SCALE, by the perturbation    *)
(* inequality and the lemma BEAL_DEG_EXPOSE), the vanishing of the losses    *)
(* and of the error budget (BEAL_DEG_TRIAL_VALID_LOSS, BEAL_DEG_TRIAL_WIRE), *)
(* and the exposed-score determinant estimate BEAL_DEG_TRIAL_GAIN: the fresh *)
(* cost gain of passing from the plain legs to legs M with monomial bonuses  *)
(* g is at least the sum over the lines of G j at the exposures, when G j is *)
(* continuous there and bounds the uniform-composition expectations of g     *)
(* from below. The Segre bound (Beal/beal_degree_segre.ml) and the penalty   *)
(* bound (Beal/beal_degree_penalty.ml) are proved from BEAL_DEG_TRIAL_GAIN.  *)
(*                                                                           *)
(*   tt:beal_trial                  a trial: the tuple (u,L,b,S,d,h,s,a)     *)
(*   beal_deg_trial p I' J tt       the validity of a trial                  *)
(*   beal_deg_trial_u tt, _l tt, _b tt   the outer ultrafilter, the local    *)
(*                                  models, the zoom                         *)
(*   beal_deg_trial_sec tt          the sectors of the inputs                *)
(*   beal_deg_trial_d tt, _h tt, _a tt   the floor site, the sites of the    *)
(*                                  lines, the exposures                     *)
(*   beal_deg_trial_s tt            the scores                               *)
(*   beal_deg_trial_rear : (real)net   the rear: an ultrafilter finer than   *)
(*                                  at_posinfinity                           *)
(*   beal_deg_trial_full tt         the ultrafilter on the samples           *)
(*   beal_deg_trial_zoom tt z       the zoom at the sample z                 *)
(*   beal_deg_trial_scores tt w     the scores divided by the zoom           *)
(*   beal_deg_trial_scene I' tt z   the scene at the sample z                *)
(*   beal_deg_trial_raw I' tt       the plain legs of the trial              *)
(*   beal_deg_trial_cost I' J tt M  the multi-input price of the legs M      *)
(*   beal_deg_trial_diff I' J tt M z   the difference of the ordinary prices *)
(*                                  of the scene bodies of M and of the      *)
(*                                  plain legs                               *)
(*   r:(U)beal_report               a report: a pair (n,D) with n nonzero    *)
(*   beal_deg_trial_report_n r, _report_d r   its components                 *)
(*   beal_deg_trial_report_mk n D   the report (n,D) (n <> 0)                *)
(*   beal_deg_trial_valid I' J tt r   the reports r z are of good blocks,    *)
(*                                  eventually along beal_deg_trial_full tt  *)
(*   beal_deg_trial_report_frac r b j i   D j i / n / b                      *)
(*   beal_deg_trial_cut tt z        1 / zoom^2                               *)
(*   beal_deg_trial_logp p tt z     the logarithm of the absolute value of p *)
(*   beal_deg_trial_loss p I' tt r j z   the loss of the report at line j    *)
(*                                                                           *)
(* Encoding (that of Beal/beal_degree_degree_bound.ml: W, B, J:U->bool,      *)
(* I':idx->bool, representatives; of Beal/beal_degree_rear.ml).              *)
(* - The variable of a trial is tt (T is a HOL constant).                    *)
(* - A trial is the tuple tt = (u,L,b,S,d,h,s,a) : beal_trial with accessors *)
(*   and the validity predicate beal_deg_trial p I' J tt: the typing of u    *)
(*   and L (lib_ultrafilter, local models at every index), the rate          *)
(*   condition, the positivity of the scores (for i IN I', j IN J) and the   *)
(*   exposure (for i IN I'); BEAL_DEG_TRIAL_FIELDS gives the conjuncts and   *)
(*   BEAL_DEG_TRIAL_MK the components of an explicit tuple. The sectors are  *)
(*   beal_deg_trial_sec, the scores beal_deg_trial_s.                        *)
(* - beal_deg_trial_rear is an ultrafilter on the reals finer than           *)
(*   at_posinfinity, chosen by @ (as beal_lm_u; BEAL_DEG_TRIAL_REAR_EXISTS   *)
(*   from LIB_ULTRAFILTER_EXISTS, BEAL_DEG_TRIAL_REAR); beal_deg_trial_full  *)
(*   tt is the tensor beal_asym_tensor (beal_deg_flat u) beal_deg_trial_rear *)
(*   on the samples, an ultrafilter (BEAL_DEG_TRIAL_FULL_ULTRAFILTER). A     *)
(*   sample is z:(W#(B)beal_lm_iota)#real (no abbreviation), with the        *)
(*   components FST(FST z), SND(FST z), SND z.                               *)
(* - Limits: lib_tendsto f l l' between nets; (f ---> c) l for a real limit; *)
(*   lib_tendsto f l at_posinfinity for a limit at infinity (the form of the *)
(*   first conjunct of beal_deg_rate).                                       *)
(* - beal_deg_trial_cost and BEAL_DEG_COST_PLAIN are about representatives   *)
(*   of asymptotic quantities for beal_deg_flat u: equations are             *)
(*   beal_asym_eq (beal_deg_flat u), inequalities beal_asym_le; a constant c *)
(*   is \z. c; a quantity that depends on the outer index alone is           *)
(*   beal_asym_outer x on the samples.                                       *)
(* - A report is an element of the NEW TYPE (U)beal_report of the pairs      *)
(*   (n,D) with n <> 0, D:U->idx->num not normalized (reports are never      *)
(*   compared): BEAL_DEG_TRIAL_REPORT_EXISTS is the existence theorem of the *)
(*   type, BEAL_DEG_TRIAL_REPORT_NZ says n <> 0, BEAL_DEG_TRIAL_REPORT_MK    *)
(*   gives the components of beal_deg_trial_report_mk n D.                   *)
(* - BEAL_DEG_EXPOSE: u is any net u:(X)net (it may be trivial); the         *)
(*   derivative is (f has_real_derivative --a) (atreal (&0)); for all t near *)
(*   0 is ?e. &0 < e /\ !t. abs t < e ==> .. (the full neighbourhood, as in  *)
(*   beal_deg_exposed).                                                      *)
(* - BEAL_DEG_TRIAL_GAIN: G is G:U->real#(idx->real)->real; the continuity   *)
(*   of G j at 0 and the exposures is written out for the maximum metric     *)
(*   over I' (as in BEAL_DEG_PENALTY_THEORY_BOUND): for every e > 0 there is *)
(*   dl > 0 with abs(G j (x,y) - G j (&0,(\i. a i j))) < e whenever          *)
(*   abs x < dl and abs(y i - a i j) < dl for i IN I' (y:idx->real is not    *)
(*   constrained outside I': for a G that reads y on I' only this is         *)
(*   continuity on the functions on I'); the bound of the expectations is    *)
(*   for all d:idx->num and all n with ~(n = 0); the monotonicity of         *)
(*   beal_deg_net is for the order of the values on I'                       *)
(*   (Beal/beal_degree_gain.ml); g:W->U->(idx->num)->real as in              *)
(*   beal_deg_bonus.                                                         *)
(* - The logarithm in beal_deg_trial_logp is lib_rlog (a definition at all   *)
(*   samples; the argument is positive on a local model: BEAL_LM_AV_P_POS,   *)
(*   LIB_RLOG_POS); the square root in beal_deg_trial_loss and               *)
(*   BEAL_DEG_TRIAL_SQUEEZE is sqrt: its values at a negative zoom do not    *)
(*   matter, since every statement is a limit along beal_deg_trial_full tt,  *)
(*   where the zoom is eventually positive (BEAL_DEG_TRIAL_POS).             *)
(* - beal_deg_trial_scene, _raw, _cost, _diff, _valid, _loss take the index  *)
(*   sets I', J (before the trial); beal_deg_trial_logp and _loss take p.    *)
(* - BEAL_DEG_TRIAL_TENDSTO_FLAT and _TENDSTO_OUTER are proved for every     *)
(*   tuple (no validity hypothesis); the other statements on a trial have    *)
(*   the hypothesis beal_deg_trial p I' J tt.                                *)
(* Inputs: Beal/beal_degree_rear.ml (beal_deg_rear_scene,                    *)
(* BEAL_DEG_REAR_COST_RAW, _REAR_TENDSTO, _REAR_GOOD_GAIN and the links      *)
(* BEAL_DEG_REAR_COST_MULTI, _REAR_ONE_BODY_COST, _REAR_RAW_PLAIN to         *)
(* beal_deg_multi_cost, beal_deg_one_cost, beal_deg_plain; through it        *)
(* Beal/beal_degree_degree_bound.ml,                                         *)
(* Beal/beal_degree_ordinary_determinant.ml: beal_deg_mean,                  *)
(* beal_deg_scene_loss; Beal/beal_degree_gain.ml: beal_deg_net,              *)
(* beal_deg_scene_budget; Beal/beal_degree_block.ml: beal_deg_scene_good,    *)
(* BEAL_DEG_SCENE_GOOD, _SCENE_GOOD_PERTURB),                                *)
(* Beal/beal_asymptotic_iteration.ml (beal_asym_tensor, beal_asym_outer),    *)
(* Beal/beal_cone.ml (the cost laws).                                        *)
(* Used in Beal/beal_degree_segre.ml (the Segre bound: BEAL_DEG_TRIAL_GAIN   *)
(* at the tuple (u,L,b,S,d,h,(\i. s),(\i. a)), I' = ixprod (ixnums 2)        *)
(* (ixnums K) and g = \w j k. e j / b w * &(beal_deg_segre_count K k)) and   *)
(* in Beal/beal_degree_penalty.ml (the penalty bound: BEAL_DEG_TRIAL_GAIN at *)
(* a trial of one input and one line).                                       *)
(* Proofs. BEAL_DEG_COST_PLAIN: from BEAL_DEG_REAR_COST_RAW and the three    *)
(* links. BEAL_DEG_TRIAL_DIFF_OUTER: from BEAL_DEG_REAR_TENDSTO, along the   *)
(* rear. BEAL_DEG_TRIAL_VALID: from BEAL_DEG_SCENE_GOOD with                 *)
(* BEAL_DEG_REAR_SCENE and the new type of reports. BEAL_DEG_TRIAL_WIRE:     *)
(* BEAL_BOSE_COST_TENDSTO_AT_TOP along BEAL_DEG_TRIAL_LARGE.                 *)
(* BEAL_DEG_EXPOSE: the two one-sided difference quotients at t and -t for   *)
(* one small t > 0 (HAS_REAL_DERIVATIVE_ATREAL, REALLIM_ATREAL).             *)
(* BEAL_DEG_TRIAL_VALID_SCALE: BEAL_DEG_EXPOSE at the function f of the      *)
(* exposure of the input i at the line j; the costs of the plain legs at the *)
(* scores perturbed in the entry (i,j) differ by f t                         *)
(* (BEAL_DEG_TRIAL_COST_PERTURB, the instance at a trial of                  *)
(* BEAL_DEG_COST_PLAIN_PERTURB: BEAL_DEG_COST_PLAIN twice),                  *)
(* BEAL_DEG_TRIAL_DIFF_OUTER turns this into the limit of                    *)
(* beal_deg_trial_diff along beal_deg_trial_full tt, and the perturbation    *)
(* inequality BEAL_DEG_SCENE_GOOD_PERTURB at the scores divided by the zoom  *)
(* gives the inequality (BEAL_DEG_TRIAL_SUM_PERTURB).                        *)
(* BEAL_DEG_TRIAL_SQUEEZE: the second conjunct of beal_deg_rate.             *)
(* BEAL_DEG_TRIAL_VALID_LOSS: an identity by REAL_FIELD where the zoom is    *)
(* positive. BEAL_DEG_TRIAL_EVENTUALLY_OK: BEAL_CONE_PM_ONTO,                *)
(* BEAL_LM_MEM_O_OF_LT, BEAL_LM_EVENTUALLY_MEM_S, BEAL_LM_TENDSTO_THRESHOLD. *)
(* BEAL_DEG_TRIAL_GAIN: the limit of G j at 1 / zoom and the fractions by    *)
(* the e, dl continuity and BEAL_DEG_TRIAL_VALID_SCALE on the finite I'      *)
(* (BEAL_DEG_TRIAL_EVENTUALLY_FINITE), BEAL_DEG_TRIAL_VALID_LOSS,            *)
(* BEAL_DEG_TRIAL_WIRE; the pointwise inequality is BEAL_DEG_REAR_GOOD_GAIN  *)
(* with the hypotheses from BEAL_DEG_TRIAL_VALID, _TRIAL_POS,                *)
(* _TRIAL_EVENTUALLY_OK, the bonus along BEAL_DEG_TRIAL_TENDSTO_FLAT and the *)
(* last hypothesis along BEAL_DEG_TRIAL_TENDSTO_OUTER; then                  *)
(* BEAL_ASYM_OUTER_LE and BEAL_DEG_TRIAL_DIFF_OUTER. Further lemmas:         *)
(* BEAL_DEG_TRIAL_DIV_ZOOM, BEAL_DEG_TRIAL_SUM_SINGLE; the zoom of a rate is *)
(* eventually positive by BEAL_DEG_RATE_POS of                               *)
(* Beal/beal_degree_degree_bound.ml.                                         *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_degree_rear.ml";;
needs "Beal/beal_asymptotic_iteration.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The multi-input price of the plain legs; the exposure lemma.              *)
(* ------------------------------------------------------------------------- *)

let BEAL_DEG_COST_PLAIN = prove
 (`!p (u:(W)net) (L:W->beal_lm) b (J:U->bool) (I':idx->bool) S d h s.
        lib_ultrafilter u /\ (!w. beal_lm_local_model p (L w)) /\
        beal_deg_rate p u L b /\ FINITE J /\ FINITE I' /\
        (!i j. i IN I' /\ j IN J ==> &0 <= s i j)
        ==> beal_asym_eq (beal_deg_flat u)
              (beal_deg_multi_cost L J I' S d h (beal_deg_plain L b I' s))
              (\z:W#(B)beal_lm_iota.
                 sum I' (\i. beal_deg_one_cost L b J (S i) d h (s i) z))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_ASYM_MK_CONGR THEN
  REWRITE_TAC[BEAL_DEG_EVENTUALLY_FLAT] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_DEG_RATE_POS) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `w:W` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `k:(B)beal_lm_iota` THEN
  REWRITE_TAC[BEAL_DEG_REAR_COST_MULTI; BEAL_DEG_REAR_ONE_BODY_COST] THEN
  MP_TAC(ISPECL
   [`L:W->beal_lm`; `b:W->real`; `I':idx->bool`; `S:idx->beal_sector`;
    `d:real^2`; `h:U->real^2`; `&0`; `s:idx->U->real`;
    `(w:W),(k:(B)beal_lm_iota)`] BEAL_DEG_REAR_RAW_PLAIN) THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[BEAL_DEG_REAR_COST_RAW; REAL_LE_DIV; REAL_LT_IMP_LE]);;

let BEAL_DEG_EXPOSE = prove
 (`!(u:(X)net) A a f.
        (f has_real_derivative --a) (atreal (&0)) /\ f (&0) = &0 /\
        (?e. &0 < e /\
             !t. abs t < e
                 ==> ?r. (r ---> f t) u /\
                         eventually (\x. --(A x) * t <= r x) u)
        ==> (A ---> a) u`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[HAS_REAL_DERIVATIVE_ATREAL; REALLIM_ATREAL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `e0:real` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[REAL_SUB_RZERO; REAL_ARITH `x - --a:real = x + a`] THEN
  DISCH_TAC THEN REWRITE_TAC[tendsto_real] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2` o check (fun th ->
    is_forall(concl th) && free_in `a:real` (concl th))) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `t = min d e0 / &2` THEN
  SUBGOAL_THEN `&0 < t /\ t < d /\ t < e0` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM((fun th ->
    MP_TAC(SPEC `t:real` th) THEN MP_TAC(SPEC `--t:real` th)) o check (fun th ->
      is_forall(concl th) && free_in `u:(X)net` (concl th))) THEN
  ASM_SIMP_TAC[REAL_ABS_NEG; REAL_ARITH `&0 < t /\ t < e0 ==> abs t < e0`] THEN
  DISCH_THEN(X_CHOOSE_THEN `r2:X->real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:X->real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM((fun th ->
    MP_TAC(SPEC `t:real` th) THEN MP_TAC(SPEC `--t:real` th)) o check (fun th ->
      is_forall(concl th) && free_in `d:real` (concl th))) THEN
  ASM_SIMP_TAC[REAL_ABS_NEG;
               REAL_ARITH `&0 < t /\ t < d ==> &0 < abs t /\ abs t < d`] THEN
  SUBGOAL_THEN
   `(f:real->real) (--t) / --t + a = --(f (--t) - a * t) / t /\
    f t / t + a = (f t + a * t) / t`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ABS_NEG; REAL_ARITH `&0 < t ==> abs t = t`; REAL_LT_LDIV_EQ] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `eventually (\x:X. abs(r1 x - f t) < e / &2 * t) u /\
    eventually (\x:X. abs(r2 x - f (--t)) < e / &2 * t) u`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tendsto_real];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually
      (\x:X. (--(A x) * t <= r1 x /\ --(A x) * --t <= r2 x) /\
             abs(r1 x - f t) < e / &2 * t /\
             abs(r2 x - f (--t)) < e / &2 * t) u`
  MP_TAC THENL
   [ASM_REWRITE_TAC[EVENTUALLY_AND]; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `x:X` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs((A:X->real) x - a) * t < e * t` MP_TAC THENL
   [SUBGOAL_THEN `abs((A:X->real) x - a) * t = abs(A x * t - a * t)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM REAL_SUB_RDISTRIB; REAL_ABS_MUL; REAL_ARITH `&0 < t ==> abs t = t`];
      ASM_REAL_ARITH_TAC];
    ASM_SIMP_TAC[REAL_LT_RMUL_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Trials.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* The type of a trial: the outer ultrafilter, the local models, the zoom,   *)
(* the sectors of the inputs, the floor site, the sites of the lines, the    *)
(* scores and the exposures.                                                 *)
new_type_abbrev("beal_trial",
 `:(W)net#(W->beal_lm)#(W->real)#(idx->beal_sector)#real^2#(U->real^2)#
   (idx->U->real)#(idx->U->real)`);;

let beal_deg_trial_u = new_definition
 `beal_deg_trial_u (tt:beal_trial) = FST tt`;;

let beal_deg_trial_l = new_definition
 `beal_deg_trial_l (tt:beal_trial) = FST(SND tt)`;;

let beal_deg_trial_b = new_definition
 `beal_deg_trial_b (tt:beal_trial) = FST(SND(SND tt))`;;

(* The sectors of the inputs                                                 *)
let beal_deg_trial_sec = new_definition
 `beal_deg_trial_sec (tt:beal_trial) = FST(SND(SND(SND tt)))`;;

let beal_deg_trial_d = new_definition
 `beal_deg_trial_d (tt:beal_trial) = FST(SND(SND(SND(SND tt))))`;;

let beal_deg_trial_h = new_definition
 `beal_deg_trial_h (tt:beal_trial) = FST(SND(SND(SND(SND(SND tt)))))`;;

(* The scores                                                                *)
let beal_deg_trial_s = new_definition
 `beal_deg_trial_s (tt:beal_trial) = FST(SND(SND(SND(SND(SND(SND tt))))))`;;

let beal_deg_trial_a = new_definition
 `beal_deg_trial_a (tt:beal_trial) = SND(SND(SND(SND(SND(SND(SND tt))))))`;;

(* A trial: setup with positive scores and exposure information; the typing  *)
(* of u and L, the rate condition, the positive scores and the exposure      *)
let beal_deg_trial = new_definition
 `beal_deg_trial (p:num) (I':idx->bool) (J:U->bool) (tt:beal_trial) <=>
    lib_ultrafilter (beal_deg_trial_u tt) /\
    (!w. beal_lm_local_model p (beal_deg_trial_l tt w)) /\
    beal_deg_rate p (beal_deg_trial_u tt) (beal_deg_trial_l tt)
                  (beal_deg_trial_b tt) /\
    (!i j. i IN I' /\ j IN J ==> &0 < beal_deg_trial_s tt i j) /\
    (!i. i IN I'
         ==> beal_deg_exposed (beal_deg_trial_u tt) (beal_deg_trial_l tt)
               (beal_deg_trial_b tt) J (beal_deg_trial_sec tt i)
               (beal_deg_trial_d tt) (beal_deg_trial_h tt)
               (beal_deg_trial_s tt i) (beal_deg_trial_a tt i))`;;

(* The components of an explicit trial                                       *)
let BEAL_DEG_TRIAL_MK = prove
 (`!(u:(W)net) (L:W->beal_lm) b S d (h:U->real^2) s a.
        beal_deg_trial_u (u,L,b,S,d,h,s,a) = u /\
        beal_deg_trial_l (u,L,b,S,d,h,s,a) = L /\
        beal_deg_trial_b (u,L,b,S,d,h,s,a) = b /\
        beal_deg_trial_sec (u,L,b,S,d,h,s,a) = S /\
        beal_deg_trial_d (u,L,b,S,d,h,s,a) = d /\
        beal_deg_trial_h (u,L,b,S,d,h,s,a) = h /\
        beal_deg_trial_s (u,L,b,S,d,h,s,a) = s /\
        beal_deg_trial_a (u,L,b,S,d,h,s,a) = a`,
  REWRITE_TAC[beal_deg_trial_u; beal_deg_trial_l; beal_deg_trial_b;
              beal_deg_trial_sec; beal_deg_trial_d; beal_deg_trial_h;
              beal_deg_trial_s; beal_deg_trial_a]);;

(* The conjuncts of beal_deg_trial                                           *)
let BEAL_DEG_TRIAL_FIELDS = prove
 (`!p (I':idx->bool) (J:U->bool) (tt:beal_trial).
        beal_deg_trial p I' J tt
        ==> lib_ultrafilter (beal_deg_trial_u tt) /\
            (!w. beal_lm_local_model p (beal_deg_trial_l tt w)) /\
            beal_deg_rate p (beal_deg_trial_u tt) (beal_deg_trial_l tt)
                          (beal_deg_trial_b tt) /\
            (!i j. i IN I' /\ j IN J ==> &0 < beal_deg_trial_s tt i j) /\
            (!i. i IN I'
                 ==> beal_deg_exposed (beal_deg_trial_u tt) (beal_deg_trial_l tt)
                       (beal_deg_trial_b tt) J (beal_deg_trial_sec tt i)
                       (beal_deg_trial_d tt) (beal_deg_trial_h tt)
                       (beal_deg_trial_s tt i) (beal_deg_trial_a tt i))`,
  REWRITE_TAC[beal_deg_trial]);;

(* An ultrafilter on the reals finer than at_posinfinity exists (for the @   *)
(* below)                                                                    *)
let BEAL_DEG_TRIAL_REAR_EXISTS = prove
 (`?v:real net. lib_ultrafilter v /\ lib_tendsto (\x. x) v at_posinfinity`,
  ASM_SIMP_TAC[LIB_ULTRAFILTER_EXISTS; TRIVIAL_LIMIT_AT_POSINFINITY]);;

(* The rear: an ultrafilter finer than at_posinfinity, chosen by @           *)
let beal_deg_trial_rear = new_definition
 `beal_deg_trial_rear =
    @v:real net. lib_ultrafilter v /\ lib_tendsto (\x. x) v at_posinfinity`;;

(* The chosen rear is such an ultrafilter                                    *)
let BEAL_DEG_TRIAL_REAR = prove
 (`lib_ultrafilter beal_deg_trial_rear /\
   lib_tendsto (\x. x) beal_deg_trial_rear at_posinfinity`,
  ASM_SMT_TAC[beal_deg_trial_rear; BEAL_DEG_TRIAL_REAR_EXISTS]);;

let beal_deg_trial_full = new_definition
 `beal_deg_trial_full (tt:beal_trial) =
    beal_asym_tensor
      (beal_deg_flat (beal_deg_trial_u tt):(W#(B)beal_lm_iota)net)
      beal_deg_trial_rear`;;

(* beal_deg_trial_full tt is an ultrafilter                                  *)
let BEAL_DEG_TRIAL_FULL_ULTRAFILTER = prove
 (`!p (I':idx->bool) (J:U->bool) (tt:beal_trial).
        beal_deg_trial p I' J tt
        ==> lib_ultrafilter
              (beal_deg_trial_full tt:((W#(B)beal_lm_iota)#real)net)`,
  ASM_SMT_TAC[beal_deg_trial; beal_deg_trial_full; BEAL_ASYM_TENSOR_ULTRAFILTER;
    BEAL_DEG_FLAT_ULTRAFILTER; BEAL_DEG_TRIAL_REAR]);;

let BEAL_DEG_TRIAL_TENDSTO_FLAT = prove
 (`!tt:beal_trial.
        lib_tendsto FST
          (beal_deg_trial_full tt:((W#(B)beal_lm_iota)#real)net)
          (beal_deg_flat (beal_deg_trial_u tt))`,
  REWRITE_TAC[beal_deg_trial_full; BEAL_ASYM_TENDSTO_FST_TENSOR]);;

let BEAL_DEG_TRIAL_TENDSTO_OUTER = prove
 (`!tt:beal_trial.
        lib_tendsto (\z. FST(FST z))
          (beal_deg_trial_full tt:((W#(B)beal_lm_iota)#real)net)
          (beal_deg_trial_u tt)`,
  ASM_SMT_TAC[lib_tendsto; BEAL_DEG_TRIAL_TENDSTO_FLAT; BEAL_ASYM_TENDSTO_FST_TENSOR;
    beal_deg_flat]);;

let beal_deg_trial_zoom = new_definition
 `beal_deg_trial_zoom (tt:beal_trial) =
    \z:(W#(B)beal_lm_iota)#real. beal_deg_trial_b tt (FST(FST z))`;;

let BEAL_DEG_TRIAL_LARGE = prove
 (`!p (I':idx->bool) (J:U->bool) (tt:beal_trial).
        beal_deg_trial p I' J tt
        ==> lib_tendsto (beal_deg_trial_zoom tt)
              (beal_deg_trial_full tt:((W#(B)beal_lm_iota)#real)net)
              at_posinfinity`,
  REWRITE_TAC[beal_deg_trial; beal_deg_rate; beal_deg_trial_zoom] THEN
  ASM_SMT_TAC[lib_tendsto; BEAL_DEG_TRIAL_TENDSTO_OUTER]);;

let BEAL_DEG_TRIAL_POS = prove
 (`!p (I':idx->bool) (J:U->bool) (tt:beal_trial).
        beal_deg_trial p I' J tt
        ==> eventually (\z. &0 < beal_deg_trial_zoom tt z)
              (beal_deg_trial_full tt:((W#(B)beal_lm_iota)#real)net)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_DEG_TRIAL_LARGE) THEN
  REWRITE_TAC[lib_tendsto] THEN
  DISCH_THEN(MP_TAC o SPEC `\x:real. &0 < x`) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `&1` THEN
  REAL_ARITH_TAC);;

let beal_deg_trial_scores = new_definition
 `beal_deg_trial_scores (tt:beal_trial) (w:W) =
    \(i:idx) (j:U). beal_deg_trial_s tt i j / beal_deg_trial_b tt w`;;

let beal_deg_trial_scene = new_definition
 `beal_deg_trial_scene (I':idx->bool) (tt:beal_trial)
                       (z:(W#(B)beal_lm_iota)#real) =
    beal_deg_rear_scene (beal_deg_trial_l tt (FST(FST z))) (SND(FST z)) I'
      (beal_deg_trial_sec tt) (beal_deg_trial_d tt) (beal_deg_trial_h tt)
      (SND z)`;;

let beal_deg_trial_raw = new_definition
 `beal_deg_trial_raw (I':idx->bool) (tt:beal_trial) =
    (beal_deg_plain (beal_deg_trial_l tt) (beal_deg_trial_b tt) I'
                    (beal_deg_trial_s tt):
     W#(B)beal_lm_iota->U->(idx->B)->bool)`;;

(* The cost of the legs M (a representative, as beal_deg_multi_cost)         *)
let beal_deg_trial_cost = new_definition
 `beal_deg_trial_cost (I':idx->bool) (J:U->bool) (tt:beal_trial)
                      (M:W#(B)beal_lm_iota->U->(idx->B)->bool) =
    beal_deg_multi_cost (beal_deg_trial_l tt) J I' (beal_deg_trial_sec tt)
      (beal_deg_trial_d tt) (beal_deg_trial_h tt) M`;;

let beal_deg_trial_diff = new_definition
 `beal_deg_trial_diff (I':idx->bool) (J:U->bool) (tt:beal_trial)
                      (M:W#(B)beal_lm_iota->U->(idx->B)->bool) =
    \z:(W#(B)beal_lm_iota)#real.
      beal_cone_body_ord (beal_lm_pm (beal_deg_trial_l tt (FST(FST z))))
        (ixpi I' (\i. ring_carrier
                        (beal_lm_r (beal_deg_trial_l tt (FST(FST z)))
                                   (SND(FST z)))))
        (beal_deg_scene_body (beal_lm_pm (beal_deg_trial_l tt (FST(FST z))))
           (ixpi I' (\i. ring_carrier
                           (beal_lm_r (beal_deg_trial_l tt (FST(FST z)))
                                      (SND(FST z)))))
           J (beal_deg_trial_scene I' tt z) (M (FST z))) -
      beal_cone_body_ord (beal_lm_pm (beal_deg_trial_l tt (FST(FST z))))
        (ixpi I' (\i. ring_carrier
                        (beal_lm_r (beal_deg_trial_l tt (FST(FST z)))
                                   (SND(FST z)))))
        (beal_deg_scene_body (beal_lm_pm (beal_deg_trial_l tt (FST(FST z))))
           (ixpi I' (\i. ring_carrier
                           (beal_lm_r (beal_deg_trial_l tt (FST(FST z)))
                                      (SND(FST z)))))
           J (beal_deg_trial_scene I' tt z)
           (beal_deg_trial_raw I' tt (FST z)))`;;

let BEAL_DEG_TRIAL_DIFF_OUTER = prove
 (`!p (I':idx->bool) (J:U->bool) (tt:beal_trial) M.
        beal_deg_trial p I' J tt /\ FINITE I' /\ FINITE J /\
        beal_deg_legs (beal_deg_trial_l tt) J I' M
        ==> beal_asym_eq (beal_deg_trial_full tt)
              (beal_asym_outer
                 (\z:W#(B)beal_lm_iota.
                    beal_deg_trial_cost I' J tt M z -
                    beal_deg_trial_cost I' J tt (beal_deg_trial_raw I' tt) z))
              (beal_deg_trial_diff I' J tt M)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_DEG_TRIAL_FIELDS) THEN
  SUBGOAL_THEN
   `!z:W#(B)beal_lm_iota.
        ((\r. beal_deg_trial_diff (I':idx->bool) (J:U->bool) (tt:beal_trial)
                 M (z,r))
         ---> beal_deg_trial_cost I' J tt M z -
              beal_deg_trial_cost I' J tt (beal_deg_trial_raw I' tt) z)
        at_posinfinity`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[beal_deg_trial_diff; beal_deg_trial_cost;
                BEAL_DEG_REAR_COST_MULTI; beal_deg_trial_scene] THEN
    MP_TAC(ISPECL
     [`p:num`; `beal_deg_trial_l (tt:beal_trial) (FST(z:W#(B)beal_lm_iota))`;
      `SND(z:W#(B)beal_lm_iota)`; `J:U->bool`; `I':idx->bool`;
      `beal_deg_trial_sec (tt:beal_trial)`; `beal_deg_trial_d (tt:beal_trial)`;
      `beal_deg_trial_h (tt:beal_trial)`;
      `(M:W#(B)beal_lm_iota->U->(idx->B)->bool) z`] BEAL_DEG_REAR_TENDSTO) THEN
    MP_TAC(ISPECL
     [`p:num`; `beal_deg_trial_l (tt:beal_trial) (FST(z:W#(B)beal_lm_iota))`;
      `SND(z:W#(B)beal_lm_iota)`; `J:U->bool`; `I':idx->bool`;
      `beal_deg_trial_sec (tt:beal_trial)`; `beal_deg_trial_d (tt:beal_trial)`;
      `beal_deg_trial_h (tt:beal_trial)`;
      `beal_deg_trial_raw (I':idx->bool) (tt:beal_trial)
         (z:W#(B)beal_lm_iota):U->(idx->B)->bool`] BEAL_DEG_REAR_TENDSTO) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`p:num`; `beal_deg_trial_l (tt:beal_trial)`; `beal_deg_trial_b (tt:beal_trial)`;
      `J:U->bool`; `I':idx->bool`; `beal_deg_trial_s (tt:beal_trial)`]
     BEAL_DEG_PLAIN) THEN
    ASM_REWRITE_TAC[GSYM beal_deg_trial_raw] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[beal_deg_legs]) THEN
    REWRITE_TAC[beal_deg_legs] THEN DISCH_TAC THEN ASM_SIMP_TAC[IMP_IMP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP REALLIM_SUB o ONCE_REWRITE_RULE[CONJ_SYM]) THEN
    REWRITE_TAC[REAL_ARITH `(a - x) - (b - x):real = a - b`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. &0 < e
        ==> eventually
              (\q:(W#(B)beal_lm_iota)#real.
                 abs(beal_deg_trial_diff (I':idx->bool) (J:U->bool)
                       (tt:beal_trial) M q -
                     (beal_deg_trial_cost I' J tt M (FST q) -
                      beal_deg_trial_cost I' J tt (beal_deg_trial_raw I' tt)
                        (FST q))) < e)
              (beal_deg_trial_full tt)`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    REWRITE_TAC[beal_deg_trial_full; BEAL_ASYM_EVENTUALLY_TENSOR] THEN
    ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_DEG_TRIAL_REAR; lib_tendsto; tendsto_real];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_asym_eq; beal_asym_le; beal_asym_outer; EVENTUALLY_MONO]);;

(* ------------------------------------------------------------------------- *)
(* Reports of good blocks.                                                   *)
(* ------------------------------------------------------------------------- *)

(* The existence theorem of the type of reports                              *)
let BEAL_DEG_TRIAL_REPORT_EXISTS = prove
 (`?r:num#(U->idx->num). ~(FST r = 0)`,
  EXISTS_TAC `1,(\(j:U) (i:idx). 0)` THEN REWRITE_TAC[ARITH_EQ]);;

(* The type of reports: the pairs (n,D) with n nonzero                       *)
let BEAL_DEG_TRIAL_REPORT_TYBIJ = new_type_definition "beal_report"
  ("beal_deg_trial_report_abs","beal_deg_trial_report_rep")
  BEAL_DEG_TRIAL_REPORT_EXISTS;;

let beal_deg_trial_report_n = new_definition
 `beal_deg_trial_report_n (r:(U)beal_report) =
    FST(beal_deg_trial_report_rep r)`;;

let beal_deg_trial_report_d = new_definition
 `beal_deg_trial_report_d (r:(U)beal_report) =
    SND(beal_deg_trial_report_rep r)`;;

(* The report (n,D) (meaningful for n nonzero)                               *)
let beal_deg_trial_report_mk = new_definition
 `beal_deg_trial_report_mk (n:num) (D:U->idx->num) =
    beal_deg_trial_report_abs(n,D)`;;

let BEAL_DEG_TRIAL_REPORT_NZ = prove
 (`!r:(U)beal_report. ~(beal_deg_trial_report_n r = 0)`,
  ASM_SMT_TAC[beal_deg_trial_report_n; BEAL_DEG_TRIAL_REPORT_TYBIJ]);;

(* The components of an explicit report                                      *)
let BEAL_DEG_TRIAL_REPORT_MK = prove
 (`!(n:num) (D:U->idx->num).
        ~(n = 0)
        ==> beal_deg_trial_report_n (beal_deg_trial_report_mk n D) = n /\
            beal_deg_trial_report_d (beal_deg_trial_report_mk n D) = D`,
  ASM_SMT_TAC[beal_deg_trial_report_n; beal_deg_trial_report_d; beal_deg_trial_report_mk;
    BEAL_DEG_TRIAL_REPORT_TYBIJ]);;

let beal_deg_trial_valid = new_definition
 `beal_deg_trial_valid (I':idx->bool) (J:U->bool) (tt:beal_trial)
                       (r:(W#(B)beal_lm_iota)#real->(U)beal_report) <=>
    eventually
      (\z. beal_deg_scene_good
             (beal_lm_pm (beal_deg_trial_l tt (FST(FST z))))
             (ixpi I' (\i. ring_carrier
                             (beal_lm_r (beal_deg_trial_l tt (FST(FST z)))
                                        (SND(FST z)))))
             I' J (beal_deg_trial_scene I' tt z)
             (beal_deg_trial_scores tt (FST(FST z)))
             (&1 / beal_deg_trial_zoom tt z)
             (beal_deg_trial_report_n (r z))
             (beal_deg_trial_report_d (r z)))
      (beal_deg_trial_full tt)`;;

let BEAL_DEG_TRIAL_VALID = prove
 (`!p (I':idx->bool) (J:U->bool) (tt:beal_trial).
        beal_deg_trial p I' J tt /\ FINITE I' /\ FINITE J
        ==> ?r:(W#(B)beal_lm_iota)#real->(U)beal_report.
                beal_deg_trial_valid I' J tt r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_deg_trial_valid] THEN
  EXISTS_TAC
   `\z:(W#(B)beal_lm_iota)#real.
      @r:(U)beal_report.
        beal_deg_scene_good
          (beal_lm_pm (beal_deg_trial_l (tt:beal_trial) (FST(FST z))))
          (ixpi (I':idx->bool)
             (\i. ring_carrier
                    (beal_lm_r (beal_deg_trial_l tt (FST(FST z)))
                               (SND(FST z)))))
          I' (J:U->bool) (beal_deg_trial_scene I' tt z)
          (beal_deg_trial_scores tt (FST(FST z)))
          (&1 / beal_deg_trial_zoom tt z)
          (beal_deg_trial_report_n r) (beal_deg_trial_report_d r)` THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_DEG_TRIAL_POS) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `z:(W#(B)beal_lm_iota)#real` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  CONV_TAC SELECT_CONV THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_DEG_TRIAL_FIELDS) THEN
  MP_TAC(ISPECL
   [`beal_lm_pm (beal_deg_trial_l (tt:beal_trial)
                   (FST(FST(z:(W#(B)beal_lm_iota)#real))))`;
    `ixpi (I':idx->bool)
       (\i. ring_carrier
              (beal_lm_r (beal_deg_trial_l (tt:beal_trial)
                            (FST(FST(z:(W#(B)beal_lm_iota)#real))))
                         (SND(FST z))))`;
    `I':idx->bool`; `J:U->bool`;
    `beal_deg_trial_scene (I':idx->bool) (tt:beal_trial)
                          (z:(W#(B)beal_lm_iota)#real)`;
    `beal_deg_trial_scores (tt:beal_trial)
                           (FST(FST(z:(W#(B)beal_lm_iota)#real)))`;
    `&1 / beal_deg_trial_zoom (tt:beal_trial) (z:(W#(B)beal_lm_iota)#real)`]
   BEAL_DEG_SCENE_GOOD) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[beal_deg_trial_scene; BEAL_DEG_INPUTS_FINITE; BEAL_LM_PM; BEAL_DEG_REAR_SCENE;
      beal_deg_trial_scores; beal_deg_trial_zoom; REAL_LT_DIV];
    ASM_SMT_TAC[BEAL_DEG_TRIAL_REPORT_MK]]);;

let beal_deg_trial_report_frac = new_definition
 `beal_deg_trial_report_frac (r:(U)beal_report) (b:real) (j:U) (i:idx) =
    &(beal_deg_trial_report_d r j i) / &(beal_deg_trial_report_n r) / b`;;

(* Lemmas for BEAL_DEG_TRIAL_VALID_SCALE: c / zoom tends to 0 along *)
(* beal_deg_trial_full tt; a double sum with one nonzero term; the *)
(* difference of the costs of the plain legs at scores perturbed in one *)
(* entry is the difference of the single-input costs; the sum of the *)
(* perturbation inequality *)
let BEAL_DEG_TRIAL_DIV_ZOOM = prove
 (`!p (I':idx->bool) (J:U->bool) (tt:beal_trial) c.
        beal_deg_trial p I' J tt
        ==> ((\z:(W#(B)beal_lm_iota)#real. c / beal_deg_trial_zoom tt z)
             ---> &0) (beal_deg_trial_full tt)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tendsto_real; REAL_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_DEG_TRIAL_LARGE) THEN
  REWRITE_TAC[lib_tendsto] THEN
  DISCH_THEN(MP_TAC o SPEC `\x:real. abs(c / x) < e`) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN
  EXISTS_TAC `abs c / e + &1` THEN ASM_SMT_TAC[REAL_LE_DIV; REAL_ABS_DIV; REAL_LT_LDIV_EQ]);;

let BEAL_DEG_TRIAL_SUM_SINGLE = prove
 (`!(J:U->bool) (I':idx->bool) i j (ff:idx->U->real).
        i IN I' /\ j IN J
        ==> sum J (\j'. sum I' (\i'. if i' = i /\ j' = j then ff i' j'
                                     else &0)) = ff i j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!j':U. sum (I':idx->bool)
             (\i'. if i' = i /\ j' = j then (ff:idx->U->real) i' j' else &0) =
           if j' = j then ff i j else &0`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[SUM_0; SUM_DELTA];
    ASM_REWRITE_TAC[SUM_DELTA]]);;

(* The costs of the plain legs at scores perturbed in the entry (i,j) and at   *)
(* the scores differ by the difference of the single-input costs of the input  *)
(* i, asymptotically (BEAL_DEG_COST_PLAIN twice)                               *)
let BEAL_DEG_COST_PLAIN_PERTURB = prove
 (`!p (u:(W)net) (L:W->beal_lm) b (J:U->bool) (I':idx->bool) S d h s i j t c.
        lib_ultrafilter u /\ (!w. beal_lm_local_model p (L w)) /\
        beal_deg_rate p u L b /\ FINITE J /\ FINITE I' /\ i IN I' /\ j IN J /\
        (!i' j'. i' IN I' /\ j' IN J ==> &0 <= s i' j') /\
        (!i' j'. i' IN I' /\ j' IN J
                 ==> &0 <= s i' j' + (if i' = i /\ j' = j then t else &0)) /\
        beal_asym_eq (beal_deg_flat u)
          (\z:W#(B)beal_lm_iota.
             beal_deg_one_cost L b J (S i) d h
               (\j'. s i j' + (if j' = j then t else &0)) z -
             beal_deg_one_cost L b J (S i) d h (s i) z)
          (\z. c)
        ==> beal_asym_eq (beal_deg_flat u)
              (\z. beal_deg_multi_cost L J I' S d h
                     (beal_deg_plain L b I'
                        (\i' j'. s i' j' + (if i' = i /\ j' = j then t else &0))) z -
                   beal_deg_multi_cost L J I' S d h (beal_deg_plain L b I' s) z)
              (\z. c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_ASYM_EQ_CONST] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_DEG_COST_PLAIN) THEN
  MP_TAC(INST
   [`\(i':idx) (j':U). (s:idx->U->real) i' j' + (if i' = i /\ j' = j then t else &0)`,
    `s:idx->U->real`] (SPEC_ALL BEAL_DEG_COST_PLAIN)) THEN
  ASM_REWRITE_TAC[BEAL_ASYM_MK_EQ] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!z:W#(B)beal_lm_iota.
        sum (I':idx->bool)
            (\i'. beal_deg_one_cost (L:W->beal_lm) b (J:U->bool) (S i') d h
                    (\j'. s i' j' + (if i' = i /\ j' = j then t else &0)) z) -
        sum I' (\i'. beal_deg_one_cost L b J (S i') d h (s i') z) =
        beal_deg_one_cost L b J (S i) d h
          (\j'. s i j' + (if j' = j then t else &0)) z -
        beal_deg_one_cost L b J (S i) d h (s i) z`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[GSYM SUM_SUB] THEN
    TRANS_TAC EQ_TRANS
     `sum (I':idx->bool)
        (\i'. if i' = i
              then beal_deg_one_cost (L:W->beal_lm) b (J:U->bool) (S i) d h
                     (\j'. s i j' + (if j' = j then t else &0))
                     (z:W#(B)beal_lm_iota) -
                   beal_deg_one_cost L b J (S i) d h (s i) z
              else &0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i':idx` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[REAL_ADD_RID; ETA_AX; REAL_SUB_REFL];
      ASM_REWRITE_TAC[SUM_DELTA]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z:W#(B)beal_lm_iota.
       beal_deg_multi_cost (L:W->beal_lm) (J:U->bool) I' S d h
         (beal_deg_plain L b I'
            (\i' j'. s i' j' + (if i' = i /\ j' = j then t else &0))) z -
       beal_deg_multi_cost L J I' S d h (beal_deg_plain L b I' s) z) =
    (\z. ((beal_deg_multi_cost L J I' S d h
             (beal_deg_plain L b I'
                (\i' j'. s i' j' + (if i' = i /\ j' = j then t else &0))) z -
           sum I' (\i'. beal_deg_one_cost L b J (S i') d h
                          (\j'. s i' j' + (if i' = i /\ j' = j then t else &0)) z)) -
          (beal_deg_multi_cost L J I' S d h (beal_deg_plain L b I' s) z -
           sum I' (\i'. beal_deg_one_cost L b J (S i') d h (s i') z))) +
         (beal_deg_one_cost L b J (S i) d h
            (\j'. s i j' + (if j' = j then t else &0)) z -
          beal_deg_one_cost L b J (S i) d h (s i) z))`
  SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
   [REAL_ARITH `c:real = (&0 - &0) + c`] THEN
  ASM_SIMP_TAC[REALLIM_ADD; REALLIM_SUB]);;

let BEAL_DEG_TRIAL_COST_PERTURB = prove
 (`!p (I':idx->bool) (J:U->bool) (tt:beal_trial) i j t c.
        beal_deg_trial p I' J tt /\ FINITE I' /\ FINITE J /\
        i IN I' /\ j IN J /\
        (!i' j'. i' IN I' /\ j' IN J
                 ==> &0 <= beal_deg_trial_s tt i' j' +
                           (if i' = i /\ j' = j then t else &0)) /\
        beal_asym_eq (beal_deg_flat (beal_deg_trial_u tt))
          (\z:W#(B)beal_lm_iota.
             beal_deg_one_cost (beal_deg_trial_l tt) (beal_deg_trial_b tt) J
               (beal_deg_trial_sec tt i) (beal_deg_trial_d tt)
               (beal_deg_trial_h tt)
               (\j'. beal_deg_trial_s tt i j' + (if j' = j then t else &0)) z -
             beal_deg_one_cost (beal_deg_trial_l tt) (beal_deg_trial_b tt) J
               (beal_deg_trial_sec tt i) (beal_deg_trial_d tt)
               (beal_deg_trial_h tt) (beal_deg_trial_s tt i) z)
          (\z. c)
        ==> beal_asym_eq (beal_deg_flat (beal_deg_trial_u tt))
              (\z:W#(B)beal_lm_iota.
                 beal_deg_trial_cost I' J tt
                   (beal_deg_plain (beal_deg_trial_l tt) (beal_deg_trial_b tt)
                      I'
                      (\i' j'. beal_deg_trial_s tt i' j' +
                               (if i' = i /\ j' = j then t else &0))) z -
                 beal_deg_trial_cost I' J tt (beal_deg_trial_raw I' tt) z)
              (\z. c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_DEG_TRIAL_FIELDS) THEN
  REWRITE_TAC[beal_deg_trial_cost; beal_deg_trial_raw] THEN
  MATCH_MP_TAC BEAL_DEG_COST_PLAIN_PERTURB THEN EXISTS_TAC `p:num` THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

let BEAL_DEG_TRIAL_SUM_PERTURB = prove
 (`!(J:U->bool) (I':idx->bool) i j (D:U->idx->num) (n:num) (s:idx->U->real)
    b t.
        i IN I' /\ j IN J
        ==> sum J (\j'. sum I'
                     (\i'. &(D j' i') / &n *
                           (s i' j' / b -
                            (s i' j' + (if i' = i /\ j' = j then t else &0)) /
                            b))) =
            --(&(D j i) / &n / b) * t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`J:U->bool`; `I':idx->bool`; `i:idx`; `j:U`;
    `\(i':idx) (j':U). --(&((D:U->idx->num) j' i') / &n / b) * t`]
   BEAL_DEG_TRIAL_SUM_SINGLE) THEN
  ASM_SMT_TAC[SUM_EQ]);;

let BEAL_DEG_TRIAL_VALID_SCALE = prove
 (`!p (I':idx->bool) (J:U->bool) (tt:beal_trial)
    (r:(W#(B)beal_lm_iota)#real->(U)beal_report) i j.
        beal_deg_trial p I' J tt /\ FINITE I' /\ FINITE J /\
        beal_deg_trial_valid I' J tt r /\ i IN I' /\ j IN J
        ==> ((\z. beal_deg_trial_report_frac (r z)
                    (beal_deg_trial_zoom tt z) j i)
             ---> beal_deg_trial_a tt i j) (beal_deg_trial_full tt)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_DEG_TRIAL_FIELDS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_DEG_TRIAL_FULL_ULTRAFILTER) THEN
  SUBGOAL_THEN `lib_ultrafilter (beal_deg_flat (beal_deg_trial_u
      (tt:beal_trial)):(W#(B)beal_lm_iota)net)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_DEG_FLAT_ULTRAFILTER]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:idx` o check (fun th ->
    can (find_term (fun t ->
      is_const t && fst(dest_const t) = "beal_deg_exposed")) (concl th))) THEN
  ASM_REWRITE_TAC[beal_deg_exposed] THEN
  DISCH_THEN(MP_TAC o SPEC `j:U`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:real->real` (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `e0:real` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `(f:real->real) (&0) = &0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&0` o check (is_forall o concl)) THEN
    ASM_SIMP_TAC[REAL_ABS_NUM; COND_ID; REAL_ADD_RID; ETA_AX; REAL_SUB_REFL;
      BEAL_ASYM_CONST_INJ] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_DEG_EXPOSE THEN EXISTS_TAC `f:real->real` THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `min e0 ((beal_deg_trial_s (tt:beal_trial)) (i:idx) (j:U))` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_MIN]; ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN REWRITE_TAC[REAL_LT_MIN] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i' j'. i' IN I' /\ j' IN (J:U->bool)
            ==> &0 <= (beal_deg_trial_s (tt:beal_trial)) i' j' + (if i' = i /\ j' = j then t else &0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_deg_legs (beal_deg_trial_l (tt:beal_trial)) (J:U->bool) I' (beal_deg_plain
      (beal_deg_trial_l (tt:beal_trial)) (beal_deg_trial_b (tt:beal_trial)) (I':idx->bool)
      (\(i':idx) (j':U). (beal_deg_trial_s (tt:beal_trial)) i' j' + (if i' = i /\ j' = j then t
      else &0)))` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_DEG_PLAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(beal_deg_trial_diff I' (J:U->bool) tt (beal_deg_plain (beal_deg_trial_l (tt:beal_trial))
       (beal_deg_trial_b (tt:beal_trial)) (I':idx->bool) (\(i':idx) (j':U). (beal_deg_trial_s
       (tt:beal_trial)) i' j' + (if i' = i /\ j' = j then t else &0))) ---> (f:real->real) t)
       (beal_deg_trial_full (tt:beal_trial):((W#(B)beal_lm_iota)#real)net)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM BEAL_ASYM_EQ_CONST] THEN
    TRANS_TAC BEAL_ASYM_EQ_TRANS `beal_asym_outer (\z:W#(B)beal_lm_iota. beal_deg_trial_cost I'
      (J:U->bool) tt (beal_deg_plain (beal_deg_trial_l (tt:beal_trial)) (beal_deg_trial_b
      (tt:beal_trial)) (I':idx->bool) (\(i':idx) (j':U). (beal_deg_trial_s (tt:beal_trial)) i' j' +
      (if i' = i /\ j' = j then t else &0))) z - beal_deg_trial_cost I' J tt (beal_deg_trial_raw I'
      tt) z): (W#(B)beal_lm_iota)#real->real` THEN
    CONJ_TAC THENL
     [ONCE_REWRITE_TAC[BEAL_ASYM_EQ_SYM] THEN
      ASM_SIMP_TAC[BEAL_DEG_TRIAL_DIFF_OUTER];
      ALL_TAC] THEN
    TRANS_TAC BEAL_ASYM_EQ_TRANS `beal_asym_outer (\z:W#(B)beal_lm_iota. (f:real->real) t):
      (W#(B)beal_lm_iota)#real->real` THEN
    ASM_SIMP_TAC[beal_deg_trial_full; BEAL_ASYM_OUTER_CONST; BEAL_ASYM_OUTER_CONG;
      BEAL_DEG_TRIAL_COST_PERTURB];
    ALL_TAC] THEN
  EXISTS_TAC
   `\z:(W#(B)beal_lm_iota)#real.
        beal_deg_trial_diff I' (J:U->bool) tt (beal_deg_plain (beal_deg_trial_l (tt:beal_trial))
            (beal_deg_trial_b (tt:beal_trial)) (I':idx->bool) (\(i':idx) (j':U). (beal_deg_trial_s
            (tt:beal_trial)) i' j' + (if i' = i /\ j' = j then t else &0))) z +
        &1 / beal_deg_trial_zoom tt z` THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
     [REAL_ARITH `c:real = c + &0`] THEN
    ASM_SIMP_TAC[REALLIM_ADD; ETA_AX; BEAL_DEG_TRIAL_DIV_ZOOM];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_DEG_TRIAL_POS) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_deg_trial_valid]) THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `z:(W#(B)beal_lm_iota)#real` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_lm_pm ((beal_deg_trial_l (tt:beal_trial)) (FST(FST (z:(W#(B)beal_lm_iota)#real))))`;
    `ixpi (I':idx->bool)
       (\i. ring_carrier (beal_lm_r ((beal_deg_trial_l (tt:beal_trial)) (FST(FST
           (z:(W#(B)beal_lm_iota)#real)))) (SND(FST z))))`;
    `I':idx->bool`; `J:U->bool`;
    `beal_deg_trial_scene (I':idx->bool) (tt:beal_trial) (z:(W#(B)beal_lm_iota)#real)`;
    `beal_deg_trial_scores (tt:beal_trial) (FST(FST (z:(W#(B)beal_lm_iota)#real)))`;
    `beal_deg_trial_report_n
       ((r:(W#(B)beal_lm_iota)#real->(U)beal_report) z)`;
    `beal_deg_trial_report_d
       ((r:(W#(B)beal_lm_iota)#real->(U)beal_report) z)`;
    `&1 / beal_deg_trial_zoom (tt:beal_trial) (z:(W#(B)beal_lm_iota)#real)`;
    `\(i':idx) (j':U). (\(i':idx) (j':U). (beal_deg_trial_s (tt:beal_trial)) i' j' + (if i' = i /\
        j' = j then t else &0)) i' j' / beal_deg_trial_zoom (tt:beal_trial)
        (z:(W#(B)beal_lm_iota)#real)`]
   BEAL_DEG_SCENE_GOOD_PERTURB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[BEAL_DEG_TRIAL_REPORT_NZ] THEN
    MP_TAC(ISPECL
     [`p:num`; `(beal_deg_trial_l (tt:beal_trial)) (FST(FST (z:(W#(B)beal_lm_iota)#real)))`;
         `SND(FST (z:(W#(B)beal_lm_iota)#real))`; `I':idx->bool`]
     BEAL_DEG_INPUTS_FINITE) THEN
    ASM_SMT_TAC[BEAL_LM_PM; beal_deg_trial_scene; BEAL_DEG_REAR_SCENE; REAL_LE_DIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(beal_deg_trial_l (tt:beal_trial))`; `(beal_deg_trial_b (tt:beal_trial))`; `I':idx->bool`;
       `(beal_deg_trial_sec (tt:beal_trial))`; `(beal_deg_trial_d (tt:beal_trial))`;
       `(beal_deg_trial_h (tt:beal_trial))`; `SND (z:(W#(B)beal_lm_iota)#real)`; `(\(i':idx)
       (j':U). (beal_deg_trial_s (tt:beal_trial)) i' j' + (if i' = i /\ j' = j then t else &0))`;
    `FST (z:(W#(B)beal_lm_iota)#real)`] BEAL_DEG_REAR_RAW_PLAIN) THEN
  MP_TAC(ISPECL
   [`(beal_deg_trial_l (tt:beal_trial))`; `(beal_deg_trial_b (tt:beal_trial))`; `I':idx->bool`;
       `(beal_deg_trial_sec (tt:beal_trial))`; `(beal_deg_trial_d (tt:beal_trial))`;
       `(beal_deg_trial_h (tt:beal_trial))`; `SND (z:(W#(B)beal_lm_iota)#real)`; `(beal_deg_trial_s
       (tt:beal_trial))`;
    `FST (z:(W#(B)beal_lm_iota)#real)`] BEAL_DEG_REAR_RAW_PLAIN) THEN
  REWRITE_TAC[beal_deg_trial_diff; beal_deg_trial_raw; beal_deg_trial_scene;
              beal_deg_trial_scores; beal_deg_trial_zoom;
              beal_deg_trial_report_frac] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[BEAL_DEG_TRIAL_SUM_PERTURB] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Losses, the error budget, and the determinant estimate.                   *)
(* ------------------------------------------------------------------------- *)

let beal_deg_trial_cut = new_definition
 `beal_deg_trial_cut (tt:beal_trial) =
    \z:(W#(B)beal_lm_iota)#real. &1 / beal_deg_trial_zoom tt z pow 2`;;

let beal_deg_trial_logp = new_definition
 `beal_deg_trial_logp (p:num) (tt:beal_trial) =
    \z:(W#(B)beal_lm_iota)#real.
      lib_rlog (beal_cone_pm_av (beal_lm_pm (beal_deg_trial_l tt (FST(FST z))))
                  (ring_of_num
                     (beal_cone_pm_ring
                        (beal_lm_pm (beal_deg_trial_l tt (FST(FST z))))) p))`;;

let beal_deg_trial_loss = new_definition
 `beal_deg_trial_loss (p:num) (I':idx->bool) (tt:beal_trial)
                      (r:(W#(B)beal_lm_iota)#real->(U)beal_report) (j:U) =
    \z. beal_deg_scene_loss I' (beal_deg_trial_report_n (r z))
          (beal_deg_trial_report_d (r z) j) (beal_deg_trial_cut tt z)
          (sqrt (beal_deg_trial_zoom tt z)) (beal_deg_trial_logp p tt z)`;;

let BEAL_DEG_TRIAL_SQUEEZE = prove
 (`!p (I':idx->bool) (J:U->bool) (tt:beal_trial).
        beal_deg_trial p I' J tt
        ==> ((\z:(W#(B)beal_lm_iota)#real.
                sqrt (beal_deg_trial_zoom tt z) * beal_deg_trial_logp p tt z)
             ---> &0) (beal_deg_trial_full tt)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_DEG_TRIAL_FIELDS) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `C:real` o CONJUNCT2 o
    GEN_REWRITE_RULE I [beal_deg_rate]) THEN
  REWRITE_TAC[tendsto_real; REAL_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC `K = abs C + &1` THEN
  SUBGOAL_THEN
   `!z:(W#(B)beal_lm_iota)#real. beal_deg_trial_logp p (tt:beal_trial) z < &0`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[beal_deg_trial_logp] THEN
    ASM_SMT_TAC[BEAL_LM_AV_P_POS; BEAL_LM_AV_P_LT; LIB_RLOG_POS; LOG_1; LOG_MONO_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually
      (\z:(W#(B)beal_lm_iota)#real.
         beal_deg_trial_zoom (tt:beal_trial) z *
         --beal_deg_trial_logp p tt z <= C)
      (beal_deg_trial_full tt)`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_deg_trial_zoom; beal_deg_trial_logp] THEN
    ASM_SMT_TAC[BEAL_DEG_TRIAL_TENDSTO_OUTER; lib_tendsto];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually
      (\z:(W#(B)beal_lm_iota)#real.
         (K / e) pow 2 < beal_deg_trial_zoom (tt:beal_trial) z)
      (beal_deg_trial_full tt)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_DEG_TRIAL_LARGE) THEN
    REWRITE_TAC[lib_tendsto] THEN
    DISCH_THEN(MP_TAC o SPEC `\x:real. (K / e) pow 2 < x`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN
    EXISTS_TAC `(K / e) pow 2 + &1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually
      (\z:(W#(B)beal_lm_iota)#real.
         beal_deg_trial_zoom (tt:beal_trial) z *
         --beal_deg_trial_logp p tt z <= C /\
         (K / e) pow 2 < beal_deg_trial_zoom tt z)
      (beal_deg_trial_full tt)`
  MP_TAC THENL [ASM_REWRITE_TAC[EVENTUALLY_AND]; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `z:(W#(B)beal_lm_iota)#real` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SPEC `z:(W#(B)beal_lm_iota)#real` o
    check (is_forall o concl)) THEN
  ABBREV_TAC `Z = beal_deg_trial_zoom (tt:beal_trial)
                    (z:(W#(B)beal_lm_iota)#real)` THEN
  ABBREV_TAC `l = beal_deg_trial_logp p (tt:beal_trial)
                    (z:(W#(B)beal_lm_iota)#real)` THEN
  SUBGOAL_THEN `&0 < sqrt Z /\ &0 <= Z` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_POW_2; REAL_LT_RSQRT];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(sqrt Z * l) = sqrt Z * --l` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(sqrt Z * --l) * sqrt Z < e * sqrt Z` MP_TAC THENL
   [ASM_SMT_TAC[SQRT_POW_2; REAL_LT_LDIV_EQ; REAL_LT_RSQRT];
    ASM_SIMP_TAC[REAL_LT_RMUL_EQ]]);;

let BEAL_DEG_TRIAL_VALID_LOSS = prove
 (`!p (I':idx->bool) (J:U->bool) (tt:beal_trial)
    (r:(W#(B)beal_lm_iota)#real->(U)beal_report) j.
        beal_deg_trial p I' J tt /\ FINITE I' /\ FINITE J /\
        beal_deg_trial_valid I' J tt r /\ j IN J
        ==> (beal_deg_trial_loss p I' tt r j ---> &0) (beal_deg_trial_full tt)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((\z:(W#(B)beal_lm_iota)#real.
        sum I'
          (\i. &6 / beal_deg_trial_zoom tt z *
               beal_deg_trial_report_frac (r z) (beal_deg_trial_zoom tt z)
                                          (j:U) i -
               (sqrt (beal_deg_trial_zoom tt z) *
                beal_deg_trial_logp p tt z) *
               (&1 + beal_deg_trial_report_frac (r z)
                       (beal_deg_trial_zoom tt z) j i))) ---> &0) (beal_deg_trial_full
                           (tt:beal_trial):((W#(B)beal_lm_iota)#real)net)`
  MP_TAC THENL
   [SUBGOAL_THEN `&0 = sum (I':idx->bool) (\i. &0)`
     (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [th])
    THENL [REWRITE_TAC[SUM_0]; ALL_TAC] THEN
    MATCH_MP_TAC REALLIM_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL BEAL_DEG_TRIAL_VALID_SCALE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `&0 = &0 * (beal_deg_trial_a (tt:beal_trial)) (i:idx) (j:U) - &0 * (&1 + (beal_deg_trial_a
         (tt:beal_trial)) i j)`
     (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [th])
    THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REALLIM_SUB; REALLIM_MUL; BEAL_DEG_TRIAL_DIV_ZOOM; REALLIM_ADD; REALLIM_CONST;
      BEAL_DEG_TRIAL_SQUEEZE];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REALLIM_TRANSFORM_EVENTUALLY) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_DEG_TRIAL_POS) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `z:(W#(B)beal_lm_iota)#real` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[beal_deg_trial_loss; beal_deg_scene_loss;
              beal_deg_trial_report_frac; beal_deg_trial_cut] THEN
  ABBREV_TAC `Z = beal_deg_trial_zoom (tt:beal_trial) (z:(W#(B)beal_lm_iota)#real)` THEN
  ABBREV_TAC `l = beal_deg_trial_logp p (tt:beal_trial) (z:(W#(B)beal_lm_iota)#real)` THEN
  ABBREV_TAC
   `nn = &(beal_deg_trial_report_n
             ((r:(W#(B)beal_lm_iota)#real->(U)beal_report) z))` THEN
  SUBGOAL_THEN `~(nn = &0)` ASSUME_TAC THENL
   [EXPAND_TAC "nn" THEN
    REWRITE_TAC[REAL_OF_NUM_EQ; BEAL_DEG_TRIAL_REPORT_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt Z /\ sqrt Z pow 2 = Z` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  ABBREV_TAC `sq = sqrt Z` THEN
  REWRITE_TAC[real_div; GSYM SUM_RMUL] THEN REWRITE_TAC[GSYM real_div] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `Z:real` && is_var(rand(concl th)) &&
    free_in `sq:real` (concl th))) THEN
  UNDISCH_TAC `~(nn = &0)` THEN UNDISCH_TAC `&0 < sq` THEN
  CONV_TAC REAL_FIELD);;

let BEAL_DEG_TRIAL_WIRE = prove
 (`!p (I':idx->bool) (J:U->bool) (tt:beal_trial).
        beal_deg_trial p I' J tt /\ FINITE I' /\ FINITE J
        ==> ((\z:(W#(B)beal_lm_iota)#real.
                beal_deg_scene_budget I' J (beal_deg_trial_d tt)
                  (beal_deg_trial_h tt) (beal_deg_trial_zoom tt z))
             ---> &0) (beal_deg_trial_full tt)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_deg_scene_budget] THEN
  SUBGOAL_THEN
   `!c. ((\z:(W#(B)beal_lm_iota)#real.
            beal_bose_cost c (beal_deg_trial_zoom (tt:beal_trial) z))
         ---> &0) (beal_deg_trial_full tt)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tendsto_real; BEAL_DEG_TRIAL_LARGE; lib_tendsto; BEAL_BOSE_COST_TENDSTO_AT_TOP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 = sum (J:U->bool) (\j. sum (I':idx->bool) (\i. &0))`
  SUBST1_TAC THENL [REWRITE_TAC[SUM_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[REALLIM_SUM]);;

let BEAL_DEG_TRIAL_EVENTUALLY_OK = prove
 (`!p (I':idx->bool) (J:U->bool) (tt:beal_trial).
        beal_deg_trial p I' J tt
        ==> eventually
              (\z:(W#(B)beal_lm_iota)#real.
                 beal_lm_threshold p (beal_deg_trial_l tt (FST(FST z)))
                                   (SND(FST z)) <=
                 exp(--(beal_deg_trial_zoom tt z)) /\
                 ?x. x IN beal_lm_s (beal_deg_trial_l tt (FST(FST z)))
                                    (SND(FST z)) /\
                     beal_cone_pm_av
                       (beal_lm_pm (beal_deg_trial_l tt (FST(FST z)))) x =
                     exp(--(beal_deg_trial_cut tt z)))
              (beal_deg_trial_full tt)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_DEG_TRIAL_FIELDS) THEN
  REWRITE_TAC[beal_deg_trial_full; BEAL_ASYM_EVENTUALLY_TENSOR; BEAL_DEG_EVENTUALLY_FLAT;
    beal_deg_trial_zoom; beal_deg_trial_cut] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_DEG_RATE_POS) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `w:W` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `Lm = beal_deg_trial_l (tt:beal_trial) (w:W)` THEN
  SUBGOAL_THEN `beal_lm_local_model p (Lm:beal_lm)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_lm_pm (Lm:beal_lm)`;
    `exp(--(&1 / beal_deg_trial_b (tt:beal_trial) (w:W) pow 2))`]
   BEAL_CONE_PM_ONTO) THEN
  REWRITE_TAC[REAL_EXP_POS_LT] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[BEAL_LM_PM]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(x:B) IN beal_lm_o Lm` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_MEM_O_OF_LT; REAL_EXP_0; REAL_EXP_MONO_LT; REAL_LT_DIV; REAL_POW_LT];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_LM_EVENTUALLY_MEM_S) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_LM_TENDSTO_THRESHOLD) THEN
  ASM_REWRITE_TAC[tendsto_real; REAL_SUB_RZERO] THEN
  DISCH_THEN(MP_TAC o SPEC `exp(--(beal_deg_trial_b (tt:beal_trial) (w:W)))`) THEN
  REWRITE_TAC[REAL_EXP_POS_LT] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    fst(strip_comb(concl th)) = `eventually:((B)beal_lm_iota->bool)->((B)beal_lm_iota)net->bool`)) THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; ALWAYS_EVENTUALLY]);;

(* A finite conjunction of eventual properties (the index set may be empty)  *)
let BEAL_DEG_TRIAL_EVENTUALLY_FINITE = prove
 (`!(net:(X)net) (s:C->bool) P.
        FINITE s /\ (!a. a IN s ==> eventually (P a) net)
        ==> eventually (\x. !a. a IN s ==> P a x) net`,
  MATCH_ACCEPT_TAC RH_PRICE_LIMIT_FORALL);;

(* The exposed-score determinant estimate. For raw bodies at fixed positive  *)
(* scores s, the fresh cost gain of passing to legs M is at least the sum of *)
(* G j over the lines j, evaluated at their exposures; g records the         *)
(* monomial bonuses (beal_deg_bonus), assumed monotone-net, and G lower      *)
(* bounds their uniform-composition expectations                             *)
let BEAL_DEG_TRIAL_GAIN = prove
 (`!p (I':idx->bool) (J:U->bool) (tt:beal_trial)
    (M:W#(B)beal_lm_iota->U->(idx->B)->bool) g G.
        beal_deg_trial p I' J tt /\ FINITE I' /\ FINITE J /\
        beal_deg_legs (beal_deg_trial_l tt) J I' M /\
        (!j. j IN J
             ==> !e. &0 < e
                     ==> ?dl. &0 < dl /\
                              !x y. abs x < dl /\
                                    (!i. i IN I'
                                         ==> abs(y i - beal_deg_trial_a tt i j)
                                             < dl)
                                    ==> abs(G j (x,y) -
                                            G j (&0,
                                                 (\i. beal_deg_trial_a tt i j)))
                                        < e) /\
        beal_deg_bonus (beal_deg_trial_u tt) (beal_deg_trial_l tt)
                       (beal_deg_trial_b tt) J I' (beal_deg_trial_s tt) M g /\
        eventually
          (\w. !j. j IN J
                   ==> (!k k'. (!i. i IN I' ==> k i <= k' i)
                               ==> beal_deg_net I'
                                     (beal_deg_trial_scores tt w) (g w) j k <=
                                   beal_deg_net I'
                                     (beal_deg_trial_scores tt w) (g w) j k') /\
                       (!d (n:num).
                            ~(n = 0)
                            ==> G j (&1 / beal_deg_trial_b tt w,
                                     (\i. &(d i) / &n / beal_deg_trial_b tt w))
                                <= beal_deg_mean I' d n (g w j)))
          (beal_deg_trial_u tt)
        ==> beal_asym_le (beal_deg_flat (beal_deg_trial_u tt))
              (\z. sum J (\j. G j (&0,(\i. beal_deg_trial_a tt i j))))
              (\z. beal_deg_trial_cost I' J tt M z -
                   beal_deg_trial_cost I' J tt (beal_deg_trial_raw I' tt) z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_DEG_TRIAL_FIELDS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_DEG_TRIAL_FULL_ULTRAFILTER) THEN
  MP_TAC(SPEC_ALL BEAL_DEG_TRIAL_VALID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `r:(W#(B)beal_lm_iota)#real->(U)beal_report`) THEN
  SUBGOAL_THEN
   `?ff. (ff ---> sum (J:U->bool)
                    (\j. (G:U->real#(idx->real)->real) j
                           (&0,(\i. beal_deg_trial_a (tt:beal_trial) i j))))
         (beal_deg_trial_full tt:((W#(B)beal_lm_iota)#real)net) /\
         eventually (\z. ff z <= beal_deg_trial_diff I' J tt M z)
                    (beal_deg_trial_full tt)`
  (X_CHOOSE_THEN `ff:(W#(B)beal_lm_iota)#real->real` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC
     `\z:(W#(B)beal_lm_iota)#real.
          sum (J:U->bool)
            (\j. (G:U->real#(idx->real)->real) j
                   (&1 / beal_deg_trial_zoom tt z,
                    (\i. beal_deg_trial_report_frac
                           ((r:(W#(B)beal_lm_iota)#real->(U)beal_report) z)
                           (beal_deg_trial_zoom tt z) j i)) -
                 beal_deg_trial_loss p I' tt r j z) -
          &1 / beal_deg_trial_zoom tt z -
          beal_deg_scene_budget I' J (beal_deg_trial_d (tt:beal_trial)) (beal_deg_trial_h tt)
            (beal_deg_trial_zoom tt z)` THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
       [REAL_ARITH `c:real = (c - &0) - &0`] THEN
      MATCH_MP_TAC REALLIM_SUB THEN CONJ_TAC THENL
       [MATCH_MP_TAC REALLIM_SUB THEN CONJ_TAC THENL
         [MATCH_MP_TAC REALLIM_SUM THEN ASM_REWRITE_TAC[] THEN
          X_GEN_TAC `j:U` THEN DISCH_TAC THEN
          GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
           [REAL_ARITH `c:real = c - &0`] THEN
          MATCH_MP_TAC REALLIM_SUB THEN CONJ_TAC THENL
           [ALL_TAC;
            ASM_SIMP_TAC[ETA_AX; BEAL_DEG_TRIAL_VALID_LOSS]] THEN
          REWRITE_TAC[tendsto_real] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `j:U` o check (fun th ->
            is_forall(concl th) &&
            free_in `G:U->real#(idx->real)->real` (concl th))) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `e:real`) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(X_CHOOSE_THEN `dl:real` STRIP_ASSUME_TAC) THEN
          SUBGOAL_THEN
           `eventually
              (\z:(W#(B)beal_lm_iota)#real.
                 abs(&1 / beal_deg_trial_zoom tt z) < dl /\
                 !i. i IN I'
                     ==> abs(beal_deg_trial_report_frac
                               ((r:(W#(B)beal_lm_iota)#real->(U)beal_report) z)
                               (beal_deg_trial_zoom tt z) (j:U) i -
                             (beal_deg_trial_a (tt:beal_trial)) i j) < dl) (beal_deg_trial_full
                                 (tt:beal_trial):((W#(B)beal_lm_iota)#real)net)`
          MP_TAC THENL
           [REWRITE_TAC[EVENTUALLY_AND] THEN CONJ_TAC THENL
             [FIRST_ASSUM(MP_TAC o ISPECL [`&1`] o MATCH_MP BEAL_DEG_TRIAL_DIV_ZOOM) THEN
              ASM_SIMP_TAC[tendsto_real; REAL_SUB_RZERO];
              MATCH_MP_TAC BEAL_DEG_TRIAL_EVENTUALLY_FINITE THEN
              ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
              MP_TAC(SPEC_ALL BEAL_DEG_TRIAL_VALID_SCALE) THEN
              ASM_SMT_TAC[tendsto_real]];
            ALL_TAC] THEN
          ASM_SMT_TAC[EVENTUALLY_MONO];
          ASM_SIMP_TAC[BEAL_DEG_TRIAL_DIV_ZOOM]];
        ASM_SIMP_TAC[BEAL_DEG_TRIAL_WIRE]];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_DEG_TRIAL_EVENTUALLY_OK) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_DEG_TRIAL_POS) THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP
      (REWRITE_RULE[lib_tendsto]
        (SPEC_ALL BEAL_DEG_TRIAL_TENDSTO_OUTER)) o
      check (fun th ->
        fst(strip_comb(concl th)) = `eventually:(W->bool)->(W)net->bool`)) THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP
      (REWRITE_RULE[lib_tendsto]
        (SPEC_ALL BEAL_DEG_TRIAL_TENDSTO_FLAT)) o
      GEN_REWRITE_RULE I [beal_deg_bonus]) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_deg_trial_valid]) THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `z:(W#(B)beal_lm_iota)#real` THEN
    REWRITE_TAC[beal_deg_trial_scene; beal_deg_val_at] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`p:num`; `(beal_deg_trial_l (tt:beal_trial)) (FST(FST (z:(W#(B)beal_lm_iota)#real)))`;
      `SND(FST (z:(W#(B)beal_lm_iota)#real))`; `I':idx->bool`;
      `J:U->bool`; `(beal_deg_trial_sec (tt:beal_trial))`; `(beal_deg_trial_d (tt:beal_trial))`;
      `(beal_deg_trial_h (tt:beal_trial))`; `SND (z:(W#(B)beal_lm_iota)#real)`;
      `beal_deg_trial_scores (tt:beal_trial) (FST(FST (z:(W#(B)beal_lm_iota)#real)))`;
      `beal_deg_trial_report_n
         ((r:(W#(B)beal_lm_iota)#real->(U)beal_report) z)`;
      `beal_deg_trial_report_d
         ((r:(W#(B)beal_lm_iota)#real->(U)beal_report) z)`;
      `beal_deg_trial_zoom (tt:beal_trial) (z:(W#(B)beal_lm_iota)#real)`;
      `&1 / beal_deg_trial_zoom (tt:beal_trial) (z:(W#(B)beal_lm_iota)#real)`;
      `beal_deg_trial_cut (tt:beal_trial) (z:(W#(B)beal_lm_iota)#real)`;
      `sqrt(beal_deg_trial_zoom (tt:beal_trial) (z:(W#(B)beal_lm_iota)#real))`;
      `(M:W#(B)beal_lm_iota->U->(idx->B)->bool) (FST (z:(W#(B)beal_lm_iota)#real))`;
      `(g:W->U->(idx->num)->real) (FST(FST (z:(W#(B)beal_lm_iota)#real)))`]
     BEAL_DEG_REAR_GOOD_GAIN) THEN
    ASM_REWRITE_TAC[BEAL_DEG_TRIAL_REPORT_NZ] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[beal_deg_trial_cut; REAL_LT_DIV; REAL_POW_LT];
        EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[SQRT_POS_LT];
        RULE_ASSUM_TAC(REWRITE_RULE[beal_deg_legs]) THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[beal_deg_trial_scores];
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`(beal_deg_trial_l (tt:beal_trial))`; `(beal_deg_trial_b (tt:beal_trial))`; `I':idx->bool`;
         `(beal_deg_trial_sec (tt:beal_trial))`; `(beal_deg_trial_d (tt:beal_trial))`;
         `(beal_deg_trial_h (tt:beal_trial))`; `SND (z:(W#(B)beal_lm_iota)#real)`;
         `(beal_deg_trial_s (tt:beal_trial))`;
      `FST (z:(W#(B)beal_lm_iota)#real)`] BEAL_DEG_REAR_RAW_PLAIN) THEN
    REWRITE_TAC[beal_deg_trial_diff; beal_deg_trial_raw; beal_deg_trial_scene;
                beal_deg_trial_scores; beal_deg_trial_loss;
                beal_deg_trial_logp] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(REAL_ARITH
     `s1 <= s2 ==> a - e + s2 <= b + c ==> s1 - e - c <= b - a`) THEN
    MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:U` THEN
    DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> a - c <= b - c`) THEN
    ASM_SIMP_TAC[BEAL_DEG_TRIAL_REPORT_NZ; beal_deg_trial_zoom; beal_deg_trial_report_frac];
    MP_TAC(ISPECL
     [`(beal_deg_flat (beal_deg_trial_u (tt:beal_trial)):(W#(B)beal_lm_iota)net)`;
      `beal_deg_trial_rear`;
      `\z:W#(B)beal_lm_iota.
         sum (J:U->bool)
           (\j. (G:U->real#(idx->real)->real) j (&0,(\i. (beal_deg_trial_a (tt:beal_trial)) i j)))`;
      `\z:W#(B)beal_lm_iota.
         beal_deg_trial_cost I' (J:U->bool) tt M z -
         beal_deg_trial_cost I' J tt (beal_deg_trial_raw I' tt) z`]
     BEAL_ASYM_OUTER_LE) THEN
    REWRITE_TAC[BEAL_DEG_TRIAL_REAR; GSYM beal_deg_trial_full] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC BEAL_ASYM_LE_TRANS `beal_deg_trial_diff I' (J:U->bool) tt M:
      (W#(B)beal_lm_iota)#real->real` THEN
    ASM_SMT_TAC[BEAL_DEG_TRIAL_DIFF_OUTER; beal_asym_eq; BEAL_ASYM_LE_TRANS; BEAL_ASYM_PRE_EV;
      beal_asym_outer; BEAL_ASYM_EQ_CONST]]);;

type_invention_error := false;;
