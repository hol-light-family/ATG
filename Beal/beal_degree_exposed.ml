(* ========================================================================= *)
(* The exposure of a single positive score on a vertical line. For a family  *)
(* of local models with zoom b tending to infinity, the price of a fresh     *)
(* single input with the power of its scaled lift at the site up h over the  *)
(* floor tap at up d, d < h, is differentiable in the score s, with          *)
(* derivative -(h - d) * mass S / s: the price is the length of the query    *)
(* beal_lm_ask S (up d) (up h) (s / b), the differences of the lengths are   *)
(* capacities, the capacities are integrals of hinges against the Bose       *)
(* measure, which tend to the integral against log Haar times the mass of    *)
(* the sector (the law BEAL_BOSE_TENDS_MU), and the exposure of the roof     *)
(* gives the derivative.                                                     *)
(*                                                                           *)
(* The file has no definition.                                               *)
(*   BEAL_DEG_QUERY_LEG      the query leg of the identity shape is the      *)
(*                           power leg of the scaled lift                    *)
(*   BEAL_DEG_SINGLE_LEN     the single-input price is the length of the     *)
(*                           query                                           *)
(*   BEAL_DEG_ROOF_EQ, _LOAD_EQ   the roof on a one-point set; the integral  *)
(*                           of its load against log Haar                    *)
(*   BEAL_DEG_EXPOSED        the exposure (the predicate beal_deg_exposed is *)
(*                           of Beal/beal_degree_degree_bound.ml)            *)
(*                                                                           *)
(* Encoding (that of Beal/beal_degree_degree_bound.ml: u:(W)net,             *)
(* L:W->beal_lm, b:W->real, representatives; of Beal/beal_bose_query.ml for  *)
(* queries).                                                                 *)
(* - The index set of the lines is a ONE-POINT SET {j} of any type U: the    *)
(*   score is s:U->real with the value s j; the site is                      *)
(*   \i. beal_cone_up h; the exposure is                                     *)
(*   \i. (h - d) * beal_cone_sector_mass S / s j.                            *)
(* - That b tends to infinity along u is lib_tendsto b u at_posinfinity.     *)
(* - BEAL_DEG_QUERY_LEG: the identity shape is Beal_shape_id; its assignment *)
(*   set is the carrier of the stage ring (BEAL_PROF_SHAPE_ID_X); the scaled *)
(*   lift is the pointwise product of beal_cone_pm_scl (beal_lm_pm Lm) s and *)
(*   beal_lm_lift Lm i.                                                      *)
(* - BEAL_DEG_SINGLE_LEN: an equation of asymptotic quantities,              *)
(*   beal_asym_eq (beal_deg_flat u), with beal_asym_pack; the length of the  *)
(*   query is the sequence beal_pc_probe_len (beal_lm_series (L w)) S        *)
(*   (\i. ring_additive_group (beal_lm_r (L w) i)) (beal_lm_ask ..) (the     *)
(*   family of groups of an ask). Of the probe calculus only the constant    *)
(*   beal_pc_probe_len occurs: no world, value or reading.                   *)
(* - BEAL_DEG_ROOF_EQ, _LOAD_EQ: roof and load are beal_segre_roof,          *)
(*   beal_segre_load on the one-point set {j} (BEAL_SEGRE_ROOF_SING); the    *)
(*   integral against log Haar is                                            *)
(*   beal_meas_integral_on beal_prof_log_haar (:real). BEAL_DEG_EXPOSED      *)
(*   applies both at h - d.                                                  *)
(* Inputs: Beal/beal_degree_degree_bound.ml (beal_deg_one_cost,              *)
(* beal_deg_exposed, beal_deg_flat), Beal/beal_bose.ml (the query laws:      *)
(* BEAL_LM_QUERY_DEF, beal_lm_ask, beal_lm_mu; BEAL_LM_BOSE_LAWS_CAP_ASK,    *)
(* _INTEGRABLE_HINGE; through it the reading laws of the probe calculus:     *)
(* BEAL_PC_PROBE_LEN_OF_BODY), Beal/beal_bose_shears.ml                      *)
(* (BEAL_LM_BOSE_IMPL_VALID_QUERY), Beal/beal_segre_roof.ml                  *)
(* (beal_segre_roof, beal_segre_load, BEAL_SEGRE_EXPOSURE, _RADIAL_ROOF,     *)
(* _ROOF_LIP), Beal/beal_cone_costs.ml, Beal/beal_asymptotic_iteration.ml    *)
(* (beal_asym_pack, beal_asym_outer).                                        *)
(* THE LAWS. The file needs Beal/beal_cone.ml (the laws of the cone prices), *)
(* with Beal/beal_cone_costs.ml and Beal/beal_cone_costs_b.ml.               *)
(* BEAL_DEG_EXPOSED uses the Bose laws: its hypotheses are the typing only   *)
(* (no hypothesis beal_lm_bose_laws), and the file of the Bose laws,         *)
(* Beal/beal_bose_existence.ml, is among the needs lines below; the proof    *)
(* uses BEAL_BOSE_TENDS_MU and BEAL_LM_BOSE_LAWS_CAP_ASK, _INTEGRABLE_HINGE  *)
(* (MATCH_MP BEAL_BOSE_LAWS typing).                                         *)
(* Used in Beal/beal_degree_penalty.ml (the exposure of its trial).          *)
(* Proofs. BEAL_DEG_ROOF_EQ is BEAL_SEGRE_ROOF_SING. BEAL_DEG_QUERY_LEG: by  *)
(* BEAL_PROF_SHAPE_ID, BEAL_PROF_SHAPE_ID_X, the sum of legs over the one    *)
(* coordinate of the identity shape. BEAL_DEG_SINGLE_LEN: for every w with   *)
(* 0 <= b w the price is the length of the query, by the reading law         *)
(* BEAL_PC_PROBE_LEN_OF_BODY at the groups of the identity shape and         *)
(* BEAL_DEG_QUERY_LEG (the sum of bodies over the one-point set is its       *)
(* term); then BEAL_DEG_EXPOSED_ASYM_SLICES. BEAL_DEG_LOAD_EQ: the load      *)
(* times the density of log Haar is inv r times the density on the ray from  *)
(* s j / h, off the point s j / h; its integral is                           *)
(* BEAL_PROF_LOG_HAAR_INTEGRAL_IOI_INV. BEAL_DEG_EXPOSED: the function is    *)
(* the mass of the sector times the integral against log Haar of the         *)
(* difference of the roofs; its derivative is BEAL_SEGRE_EXPOSURE with       *)
(* BEAL_DEG_LOAD_EQ; for abs t < s j the difference of the prices is the     *)
(* difference of the lengths (BEAL_DEG_SINGLE_LEN twice), for b w > 0 a      *)
(* difference of capacities, which is the integral of the difference of the  *)
(* hinges against the Bose measure (BEAL_LM_BOSE_LAWS_CAP_ASK and            *)
(* _INTEGRABLE_HINGE from BEAL_BOSE_LAWS), and these integrals tend to the   *)
(* value by the law BEAL_BOSE_TENDS_MU (integrability by                     *)
(* BEAL_PROF_RADIAL_LOG_INTEGRABLE_SUB). Lemmas: BEAL_DEG_EXPOSED_ASYM_SUB   *)
(* (the difference of two asymptotic equations) and                          *)
(* BEAL_DEG_EXPOSED_ASYM_SLICES (BEAL_ASYM_PACK_CONGR for functions of       *)
(* pairs).                                                                   *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_costs.ml";;
needs "Beal/beal_cone_costs_b.ml";;
needs "Beal/beal_bose.ml";;
needs "Beal/beal_degree_degree_bound.ml";;
needs "Beal/beal_bose_shears.ml";;
needs "Beal/beal_segre_roof.ml";;
needs "Beal/beal_asymptotic_iteration.ml";;
needs "Beal/beal_cone.ml";;
needs "Beal/beal_bose_existence.ml";;        (* the Bose laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The query leg of the identity shape is the power leg of the scaled lift   *)
let BEAL_DEG_QUERY_LEG = prove
 (`!p (Lm:beal_lm) s i.
        beal_lm_local_model p Lm
        ==> beal_lm_query_leg Lm Beal_shape_id s i =
            beal_cone_leg_power (beal_lm_pm Lm)
              (ring_carrier (beal_lm_r Lm i))
              (\x. ring_mul (beal_cone_pm_ring (beal_lm_pm Lm))
                     (beal_cone_pm_scl (beal_lm_pm Lm) s)
                     (beal_lm_lift Lm i x))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_lm_query_leg; beal_lm_power_leg; BEAL_PROF_SHAPE_ID;
              BEAL_PROF_SHAPE_ID_X] THEN
  SUBGOAL_THEN `{d:num | d < 1} = {0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[beal_cone_leg_sum; beal_cone_leg_monoid] THEN
  MP_TAC(ISPECL [`beal_lm_pm (Lm:beal_lm)`;
                 `ring_carrier (beal_lm_r (Lm:beal_lm) i)`]
    BEAL_CONE_LEG_MONOID) THEN
  ASM_SIMP_TAC[beal_cone_leg_monoid; BEAL_CONE_CSUM_SING; IN_ELIM_THM;
    BEAL_CONE_LEG_POWER; BEAL_PROF_SHAPE_ID_X; RING_POW_1; BEAL_CONE_PM_SCL; BEAL_LM_FINITE;
      BEAL_LM_PM]);;

(* Asymptotic equality along the tensor of two nets from the slices at       *)
(* eventually all first coordinates                                          *)
let BEAL_DEG_EXPOSED_ASYM_SLICES = prove
 (`!(u:(I)net) (v:(J)net) f g.
        eventually (\i. beal_asym_eq v (\k. f (i,k)) (\k. g (i,k))) u
        ==> beal_asym_eq (beal_asym_tensor u v) f g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_ASYM_PACK_CONGR) THEN
  ASM_SMT_TAC[FUN_EQ_THM; beal_asym_pack]);;

(* The single-input price is the length of the query                         *)
let BEAL_DEG_SINGLE_LEN = prove
 (`!p (u:(W)net) (L:W->beal_lm) b S d h (j:U) s.
        lib_ultrafilter u /\ (!w. beal_lm_local_model p (L w)) /\
        lib_tendsto b u at_posinfinity /\ &0 < s j
        ==> beal_asym_eq (beal_deg_flat u)
              (beal_deg_one_cost L b {j} S (beal_cone_up d)
                                 (\i. beal_cone_up h) s)
              (beal_asym_pack
                 (\w. beal_pc_probe_len (beal_lm_series (L w)) S
                        (\i. ring_additive_group (beal_lm_r (L w) i))
                        (beal_lm_ask (L w) S (beal_cone_up d) (beal_cone_up h)
                                     (s j / b w))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!w:W. &0 <= b w
          ==> beal_asym_eq beal_lm_u
                (\i. beal_deg_one_cost (L:W->beal_lm) b {j:U} S (beal_cone_up d)
                       (\i. beal_cone_up h) s (w,i))
                (beal_pc_probe_len (beal_lm_series (L w)) S
                   (\i. ring_additive_group (beal_lm_r (L w) i))
                   (beal_lm_ask (L w) S (beal_cone_up d) (beal_cone_up h)
                                (s j / b w)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:W` THEN DISCH_TAC THEN
    ABBREV_TAC `Lm = (L:W->beal_lm) w` THEN
    MP_TAC(SPEC_ALL BEAL_LM_PM) THEN
    DISCH_TAC THEN
    ONCE_REWRITE_TAC[BEAL_ASYM_EQ_SYM] THEN
    MP_TAC(ISPECL
     [`beal_lm_series (Lm:beal_lm)`; `S:beal_sector`;
      `\i:(B)beal_lm_iota. beal_prof_shape_xgroup Beal_shape_id
                             (beal_lm_r (Lm:beal_lm) i)`;
      `beal_lm_query_body (Lm:beal_lm) Beal_shape_id (beal_cone_up d)
         (beal_cone_up h) ((s:U->real) j / b (w:W))`]
     BEAL_PC_PROBE_LEN_OF_BODY) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_PROF_SHAPE_ID_X; RING_ADDITIVE_GROUP;
       BEAL_LM_SERIES; BEAL_LM_QUERY_GROUPS; BEAL_LM_QUERY_BODY; BEAL_LM_BOSE_IMPL_VALID_QUERY;
       REAL_LE_DIV];
      ALL_TAC] THEN
    REWRITE_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_PROF_SHAPE_ID_X;
                RING_ADDITIVE_GROUP; beal_lm_ask; BEAL_LM_QUERY_DEF] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:(B)beal_lm_iota` THEN
    ASM_REWRITE_TAC[beal_deg_one_cost; beal_lm_query_body;
                    BEAL_PROF_SHAPE_ID_X] THEN
    ASM_SMT_TAC[BEAL_DEG_QUERY_LEG; beal_cone_body_sum; beal_cone_body_monoid;
      BEAL_CONE_BODY_MONOID; BEAL_CONE_CSUM_SING; BEAL_CONE_LEG_AT_SITE;
      BEAL_CONE_LEG_POWER; BEAL_LM_FINITE];
    ALL_TAC] THEN
  REWRITE_TAC[beal_deg_flat] THEN
  MATCH_MP_TAC BEAL_DEG_EXPOSED_ASYM_SLICES THEN
  REWRITE_TAC[beal_asym_pack; ETA_AX] THEN
  ASM_SMT_TAC[BEAL_COUNTABLE_TENDSTO_POSINFINITY; EVENTUALLY_MONO]);;

let BEAL_DEG_ROOF_EQ = prove
 (`!(j:U) h s r.
        beal_segre_roof {j} (\i. h) s r = max (h - s j / r) (&0)`,
  REWRITE_TAC[BEAL_SEGRE_ROOF_SING] THEN REAL_ARITH_TAC);;

let BEAL_DEG_LOAD_EQ = prove
 (`!(j:U) h s.
        &0 < h /\ &0 < s j
        ==> beal_meas_integral_on beal_prof_log_haar (:real)
              (beal_segre_load {j} (\i. h) s j) = h / s j`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `a = (s:U->real) j / h` THEN
  SUBGOAL_THEN `&0 < a` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\r. beal_segre_load {j:U} (\i. h) s j r * beal_prof_log_haar r) =
    (\r. if r IN {r | a <= r} then inv r * beal_prof_log_haar r else &0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_segre_load; BEAL_SEGRE_ROOF_SING; beal_prof_log_haar;
     REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  MP_TAC(SPEC `a:real` BEAL_PROF_LOG_HAAR_INTEGRABLE_ON_ICI_INV) THEN
  MP_TAC(SPEC `a:real` BEAL_PROF_LOG_HAAR_INTEGRAL_IOI_INV) THEN
  ASM_SIMP_TAC[BEAL_PROF_LOG_HAAR_INTEGRABLE_ON_IOI_INV; beal_meas_integral_on;
    beal_meas_integrable_on] THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[ABSOLUTELY_REAL_INTEGRABLE_RESTRICT_UNIV] THEN
  SUBGOAL_THEN `h / (s:U->real) j = inv a` SUBST1_TAC THENL
   [EXPAND_TAC "a" THEN REWRITE_TAC[REAL_INV_DIV]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `inv a`)) THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INTEGRAL_RESTRICT_UNIV] THEN
  MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{a:real}` THEN
  ASM_SMT_TAC[REAL_NEGLIGIBLE_SING]);;

(* The difference of two asymptotic equations.                               *)
let BEAL_DEG_EXPOSED_ASYM_SUB = prove
 (`!(u:(Z)net) x x' y y'.
        beal_asym_eq u x x' /\ beal_asym_eq u y y'
        ==> beal_asym_eq u (\i. x i - y i) (\i. x' i - y' i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_ASYM_MK_EQ] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REALLIM_SUB) THEN
  ASM_SMT_TAC[FUN_EQ_THM]);;

(* The exposure of a single positive score on a vertical line                *)
let BEAL_DEG_EXPOSED = prove
 (`!p (u:(W)net) (L:W->beal_lm) b S d h (j:U) s.
        lib_ultrafilter u /\ (!w. beal_lm_local_model p (L w)) /\
        lib_tendsto b u at_posinfinity /\ d < h /\ &0 < s j
        ==> beal_deg_exposed u L b {j} S (beal_cone_up d)
              (\i. beal_cone_up h) s
              (\i. (h - d) * beal_cone_sector_mass S / s j)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_deg_exposed; IN_SING; FORALL_UNWIND_THM2] THEN
  EXISTS_TAC
   `\t. beal_cone_sector_mass S *
        beal_meas_integral_on beal_prof_log_haar (:real) (\r:real. (beal_segre_roof {j:U} (\i. h -
            d) (\i:U. (s:U->real) i + (if i = j then t else &0))) r - (beal_segre_roof {j:U} (\i. h
            - d) (s:U->real)) r)` THEN
  SUBGOAL_THEN `&0 < h - d` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [(* the derivative: the exposure of the roof and BEAL_DEG_LOAD_EQ *)
    MP_TAC(ISPECL [`{j:U}`; `\i:U. h - d`; `s:U->real`; `j:U`]
      BEAL_SEGRE_EXPOSURE) THEN
    ASM_REWRITE_TAC[FINITE_SING; IN_SING] THEN ANTS_TAC THENL
     [MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `beal_cone_sector_mass S` o
      MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL o CONJUNCT2) THEN
    ASM_SIMP_TAC[BEAL_DEG_LOAD_EQ] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `(s:U->real) j` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (s:U->real) j + t` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  (* the difference of the roofs is integrable against log Haar *)
  SUBGOAL_THEN
   `beal_meas_integrable_on beal_prof_log_haar (:real) (\r:real. (beal_segre_roof {j:U} (\i. h - d)
       (\i:U. (s:U->real) i + (if i = j then t else &0))) r - (beal_segre_roof {j:U} (\i. h - d)
       (s:U->real)) r)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PROF_RADIAL_LOG_INTEGRABLE_SUB THEN
    MAP_EVERY EXISTS_TAC [`&0`; `abs t`] THEN REWRITE_TAC[ETA_AX] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_SEGRE_RADIAL_ROOF; FINITE_SING];
      ASM_SMT_TAC[BEAL_SEGRE_RADIAL_ROOF; FINITE_SING];
      X_GEN_TAC `r:real` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`{j:U}`; `\i:U. h - d`; `s:U->real`; `j:U`; `t:real`;
                     `&0`; `r:real`] BEAL_SEGRE_ROOF_LIP) THEN
      ASM_REWRITE_TAC[FINITE_SING; IN_SING; COND_ID; REAL_ADD_RID; ETA_AX;
                      REAL_SUB_RZERO]];
    ALL_TAC] THEN
  (* the prices are the lengths of the queries (BEAL_DEG_SINGLE_LEN, twice) *)
  MP_TAC(SPEC_ALL BEAL_DEG_SINGLE_LEN) THEN
  MP_TAC(ISPECL [`p:num`; `u:(W)net`; `L:W->beal_lm`; `b:W->real`;
                 `S:beal_sector`; `d:real`; `h:real`; `j:U`; `(\i:U. (s:U->real) i + (if i = j then
                     t else &0))`]
     BEAL_DEG_SINGLE_LEN) THEN
  ASM_REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_DEG_EXPOSED_ASYM_SUB) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ]
    (ONCE_REWRITE_RULE[CONJ_SYM] BEAL_ASYM_EQ_TRANS)) THEN
  TRANS_TAC BEAL_ASYM_EQ_TRANS `(beal_asym_outer (\w:W. beal_meas_integral_on (beal_lm_mu
    ((L:W->beal_lm) w) S (b w)) (:real) (\r:real. (beal_segre_roof {j:U} (\i. h - d) (\i:U.
    (s:U->real) i + (if i = j then t else &0))) r - (beal_segre_roof {j:U} (\i. h - d) (s:U->real))
    r))) :W#(B)beal_lm_iota->real` THEN
  CONJ_TAC THENL
   [(* eventually in w the difference of the lengths is a difference of  *)
    (* capacities: the integral of the difference of the hinges          *)
    (* (BEAL_LM_BOSE_LAWS_CAP_ASK)                                       *)
    REWRITE_TAC[beal_deg_flat] THEN
    MATCH_MP_TAC BEAL_DEG_EXPOSED_ASYM_SLICES THEN
    REWRITE_TAC[beal_asym_pack; beal_asym_outer] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_BOSE_SEED_TEST_EVENTUALLY_POS) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `w:W` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `beal_lm_bose_laws p ((L:W->beal_lm) w)` ASSUME_TAC THENL
     [MATCH_MP_TAC BEAL_BOSE_LAWS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[BEAL_DEG_ROOF_EQ] THEN
    MP_TAC(ISPECL
     [`(beal_lm_mu ((L:W->beal_lm) w) S (b w))`; `(:real)`;
      `\r. max ((h - d) - ((s:U->real) j + t) / r) (&0)`;
      `\r. max ((h - d) - (s:U->real) j / r) (&0)`]
     BEAL_MEAS_INTEGRAL_SUB) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[BEAL_LM_BOSE_LAWS_INTEGRABLE_HINGE];
      DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_LM_BOSE_LAWS_CAP_ASK) THEN
    DISCH_THEN(fun th ->
      MP_TAC(CONJ
       (ISPECL [`S:beal_sector`; `beal_cone_up d`; `h - d`;
                `(s:U->real) j + t`; `(b:W->real) w`] th)
       (ISPECL [`S:beal_sector`; `beal_cone_up d`; `h - d`;
                `(s:U->real) j`; `(b:W->real) w`] th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP BEAL_DEG_EXPOSED_ASYM_SUB) THEN
    REWRITE_TAC[beal_pc_probe_cap; GSYM BEAL_CONE_UP_ADD;
                REAL_ARITH `d + (h - d):real = h`;
                REAL_ARITH `(a - c) - (b - c):real = a - b`];
    (* the integrals against the Bose measures tend to the integral     *)
    (* against log Haar times the mass of the sector (the law           *)
    (* BEAL_BOSE_TENDS_MU)                                              *)
    REWRITE_TAC[beal_deg_flat] THEN
    TRANS_TAC BEAL_ASYM_EQ_TRANS `(beal_asym_outer (\w:W. beal_cone_sector_mass S *
      beal_meas_integral_on beal_prof_log_haar (:real) (\r:real. (beal_segre_roof {j:U} (\i. h - d)
      (\i:U. (s:U->real) i + (if i = j then t else &0))) r - (beal_segre_roof {j:U} (\i. h - d)
      (s:U->real)) r))) :W#(B)beal_lm_iota->real` THEN
    ASM_SMT_TAC[BEAL_ASYM_OUTER_CONST; BEAL_ASYM_OUTER_CONG; BEAL_ASYM_EQ_CONST;
      BEAL_BOSE_TENDS_MU]]);;

type_invention_error := false;;
