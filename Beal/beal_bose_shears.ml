(* ========================================================================= *)
(* The family of query bodies is valid (it is sheared by the group law of    *)
(* the shape up to a fee that tends to zero: changing the chosen lifts costs *)
(* the fee), hence the query probes shift and restrict, and their readings   *)
(* are realized by the weighted power legs of ANY stage lifts.               *)
(*                                                                           *)
(*   beal_lm_bose_impl_fee p Lm S a c i    the fee                           *)
(*   beal_lm_bose_impl_approx_stage Lm i x                                   *)
(*                                         a stage element matching x if     *)
(*                                         available                         *)
(*   BEAL_LM_BOSE_IMPL_INT_SCL, _AV_SCL    the scale element                 *)
(*   BEAL_LM_BOSE_IMPL_TENDS_FEE           the fee tends to zero             *)
(*   BEAL_LM_BOSE_IMPL_CHEAP_OF_ZERO, _CHANGE_LIFT                           *)
(*                                         changing the lifts costs the fee  *)
(*   BEAL_LM_BOSE_IMPL_COMAP_QUERY_BODY, _QUERY_BODY_LE_TAPS                 *)
(*                                         the query body                    *)
(*   BEAL_LM_BOSE_IMPL_GOOD, _VALID_QUERY  the query bodies are valid        *)
(*   BEAL_LM_BOSE_IMPL_SHIFT_QUERY, _RES_QUERY                               *)
(*                                         the query probes shift and        *)
(*                                         restrict                          *)
(*   BEAL_LM_BOSE_IMPL_REALIZES_QUERY_BODY, _REALIZES_TAP_QUERY,             *)
(*   _REALIZES_WEIGHTED                    the readings                      *)
(*   BEAL_LM_BOSE_IMPL_APPROX_STAGE (typing), _APPROX_STAGE_VAL,             *)
(*   _PI_APPROX_STAGE                      the stage approximations          *)
(*   BEAL_LM_BOSE_IMPL_REALIZES_TAP_SUP_READ_ASK, _REALIZES_READ_ASK         *)
(*                                         the two reading laws of the       *)
(*                                         scalar query                      *)
(*                                                                           *)
(* Encoding: as Beal/beal_bose_query.ml and                                  *)
(* Beal/beal_bose_weighted_powers.ml (stage vectors x:num->B in the carrier  *)
(* of the shape over beal_lm_bose_impl_stage Lm i; the elements of the shape *)
(* over beal_lm_r Lm i are elements of the carrier                           *)
(* beal_prof_shape_x S (beal_lm_r Lm i); that a stage vector y reduces to    *)
(* such an element x is beal_prof_shape_map S (beal_lm_pi Lm i) y =          *)
(* beal_prof_shape_vec S (beal_lm_r Lm i) x; that y reduces to zero has the  *)
(* zero of the shape over beal_lm_r Lm i on the right). Further:             *)
(* - beal_lm_bose_impl_fee: the dimension of the shape is                    *)
(*   beal_prof_shape_dim S, the logarithm is lib_rlog, the distance on the   *)
(*   plane is dist(a,c) (as BEAL_CONE_BODY_WIRE_POWER); the threshold needs  *)
(*   the prime, so p is an argument of the fee.                              *)
(* - E is a finite set of idx; the tap values are of arbitrary types:        *)
(*   v:idx->V, v:(B)beal_lm_iota->idx->V.                                    *)
(* - Good and valid are beal_pc_good, beal_pc_valid of                       *)
(*   Beal/beal_probe_calculus_validity.ml with the group                     *)
(*   beal_prof_shape_xgroup S (beal_lm_r Lm i).                              *)
(* - Readings: the environments are A with beal_pc_envs A; f maps the        *)
(*   carrier of A i into beal_prof_shape_x S (beal_lm_r Lm i) at EVERY i;    *)
(*   the stage lifts are x:(B)beal_lm_iota->idx->num->B, typed on the        *)
(*   carriers at every i; eventually is eventually P beal_lm_u. The tap      *)
(*   reading, the supremum of readings, the reading of a probe and           *)
(*   realization are beal_pc_read_tap, beal_pc_read_sup, beal_pc_probe_read, *)
(*   beal_pc_read_realizes with the series beal_lm_series Lm.                *)
(* - beal_lm_bose_impl_approx_stage Lm i x is an element of B (x if it is in *)
(*   the stage subring, zero otherwise); as an element of the shape          *)
(*   Beal_shape_id over the stage subring it is the vector with this         *)
(*   coordinate 0.                                                           *)
(* - Typing hypotheses: u in the carrier of the field; the maps typed at all *)
(*   indices. BEAL_LM_BOSE_IMPL_APPROX_STAGE_VAL and _PI_APPROX_STAGE have   *)
(*   no hypothesis beal_lm_local_model.                                      *)
(* Four theorems of the file (BEAL_LM_BOSE_IMPL_SHIFT_QUERY, _RES_QUERY,     *)
(* _REALIZES_TAP_SUP_READ_ASK, _REALIZES_READ_ASK) have exactly the text of  *)
(* conjuncts of beal_lm_query_laws (Beal/beal_bose.ml), under the            *)
(* hypothesis beal_lm_local_model p Lm, so that                              *)
(* BEAL_LM_BOSE_IMPL_QUERY_LAWS of Beal/beal_bose_laws.ml is the conjunction *)
(* of such theorems.                                                         *)
(* Inputs: Beal/beal_bose_weighted_powers.ml, Beal/beal_degree_power_body.ml *)
(* (BEAL_CONE_BODY_WIRE_POWER, BEAL_CONE_BODY_FRAME_LE_PAY_SUM,              *)
(* BEAL_CONE_BODY_FRAME_LE_SANDWICH),                                        *)
(* Beal/beal_probe_calculus_reading_laws.ml,                                 *)
(* Beal/beal_probe_calculus_identities.ml, Beal/beal_cone.ml (the cost       *)
(* laws).                                                                    *)
(* Support lemmas of the proofs: BEAL_BOSE_SHEARS_AV_MUL, _WEIGHTED_CONGR,   *)
(* _MAP_PI, _XGROUP,                                                         *)
(* _PI_NEG, _PI_ADD, _GOOD_NEG, _GOOD_SHEAR (the two frame clauses of        *)
(* beal_pc_good), _TAP_QUERY_FRAME (BEAL_LM_BOSE_IMPL_REALIZES_TAP_QUERY at  *)
(* one index), _LE_OF_REALIZES, _EQ_OF_REALIZES, _SUP_OF_REALIZES,           *)
(* _INTERP_OF_REALIZES (the laws of realized readings with the realizations  *)
(* in front; any series), _REALIZES_DROP_TAP. The proofs also use the        *)
(* support lemmas                                                            *)
(* BEAL_BOSE_WEIGHTED_POWERS_STAGE_COORD, _AV_POS of                         *)
(* Beal/beal_bose_weighted_powers.ml.                                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_bose_weighted_powers.ml";;
needs "Beal/beal_degree_power_body.ml";;
needs "Beal/beal_probe_calculus_reading_laws.ml";;
needs "Beal/beal_probe_calculus_identities.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The scale element; the fee.                                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_BOSE_IMPL_INT_SCL = prove
 (`!p (Lm:beal_lm) s.
        beal_lm_local_model p Lm /\ &0 <= s
        ==> beal_cone_pm_scl (beal_lm_pm Lm) s IN beal_cone_pm_int (beal_lm_pm Lm)`,
  MESON_TAC[BEAL_LM_PM; BEAL_CONE_PM_SCL_MEM_INT]);;

let BEAL_LM_BOSE_IMPL_AV_SCL = prove
 (`!p (Lm:beal_lm) s.
        beal_lm_local_model p Lm
        ==> beal_cone_pm_av (beal_lm_pm Lm) (beal_cone_pm_scl (beal_lm_pm Lm) s) = exp(--s)`,
  MESON_TAC[BEAL_LM_PM; BEAL_CONE_PM_AV_SCL]);;

let beal_lm_bose_impl_fee = new_definition
 `beal_lm_bose_impl_fee (p:num) (Lm:beal_lm) (S:beal_shape) (a:real^2)
                        (c:real^2) (i:(B)beal_lm_iota) =
    &(beal_prof_shape_dim S) *
    beal_bose_cost (dist(a,c)) (--(lib_rlog (beal_lm_threshold p Lm i)))`;;

let BEAL_LM_BOSE_IMPL_TENDS_FEE = prove
 (`!p (Lm:beal_lm) S a c.
        beal_lm_local_model p Lm
        ==> ((\i. beal_lm_bose_impl_fee p Lm S a c i) ---> &0) beal_lm_u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tendsto_real] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `dist(a:real^2,c)` BEAL_BOSE_COST_TENDSTO_AT_TOP) THEN
  REWRITE_TAC[REALLIM_AT_POSINFINITY] THEN
  DISCH_THEN(MP_TAC o SPEC `e / (&(beal_prof_shape_dim S) + &1)`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LT] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_SUB_RZERO] THEN DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_LM_TENDSTO_THRESHOLD) THEN
  REWRITE_TAC[tendsto_real] THEN DISCH_THEN(MP_TAC o SPEC `exp(--b)`) THEN
  REWRITE_TAC[REAL_EXP_POS_LT; REAL_SUB_RZERO] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:(B)beal_lm_iota` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[beal_lm_bose_impl_fee; REAL_ABS_MUL; REAL_ABS_NUM] THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:(B)beal_lm_iota` o
    MATCH_MP BEAL_LM_THRESHOLD_POS) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `--(lib_rlog(beal_lm_threshold p (Lm:beal_lm) i))`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LIB_RLOG_POS; real_ge] THEN
    MATCH_MP_TAC(REAL_ARITH `l < --b ==> b <= --l`) THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP] THEN
    ASM_SIMP_TAC[LOG_MONO_LT; REAL_EXP_POS_LT] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &(beal_prof_shape_dim S) + &1` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LT] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Support lemmas of the proofs.                                             *)
(* ------------------------------------------------------------------------- *)

(* the absolute value of a product *)
let BEAL_BOSE_SHEARS_AV_MUL = prove
 (`!(L:beal_pm) u v.
        beal_cone_price_model L /\ u IN ring_carrier (beal_cone_pm_ring L) /\
        v IN ring_carrier (beal_cone_pm_ring L)
        ==> beal_cone_pm_av L (ring_mul (beal_cone_pm_ring L) u v) =
            beal_cone_pm_av L u * beal_cone_pm_av L v`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_MUL THEN
  ASM_MESON_TAC[BEAL_CONE_PM_ULTRA; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]);;

(* the weighted leg depends on the family on E only *)
let BEAL_BOSE_SHEARS_WEIGHTED_CONGR = prove
 (`!p (Lm:beal_lm) E S u x y.
        beal_lm_local_model p Lm /\ FINITE E /\ (!e. e IN E ==> x e = y e)
        ==> beal_lm_bose_impl_weighted Lm E S u x =
            beal_lm_bose_impl_weighted Lm E S u y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_bose_impl_weighted] THEN
  MATCH_MP_TAC BEAL_LM_POWER_LEG_CONGR THEN ASM_SIMP_TAC[] THEN
  ASM_MESON_TAC[BEAL_LM_PM]);;

(* the reduction of stage vectors to vectors over beal_lm_r Lm i is additive *)
let BEAL_BOSE_SHEARS_MAP_PI = prove
 (`!p (Lm:beal_lm) i S.
        beal_lm_local_model p Lm
        ==> group_homomorphism
              (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i),
               beal_prof_shape_group S (beal_lm_r Lm i))
              (beal_prof_shape_map S (beal_lm_pi Lm i))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PROF_SHAPE_MAP THEN
  ASM_MESON_TAC[BEAL_LM_BOSE_IMPL_STAGE]);;

(* ------------------------------------------------------------------------- *)
(* Changing the lifts costs the fee.                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_BOSE_IMPL_CHEAP_OF_ZERO = prove
 (`!p (Lm:beal_lm) i E S u x (v:idx->V) a c.
        beal_lm_local_model p Lm /\ FINITE E /\
        u IN beal_cone_pm_int (beal_lm_pm Lm) /\
        (!e. e IN E ==> x e IN (group_carrier (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i)))) /\
        (!e. e IN E
             ==> beal_prof_shape_map S (beal_lm_pi Lm i) (x e) =
                 group_id (beal_prof_shape_group S (beal_lm_r Lm i))) /\
        (!e e'. e IN E /\ e' IN E /\ v e = v e' ==> x e = x e')
        ==> beal_cone_body_frame_le (beal_lm_pm Lm) E
              (beal_cone_body_add (beal_lm_pm Lm) E
                 (beal_cone_body_tap (beal_lm_pm Lm) E a v)
                 (beal_cone_leg_at_site (beal_lm_pm Lm) E
                    (beal_lm_bose_impl_weighted Lm E S u x) c))
              (beal_cone_body_tap (beal_lm_pm Lm) E a v)
              (beal_lm_bose_impl_fee p Lm S a c i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  REWRITE_TAC[BEAL_LM_BOSE_IMPL_WEIGHTED_EQ] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `E:idx->bool`;
    `{d:num | d < beal_prof_shape_dim S}`;
    `\d:num. beal_cone_leg_power (beal_lm_pm (Lm:beal_lm)) E
               (\e. beal_lm_bose_impl_obs Lm S u (x e) d)`; `c:real^2`]
   BEAL_LM_BOSE_IMPL_AT_SITE_SUM) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; BEAL_CONE_LEG_POWER] THEN
  DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN
   `beal_lm_bose_impl_fee p (Lm:beal_lm) S a c i =
    sum {d:num | d < beal_prof_shape_dim S}
        (\d. beal_bose_cost (dist(a,c))
               (--(lib_rlog(beal_lm_threshold p Lm i))))`
  SUBST1_TAC THENL
   [SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT;
             beal_lm_bose_impl_fee];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CONE_BODY_FRAME_LE_PAY_SUM THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; BEAL_CONE_BODY_TAP; BEAL_CONE_LEG_AT_SITE;
               BEAL_CONE_LEG_POWER; IN_ELIM_THM] THEN
  X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_CONE_BODY_WIRE_POWER THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:(B)beal_lm_iota` o
    MATCH_MP BEAL_LM_THRESHOLD_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:(B)beal_lm_iota` o
    MATCH_MP BEAL_LM_THRESHOLD_LT) THEN
  SUBGOAL_THEN
   `!e:idx. e IN E
            ==> beal_lm_bose_impl_obs (Lm:beal_lm) S u (x e) d IN
                beal_cone_pm_int (beal_lm_pm Lm)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_LM_BOSE_IMPL_INT_OBS THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `i:(B)beal_lm_iota`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_PM_MEM_INT];
    ASM_SMT_TAC[];
    ASM_SIMP_TAC[LIB_RLOG_POS] THEN
    MATCH_MP_TAC(REAL_ARITH `l < &0 ==> &0 < --l`) THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM LOG_1] THEN
    ASM_SIMP_TAC[LOG_MONO_LT; REAL_LT_01];
    ALL_TAC] THEN
  X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[REAL_NEG_NEG; LIB_RLOG_POS; EXP_LOG] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `S:beal_shape`;
    `(x:idx->num->B) e`; `d:num`] BEAL_BOSE_WEIGHTED_POWERS_STAGE_COORD) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_pow (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) u
             (beal_prof_shape_w S d) IN beal_cone_pm_int (beal_lm_pm Lm)`
  MP_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_POW THEN
    ASM_SIMP_TAC[BEAL_CONE_PM_INT_SUBRING];
    REWRITE_TAC[BEAL_CONE_PM_MEM_INT] THEN STRIP_TAC] THEN
  ASM_SIMP_TAC[beal_lm_bose_impl_obs; BEAL_BOSE_SHEARS_AV_MUL] THEN
  SUBGOAL_THEN
   `beal_cone_pm_av (beal_lm_pm (Lm:beal_lm)) ((x:idx->num->B) e d) <=
    beal_lm_threshold p Lm i`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_lm_threshold] THEN
    MP_TAC(ISPECL
     [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `(x:idx->num->B) e d`]
     BEAL_LM_PI_EQ_ZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:idx` o check (fun th ->
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "beal_prof_shape_map")) (concl th))) THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; BEAL_PROF_SHAPE_COORD_MAP;
                    BEAL_PROF_SHAPE_COORD_ZERO] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `&1 * beal_cone_pm_av (beal_lm_pm (Lm:beal_lm)) ((x:idx->num->B) e d)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[BEAL_BOSE_WEIGHTED_POWERS_AV_POS];
    ASM_REWRITE_TAC[REAL_MUL_LID]]);;

let BEAL_LM_BOSE_IMPL_CHANGE_LIFT = prove
 (`!p (Lm:beal_lm) i E S u x y (v:idx->V) a c.
        beal_lm_local_model p Lm /\ FINITE E /\
        u IN beal_cone_pm_int (beal_lm_pm Lm) /\
        (!e. e IN E ==> x e IN (group_carrier (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i)))) /\
        (!e. e IN E ==> y e IN (group_carrier (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i)))) /\
        (!e. e IN E
             ==> beal_prof_shape_map S (beal_lm_pi Lm i) (x e) =
                 beal_prof_shape_map S (beal_lm_pi Lm i) (y e)) /\
        (!e e'. e IN E /\ e' IN E /\ v e = v e' ==> x e = x e') /\
        (!e e'. e IN E /\ e' IN E /\ v e = v e' ==> y e = y e')
        ==> beal_cone_body_frame_le (beal_lm_pm Lm) E
              (beal_cone_body_add (beal_lm_pm Lm) E
                 (beal_cone_body_tap (beal_lm_pm Lm) E a v)
                 (beal_cone_leg_at_site (beal_lm_pm Lm) E
                    (beal_lm_bose_impl_weighted Lm E S u x) c))
              (beal_cone_body_add (beal_lm_pm Lm) E
                 (beal_cone_body_tap (beal_lm_pm Lm) E a v)
                 (beal_cone_leg_at_site (beal_lm_pm Lm) E
                    (beal_lm_bose_impl_weighted Lm E S u y) c))
              (beal_lm_bose_impl_fee p Lm S a c i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ] BEAL_LM_BOSE_IMPL_WEIGHTED)) THEN
  ABBREV_TAC
   `z = \e:idx. group_mul
            (beal_prof_shape_group S (beal_lm_bose_impl_stage (Lm:beal_lm) i))
            ((x:idx->num->B) e)
            (group_inv
              (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i))
              (y e))` THEN
  SUBGOAL_THEN
   `!e:idx. e IN E
            ==> (z:idx->num->B) e IN
                group_carrier
                 (beal_prof_shape_group S
                    (beal_lm_bose_impl_stage (Lm:beal_lm) i))`
  ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `E:idx->bool`;
    `S:beal_shape`; `u:B`; `z:idx->num->B`; `v:idx->V`; `a:real^2`;
    `c:real^2`] BEAL_LM_BOSE_IMPL_CHEAP_OF_ZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `e:idx` THEN DISCH_TAC THEN EXPAND_TAC "z" THEN
      MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`;
                     `S:beal_shape`] BEAL_BOSE_SHEARS_MAP_PI) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                     MATCH_MP GROUP_HOMOMORPHISM_INV th; GROUP_INV]) THEN
      MATCH_MP_TAC GROUP_MUL_RINV THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      EXPAND_TAC "z" THEN ASM_SMT_TAC[]];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `beal_lm_bose_impl_weighted (Lm:beal_lm) E S u x SUBSET
    beal_cone_leg_add (beal_lm_pm Lm) E
      (beal_lm_bose_impl_weighted Lm E S u z)
      (beal_lm_bose_impl_weighted Lm E S u y)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `E:idx->bool`;
      `S:beal_shape`; `u:B`; `z:idx->num->B`; `y:idx->num->B`]
     BEAL_LM_BOSE_IMPL_WEIGHTED_ADD_LE) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE
     `(s:(idx->B)->bool) = t ==> t SUBSET w ==> s SUBSET w`) THEN
    MATCH_MP_TAC BEAL_BOSE_SHEARS_WEIGHTED_CONGR THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `e:idx` THEN DISCH_TAC THEN EXPAND_TAC "z" THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_RID];
    ALL_TAC] THEN
  ABBREV_TAC
   `tp = beal_cone_body_tap (beal_lm_pm (Lm:beal_lm)) E a (v:idx->V)` THEN
  SUBGOAL_THEN `beal_cone_body (beal_lm_pm (Lm:beal_lm)) E tp` ASSUME_TAC THENL
   [EXPAND_TAC "tp" THEN MATCH_MP_TAC BEAL_CONE_BODY_TAP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:idx->num->B.
        beal_cone_body (beal_lm_pm (Lm:beal_lm)) E
          (beal_cone_leg_at_site (beal_lm_pm Lm) E
             (beal_lm_bose_impl_weighted Lm E S u w) c)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC BEAL_CONE_LEG_AT_SITE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CONE_BODY_FRAME_LE_SANDWICH THEN
  EXISTS_TAC
   `beal_cone_body_add (beal_lm_pm (Lm:beal_lm)) E
      (beal_cone_body_add (beal_lm_pm Lm) E tp
         (beal_cone_leg_at_site (beal_lm_pm Lm) E
            (beal_lm_bose_impl_weighted Lm E S u z) c))
      (beal_cone_leg_at_site (beal_lm_pm Lm) E
         (beal_lm_bose_impl_weighted Lm E S u y) c)` THEN
  EXISTS_TAC
   `beal_cone_body_add (beal_lm_pm (Lm:beal_lm)) E tp
      (beal_cone_leg_at_site (beal_lm_pm Lm) E
         (beal_lm_bose_impl_weighted Lm E S u y) c)` THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_ADD; SUBSET_REFL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_BODY_FRAME_LE_ADD_RIGHT THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_ADD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_ADD_ASSOC] THEN
  MATCH_MP_TAC BEAL_CONE_SEPARATION_ADD_MONO_RIGHT THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_ADD] THEN
  ASM_SIMP_TAC[GSYM BEAL_CONE_LEG_AT_SITE_ADD] THEN
  MATCH_MP_TAC BEAL_CONE_LEG_AT_SITE_MONO THEN
  ASM_SIMP_TAC[BEAL_CONE_LEG_ADD]);;

(* ------------------------------------------------------------------------- *)
(* The query body.                                                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_BOSE_IMPL_COMAP_QUERY_BODY = prove
 (`!p (Lm:beal_lm) i E S a c s f.
        beal_lm_local_model p Lm /\ FINITE E /\ &0 <= s /\
        (!e. e IN E ==> f e IN (beal_prof_shape_x S (beal_lm_r Lm i)))
        ==> beal_cone_body_comap (beal_lm_pm Lm)
              (beal_prof_shape_x S (beal_lm_r Lm i)) E
              (beal_lm_query_body Lm S a c s i) f =
            beal_cone_body_add (beal_lm_pm Lm) E
              (beal_cone_body_tap (beal_lm_pm Lm) E a f)
              (beal_cone_leg_at_site (beal_lm_pm Lm) E
                 (beal_lm_bose_impl_weighted Lm E S
                    (beal_cone_pm_scl (beal_lm_pm Lm) s)
                    (\e. beal_lm_bose_impl_select Lm i S (f e))) c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  REWRITE_TAC[beal_lm_query_body] THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP_ADD; BEAL_CONE_BODY_TAP;
               BEAL_CONE_LEG_AT_SITE; BEAL_LM_QUERY_LEG;
               BEAL_CONE_BODY_COMAP_TAP; BEAL_CONE_LEG_COMAP_AT_SITE;
               ETA_AX] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP BEAL_LM_BOSE_IMPL_QUERY_LEG_EQ th]) THEN
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_COMAP_WEIGHTED THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `i:(B)beal_lm_iota`] THEN ASM_SIMP_TAC[]);;

let BEAL_LM_BOSE_IMPL_QUERY_BODY_LE_TAPS = prove
 (`!p (Lm:beal_lm) i S a c s.
        beal_lm_local_model p Lm
        ==> beal_lm_query_body Lm S a c s i SUBSET
            beal_cone_body_add (beal_lm_pm Lm)
              (beal_prof_shape_x S (beal_lm_r Lm i))
              (beal_cone_body_tap (beal_lm_pm Lm)
                 (beal_prof_shape_x S (beal_lm_r Lm i)) a (\x:idx. x))
              (beal_cone_body_tap (beal_lm_pm Lm)
                 (beal_prof_shape_x S (beal_lm_r Lm i)) c (\x:idx. x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  REWRITE_TAC[beal_lm_query_body] THEN
  MATCH_MP_TAC BEAL_CONE_SEPARATION_ADD_MONO_RIGHT THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_TAP; BEAL_CONE_LEG_AT_SITE;
               BEAL_LM_QUERY_LEG; GSYM BEAL_CONE_LEG_TAP_AT_SITE] THEN
  MATCH_MP_TAC BEAL_CONE_LEG_AT_SITE_MONO THEN
  ASM_SIMP_TAC[BEAL_CONE_LEG_TAP; BEAL_LM_QUERY_LEG] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP BEAL_LM_BOSE_IMPL_QUERY_LEG_EQ th]) THEN
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_LE_TAP THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Support lemmas for BEAL_LM_BOSE_IMPL_GOOD.                                *)
(* ------------------------------------------------------------------------- *)

(* the group of the carrier: closure, and the coordinates are additive *)
let BEAL_BOSE_SHEARS_XGROUP = prove
 (`!S (r:(idx)ring).
        group_homomorphism
          (beal_prof_shape_xgroup S r,beal_prof_shape_group S r)
          (beal_prof_shape_vec S r) /\
        (!e. e IN beal_prof_shape_x S r
             ==> group_inv (beal_prof_shape_xgroup S r) e IN
                 beal_prof_shape_x S r) /\
        (!e e'. e IN beal_prof_shape_x S r /\ e' IN beal_prof_shape_x S r
                ==> group_mul (beal_prof_shape_xgroup S r) e e' IN
                    beal_prof_shape_x S r)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`S:beal_shape`; `r:(idx)ring`] BEAL_PROF_SHAPE_XGROUP) THEN
  REWRITE_TAC[group_isomorphisms] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "group_carrier")) (concl th))) THEN
  SIMP_TAC[GROUP_INV; GROUP_MUL]);;

(* the chosen lifts of -e and of e + e' reduce like the opposite and the sum *)
(* of the chosen lifts                                                       *)
let BEAL_BOSE_SHEARS_PI_NEG = prove
 (`!p (Lm:beal_lm) i S e.
        beal_lm_local_model p Lm /\
        e IN beal_prof_shape_x S (beal_lm_r Lm i)
        ==> beal_prof_shape_map S (beal_lm_pi Lm i)
              (beal_lm_bose_impl_select Lm i S
                 (group_inv (beal_prof_shape_xgroup S (beal_lm_r Lm i)) e)) =
            beal_prof_shape_map S (beal_lm_pi Lm i)
              (group_inv
                 (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i))
                 (beal_lm_bose_impl_select Lm i S e))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  MP_TAC(ISPECL [`S:beal_shape`; `beal_lm_r (Lm:beal_lm) i`]
    BEAL_BOSE_SHEARS_XGROUP) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV)
    STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV o
    SPECL [`i:(B)beal_lm_iota`; `S:beal_shape`] o
    MATCH_MP BEAL_BOSE_SHEARS_MAP_PI) THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_XGROUP]);;

let BEAL_BOSE_SHEARS_PI_ADD = prove
 (`!p (Lm:beal_lm) i S e e'.
        beal_lm_local_model p Lm /\
        e IN beal_prof_shape_x S (beal_lm_r Lm i) /\
        e' IN beal_prof_shape_x S (beal_lm_r Lm i)
        ==> beal_prof_shape_map S (beal_lm_pi Lm i)
              (beal_lm_bose_impl_select Lm i S
                 (group_mul (beal_prof_shape_xgroup S (beal_lm_r Lm i))
                            e e')) =
            beal_prof_shape_map S (beal_lm_pi Lm i)
              (group_mul
                 (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i))
                 (beal_lm_bose_impl_select Lm i S e)
                 (beal_lm_bose_impl_select Lm i S e'))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  MP_TAC(ISPECL [`S:beal_shape`; `beal_lm_r (Lm:beal_lm) i`]
    BEAL_BOSE_SHEARS_XGROUP) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL)
    STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL o
    SPECL [`i:(B)beal_lm_iota`; `S:beal_shape`] o
    MATCH_MP BEAL_BOSE_SHEARS_MAP_PI) THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_XGROUP]);;

(* the clauses neg and shear of beal_pc_good for the query body              *)
let BEAL_BOSE_SHEARS_GOOD_NEG = prove
 (`!p (Lm:beal_lm) i S a c s e.
        beal_lm_local_model p Lm /\ &0 <= s /\
        beal_lm_bose_impl_fee p Lm S a c i <= e
        ==> beal_cone_body_frame_le (beal_lm_pm Lm)
              (beal_prof_shape_x S (beal_lm_r Lm i))
              (beal_cone_body_comap (beal_lm_pm Lm)
                 (beal_prof_shape_x S (beal_lm_r Lm i))
                 (beal_prof_shape_x S (beal_lm_r Lm i))
                 (beal_lm_query_body Lm S a c s i)
                 (group_inv (beal_prof_shape_xgroup S (beal_lm_r Lm i))))
              (beal_lm_query_body Lm S a c s i) e`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  SUBGOAL_THEN `FINITE (beal_prof_shape_x S (beal_lm_r (Lm:beal_lm) i))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_PROF_SHAPE_X_FINITE; BEAL_LM_FINITE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:beal_shape`; `beal_lm_r (Lm:beal_lm) i`]
    BEAL_BOSE_SHEARS_XGROUP) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_COMAP_QUERY_BODY] THEN
  REWRITE_TAC[beal_lm_query_body] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP BEAL_LM_BOSE_IMPL_QUERY_LEG_EQ th]) THEN
  (* changing the lifts of the opposites costs the fee *)
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`;
    `beal_prof_shape_x S (beal_lm_r (Lm:beal_lm) i)`; `S:beal_shape`;
    `beal_cone_pm_scl (beal_lm_pm (Lm:beal_lm)) s`;
    `\e:idx. beal_lm_bose_impl_select (Lm:beal_lm) i S
               (group_inv (beal_prof_shape_xgroup S (beal_lm_r Lm i)) e)`;
    `\e:idx. group_inv
               (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i))
               (beal_lm_bose_impl_select (Lm:beal_lm) i S e)`;
    `\x:idx. x`; `a:real^2`; `c:real^2`]
   BEAL_LM_BOSE_IMPL_CHANGE_LIFT) THEN
  ASM_SIMP_TAC[GROUP_INV; BEAL_LM_BOSE_IMPL_SELECT; BEAL_LM_BOSE_IMPL_INT_SCL;
               BEAL_BOSE_SHEARS_PI_NEG] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real` o MATCH_MP
    (REWRITE_RULE[IMP_CONJ] BEAL_CONE_BODY_FRAME_LE_MONO)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[TAUT
    `p /\ a /\ b /\ c /\ d /\ f /\ s /\ t ==> g <=>
     f ==> p /\ a /\ b /\ c /\ d /\ s /\ t ==> g`]
    BEAL_CONE_BODY_FRAME_LE_SANDWICH)) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_TAP; BEAL_CONE_LEG_AT_SITE;
               BEAL_LM_BOSE_IMPL_WEIGHTED] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_BODY_ADD_MONO THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_TAP; BEAL_CONE_LEG_AT_SITE;
                 BEAL_LM_BOSE_IMPL_WEIGHTED; SUBSET_REFL] THEN
    MATCH_MP_TAC BEAL_CONE_BODY_TAP_MONO THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    MATCH_MP_TAC BEAL_CONE_SEPARATION_ADD_MONO_RIGHT THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_TAP; BEAL_CONE_LEG_AT_SITE;
                 BEAL_LM_BOSE_IMPL_WEIGHTED] THEN
    MATCH_MP_TAC BEAL_CONE_LEG_AT_SITE_MONO THEN
    ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_WEIGHTED] THEN
    MATCH_MP_TAC BEAL_LM_BOSE_IMPL_WEIGHTED_NEG_LE THEN
    EXISTS_TAC `p:num` THEN
    ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_SELECT; BEAL_LM_BOSE_IMPL_INT_SCL]]);;

let BEAL_BOSE_SHEARS_GOOD_SHEAR = prove
 (`!p (Lm:beal_lm) i S a c s e.
        beal_lm_local_model p Lm /\ &0 <= s /\
        beal_lm_bose_impl_fee p Lm S a c i <= e
        ==> beal_cone_body_frame_le (beal_lm_pm Lm)
              (ixprod (beal_prof_shape_x S (beal_lm_r Lm i))
                      (beal_prof_shape_x S (beal_lm_r Lm i)))
              (beal_cone_body_add (beal_lm_pm Lm)
                 (ixprod (beal_prof_shape_x S (beal_lm_r Lm i))
                         (beal_prof_shape_x S (beal_lm_r Lm i)))
                 (beal_cone_body_comap (beal_lm_pm Lm)
                    (beal_prof_shape_x S (beal_lm_r Lm i))
                    (ixprod (beal_prof_shape_x S (beal_lm_r Lm i))
                            (beal_prof_shape_x S (beal_lm_r Lm i)))
                    (beal_lm_query_body Lm S a c s i) ixfst)
                 (beal_cone_body_comap (beal_lm_pm Lm)
                    (beal_prof_shape_x S (beal_lm_r Lm i))
                    (ixprod (beal_prof_shape_x S (beal_lm_r Lm i))
                            (beal_prof_shape_x S (beal_lm_r Lm i)))
                    (beal_lm_query_body Lm S a c s i)
                    (\p. group_mul (beal_prof_shape_xgroup S (beal_lm_r Lm i))
                                   (ixfst p) (ixsnd p))))
              (beal_cone_body_add (beal_lm_pm Lm)
                 (ixprod (beal_prof_shape_x S (beal_lm_r Lm i))
                         (beal_prof_shape_x S (beal_lm_r Lm i)))
                 (beal_cone_body_comap (beal_lm_pm Lm)
                    (beal_prof_shape_x S (beal_lm_r Lm i))
                    (ixprod (beal_prof_shape_x S (beal_lm_r Lm i))
                            (beal_prof_shape_x S (beal_lm_r Lm i)))
                    (beal_lm_query_body Lm S a c s i) ixfst)
                 (beal_cone_body_comap (beal_lm_pm Lm)
                    (beal_prof_shape_x S (beal_lm_r Lm i))
                    (ixprod (beal_prof_shape_x S (beal_lm_r Lm i))
                            (beal_prof_shape_x S (beal_lm_r Lm i)))
                    (beal_lm_query_body Lm S a c s i) ixsnd))
              e`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ] BEAL_LM_BOSE_IMPL_WEIGHTED)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ] BEAL_LM_BOSE_IMPL_CLOSED_WEIGHTED)) THEN
  SUBGOAL_THEN `FINITE (beal_prof_shape_x S (beal_lm_r (Lm:beal_lm) i))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_PROF_SHAPE_X_FINITE; BEAL_LM_FINITE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:beal_shape`; `beal_lm_r (Lm:beal_lm) i`]
    BEAL_BOSE_SHEARS_XGROUP) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `beal_cone_pm_scl (beal_lm_pm (Lm:beal_lm)) s IN
    beal_cone_pm_int (beal_lm_pm Lm)`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_INT_SCL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e:idx. e IN beal_prof_shape_x S (beal_lm_r (Lm:beal_lm) i)
            ==> beal_lm_bose_impl_select Lm i S e IN
                group_carrier
                 (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_LM_BOSE_IMPL_SELECT THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `X = beal_prof_shape_x S (beal_lm_r (Lm:beal_lm) i)` THEN
  ABBREV_TAC `G = beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)` THEN
  ABBREV_TAC `scl = beal_cone_pm_scl (beal_lm_pm (Lm:beal_lm)) s` THEN
  SUBGOAL_THEN
   `FINITE (ixprod X X) /\
    (!q. q IN ixprod X X ==> ixfst q IN X) /\
    (!q. q IN ixprod X X ==> ixsnd q IN X) /\
    (!q. q IN ixprod X X
         ==> group_mul (G:(idx)group) (ixfst q) (ixsnd q) IN X)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD] THEN
    ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `ixprod (X:idx->bool) X`;
    `S:beal_shape`; `a:real^2`; `c:real^2`; `s:real`; `ixfst`]
   BEAL_LM_BOSE_IMPL_COMAP_QUERY_BODY) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `ixprod (X:idx->bool) X`;
    `S:beal_shape`; `a:real^2`; `c:real^2`; `s:real`; `ixsnd`]
   BEAL_LM_BOSE_IMPL_COMAP_QUERY_BODY) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `ixprod (X:idx->bool) X`;
    `S:beal_shape`; `a:real^2`; `c:real^2`; `s:real`;
    `\q:idx. group_mul (G:(idx)group) (ixfst q) (ixsnd q)`]
   BEAL_LM_BOSE_IMPL_COMAP_QUERY_BODY) THEN
  ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ABBREV_TAC `XX = ixprod (X:idx->bool) X` THEN
  ABBREV_TAC
   `t1 = beal_cone_body_tap (beal_lm_pm (Lm:beal_lm)) XX a ixfst` THEN
  ABBREV_TAC
   `t2 = beal_cone_body_tap (beal_lm_pm (Lm:beal_lm)) XX a ixsnd` THEN
  ABBREV_TAC
   `tm = beal_cone_body_tap (beal_lm_pm (Lm:beal_lm)) XX a
           (\q:idx. group_mul (G:(idx)group) (ixfst q) (ixsnd q))` THEN
  ABBREV_TAC
   `tid = beal_cone_body_tap (beal_lm_pm (Lm:beal_lm)) XX a (\x:idx. x)` THEN
  ABBREV_TAC
   `w1 = beal_lm_bose_impl_weighted (Lm:beal_lm) XX S scl
           (\e. beal_lm_bose_impl_select Lm i S (ixfst e))` THEN
  ABBREV_TAC
   `w2 = beal_lm_bose_impl_weighted (Lm:beal_lm) XX S scl
           (\e. beal_lm_bose_impl_select Lm i S (ixsnd e))` THEN
  ABBREV_TAC
   `wm = beal_lm_bose_impl_weighted (Lm:beal_lm) XX S scl
           (\e. beal_lm_bose_impl_select Lm i S
                  (group_mul (G:(idx)group) (ixfst e) (ixsnd e)))` THEN
  ABBREV_TAC
   `ws = beal_lm_bose_impl_weighted (Lm:beal_lm) XX S scl
           (\e. group_mul
                  (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i))
                  (beal_lm_bose_impl_select Lm i S (ixfst e))
                  (beal_lm_bose_impl_select Lm i S (ixsnd e)))` THEN
  SUBGOAL_THEN
   `beal_cone_body (beal_lm_pm (Lm:beal_lm)) XX t1 /\
    beal_cone_body (beal_lm_pm Lm) XX t2 /\
    beal_cone_body (beal_lm_pm Lm) XX tm /\
    beal_cone_body (beal_lm_pm Lm) XX tid /\
    beal_cone_leg (beal_lm_pm Lm) XX w1 /\
    beal_cone_leg (beal_lm_pm Lm) XX w2 /\
    beal_cone_leg (beal_lm_pm Lm) XX wm /\
    beal_cone_leg (beal_lm_pm Lm) XX ws /\
    beal_cone_leg_closed (beal_lm_pm Lm) XX w1 /\
    beal_cone_leg_closed (beal_lm_pm Lm) XX w2`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t1"; "t2"; "tm"; "tid"; "w1"; "w2"; "wm"; "ws"] THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_TAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_body (beal_lm_pm (Lm:beal_lm)) XX
      (beal_cone_leg_at_site (beal_lm_pm Lm) XX w1 c) /\
    beal_cone_body (beal_lm_pm Lm) XX
      (beal_cone_leg_at_site (beal_lm_pm Lm) XX w2 c) /\
    beal_cone_body (beal_lm_pm Lm) XX
      (beal_cone_leg_at_site (beal_lm_pm Lm) XX wm c) /\
    beal_cone_body (beal_lm_pm Lm) XX
      (beal_cone_leg_at_site (beal_lm_pm Lm) XX ws c)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC BEAL_CONE_LEG_AT_SITE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* changing the lifts of the sums *)
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `XX:idx->bool`;
    `S:beal_shape`; `scl:B`;
    `\e:idx. beal_lm_bose_impl_select (Lm:beal_lm) i S
               (group_mul (G:(idx)group) (ixfst e) (ixsnd e))`;
    `\e:idx. group_mul
               (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i))
               (beal_lm_bose_impl_select (Lm:beal_lm) i S (ixfst e))
               (beal_lm_bose_impl_select Lm i S (ixsnd e))`;
    `\x:idx. x`; `a:real^2`; `c:real^2`]
   BEAL_LM_BOSE_IMPL_CHANGE_LIFT) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN ANTS_TAC THENL
   [X_GEN_TAC `q:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`;
                   `S:beal_shape`; `ixfst (q:idx)`; `ixsnd (q:idx)`]
      BEAL_BOSE_SHEARS_PI_ADD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real` o MATCH_MP
    (REWRITE_RULE[IMP_CONJ] BEAL_CONE_BODY_FRAME_LE_MONO)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_lm_pm (Lm:beal_lm)`; `XX:idx->bool`;
    `beal_cone_leg_at_site (beal_lm_pm (Lm:beal_lm)) XX w1 c`;
    `beal_cone_body_add (beal_lm_pm (Lm:beal_lm)) XX tid
       (beal_cone_leg_at_site (beal_lm_pm Lm) XX wm c)`;
    `beal_cone_body_add (beal_lm_pm (Lm:beal_lm)) XX tid
       (beal_cone_leg_at_site (beal_lm_pm Lm) XX ws c)`; `e:real`]
   BEAL_CONE_BODY_FRAME_LE_ADD_LEFT) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_ADD] THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_CONE_BODY_FRAME_LE_SANDWICH THEN
  FIRST_ASSUM(fun th -> MAP_EVERY EXISTS_TAC
    [lhand(rator(concl th)); rand(rator(concl th))]) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_ADD] THEN CONJ_TAC THENL
   [(* (t1 + A1) + (tm + Am) <= A1 + (tid + Am) *)
    MP_TAC(ISPECL
     [`beal_lm_pm (Lm:beal_lm)`; `XX:idx->bool`;
      `t1:((real^2)layout#(idx->idx->B))->bool`;
      `beal_cone_leg_at_site (beal_lm_pm (Lm:beal_lm)) XX w1 c`;
      `tm:((real^2)layout#(idx->idx->B))->bool`;
      `beal_cone_leg_at_site (beal_lm_pm (Lm:beal_lm)) XX wm c`]
     BEAL_CONE_LIMIT_ADD4) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL
     [`beal_lm_pm (Lm:beal_lm)`; `XX:idx->bool`;
      `beal_cone_leg_at_site (beal_lm_pm (Lm:beal_lm)) XX w1 c`;
      `tid:((real^2)layout#(idx->idx->B))->bool`;
      `beal_cone_leg_at_site (beal_lm_pm (Lm:beal_lm)) XX wm c`]
     BEAL_PC_BODY_ADD_LCOMM) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC BEAL_CONE_BODY_ADD_MONO THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_ADD] THEN
    MP_TAC(ISPECL
     [`beal_lm_pm (Lm:beal_lm)`; `XX:idx->bool`; `a:real^2`; `\x:idx. x`]
     BEAL_CONE_BODY_TAP_ADD_SELF) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC BEAL_CONE_SEPARATION_ADD_MONO2 THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXPAND_TAC ["t1"; "tm"; "tid"] THEN CONJ_TAC THEN
    MATCH_MP_TAC BEAL_CONE_BODY_TAP_MONO THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    (* A1 + (tid + As) <= (t1 + A1) + (t2 + A2) *)
    MP_TAC(ISPECL
     [`beal_lm_pm (Lm:beal_lm)`; `XX:idx->bool`;
      `t1:((real^2)layout#(idx->idx->B))->bool`;
      `beal_cone_leg_at_site (beal_lm_pm (Lm:beal_lm)) XX w1 c`;
      `t2:((real^2)layout#(idx->idx->B))->bool`;
      `beal_cone_leg_at_site (beal_lm_pm (Lm:beal_lm)) XX w2 c`]
     BEAL_CONE_LIMIT_ADD4) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL
     [`beal_lm_pm (Lm:beal_lm)`; `XX:idx->bool`;
      `beal_cone_leg_at_site (beal_lm_pm (Lm:beal_lm)) XX w1 c`;
      `tid:((real^2)layout#(idx->idx->B))->bool`;
      `beal_cone_leg_at_site (beal_lm_pm (Lm:beal_lm)) XX ws c`]
     BEAL_PC_BODY_ADD_LCOMM) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC BEAL_CONE_SEPARATION_ADD_MONO2 THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_ADD] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`beal_lm_pm (Lm:beal_lm)`; `XX:idx->bool`; `a:real^2`; `ixfst`;
        `ixsnd`] BEAL_CONE_BODY_TAP_PAIR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      EXPAND_TAC "tid" THEN MATCH_MP_TAC BEAL_CONE_BODY_TAP_MONO THEN
      ASM_REWRITE_TAC[PAIR_EQ] THEN EXPAND_TAC "XX" THEN
      MESON_TAC[TR_BASIC_IXPROD_FST_SND];
      ASM_SIMP_TAC[GSYM BEAL_CONE_LEG_AT_SITE_ADD] THEN
      MATCH_MP_TAC BEAL_CONE_LEG_AT_SITE_MONO THEN
      ASM_SIMP_TAC[BEAL_CONE_LEG_ADD] THEN
      MATCH_MP_TAC BEAL_CONE_LEG_CLOSED_ADD_LE THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC BEAL_CONE_LEG_CLOSED_ADD THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC BEAL_CONE_LEG_LE_ADD_LEFT THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `XX:idx->bool`;
          `S:beal_shape`; `scl:B`;
          `\e:idx. beal_lm_bose_impl_select (Lm:beal_lm) i S (ixfst e)`;
          `\e:idx. beal_lm_bose_impl_select (Lm:beal_lm) i S (ixsnd e)`]
         BEAL_LM_BOSE_IMPL_WEIGHTED_ADD_LE) THEN
        ASM_SIMP_TAC[]]]]);;

let BEAL_LM_BOSE_IMPL_GOOD = prove
 (`!p (Lm:beal_lm) i S a c s e.
        beal_lm_local_model p Lm /\ &0 <= s /\
        beal_lm_bose_impl_fee p Lm S a c i <= e
        ==> beal_pc_good (beal_lm_pm Lm)
              (beal_prof_shape_xgroup S (beal_lm_r Lm i))
              (beal_lm_query_body Lm S a c s i) e`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  REWRITE_TAC[beal_pc_good; BEAL_PROF_SHAPE_XGROUP] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[beal_lm_query_body] THEN
    MATCH_MP_TAC BEAL_CONE_BODY_SEP_ADD_RIGHT THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_TAP; BEAL_CONE_BODY_SEP_TAP;
                 BEAL_CONE_LEG_AT_SITE; BEAL_LM_QUERY_LEG];
    EXISTS_TAC `{a:real^2} UNION {c}` THEN
    ASM_SIMP_TAC[FINITE_UNION; FINITE_SING; BEAL_CONE_BODY_TAPS_UNION;
                 BEAL_CONE_BODY_TAPS_SINGLETON;
                 BEAL_LM_BOSE_IMPL_QUERY_BODY_LE_TAPS];
    MATCH_MP_TAC BEAL_BOSE_SHEARS_GOOD_NEG THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC BEAL_BOSE_SHEARS_GOOD_SHEAR THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[]]);;

let BEAL_LM_BOSE_IMPL_VALID_QUERY = prove
 (`!p (Lm:beal_lm) S a c s.
        beal_lm_local_model p Lm /\ &0 <= s
        ==> beal_pc_valid (beal_lm_series Lm)
              (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
              (beal_lm_query_body Lm S a c s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_pc_valid; BEAL_LM_SERIES_CLAUSES] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `S:beal_shape`; `a:real^2`;
                 `c:real^2`] BEAL_LM_BOSE_IMPL_TENDS_FEE) THEN
  ASM_REWRITE_TAC[tendsto_real] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:(B)beal_lm_iota` THEN REWRITE_TAC[REAL_SUB_RZERO] THEN
  DISCH_TAC THEN MATCH_MP_TAC BEAL_LM_BOSE_IMPL_GOOD THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The query probes: shift, restriction, readings.                           *)
(* ------------------------------------------------------------------------- *)

(* A law of beal_lm_query_laws (Beal/beal_bose.ml) *)
let BEAL_LM_BOSE_IMPL_SHIFT_QUERY = prove
 (`!p (Lm:beal_lm) si S a c s d.
        beal_lm_local_model p Lm /\
        &0 <= s
        ==> beal_pc_probe_shift (beal_lm_series Lm) si
              (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
              (beal_lm_query Lm si S a c s) d =
            beal_lm_query Lm si S (a + d) (c + d) s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  REWRITE_TAC[beal_lm_query; beal_pc_probe_shift] THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `beal_lm_query_body (Lm:beal_lm) S a c s`;
    `\i:(B)beal_lm_iota. (d:real^2)`]
   BEAL_PC_PROBE_SHIFT_SEQ_OF_BODY) THEN
  ASM_SIMP_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_PROF_SHAPE_XGROUP;
               BEAL_LM_QUERY_BODY; BEAL_LM_BOSE_IMPL_VALID_QUERY] THEN
  DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `i:(B)beal_lm_iota` THEN REWRITE_TAC[beal_lm_query_body] THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_ADD_SHIFT; BEAL_CONE_BODY_TAP;
               BEAL_CONE_LEG_AT_SITE; BEAL_LM_QUERY_LEG;
               BEAL_CONE_BODY_SHIFT_TAP; BEAL_CONE_LEG_SHIFT_AT_SITE]);;

(* A law of beal_lm_query_laws (Beal/beal_bose.ml) *)
let BEAL_LM_BOSE_IMPL_RES_QUERY = prove
 (`!p (Lm:beal_lm) si sj S a c s.
        beal_lm_local_model p Lm /\
        &0 <= s /\
        beal_cone_sector_le sj si
        ==> beal_pc_probe_res (beal_lm_series Lm) si
              (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
              (beal_lm_query Lm si S a c s) sj =
            beal_lm_query Lm sj S a c s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_query] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_RES_OF_BODY THEN
  ASM_REWRITE_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_PROF_SHAPE_XGROUP] THEN
  ASM_SMT_TAC[BEAL_LM_SERIES; BEAL_LM_QUERY_GROUPS; BEAL_LM_QUERY_BODY;
                BEAL_LM_BOSE_IMPL_VALID_QUERY]);;

let BEAL_LM_BOSE_IMPL_REALIZES_QUERY_BODY = prove
 (`!p (Lm:beal_lm) si S a c s A f.
        beal_lm_local_model p Lm /\ &0 <= s /\ beal_pc_envs A /\
        (!i z. z IN (beal_cone_env_carrier (A i))
               ==> f i z IN (beal_prof_shape_x S (beal_lm_r Lm i))) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) beal_lm_u
        ==> beal_pc_read_realizes (beal_lm_series Lm) A
              (beal_pc_probe_read (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) A
                 (beal_lm_query Lm si S a c s) f)
              (\i. beal_cone_body_comap (beal_lm_pm Lm)
                     (beal_prof_shape_x S (beal_lm_r Lm i))
                     (beal_cone_env_carrier (A i))
                     (beal_lm_query_body Lm S a c s i) (f i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_query] THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `A:(B)beal_lm_iota->beal_env`;
    `beal_lm_query_body (Lm:beal_lm) S a c s`;
    `f:(B)beal_lm_iota->idx->idx`]
   BEAL_PC_PROBE_REALIZES_READ_OF_BODY) THEN
  ASM_REWRITE_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_PROF_SHAPE_XGROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[BEAL_LM_SERIES; BEAL_LM_QUERY_GROUPS; BEAL_LM_QUERY_BODY;
                BEAL_LM_BOSE_IMPL_VALID_QUERY]);;

(* ------------------------------------------------------------------------- *)
(* Support lemmas for the readings.                                          *)
(* ------------------------------------------------------------------------- *)

(* the two frame inequalities of BEAL_LM_BOSE_IMPL_REALIZES_TAP_QUERY at one *)
(* index                                                                     *)
let BEAL_BOSE_SHEARS_TAP_QUERY_FRAME = prove
 (`!p (Lm:beal_lm) i E S a c s u f x (v:idx->V) e.
        beal_lm_local_model p Lm /\ FINITE E /\ &0 <= s /\
        u IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm)) /\
        beal_cone_pm_av (beal_lm_pm Lm) u = exp(--s) /\
        (!z. z IN E ==> f z IN beal_prof_shape_x S (beal_lm_r Lm i)) /\
        (!z. z IN E
             ==> x z IN
                 group_carrier
                  (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i))) /\
        (!z. z IN E
             ==> beal_prof_shape_map S (beal_lm_pi Lm i) (x z) =
                 beal_prof_shape_vec S (beal_lm_r Lm i) (f z)) /\
        (!z w. z IN E /\ w IN E /\ v z = v w ==> x z = x w) /\
        beal_lm_bose_impl_fee p Lm S a c i <= e
        ==> beal_cone_body_frame_le (beal_lm_pm Lm) E
              (beal_cone_body_add (beal_lm_pm Lm) E
                 (beal_cone_body_tap (beal_lm_pm Lm) E a v)
                 (beal_cone_body_comap (beal_lm_pm Lm)
                    (beal_prof_shape_x S (beal_lm_r Lm i)) E
                    (beal_lm_query_body Lm S a c s i) f))
              (beal_cone_body_add (beal_lm_pm Lm) E
                 (beal_cone_body_tap (beal_lm_pm Lm) E a v)
                 (beal_cone_leg_at_site (beal_lm_pm Lm) E
                    (beal_lm_bose_impl_weighted Lm E S u x) c))
              e /\
            beal_cone_body_frame_le (beal_lm_pm Lm) E
              (beal_cone_body_add (beal_lm_pm Lm) E
                 (beal_cone_body_tap (beal_lm_pm Lm) E a v)
                 (beal_cone_leg_at_site (beal_lm_pm Lm) E
                    (beal_lm_bose_impl_weighted Lm E S u x) c))
              (beal_cone_body_add (beal_lm_pm Lm) E
                 (beal_cone_body_tap (beal_lm_pm Lm) E a v)
                 (beal_cone_body_comap (beal_lm_pm Lm)
                    (beal_prof_shape_x S (beal_lm_r Lm i)) E
                    (beal_lm_query_body Lm S a c s i) f))
              e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  SUBGOAL_THEN
   `beal_lm_bose_impl_weighted (Lm:beal_lm) E S u x =
    beal_lm_bose_impl_weighted Lm E S (beal_cone_pm_scl (beal_lm_pm Lm) s) x`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC BEAL_LM_BOSE_IMPL_WEIGHTED_CONGR THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `i:(B)beal_lm_iota`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_COMAP_QUERY_BODY] THEN
  SUBGOAL_THEN
   `!z w:idx. z IN E /\ w IN E /\ (v:idx->V) z = v w ==> (f:idx->idx) z = f w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`S:beal_shape`; `beal_lm_r (Lm:beal_lm) i`;
                   `(f:idx->idx) z`] BEAL_PROF_SHAPE_CODE_VEC) THEN
    MP_TAC(ISPECL [`S:beal_shape`; `beal_lm_r (Lm:beal_lm) i`;
                   `(f:idx->idx) w`] BEAL_PROF_SHAPE_CODE_VEC) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM(CONJUNCT2 th)]) THEN
    AP_TERM_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_body_add (beal_lm_pm (Lm:beal_lm)) E
      (beal_cone_body_tap (beal_lm_pm Lm) E a (v:idx->V))
      (beal_cone_body_tap (beal_lm_pm Lm) E a (f:idx->idx)) =
    beal_cone_body_tap (beal_lm_pm Lm) E a v`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_LE_ADD; BEAL_CONE_BODY_TAP] THEN
    MP_TAC(ISPECL
     [`beal_lm_pm (Lm:beal_lm)`; `E:idx->bool`; `a:real^2`; `v:idx->V`]
     BEAL_CONE_BODY_TAP_ADD_SELF) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC BEAL_CONE_SEPARATION_ADD_MONO_RIGHT THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_TAP] THEN
    MATCH_MP_TAC BEAL_CONE_BODY_TAP_MONO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM BEAL_CONE_BODY_ADD_ASSOC; BEAL_CONE_BODY_TAP] THEN
  (* the lifts x and the chosen lifts of f: the fee, in both directions *)
  CONJ_TAC THEN MATCH_MP_TAC BEAL_CONE_BODY_FRAME_LE_MONO THEN
  EXISTS_TAC `beal_lm_bose_impl_fee p (Lm:beal_lm) S a c i` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_LM_BOSE_IMPL_CHANGE_LIFT THEN
  ASM_SIMP_TAC[] THEN ASM_SMT_TAC[]);;

(* BEAL_PC_READ_REALIZES_LE, BEAL_PC_READ_REALIZES_SUP and                    *)
(* BEAL_PC_READ_INTERP_OF_SLIDE with the realizations in front, and the      *)
(* equality of two readings with eventually equal bodies: applied to the     *)
(* realizations at hand, they find the series, the environments and the      *)
(* bodies                                                                    *)
let BEAL_BOSE_SHEARS_LE_OF_REALIZES = prove
 (`!(L:beal_series) A R S b c.
        beal_pc_read_realizes L A R b /\ beal_pc_read_realizes L A S c
        ==> beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S /\
            (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (b i)) /\
            (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (c i)) /\
            eventually (\i. b i SUBSET c i) (FST L)
            ==> beal_pc_read_le R S`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_READ_REALIZES_LE THEN
  ASM_MESON_TAC[]);;

let BEAL_BOSE_SHEARS_EQ_OF_REALIZES = prove
 (`!(L:beal_series) A R S b c.
        beal_pc_read_realizes L A R b /\ beal_pc_read_realizes L A S c
        ==> beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S /\
            (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (b i)) /\
            (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (c i)) /\
            eventually (\i. b i = c i) (FST L)
            ==> R = S`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_READ_LE_ANTISYM THEN
  CONJ_TAC THEN MATCH_MP_TAC BEAL_PC_READ_REALIZES_LE THENL
   [MAP_EVERY EXISTS_TAC
     [`L:beal_series`; `A:I->beal_env`; `b:I->beal_body`; `c:I->beal_body`];
    MAP_EVERY EXISTS_TAC
     [`L:beal_series`; `A:I->beal_env`; `c:I->beal_body`; `b:I->beal_body`]] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
    EVENTUALLY_MONO)) THEN
  SIMP_TAC[SUBSET_REFL]);;

let BEAL_BOSE_SHEARS_SUP_OF_REALIZES = prove
 (`!(L:beal_series) A R S b c.
        beal_pc_read_realizes L A R b /\ beal_pc_read_realizes L A S c
        ==> beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S /\
            (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (b i)) /\
            (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (c i))
            ==> beal_pc_read_realizes L A (beal_pc_read_sup R S)
                  (\i. beal_cone_body_add (SND L i) (beal_cone_env_carrier (A i))
                         (b i) (c i))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_READ_REALIZES_SUP THEN
  ASM_REWRITE_TAC[]);;

let BEAL_BOSE_SHEARS_INTERP_OF_REALIZES = prove
 (`!(L:beal_series) A R S Rm b c bm t.
        beal_pc_read_realizes L A R b /\ beal_pc_read_realizes L A S c /\
        beal_pc_read_realizes L A Rm bm
        ==> beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S /\
            beal_pc_read L A Rm /\
            (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (b i)) /\
            (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (c i)) /\
            (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (bm i)) /\
            eventually
             (\i. beal_cone_body_slide (SND L i) t (beal_cone_env_carrier (A i))
                    (b i) (c i) (bm i)) (FST L)
            ==> beal_pc_read_interp L A t R S Rm`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_READ_INTERP_OF_SLIDE THEN
  ASM_MESON_TAC[]);;

(* a reading realized together with a tap at the floor 0 is realized alone   *)
let BEAL_BOSE_SHEARS_REALIZES_DROP_TAP = prove
 (`!(L:beal_series) A R b (g:I->idx->V).
        beal_pc_series L /\ beal_pc_envs A /\ beal_pc_read L A R /\
        (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (b i)) /\
        beal_pc_read_realizes L A
          (beal_pc_read_sup (beal_pc_read_tap L A (vec 0) g) R)
          (\i. beal_cone_body_add (SND L i) (beal_cone_env_carrier (A i))
                 (beal_cone_body_tap (SND L i) (beal_cone_env_carrier (A i))
                    (vec 0) (g i))
                 (b i))
        ==> beal_pc_read_realizes L A R b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:beal_series`; `A:I->beal_env`; `R:beal_probe`;
                 `b:I->beal_body`; `g:I->idx->V`]
    BEAL_PC_READ_REALIZES_ADD_TAP_ZERO_IFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "beal_pc_read_sup")) (concl th))) THEN
  MP_TAC(ISPECL [`L:beal_series`; `A:I->beal_env`; `g:I->idx->V`]
    BEAL_PC_READ_TAP_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_READ_BOT_SUP]);;

let BEAL_LM_BOSE_IMPL_REALIZES_TAP_QUERY = prove
 (`!p (Lm:beal_lm) si S a c s u A f x (v:(B)beal_lm_iota->idx->V).
        beal_lm_local_model p Lm /\ &0 <= s /\
        u IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm)) /\
        beal_cone_pm_av (beal_lm_pm Lm) u = exp(--s) /\ beal_pc_envs A /\
        (!i z. z IN (beal_cone_env_carrier (A i))
               ==> f i z IN (beal_prof_shape_x S (beal_lm_r Lm i))) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) beal_lm_u /\
        (!i z. z IN (beal_cone_env_carrier (A i))
               ==> x i z IN
                   (group_carrier (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i)))) /\
        eventually
         (\i. !z. z IN (beal_cone_env_carrier (A i))
                  ==> beal_prof_shape_map S (beal_lm_pi Lm i) (x i z) =
                      beal_prof_shape_vec S (beal_lm_r Lm i) (f i z))
         beal_lm_u /\
        eventually
         (\i. !z w. z IN (beal_cone_env_carrier (A i)) /\
                    w IN (beal_cone_env_carrier (A i)) /\ v i z = v i w
                    ==> x i z = x i w)
         beal_lm_u
        ==> beal_pc_read_realizes (beal_lm_series Lm) A
              (beal_pc_read_sup
                 (beal_pc_read_tap (beal_lm_series Lm) A a v)
                 (beal_pc_probe_read (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) A
                    (beal_lm_query Lm si S a c s) f))
              (\i. beal_cone_body_add (beal_lm_pm Lm) (beal_cone_env_carrier (A i))
                     (beal_cone_body_tap (beal_lm_pm Lm) (beal_cone_env_carrier (A i))
                        a (v i))
                     (beal_cone_leg_at_site (beal_lm_pm Lm) (beal_cone_env_carrier (A i))
                        (beal_lm_bose_impl_weighted Lm (beal_cone_env_carrier (A i))
                           S u (x i)) c))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM] o
    GEN_REWRITE_RULE I [beal_pc_envs]) THEN
  (* the tap and the body of the query realize the sup of the two readings *)
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `a:real^2`;
    `c:real^2`; `s:real`; `A:(B)beal_lm_iota->beal_env`;
    `f:(B)beal_lm_iota->idx->idx`] BEAL_LM_BOSE_IMPL_REALIZES_QUERY_BODY) THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `A:(B)beal_lm_iota->beal_env`;
    `a:real^2`; `v:(B)beal_lm_iota->idx->V`] BEAL_PC_READ_REALIZES_TAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun rt -> DISCH_THEN(fun rq ->
    MP_TAC(MATCH_MP BEAL_BOSE_SHEARS_SUP_OF_REALIZES (CONJ rt rq)))) THEN
  ASM_SIMP_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_PC_READ_TAP; BEAL_PC_PROBE_READ;
               BEAL_PROF_SHAPE_XGROUP; BEAL_CONE_BODY_TAP;
               BEAL_CONE_BODY_COMAP; BEAL_LM_QUERY_BODY] THEN
  (* the frame between that body and the body of the weighted leg *)
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[TAUT
    `a /\ b /\ c /\ d /\ e /\ f ==> g <=> e ==> a /\ b /\ c /\ d /\ f ==> g`]
    BEAL_PC_READ_REALIZES_OF_FRAME)) THEN
  ASM_SIMP_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_PC_READ_SUP; BEAL_PC_READ_TAP;
               BEAL_PC_PROBE_READ; BEAL_PROF_SHAPE_XGROUP; BEAL_CONE_BODY_ADD;
               BEAL_CONE_BODY_TAP; BEAL_CONE_BODY_COMAP; BEAL_LM_QUERY_BODY] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `S:beal_shape`; `a:real^2`;
                 `c:real^2`] BEAL_LM_BOSE_IMPL_TENDS_FEE) THEN
  ASM_REWRITE_TAC[tendsto_real] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN
  ASM_REWRITE_TAC[REAL_SUB_RZERO] THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
    EVENTUALLY_MP))) THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:(B)beal_lm_iota` THEN
  REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC BEAL_BOSE_SHEARS_TAP_QUERY_FRAME THEN
  EXISTS_TAC `p:num` THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* Realize a reading (floor 0) using weights on any stage lifts              *)
let BEAL_LM_BOSE_IMPL_REALIZES_WEIGHTED = prove
 (`!p (Lm:beal_lm) si S c s u A f x.
        beal_lm_local_model p Lm /\ &0 <= s /\
        u IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm)) /\
        beal_cone_pm_av (beal_lm_pm Lm) u = exp(--s) /\ beal_pc_envs A /\
        (!i z. z IN (beal_cone_env_carrier (A i))
               ==> f i z IN (beal_prof_shape_x S (beal_lm_r Lm i))) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) beal_lm_u /\
        (!i z. z IN (beal_cone_env_carrier (A i))
               ==> x i z IN
                   (group_carrier (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i)))) /\
        eventually
         (\i. !z. z IN (beal_cone_env_carrier (A i))
                  ==> beal_prof_shape_map S (beal_lm_pi Lm i) (x i z) =
                      beal_prof_shape_vec S (beal_lm_r Lm i) (f i z))
         beal_lm_u
        ==> beal_pc_read_realizes (beal_lm_series Lm) A
              (beal_pc_probe_read (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) A
                 (beal_lm_query Lm si S (vec 0) c s) f)
              (\i. beal_cone_leg_at_site (beal_lm_pm Lm) (beal_cone_env_carrier (A i))
                     (beal_lm_bose_impl_weighted Lm (beal_cone_env_carrier (A i))
                        S u (x i)) c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM] o
    GEN_REWRITE_RULE I [beal_pc_envs]) THEN
  MATCH_MP_TAC(REWRITE_RULE[BEAL_LM_SERIES_CLAUSES]
   (ISPEC `beal_lm_series (Lm:beal_lm)`
     (INST_TYPE [`:num->B`,`:V`] BEAL_BOSE_SHEARS_REALIZES_DROP_TAP))) THEN
  EXISTS_TAC `x:(B)beal_lm_iota->idx->num->B` THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_READ; BEAL_PROF_SHAPE_XGROUP] THEN
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_REALIZES_TAP_QUERY THEN
  EXISTS_TAC `p:num` THEN ASM_SIMP_TAC[ALWAYS_EVENTUALLY]);;

(* ------------------------------------------------------------------------- *)
(* Stage approximations; the two reading laws of the scalar query.           *)
(* ------------------------------------------------------------------------- *)

(* A stage element matching x if available *)
let beal_lm_bose_impl_approx_stage = new_definition
 `beal_lm_bose_impl_approx_stage (Lm:beal_lm) (i:(B)beal_lm_iota) (x:B) =
    if x IN beal_lm_s Lm i then x
    else ring_0 (beal_cone_pm_ring (beal_lm_pm Lm))`;;

(* typing of beal_lm_bose_impl_approx_stage *)
let BEAL_LM_BOSE_IMPL_APPROX_STAGE = prove
 (`!p (Lm:beal_lm) i x.
        beal_lm_local_model p Lm
        ==> beal_lm_bose_impl_approx_stage Lm i x IN beal_lm_s Lm i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_bose_impl_approx_stage] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IN_SUBRING_0 THEN ASM_MESON_TAC[BEAL_LM_S_SUBRING]);;

let BEAL_LM_BOSE_IMPL_APPROX_STAGE_VAL = prove
 (`!(Lm:beal_lm) i y.
        y IN beal_lm_s Lm i ==> beal_lm_bose_impl_approx_stage Lm i y = y`,
  SIMP_TAC[beal_lm_bose_impl_approx_stage]);;

let BEAL_LM_BOSE_IMPL_PI_APPROX_STAGE = prove
 (`!(Lm:beal_lm) i y.
        y IN beal_lm_s Lm i
        ==> beal_lm_pi Lm i (beal_lm_bose_impl_approx_stage Lm i y) =
            beal_lm_red Lm i y`,
  SIMP_TAC[beal_lm_bose_impl_approx_stage; BEAL_LM_RED_OF_MEM]);;

(* A law of beal_lm_query_laws (Beal/beal_bose.ml) *)
let BEAL_LM_BOSE_IMPL_REALIZES_TAP_SUP_READ_ASK = prove
 (`!p (Lm:beal_lm) si a c s u A x.
        beal_lm_local_model p Lm /\
        beal_pc_envs A /\
        eventually
         (\i. beal_cone_env_typed (A i) si (x i) /\
              (!z. z IN beal_cone_env_carrier (A i) ==> x i z IN beal_lm_s Lm i))
         beal_lm_u /\
        u IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm)) /\
        beal_cone_pm_av (beal_lm_pm Lm) u = exp(--s) /\
        &0 <= s
        ==> beal_pc_read_realizes (beal_lm_series Lm) A
              (beal_pc_read_sup
                 (beal_pc_read_tap (beal_lm_series Lm) A a x)
                 (beal_pc_probe_read (beal_lm_series Lm) si
                    (\i. ring_additive_group (beal_lm_r Lm i)) A
                    (beal_lm_ask Lm si a c s)
                    (\i z. beal_lm_red Lm i (x i z))))
              (\i. beal_cone_body_add (beal_lm_pm Lm)
                     (beal_cone_env_carrier (A i))
                     (beal_cone_body_tap (beal_lm_pm Lm)
                        (beal_cone_env_carrier (A i)) a (x i))
                     (beal_cone_leg_at_site (beal_lm_pm Lm)
                        (beal_cone_env_carrier (A i))
                        (beal_cone_leg_power (beal_lm_pm Lm)
                           (beal_cone_env_carrier (A i))
                           (\z. ring_mul (beal_cone_pm_ring (beal_lm_pm Lm)) u (x i z)))
                        c))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM] o
    GEN_REWRITE_RULE I [beal_pc_envs]) THEN
  ABBREV_TAC
   `xv = \(i:(B)beal_lm_iota) (z:idx) (d:num).
            if d = 0 then beal_lm_bose_impl_approx_stage (Lm:beal_lm) i (x i z)
            else ring_0 (beal_cone_pm_ring (beal_lm_pm Lm))` THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `Beal_shape_id`; `a:real^2`;
    `c:real^2`; `s:real`; `u:B`; `A:(B)beal_lm_iota->beal_env`;
    `\(i:(B)beal_lm_iota) (z:idx). beal_lm_red (Lm:beal_lm) i (x i z)`;
    `xv:(B)beal_lm_iota->idx->num->B`; `x:(B)beal_lm_iota->idx->B`]
   BEAL_LM_BOSE_IMPL_REALIZES_TAP_QUERY) THEN
  ASM_SIMP_TAC[BEAL_LM_ASK_GROUPS_EQ; GSYM beal_lm_ask; BEAL_LM_RED] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
        EVENTUALLY_MONO)) THEN
      GEN_TAC THEN REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      MATCH_ACCEPT_TAC BEAL_CONE_ENV_TYPED_POST;
      MAP_EVERY X_GEN_TAC [`i:(B)beal_lm_iota`; `z:idx`] THEN DISCH_TAC THEN
      REWRITE_TAC[BEAL_PROF_SHAPE_ID] THEN EXPAND_TAC "xv" THEN
      REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPEC `i:(B)beal_lm_iota` o
        MATCH_MP BEAL_LM_BOSE_IMPL_STAGE) THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      ASM_SIMP_TAC[beal_lm_bose_impl_stage; CONJUNCT2 SUBRING_GENERATED;
                   BEAL_LM_BOSE_IMPL_APPROX_STAGE];
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
        EVENTUALLY_MONO)) THEN
      X_GEN_TAC `i:(B)beal_lm_iota` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
      X_GEN_TAC `z:idx` THEN DISCH_TAC THEN EXPAND_TAC "xv" THEN
      REWRITE_TAC[FUN_EQ_THM; BEAL_PROF_SHAPE_COORD_MAP;
                  beal_prof_shape_vec] THEN
      X_GEN_TAC `d:num` THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_PI_APPROX_STAGE] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o
        SPEC `i:(B)beal_lm_iota`) THEN
      REWRITE_TAC[beal_lm_bose_impl_stage; CONJUNCT2 SUBRING_GENERATED];
      MATCH_MP_TAC ALWAYS_EVENTUALLY THEN EXPAND_TAC "xv" THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  (* the weighted leg at Beal_shape_id is eventually the power leg *)
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[TAUT
    `a /\ b /\ c /\ d /\ e /\ f ==> g <=> e ==> a /\ b /\ c /\ d /\ f ==> g`]
    BEAL_PC_READ_REALIZES_CONGR)) THEN
  ASM_SIMP_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_PC_READ_SUP; BEAL_PC_READ_TAP;
               BEAL_PC_PROBE_READ; BEAL_LM_ASK; BEAL_LM_RED;
               RING_ADDITIVE_GROUP; BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_TAP;
               BEAL_CONE_LEG_AT_SITE; BEAL_CONE_LEG_POWER] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
    EVENTUALLY_MONO)) THEN
  X_GEN_TAC `i:(B)beal_lm_iota` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_WEIGHTED_ID] THEN
  MATCH_MP_TAC BEAL_CONE_LEG_POWER_CONGR THEN EXPAND_TAC "xv" THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_APPROX_STAGE_VAL]);;

(* A law of beal_lm_query_laws (Beal/beal_bose.ml) *)
let BEAL_LM_BOSE_IMPL_REALIZES_READ_ASK = prove
 (`!p (Lm:beal_lm) si c s u A x.
        beal_lm_local_model p Lm /\
        beal_pc_envs A /\
        eventually
         (\i. beal_cone_env_typed (A i) si (x i) /\
              (!z. z IN beal_cone_env_carrier (A i) ==> x i z IN beal_lm_s Lm i))
         beal_lm_u /\
        u IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm)) /\
        beal_cone_pm_av (beal_lm_pm Lm) u = exp(--s) /\
        &0 <= s
        ==> beal_pc_read_realizes (beal_lm_series Lm) A
              (beal_pc_probe_read (beal_lm_series Lm) si
                 (\i. ring_additive_group (beal_lm_r Lm i)) A
                 (beal_lm_ask Lm si (vec 0) c s)
                 (\i z. beal_lm_red Lm i (x i z)))
              (\i. beal_cone_leg_at_site (beal_lm_pm Lm)
                     (beal_cone_env_carrier (A i))
                     (beal_cone_leg_power (beal_lm_pm Lm)
                        (beal_cone_env_carrier (A i))
                        (\z. ring_mul (beal_cone_pm_ring (beal_lm_pm Lm)) u (x i z)))
                     c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM] o
    GEN_REWRITE_RULE I [beal_pc_envs]) THEN
  MATCH_MP_TAC(REWRITE_RULE[BEAL_LM_SERIES_CLAUSES]
   (ISPEC `beal_lm_series (Lm:beal_lm)`
     (INST_TYPE [`:B`,`:V`] BEAL_BOSE_SHEARS_REALIZES_DROP_TAP))) THEN
  EXISTS_TAC `x:(B)beal_lm_iota->idx->B` THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_READ; BEAL_LM_ASK; BEAL_LM_RED;
               RING_ADDITIVE_GROUP; BEAL_CONE_LEG_AT_SITE;
               BEAL_CONE_LEG_POWER] THEN
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_REALIZES_TAP_SUP_READ_ASK THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[]);;

type_invention_error := false;;
