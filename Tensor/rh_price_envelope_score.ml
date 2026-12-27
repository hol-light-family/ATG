(* ========================================================================= *)
(* The product formula inequality for admissible flexible prices. A setting  *)
(* is a number field with a cold price H with the height property, a finite  *)
(* set s of finite places and a thermal parameter t > 0. The point space is  *)
(* the compact product over the places P of s of the admissible flexible     *)
(* prices for the absolute value at P raised to the power t; a nonzero       *)
(* integral test tensor has a score on it (the weighted price gaps plus t    *)
(* times the archimedean term); scores form an additive monoid and each is   *)
(* nonnegative somewhere (RH_ENVELOPE_SETTING_WIN, the one application of    *)
(* the height property).                                                     *)
(*                                                                           *)
(*   rh_envelope_setting k H s t        k, H, s, t are a setting             *)
(*   rh_envelope_setting_av k t P       the absolute value at P to the       *)
(*                                      power t                              *)
(*   rh_envelope_setting_space k H s t  the point space, as a topology       *)
(*   rh_envelope_setting_gap H L TT P p the price gap at the place P         *)
(*   rh_envelope_setting_balance k H s L TT    the weighted sum of the gaps  *)
(*   rh_envelope_setting_score k H s t L TT    the score of TT on L          *)
(*   rh_envelope_setting_scores k H s t        the set of the scores         *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_height_spec.ml,                  *)
(* Tensor/rh_price_product_formula.ml, Tensor/tr_arith_place_defs.ml and     *)
(* Tensor/rh_price_envelope_admissible.ml).                                  *)
(* - The number field is a ring k:B ring; a setting is the predicate         *)
(*   rh_envelope_setting on the data: number_field k, rh_cold_price k H,     *)
(*   the height property rh_cold_price_height k H, s a FINITE subset of      *)
(*   tr_arith_fin_place k, and 0 < t.                                        *)
(* - rh_envelope_setting_av k t P is the function                            *)
(*   \x. tr_arith_fin_place_abv k P x rpow t; that it is a nonarchimedean    *)
(*   absolute value is RH_ENVELOPE_SETTING_ULTRA.                            *)
(* - The point space is the topology rh_envelope_setting_space on            *)
(*   functions p:(B->bool)->(real^2)layout->(idx->B)->real option: the       *)
(*   product over s of the admissible prices with the topology of            *)
(*   Tensor/rh_price_flex_topology.ml (its points are EXTENSIONAL on s). The *)
(*   price of the point p at the place P is p P. The space is compact:       *)
(*   RH_ENVELOPE_SETTING_SPACE_COMPACT.                                      *)
(* - The gap, the balance and the score are functions on all p; the sum      *)
(*   over the places is the sum over s, the weight of the place P is         *)
(*   tr_arith_place_weight k (INR P), the archimedean term is                *)
(*   rh_price_arch k (tr_tensor_layout_fmt L) TT. Continuity is              *)
(*   continuous_map from the space topology to euclideanreal;                *)
(*   RH_ENVELOPE_SETTING_SCORE_TMUL is stated on the points of the space.    *)
(* - rh_envelope_setting_scores is the set of the functions that agree ON    *)
(*   THE POINTS OF THE SPACE with the score of a nonzero integral test       *)
(*   tensor (not zero somewhere on its format, values in                     *)
(*   ring_of_integers k, as in rh_cold_price_height); that it holds 0 and    *)
(*   is closed under sums is RH_ENVELOPE_SETTING_SCORES. (Agreement on the   *)
(*   points makes the set closed under sums:                                 *)
(*   RH_ENVELOPE_SETTING_SCORE_TMUL holds only on the points.)               *)
(* - RH_ENVELOPE_SETTING_AV_BOUND is internal.                               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 22 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/rh_price_arch.ml";;
needs "Tensor/rh_price_envelope_admissible.ml";;
needs "Tensor/rh_price_height_spec.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The setting and the rescaled absolute values.                             *)
(* ------------------------------------------------------------------------- *)

let rh_envelope_setting = new_definition
 `rh_envelope_setting (k:B ring) (H:plane_price_b)
                      (s:(B->bool)->bool) (t:real) <=>
    number_field k /\ rh_cold_price k H /\ rh_cold_price_height k H /\
    FINITE s /\ s SUBSET tr_arith_fin_place k /\ &0 < t`;;

let rh_envelope_setting_av = new_definition
 `rh_envelope_setting_av (k:B ring) (t:real) (P:B->bool) =
    \x. tr_arith_fin_place_abv k P x rpow t`;;

let RH_ENVELOPE_SETTING_AV_APPLY = prove
 (`!(k:B ring) t P x.
        rh_envelope_setting_av k t P x = tr_arith_fin_place_abv k P x rpow t`,
  REWRITE_TAC[rh_envelope_setting_av]);;

let RH_ENVELOPE_SETTING_ULTRA = prove
 (`!(k:B ring) H s t P.
        rh_envelope_setting k H s t /\ P IN s
        ==> nonarchimedean_absolute_value k (rh_envelope_setting_av k t P)`,
  ASM_SMT_TAC[rh_envelope_setting; rh_envelope_setting_av;
    NONARCHIMEDEAN_ABSOLUTE_VALUE_RPOW; TR_ARITH_FIN_PLACE_IS_NONARCHIMEDEAN]);;

(* ------------------------------------------------------------------------- *)
(* The point space.                                                          *)
(* ------------------------------------------------------------------------- *)

let rh_envelope_setting_space = new_definition
 `rh_envelope_setting_space (k:B ring)
      (H:plane_price_b) (s:(B->bool)->bool) t =
    product_topology s
      (\P. subtopology
             (rh_flex_price_topology k (rh_envelope_setting_av k t P))
             (rh_envelope_points k (rh_envelope_setting_av k t P) H))`;;

let RH_ENVELOPE_SETTING_SPACE_COMPACT = prove
 (`!(k:B ring) H s t.
        rh_envelope_setting k H s t
        ==> compact_space (rh_envelope_setting_space k H s t)`,
  ASM_SMT_TAC[rh_envelope_setting_space; COMPACT_SPACE_PRODUCT_TOPOLOGY;
    COMPACT_SPACE_SUBTOPOLOGY; RH_ENVELOPE_POINTS_COMPACT_SPACE; rh_envelope_setting]);;

(* ------------------------------------------------------------------------- *)
(* Gaps, balances, scores.                                                   *)
(* ------------------------------------------------------------------------- *)

let rh_envelope_setting_gap = new_definition
 `rh_envelope_setting_gap (H:plane_price_b) L TT
      (P:B->bool) (p:(B->bool)->plane_price_b) =
    rh_flex_price_real (p P) L TT - rh_flex_price_real H L TT`;;

let rh_envelope_setting_balance = new_definition
 `rh_envelope_setting_balance (k:B ring)
      (H:plane_price_b) (s:(B->bool)->bool) L TT
      (p:(B->bool)->plane_price_b) =
    sum s (\P. tr_arith_place_weight k (INR P) *
               rh_envelope_setting_gap H L TT P p)`;;

let rh_envelope_setting_score = new_definition
 `rh_envelope_setting_score (k:B ring)
      (H:plane_price_b) (s:(B->bool)->bool) t L TT
      (p:(B->bool)->plane_price_b) =
    rh_envelope_setting_balance k H s L TT p +
    t * rh_price_arch k (tr_tensor_layout_fmt L) TT`;;

let RH_ENVELOPE_SETTING_CONTINUOUS_REAL = prove
 (`!(k:B ring) H s t L TT P.
        rh_envelope_setting k H s t /\ P IN s /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> continuous_map (rh_envelope_setting_space k H s t,euclideanreal)
              (\p:(B->bool)->plane_price_b.
                  rh_flex_price_real (p P) L TT)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\p:(B->bool)->plane_price_b.
        rh_flex_price_real (p P) L TT) =
    (\Q. rh_flex_price_real Q L TT) o (\p. p P)`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `subtopology
               (rh_flex_price_topology (k:B ring) (rh_envelope_setting_av k t P))
               (rh_envelope_points k (rh_envelope_setting_av k t P)
                  (H:plane_price_b))` THEN
  ASM_SIMP_TAC[rh_envelope_setting_space; CONTINUOUS_MAP_PRODUCT_PROJECTION;
    CONTINUOUS_MAP_FROM_SUBTOPOLOGY; RH_FLEX_PRICE_CONTINUOUS_REAL]);;

let RH_ENVELOPE_SETTING_CONTINUOUS_BALANCE = prove
 (`!(k:B ring) H s t L TT.
        rh_envelope_setting k H s t /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> continuous_map (rh_envelope_setting_space k H s t,euclideanreal)
              (rh_envelope_setting_balance k H s L TT)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[rh_envelope_setting_balance; rh_envelope_setting_gap] THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`rh_envelope_setting_space (k:B ring) H s t`;
    `\(p:(B->bool)->plane_price_b) (P:B->bool).
        tr_arith_place_weight (k:B ring) (INR P) *
        (rh_flex_price_real (p P) L TT -
         rh_flex_price_real (H:plane_price_b) L TT)`;
    `s:(B->bool)->bool`] CONTINUOUS_MAP_SUM)) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[rh_envelope_setting]; ALL_TAC] THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_REAL_SUB; CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL;
    IN_UNIV; RH_ENVELOPE_SETTING_CONTINUOUS_REAL]);;

let RH_ENVELOPE_SETTING_CONTINUOUS_SCORE = prove
 (`!(k:B ring) H s t L TT.
        rh_envelope_setting k H s t /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> continuous_map (rh_envelope_setting_space k H s t,euclideanreal)
              (rh_envelope_setting_score k H s t L TT)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[rh_envelope_setting_score] THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_REAL_ADD; CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL;
    IN_UNIV; ETA_AX; RH_ENVELOPE_SETTING_CONTINUOUS_BALANCE]);;

let RH_ENVELOPE_SETTING_IN_TOPSPACE = prove
 (`!(k:B ring) H s t p.
        p IN topspace (rh_envelope_setting_space k H s t) <=>
        EXTENSIONAL s p /\
        !P. P IN s ==> p P IN rh_envelope_points k (rh_envelope_setting_av k t P) H`,
  REWRITE_TAC[rh_envelope_setting_space; TOPSPACE_PRODUCT_TOPOLOGY; cartesian_product;
    IN_ELIM_THM; o_THM; TOPSPACE_SUBTOPOLOGY; IN_INTER; RH_FLEX_PRICE_TOPOLOGY_TOPSPACE;
    rh_envelope_points] THEN MESON_TAC[]);;

let RH_ENVELOPE_SETTING_SCORE_TMUL = prove
 (`!(k:B ring) H s t L M TT U p.
        rh_envelope_setting k H s t /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!y. y IN tr_tensor_layout_fmt M ==> U y IN ring_carrier k) /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k)) /\
        (?y. y IN tr_tensor_layout_fmt M /\ ~(U y = ring_0 k)) /\
        p IN topspace (rh_envelope_setting_space k H s t)
        ==> rh_envelope_setting_score k H s t (tr_tensor_layout_prod L M)
              (tr_tensor_tmul k TT U) p =
            rh_envelope_setting_score k H s t L TT p +
            rh_envelope_setting_score k H s t M U p`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(REWRITE_RULE[RH_ENVELOPE_SETTING_IN_TOPSPACE] th) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[rh_envelope_setting] th)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  REWRITE_TAC[rh_envelope_setting_score; rh_envelope_setting_balance;
              rh_envelope_setting_gap] THEN
  MATCH_MP_TAC(REAL_RING
   `x = y + z /\ a = b + c ==> x + t * a = (y + t * b) + (z + t * c)`) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM SUM_ADD] THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN BETA_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `rh_envelope_setting_av (k:B ring) t P`;
                   `(p:(B->bool)->plane_price_b) P`;
                   `L:(real^2)layout`; `M:(real^2)layout`; `TT:idx->B`;
                   `U:idx->B`] RH_FLEX_PRICE_REAL_TMUL) THEN
    MP_TAC(ISPECL [`k:B ring`; `rh_triv_av (k:B ring)`; `H:plane_price_b`;
                   `L:(real^2)layout`; `M:(real^2)layout`; `TT:idx->B`;
                   `U:idx->B`] RH_FLEX_PRICE_REAL_TMUL) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `P:B->bool`) THEN
        ASM_SIMP_TAC[rh_envelope_points; IN_ELIM_THM];
        ASM_SMT_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    REAL_ARITH_TAC;
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD; RH_PRICE_ARCH_TMUL; TR_TENSOR_LAYOUT_FINITE]]);;

(* ------------------------------------------------------------------------- *)
(* Scores of integral test tensors.                                          *)
(* ------------------------------------------------------------------------- *)

let rh_envelope_setting_scores = new_definition
 `rh_envelope_setting_scores (k:B ring)
      (H:plane_price_b) (s:(B->bool)->bool) t =
    {f:((B->bool)->plane_price_b)->real |
       ?L TT. (!x. x IN tr_tensor_layout_fmt L
                   ==> TT x IN ring_carrier (ring_of_integers k)) /\
              (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k)) /\
              !p. p IN topspace (rh_envelope_setting_space k H s t)
                  ==> f p = rh_envelope_setting_score k H s t L TT p}`;;

let RH_ENVELOPE_SETTING_SCORES = prove
 (`!(k:B ring) H s t.
        rh_envelope_setting k H s t
        ==> (\p. &0) IN rh_envelope_setting_scores k H s t /\
            (!f g. f IN rh_envelope_setting_scores k H s t /\
                   g IN rh_envelope_setting_scores k H s t
                   ==> (\p. f p + g p) IN rh_envelope_setting_scores k H s t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[rh_envelope_setting]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  REWRITE_TAC[rh_envelope_setting_scores; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MP_TAC(INST_TYPE [`:real^2`,`:S`]
      (ISPEC `{ARB:idx}` TR_TENSOR_LAYOUT_REL_SUBSINGLE)) THEN
    REWRITE_TAC[FINITE_SING; IN_SING] THEN
    ANTS_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MAP_EVERY EXISTS_TAC
     [`tr_tensor_layout_subsingle {ARB:idx}:(real^2)layout`;
      `\x:idx. ring_1 (k:B ring)`] THEN
    ASM_REWRITE_TAC[IN_SING; UNWIND_THM2; FORALL_UNWIND_THM2] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPEC `ring_of_integers (k:B ring)` RING_1) THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      ASM_MESON_TAC[FIELD_NONTRIVIAL];
      X_GEN_TAC `p:(B->bool)->plane_price_b` THEN
      REWRITE_TAC[RH_ENVELOPE_SETTING_IN_TOPSPACE] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[rh_envelope_setting_score; rh_envelope_setting_balance;
        rh_envelope_setting_gap; RH_PRICE_ARCH_UNIT; REAL_MUL_RZERO; REAL_ADD_RID] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_EQ_0 THEN
      X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN BETA_TAC THEN
      REWRITE_TAC[rh_flex_price_real] THEN
      MP_TAC(ISPECL [`k:B ring`; `rh_triv_av (k:B ring)`; `H:plane_price_b`;
                     `tr_tensor_layout_subsingle {ARB:idx}:(real^2)layout`]
             RH_FLEX_PRICE_VAL_ONE) THEN
      MP_TAC(ISPECL [`k:B ring`; `rh_envelope_setting_av (k:B ring) t P`;
                     `(p:(B->bool)->plane_price_b) P`;
                     `tr_tensor_layout_subsingle {ARB:idx}:(real^2)layout`]
             RH_FLEX_PRICE_VAL_ONE) THEN
      ASM_REWRITE_TAC[NOT_INSERT_EMPTY] THEN
      ANTS_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `P:B->bool`) THEN
        ASM_SIMP_TAC[rh_envelope_points; IN_ELIM_THM];
        SIMP_TAC[REAL_SUB_REFL; REAL_MUL_RZERO]]];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `L:(real^2)layout` (X_CHOOSE_THEN `TT:idx->B`
       STRIP_ASSUME_TAC))
     (X_CHOOSE_THEN `M:(real^2)layout` (X_CHOOSE_THEN `U:idx->B`
       STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC
     [`tr_tensor_layout_prod L M:(real^2)layout`;
      `tr_tensor_tmul (k:B ring) TT U`] THEN
    REWRITE_TAC[CONJUNCT1(SPEC_ALL TR_TENSOR_LAYOUT_REL_PROD)] THEN
    REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_EXISTS_IN_IXPROD;
                TR_TENSOR_TMUL_APPLY] THEN
    ASM_SMT_TAC[RING_MUL; RING_OF_INTEGERS; INTEGRAL_DOMAIN_MUL_EQ_0;
      FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_INTEGERS_SUBSET;
        RH_ENVELOPE_SETTING_SCORE_TMUL]]);;

let RH_ENVELOPE_SETTING_SCORE_MEM = prove
 (`!(k:B ring) H s t L TT.
        rh_envelope_setting k H s t /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> TT x IN ring_carrier (ring_of_integers k)) /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k))
        ==> rh_envelope_setting_score k H s t L TT IN
            rh_envelope_setting_scores k H s t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_envelope_setting_scores; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let RH_ENVELOPE_SETTING_LIMIT_LEMMA = prove
 (`!x y. (!d. &0 < d ==> &0 <= x + d * y) ==> &0 <= x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  ASM_CASES_TAC `y <= &0` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&1`) THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `&0 < y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `--x / (&2 * y)`) THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH;
                 REAL_NEG_GT0] THEN
    SUBGOAL_THEN `--x / (&2 * y) * y = --x / &2` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < y` THEN CONV_TAC REAL_FIELD; ASM_REAL_ARITH_TAC]]);;

let RH_ENVELOPE_SETTING_AV_BOUND = prove
 (`!(k:B ring) H s t P x b.
        rh_envelope_setting k H s t /\ P IN s /\ x IN ring_carrier k /\
        rh_bot_le (rh_log_bot (rh_envelope_setting_av k t P x)) (SOME b)
        ==> tr_arith_fin_place_abv k P x <= exp(b / t)`,
  ASM_SMT_TAC[rh_envelope_setting; RH_ENVELOPE_SETTING_AV_APPLY; REAL_EXP_POS_LE;
    RH_LOG_BOT_POS; RPOW_POS_LT; RH_BOT_LE;
    LOG_RPOW; EXP_LOG; REAL_EXP_MONO_LE; REAL_LE_RDIV_EQ]);;

let RH_ENVELOPE_SETTING_EVENTUALLY_ALL_GEN = prove
 (`!(s:K->bool) (A:K->bool) (Q:K->real->num->bool).
        FINITE s /\
        (!P. P IN s ==> A P /\ !d. &0 < d ==> ?N. !n. N <= n ==> Q P d n)
        ==> !d. &0 < d ==> ?N. !n. N <= n ==> !P. P IN s ==> Q P d n`,
  ASM_SIMP_TAC[FINITE_EVENTUALLY_FORALL]);;

let RH_ENVELOPE_SETTING_WIN = prove
 (`!(k:B ring) H s t f.
        rh_envelope_setting k H s t /\ f IN rh_envelope_setting_scores k H s t
        ==> ?p. p IN topspace (rh_envelope_setting_space k H s t) /\ &0 <= f p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_envelope_setting_scores; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `L:(real^2)layout` (X_CHOOSE_THEN `TT:idx->B`
     STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_envelope_setting]) THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt (L:(real^2)layout)
        ==> (TT:idx->B) x IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?x. x IN tr_tensor_layout_fmt (L:(real^2)layout) /\ ~((TT:idx->B) x = ring_0 k)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(GEN `P:B->bool` (DISCH `(P:B->bool) IN s` (ISPECL
   [`k:B ring`; `rh_envelope_setting_av (k:B ring) t P`;
    `H:plane_price_b`; `L:(real^2)layout`; `TT:idx->B`]
   RH_ENVELOPE_EXISTS_APPROX))) THEN
  ASM_SIMP_TAC[RH_ENVELOPE_SETTING_ULTRA] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `q:(B->bool)->plane_price_b`) THEN
  EXISTS_TAC `RESTRICTION s (q:(B->bool)->plane_price_b)` THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_ENVELOPE_SETTING_IN_TOPSPACE; IN; RESTRICTION_IN_EXTENSIONAL;
     RESTRICTION];
    DISCH_TAC THEN ASM_SIMP_TAC[]] THEN
  REWRITE_TAC[rh_envelope_setting_score; rh_envelope_setting_balance;
              rh_envelope_setting_gap] THEN
  SUBGOAL_THEN
   `sum s (\P. tr_arith_place_weight (k:B ring) (INR P) *
               (rh_flex_price_real (RESTRICTION s q P) L TT -
                rh_flex_price_real (H:plane_price_b)
                  L TT)) =
    sum s (\P. tr_arith_place_weight k (INR P) *
               (rh_flex_price_real
                  ((q:(B->bool)->plane_price_b) P)
                  L TT - rh_flex_price_real H L TT))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  MATCH_MP_TAC RH_ENVELOPE_SETTING_LIMIT_LEMMA THEN
  EXISTS_TAC `&2 * sum s (\P. tr_arith_place_weight (k:B ring) (INR P))` THEN
  X_GEN_TAC `d:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `d:real` o MATCH_MP (MATCH_MP
   (REWRITE_RULE[IMP_CONJ] RH_ENVELOPE_SETTING_EVENTUALLY_ALL_GEN)
   (ASSUME `FINITE(s:(B->bool)->bool)`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN
  UNDISCH_TAC `rh_cold_price_height (k:B ring) H` THEN
  REWRITE_TAC[rh_cold_price_height] THEN
  DISCH_THEN(MP_TAC o SPECL [`L:(real^2)layout`; `TT:idx->B`]) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`s:(B->bool)->bool`;
    `\P. (rh_flex_price_real
            ((q:(B->bool)->plane_price_b) P) L TT -
          rh_flex_price_real (H:plane_price_b) L TT +
          &2 * d) / t`;
    `d:real`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `N:num` THEN EXISTS_TAC `MAX N N0` THEN
    REWRITE_TAC[ARITH_RULE `N <= MAX N M`] THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `MAX N N0`) THEN
    REWRITE_TAC[ARITH_RULE `N0 <= MAX N N0`] THEN
    DISCH_THEN(MP_TAC o SPEC `P:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Z:idx->B` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[prove(`!n a t:real. n * a / t = (n * a) / t`,
                           REWRITE_TAC[real_div; REAL_MUL_ASSOC])] THEN
    TR_ASM_MATCH_MP_TAC RH_ENVELOPE_SETTING_AV_BOUND THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; TR_TENSOR_TPOW_APPLY; RING_PRODUCT]; ALL_TAC] THEN
    ASM_SMT_TAC[RH_BOT_LE_TRANS; RH_ENVELOPE_ENTRY_LE_LOG_SUP; TR_TENSOR_LAYOUT_FINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `t * sum s (\P. tr_arith_place_weight (k:B ring) (INR P) *
                   (rh_flex_price_real
                      ((q:(B->bool)->plane_price_b) P)
                      L TT -
                    rh_flex_price_real (H:plane_price_b)
                      L TT + &2 * d) / t) =
    sum s (\P. tr_arith_place_weight k (INR P) *
               (rh_flex_price_real (q P) L TT - rh_flex_price_real H L TT)) +
    d * (&2 * sum s (\P. tr_arith_place_weight k (INR P)))`
  MP_TAC THENL
   [ASM_SIMP_TAC[GSYM SUM_LMUL; GSYM SUM_ADD] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    BETA_TAC THEN UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP REAL_LE_MUL o
    CONJ (MATCH_MP REAL_LT_IMP_LE (ASSUME `&0 < t`))) THEN
  POP_ASSUM MP_TAC THEN REAL_ARITH_TAC);;
