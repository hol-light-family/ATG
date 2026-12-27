(* ========================================================================= *)
(* The power leg of a scaled observation placed at a site, moved formally in *)
(* score and site together (beal_cone_body_slide), the wire cost of sending  *)
(* the power leg of an observation from a tap that controls it (the Bose     *)
(* cost), and the calculus of beal_cone_body_frame_le under a common         *)
(* context: sums and sandwich. The file has no definition; its theorems are  *)
(* about bodies and have the prefix BEAL_CONE_BODY_.                         *)
(*                                                                           *)
(* The cost laws. Two theorems use laws, so the file needs                   *)
(* Beal/beal_cone.ml (the laws) and Beal/beal_cone_costs_b.ml (for           *)
(* BEAL_CONE_BODY_FRAME_LE_OF_LE). What each uses:                           *)
(*   BEAL_CONE_BODY_WIRE_POWER   the law BEAL_CONE_COSTS_WIRE and            *)
(*                               BEAL_CONE_BODY_FRAME_LE_OF_LE (from         *)
(*                               BEAL_CONE_PROOF_ORD_MONO)                   *)
(*   _FRAME_LE_SANDWICH          BEAL_CONE_BODY_FRAME_LE_OF_LE               *)
(* The file uses no law of Beal/beal_degree_segre.ml,                        *)
(* Beal/beal_degree_penalty.ml and Beal/beal_bose_existence.ml, which need   *)
(* it.                                                                       *)
(*                                                                           *)
(* Encoding (that of Beal/beal_cone_price.ml, Beal/beal_degree_power.ml).    *)
(* - A price model is L:beal_pm with beal_cone_price_model L, a finite index *)
(*   set X:idx->bool with FINITE X, an observation f:idx->A with values in   *)
(*   the carrier of the field on X. The three theorems on                    *)
(*   beal_cone_body_frame_le have no FINITE X.                               *)
(* - The observation f scaled at the score s is                              *)
(*   \x. ring_mul (beal_cone_pm_ring L) (beal_cone_pm_scl L s) (f x); the    *)
(*   formal movement is beal_cone_body_slide L t X b c e; the combination of *)
(*   two sites is (&1 - t) % a0 + t % a1; the distance of two sites is       *)
(*   dist(a,p); the Bose cost is beal_bose_cost.                             *)
(* - The tapped function is v:idx->B for any type B (only its fibres on X    *)
(*   matter); the hypothesis that it controls f is for x, y IN X.            *)
(* - In BEAL_CONE_BODY_FRAME_LE_CONTEXT_SUM and _FRAME_LE_PAY_SUM the index  *)
(*   set is a set S:C->bool of any type with FINITE S; f and g give bodies   *)
(*   for the indices in S (the sums look at S only); the sums are            *)
(*   beal_cone_body_sum L X S f and sum S e.                                 *)
(* - a <= b for bodies is a SUBSET b.                                        *)
(* - BEAL_CONE_BODY_SLIDE_POWER_SCL, _WIRE_POWER: the typing of f (values in *)
(*   the carrier on X) is a hypothesis; the hypotheses on                    *)
(*   beal_cone_pm_av L (f x) are for x IN X.                                 *)
(* The proofs: BEAL_CONE_BODY_SLIDE_POWER_SCL is                             *)
(* BEAL_CONE_BODY_SLIDE_LEG_ANY at the index set {j | j < CARD X} with       *)
(* BEAL_CONE_LEG_GEN_POWER_SMUL_CARD three times; BEAL_CONE_BODY_WIRE_POWER  *)
(* is the law BEAL_CONE_COSTS_WIRE with BEAL_CONE_LEG_GEN_POWER_CARD and     *)
(* BEAL_BOSE_GEOM_LE_BOSE_COST, and for a = p BEAL_CONE_BODY_FRAME_LE_OF_LE  *)
(* with BEAL_CONE_LEG_TAP_AT_SITE, _AT_SITE_ADD, _AT_SITE_MONO, _CLOSED_TAP, *)
(* _CLOSED_ADD_LE, _POWER_LE_TAP; the sums by induction with                 *)
(* BEAL_CONE_BODY_SUM_CLAUSES and BEAL_CONE_BODY_FRAME_LE_ADD_LEFT,          *)
(* _ADD_RIGHT, _TRANS.                                                       *)
(* Inputs: Beal/beal_cone_costs.ml and Beal/beal_cone_costs_b.ml             *)
(* (BEAL_CONE_BODY_FRAME_LE_OF_LE), Beal/beal_cone.ml (the cost laws),       *)
(* Beal/beal_degree_power.ml and through it Beal/beal_degree_power_a.ml      *)
(* (beal_cone_pm_scl, beal_cone_leg_power, BEAL_CONE_LEG_GEN_POWER_CARD,     *)
(* _GEN_POWER_SMUL_CARD, _POWER_LE_TAP, _CLOSED_TAP), Beal/beal_bose_cost.ml *)
(* (beal_bose_cost, BEAL_BOSE_GEOM_LE_BOSE_COST, BEAL_BOSE_COST_ZERO_LEFT);  *)
(* through them Beal/beal_cone_price.ml (beal_cone_body_frame_le,            *)
(* beal_cone_body_slide with BEAL_CONE_BODY_SLIDE_LEG_ANY),                  *)
(* Beal/beal_cone_at_site.ml, Beal/beal_cone_slide.ml (BEAL_CONE_SLIDE_AV:   *)
(* the field and its absolute value).                                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 7 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_costs.ml";;
needs "Beal/beal_cone.ml";;
needs "Beal/beal_cone_costs_b.ml";;
needs "Beal/beal_degree_power.ml";;
needs "Beal/beal_bose_cost.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Powers of a scaled observation at a site.                                 *)
(* ------------------------------------------------------------------------- *)

(* Simultaneous movement of the site and score *)
let BEAL_CONE_BODY_SLIDE_POWER_SCL = prove
 (`!(L:beal_pm) X f s0 s1 sm t a0 a1 am.
        beal_cone_price_model L /\ FINITE X /\
        (!x. x IN X ==> f x IN ring_carrier (beal_cone_pm_ring L)) /\
        sm = (&1 - t) * s0 + t * s1 /\
        am = (&1 - t) % a0 + t % a1 /\
        (!x. x IN X ==> beal_cone_pm_av L (f x) <= exp s0) /\
        (!x. x IN X ==> beal_cone_pm_av L (f x) <= exp s1) /\
        (!x. x IN X ==> beal_cone_pm_av L (f x) <= exp sm)
        ==> beal_cone_body_slide L t X
              (beal_cone_leg_at_site L X
                 (beal_cone_leg_power L X
                    (\x. ring_mul (beal_cone_pm_ring L)
                                  (beal_cone_pm_scl L s0) (f x))) a0)
              (beal_cone_leg_at_site L X
                 (beal_cone_leg_power L X
                    (\x. ring_mul (beal_cone_pm_ring L)
                                  (beal_cone_pm_scl L s1) (f x))) a1)
              (beal_cone_leg_at_site L X
                 (beal_cone_leg_power L X
                    (\x. ring_mul (beal_cone_pm_ring L)
                                  (beal_cone_pm_scl L sm) (f x))) am)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN `am:real^2 = (&1 - t) % a0 + t % a1` SUBST1_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CONE_SLIDE_AV) THEN
  SUBGOAL_THEN
   `!s. (!x. x IN X ==> beal_cone_pm_av (L:beal_pm) ((f:idx->A) x) <= exp s)
        ==> beal_cone_leg_gen L X
              (beal_cone_leg_power L X
                 (\x. ring_mul (beal_cone_pm_ring L)
                               (beal_cone_pm_scl L s) (f x)))
              {j | j < CARD X}
              (\j x. ring_mul (beal_cone_pm_ring L)
                       (ring_pow (beal_cone_pm_ring L)
                                 (beal_cone_pm_scl L s) j)
                       (ring_pow (beal_cone_pm_ring L) (f x) j))`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_CONE_LEG_GEN_POWER_SMUL_CARD THEN
    ASM_SIMP_TAC[BEAL_CONE_PM_SCL] THEN
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[BEAL_CONE_PM_MEM_INT; RING_MUL; BEAL_CONE_PM_SCL;
      BEAL_CONE_PM_AV_SCL; ABSOLUTE_VALUE_MUL] THEN
    TRANS_TAC REAL_LE_TRANS `exp(--s) * exp s` THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_EXP_POS_LE; REAL_EXP_ADD; REAL_EXP_0];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:num`,`:B`] BEAL_CONE_BODY_SLIDE_LEG_ANY) THEN
  MAP_EVERY EXISTS_TAC
   [`{j:num | j < CARD(X:idx->bool)}`;
    `\(j:num) (x:idx).
        ring_pow (beal_cone_pm_ring (L:beal_pm)) ((f:idx->A) x) j`;
    `\j:num. ring_pow (beal_cone_pm_ring (L:beal_pm)) (beal_cone_pm_scl L s0) j`;
    `\j:num. ring_pow (beal_cone_pm_ring (L:beal_pm)) (beal_cone_pm_scl L s1) j`;
    `\j:num. ring_pow (beal_cone_pm_ring (L:beal_pm)) (beal_cone_pm_scl L sm) j`]
  THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; BEAL_CONE_LEG_POWER; RING_POW;
               FIELD_POW_EQ_0; ABSOLUTE_VALUE_POW; LIB_RLOG_POW;
               LIB_RLOG_EXP; BEAL_CONE_PM_SCL; BEAL_CONE_PM_SCL_NE_ZERO;
                 BEAL_CONE_PM_AV_SCL] THEN
  REPEAT STRIP_TAC THEN CONV_TAC REAL_RING);;

(* Sending powers, frame form *)
let BEAL_CONE_BODY_WIRE_POWER = prove
 (`!(L:beal_pm) X f (v:idx->B) s a p.
        beal_cone_price_model L /\ FINITE X /\
        (!x. x IN X ==> f x IN ring_carrier (beal_cone_pm_ring L)) /\
        (!x y. x IN X /\ y IN X /\ v x = v y ==> f x = f y) /\
        &0 < s /\
        (!x. x IN X ==> beal_cone_pm_av L (f x) <= exp(--s))
        ==> beal_cone_body_frame_le L X
              (beal_cone_body_add L X (beal_cone_body_tap L X a v)
                 (beal_cone_leg_at_site L X (beal_cone_leg_power L X f) p))
              (beal_cone_body_tap L X a v)
              (beal_bose_cost (dist(a,p)) s)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `a:real^2 = p` THENL
   [ASM_SMT_TAC[DIST_REFL; BEAL_BOSE_COST_ZERO_LEFT; BEAL_CONE_BODY_FRAME_LE_OF_LE;
     BEAL_CONE_LEG_AT_SITE; BEAL_CONE_LEG_TAP_AT_SITE; BEAL_CONE_LEG_AT_SITE_ADD;
     BEAL_CONE_LEG_AT_SITE_MONO; BEAL_CONE_LEG_ADD; BEAL_CONE_LEG_CLOSED_ADD_LE;
     BEAL_CONE_LEG_CLOSED_TAP; BEAL_CONE_LEG_POWER_LE_TAP; BEAL_CONE_LEG_POWER;
       BEAL_CONE_LEG_TAP];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CONE_SLIDE_AV) THEN
  MATCH_MP_TAC BEAL_CONE_BODY_FRAME_LE_MONO THEN
  EXISTS_TAC
   `dist(a:real^2,p) *
    lib_rlog(sum {i | i < CARD(X:idx->bool)}
                 (\i. exp(--(&i * s) / dist(a,p))))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[BEAL_BOSE_GEOM_LE_BOSE_COST; DIST_POS_LE]] THEN
  MATCH_MP_TAC BEAL_CONE_COSTS_WIRE THEN
  EXISTS_TAC
   `\(j:num) (x:idx).
       ring_pow (beal_cone_pm_ring (L:beal_pm)) ((f:idx->A) x) j` THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; BEAL_CONE_LEG_POWER] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_LEG_GEN_POWER_CARD; BEAL_CONE_PM_MEM_INT; REAL_LE_TRANS;
      REAL_EXP_0; REAL_EXP_MONO_LE];
    ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; REAL_ARITH `--(&i * s) = &i * --s`;
      REAL_EXP_N] THEN
    ASM_SMT_TAC[REAL_POW_LE2; ABSOLUTE_VALUE_POS]]);;

(* ------------------------------------------------------------------------- *)
(* beal_cone_body_frame_le under a common context.                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_BODY_FRAME_LE_CONTEXT_SUM = prove
 (`!(L:beal_pm) X (S:C->bool) b f g e.
        beal_cone_price_model L /\ FINITE S /\ beal_cone_body L X b /\
        (!i. i IN S ==> beal_cone_body L X (f i) /\ beal_cone_body L X (g i)) /\
        (!i. i IN S
             ==> beal_cone_body_frame_le L X
                   (beal_cone_body_add L X b (f i))
                   (beal_cone_body_add L X b (g i)) (e i))
        ==> beal_cone_body_frame_le L X
              (beal_cone_body_add L X b (beal_cone_body_sum L X S f))
              (beal_cone_body_add L X b (beal_cone_body_sum L X S g))
              (sum S e)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `beal_cone_price_model (L:beal_pm)` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `beal_cone_body (L:beal_pm) X b` THEN ASM_REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`S:C->bool`,`S:C->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_BODY_SUM_CLAUSES; SUM_CLAUSES] THEN
    REPEAT DISCH_TAC THEN MATCH_MP_TAC BEAL_CONE_BODY_FRAME_LE_OF_LE THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_ZERO; SUBSET_REFL];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SUM_CLAUSES] THEN
  SUBGOAL_THEN
   `beal_cone_body_sum (L:beal_pm) X ((x:C) INSERT S) f =
    beal_cone_body_add L X (f x) (beal_cone_body_sum L X S f) /\
    beal_cone_body_sum L X (x INSERT S) g =
    beal_cone_body_add L X (g x) (beal_cone_body_sum L X S g)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_SUM_CLAUSES];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CONE_BODY_FRAME_LE_TRANS THEN
  EXISTS_TAC
   `beal_cone_body_add (L:beal_pm) X (beal_cone_body_add L X b (g (x:C)))
                       (beal_cone_body_sum L X (S:C->bool) f)` THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_ADD;
    BEAL_CONE_BODY_ADD_ASSOC; BEAL_CONE_BODY_FRAME_LE_ADD_LEFT;
    BEAL_CONE_BODY_ADD_SYM; BEAL_CONE_BODY_SUM]);;

let BEAL_CONE_BODY_FRAME_LE_PAY_SUM = prove
 (`!(L:beal_pm) X (S:C->bool) b f e.
        beal_cone_price_model L /\ FINITE S /\ beal_cone_body L X b /\
        (!i. i IN S ==> beal_cone_body L X (f i)) /\
        (!i. i IN S
             ==> beal_cone_body_frame_le L X
                   (beal_cone_body_add L X b (f i)) b (e i))
        ==> beal_cone_body_frame_le L X
              (beal_cone_body_add L X b (beal_cone_body_sum L X S f)) b
              (sum S e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`; `S:C->bool`; `b:beal_body`;
    `f:C->beal_body`; `(\i. beal_cone_body_zero L X):C->beal_body`;
    `e:C->real`] BEAL_CONE_BODY_FRAME_LE_CONTEXT_SUM) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_ZERO; BEAL_CONE_BODY_ADD_RZERO] THEN
  SUBGOAL_THEN
   `!t:C->bool.
        FINITE t
        ==> beal_cone_body_sum (L:beal_pm) X t (\i. beal_cone_body_zero L X) =
            beal_cone_body_zero L X`
   (fun th -> ASM_SIMP_TAC[th; BEAL_CONE_BODY_ADD_RZERO]) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_SUM_CLAUSES; BEAL_CONE_BODY_ZERO;
    BEAL_CONE_BODY_ADD_RZERO]);;

let BEAL_CONE_BODY_FRAME_LE_SANDWICH = prove
 (`!(L:beal_pm) X a b c d e.
        beal_cone_price_model L /\
        beal_cone_body L X a /\ beal_cone_body L X b /\
        beal_cone_body L X c /\ beal_cone_body L X d /\
        beal_cone_body_frame_le L X b c e /\ a SUBSET b /\ c SUBSET d
        ==> beal_cone_body_frame_le L X a d e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `e = (&0 + e) + &0` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CONE_BODY_FRAME_LE_TRANS THEN
  EXISTS_TAC `c:beal_body` THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_BODY_FRAME_LE_TRANS THEN
    EXISTS_TAC `b:beal_body` THEN ASM_SMT_TAC[BEAL_CONE_BODY_FRAME_LE_OF_LE];
    MATCH_MP_TAC BEAL_CONE_BODY_FRAME_LE_OF_LE THEN ASM_REWRITE_TAC[]]);;

type_invention_error := false;;
