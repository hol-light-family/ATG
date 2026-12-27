(* ========================================================================= *)
(* Decoupling (if a mixed body r(x,y) becomes b(x) upon tapping y at some    *)
(* height, the joint price with c(y) dominates the sum of the prices of b    *)
(* and c) and the transfer from a model input y to a target z: when the      *)
(* translate y - z is realized up to high precision by a permutation of y    *)
(* depending on z, the model penalty-price drop covers the target price      *)
(* drop, up to an error wire.                                                *)
(*                                                                           *)
(* Theorems: BEAL_DEG_PENALTY_SEP, _DECOUPLE, _TRANSLATE, _LATCH,            *)
(* _TRANSFER. (BEAL_DEG_PENALTY_THEORY_BOUND of                              *)
(* Beal/beal_degree_penalty.ml is the penalty bound, not a theorem of this   *)
(* file.) The file has no definition.                                        *)
(*                                                                           *)
(* Encoding (legs, series and power as in Beal/beal_degree_power.ml).        *)
(* - X, Y are finite sets of idx; their product is ixprod X Y with the       *)
(*   projections ixfst, ixsnd; an environment on X is A:beal_env with        *)
(*   beal_cone_env_carrier A = X; the product of two environments is         *)
(*   beal_cone_env_prod A B; the order of legs is SUBSET.                    *)
(* - That z is integral (its absolute value is at most 1 at every x) is      *)
(*   written out: !x. x IN X ==> z x IN beal_cone_pm_int L (with it z x is   *)
(*   in the carrier of the field); y - z is                                  *)
(*   \x. ring_sub (ring) (y x) (z x).                                        *)
(* - A monotone penalty is pen:num->real with                                *)
(*   !m n. m <= n ==> pen m <= pen n (the form of                            *)
(*   BEAL_CONE_LEG_GEN_SERIES); the series of z without penalty is           *)
(*   beal_cone_leg_series L X z (\n. &0).                                    *)
(* - The permutations of Y that depend on an element of the field are        *)
(*   sg:A->idx->idx with BIJ (sg t) Y Y for t in the carrier of the field    *)
(*   (sg is used at the values z x only).                                    *)
(* - The height h is the point beal_cone_up h; the tap of the observation    *)
(*   z at the point d is beal_cone_body_tap L X d z; the cost of the error   *)
(*   wire is beal_bose_cost (dist(d,beal_cone_up h)) b.                      *)
(* - BEAL_DEG_PENALTY_TRANSFER: the hypothesis on the precision is stated    *)
(*   for x IN X and v IN Y.                                                  *)
(* Inputs: Beal/beal_degree_power_body.ml (BEAL_CONE_BODY_WIRE_POWER,        *)
(* BEAL_CONE_BODY_FRAME_LE_SANDWICH; through it Beal/beal_degree_power.ml,   *)
(* Beal/beal_cone_costs.ml and Beal/beal_bose_cost.ml),                      *)
(* Beal/beal_degree_gain.ml (BEAL_DEG_LOAD_TRANSLATE at a one-point index    *)
(* set, for BEAL_DEG_PENALTY_TRANSLATE). THE COST LAWS:                      *)
(* BEAL_DEG_PENALTY_DECOUPLE and BEAL_DEG_PENALTY_TRANSFER use the cost      *)
(* laws BEAL_CONE_COSTS_FREE_LOW, _COST_SHIFT, _COST_PROD, _COST_SLIDE,      *)
(* _DRIFT_MIX, _COST_ISO: needs Beal/beal_cone.ml.                           *)
(* Proofs. BEAL_DEG_PENALTY_SEP: from BEAL_CONE_BODY_ENCODES_PAIR,           *)
(* _ENCODES_ADD_RIGHT, _ENCODES_ADD_LEFT, _SEP_ENCODES_COMAP and             *)
(* _ENCODES_MONO. BEAL_DEG_PENALTY_DECOUPLE: the affine identity below the   *)
(* free height (BEAL_DEG_PENALTY_DECOUPLE_AFFINE, from the cost laws         *)
(* BEAL_CONE_COSTS_COST_PROD and _COST_SHIFT; its hypothesis on the free     *)
(* taps is given by BEAL_CONE_COSTS_FREE_LOW) and the cost laws              *)
(* BEAL_CONE_COSTS_COST_SLIDE and _DRIFT_MIX at the half-way shift.          *)
(* BEAL_DEG_PENALTY_TRANSLATE: BEAL_DEG_LOAD_TRANSLATE at the one-point      *)
(* index set {0} of numbers, with BEAL_CONE_LEG_GEN_SERIES.                  *)
(* BEAL_DEG_PENALTY_LATCH:                                                   *)
(* BEAL_CONE_LEG_CLOSED_ADD_LE and BEAL_CONE_LEG_CLOSED_POWER_LE both ways.  *)
(* BEAL_DEG_PENALTY_TRANSFER: BEAL_DEG_PENALTY_DECOUPLE at the mixed body    *)
(* with the equation from BEAL_DEG_PENALTY_LATCH; then the cost laws         *)
(* BEAL_CONE_COSTS_COST_PROD and _COST_ISO (BEAL_DEG_PENALTY_TRANSFER_ISO)   *)
(* and BEAL_CONE_BODY_FRAME_LE_COST reduce the claim to a frame inequality   *)
(* (BEAL_DEG_PENALTY_TRANSFER_COST, stated for any bodies), which after the  *)
(* comaps are pushed to the legs and taps is BEAL_DEG_PENALTY_TRANSFER_FRAME *)
(* with the common context added. The frame inequality is stated for any     *)
(* legs and bodies in BEAL_DEG_PENALTY_FRAME_LEGS                            *)
(* (BEAL_CONE_BODY_FRAME_LE_SANDWICH; the rearrangements of sums of bodies   *)
(* are done by the tactic BEAL_DEG_PENALTY_AC_TAC: conditional AC rewriting  *)
(* with BEAL_DEG_PENALTY_BODY_AC); BEAL_DEG_PENALTY_TRANSFER_FRAME is its    *)
(* instance with BEAL_CONE_BODY_WIRE_POWER for the error,                    *)
(* BEAL_DEG_PENALTY_TRANSLATE and BEAL_CONE_LEG_POWER_ADD_LE. Lemmas:        *)
(* BEAL_DEG_PENALTY_DECOUPLE_AFFINE, BEAL_DEG_PENALTY_LEG_SUB_MEM,           *)
(* BEAL_DEG_PENALTY_LATCH_LE, BEAL_DEG_PENALTY_BODY_AC,                      *)
(* BEAL_DEG_PENALTY_SUB_ADD, BEAL_DEG_PENALTY_TRANSFER_ISO,                  *)
(* BEAL_DEG_PENALTY_FRAME_LEGS, BEAL_DEG_PENALTY_TRANSFER_FRAME,             *)
(* BEAL_DEG_PENALTY_TRANSFER_COST.                                           *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_degree_power_body.ml";;
needs "Beal/beal_degree_gain.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Decoupling.                                                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_DEG_PENALTY_SEP = prove
 (`!(L:beal_pm) X Y r c.
        beal_cone_price_model L /\ FINITE X /\ FINITE Y /\
        beal_cone_body L (ixprod X Y) r /\ beal_cone_body L Y c /\
        beal_cone_body_encodes L (ixprod X Y) r ixfst /\
        beal_cone_body_sep L Y c
        ==> beal_cone_body_sep L (ixprod X Y)
              (beal_cone_body_add L (ixprod X Y) r
                 (beal_cone_body_comap L Y (ixprod X Y) c ixsnd))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cone_body_sep] THEN
  MATCH_MP_TAC(INST_TYPE [`:idx#idx`,`:B`; `:idx`,`:C`]
    BEAL_CONE_BODY_ENCODES_MONO) THEN
  EXISTS_TAC `\a:idx. ixfst a,ixsnd a` THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_BODY_ENCODES_PAIR THEN
    ASM_SMT_TAC[BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_ENCODES_ADD_RIGHT;
      BEAL_CONE_BODY_ENCODES_ADD_LEFT; BEAL_CONE_BODY_SEP_ENCODES_COMAP; BEAL_CONE_BODY_COMAP;
        TR_BASIC_IXPROD_FST_SND; TR_BASIC_FINITE_IXPROD];
    REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[TR_BASIC_IXPROD_FST_SND]]);;

(* A step of the proof of BEAL_DEG_PENALTY_DECOUPLE: below the free height   *)
(* the cost of the shifted mixed body with c is the sum of the costs plus    *)
(* the drift (the free taps are given as a hypothesis)                       *)
let BEAL_DEG_PENALTY_DECOUPLE_AFFINE = prove
 (`!(L:beal_pm) X Y A B b c r h si d t.
        beal_cone_price_model L /\ FINITE X /\ FINITE Y /\
        ~(X = {}) /\ ~(Y = {}) /\
        beal_cone_env_carrier A = X /\ beal_cone_env_carrier B = Y /\
        beal_cone_body L X b /\ beal_cone_body_sep L X b /\
        beal_cone_body L Y c /\ beal_cone_body_sep L Y c /\
        beal_cone_body L (ixprod X Y) r /\
        beal_cone_body_encodes L (ixprod X Y) r ixfst /\
        beal_cone_body_add L (ixprod X Y) r
          (beal_cone_body_tap L (ixprod X Y) (beal_cone_up h) ixsnd) =
        beal_cone_body_add L (ixprod X Y)
          (beal_cone_body_comap L X (ixprod X Y) b ixfst)
          (beal_cone_body_tap L (ixprod X Y) (beal_cone_up h) ixsnd) /\
        (!c' tt. beal_cone_body L (ixprod X Y) c' /\
                 beal_cone_body_sep L (ixprod X Y)
                   (beal_cone_body_add L (ixprod X Y) c'
                      (beal_cone_body_comap L Y (ixprod X Y) c ixsnd)) /\
                 FINITE tt /\
                 (!a s. a IN tt /\ s IN beal_cone_sector_set si
                        ==> beal_cone_temp s a <= d)
                 ==> beal_cone_body_cost L (ixprod X Y)
                       (beal_cone_body_add L (ixprod X Y)
                          (beal_cone_body_add L (ixprod X Y) c'
                             (beal_cone_body_comap L Y (ixprod X Y) c ixsnd))
                          (beal_cone_body_taps L (ixprod X Y) tt ixsnd))
                       (beal_cone_env_prod A B) =
                     beal_cone_body_cost L (ixprod X Y)
                       (beal_cone_body_add L (ixprod X Y) c'
                          (beal_cone_body_comap L Y (ixprod X Y) c ixsnd))
                       (beal_cone_env_prod A B)) /\
        t <= d - h
        ==> beal_cone_body_cost L (ixprod X Y)
              (beal_cone_body_add L (ixprod X Y)
                 (beal_cone_body_shift L (ixprod X Y) r (beal_cone_up t))
                 (beal_cone_body_comap L Y (ixprod X Y) c ixsnd))
              (beal_cone_env_prod A B) =
            beal_cone_body_cost L X b A +
            beal_cone_env_drift A (beal_cone_up t) +
            beal_cone_body_cost L Y c B`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `beal_cone_body (L:beal_pm) (ixprod (X:idx->bool) (Y:idx->bool))
      (beal_cone_body_comap L X (ixprod (X:idx->bool) (Y:idx->bool)) (beal_cone_body_shift L X b
          (beal_cone_up t)) ixfst)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_BODY_COMAP THEN ASM_SIMP_TAC[beal_cone_body_shift; BEAL_CONE_BODY_MAP;
      TR_BASIC_IXPROD_FST_SND];
      ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_body_taps (L:beal_pm) (ixprod (X:idx->bool) (Y:idx->bool)) {beal_cone_up (h + t)} ixsnd =
    beal_cone_body_shift L (ixprod (X:idx->bool) (Y:idx->bool)) (beal_cone_body_tap (L:beal_pm)
        (ixprod (X:idx->bool) (Y:idx->bool)) (beal_cone_up h) ixsnd) (beal_cone_up t)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_TAPS_SINGLETON; BEAL_CONE_UP_ADD; BEAL_CONE_BODY_SHIFT_TAP;
      TR_BASIC_FINITE_IXPROD];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_CONE_TEMP_UP; FINITE_SING; BEAL_CONE_BODY_COMAP_SHIFT; BEAL_CONE_BODY_SEP_PROD;
    BEAL_CONE_COSTS_COST_PROD; BEAL_CONE_COSTS_COST_SHIFT; BEAL_DEG_PENALTY_SEP;
    beal_cone_body_shift; BEAL_CONE_BODY_ENCODES_MAP; BEAL_CONE_SEPARATION_ADD_RCOMM;
    BEAL_CONE_BODY_ADD_SHIFT; BEAL_CONE_BODY_TAP; BEAL_CONE_BODY_SEP_SHIFT; BEAL_CONE_BODY_MAP;
      BEAL_CONE_BODY_COMAP; TR_BASIC_IXPROD_FST_SND; TR_BASIC_FINITE_IXPROD]);;

(* Decoupling: if a mixed body r(x,y) becomes b(x) upon tapping y at some    *)
(* height, the joint price with c(y) dominates the sum of the prices of b    *)
(* and c                                                                     *)
let BEAL_DEG_PENALTY_DECOUPLE = prove
 (`!(L:beal_pm) X Y A B b c r h.
        beal_cone_price_model L /\ FINITE X /\ FINITE Y /\
        ~(X = {}) /\ ~(Y = {}) /\
        beal_cone_env_carrier A = X /\ beal_cone_env_carrier B = Y /\
        beal_cone_body L X b /\ beal_cone_body_sep L X b /\
        beal_cone_body L Y c /\ beal_cone_body_sep L Y c /\
        beal_cone_body L (ixprod X Y) r /\
        beal_cone_body_encodes L (ixprod X Y) r ixfst /\
        beal_cone_body_add L (ixprod X Y) r
          (beal_cone_body_tap L (ixprod X Y) (beal_cone_up h) ixsnd) =
        beal_cone_body_add L (ixprod X Y)
          (beal_cone_body_comap L X (ixprod X Y) b ixfst)
          (beal_cone_body_tap L (ixprod X Y) (beal_cone_up h) ixsnd)
        ==> beal_cone_body_cost L X b A + beal_cone_body_cost L Y c B <=
            beal_cone_body_cost L (ixprod X Y)
              (beal_cone_body_add L (ixprod X Y) r
                 (beal_cone_body_comap L Y (ixprod X Y) c ixsnd))
              (beal_cone_env_prod A B)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `FINITE (ixprod (X:idx->bool) (Y:idx->bool)) /\ ~((ixprod (X:idx->bool) (Y:idx->bool)) = {}) /\
       beal_cone_env_carrier (beal_cone_env_prod (A:beal_env) (B:beal_env)) = (ixprod (X:idx->bool)
       (Y:idx->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY;
                 BEAL_CONE_ENV_PROD];
    ALL_TAC] THEN
  X_CHOOSE_TAC `si:beal_sector` (SPEC `(beal_cone_env_prod (A:beal_env) (B:beal_env))`
      BEAL_CONE_ENV_TYPED_EXISTS) THEN
  FIRST_X_ASSUM(MP_TAC o ISPEC `ixsnd` o MATCH_MP BEAL_CONE_ENV_TYPED_POST) THEN
  REWRITE_TAC[ETA_AX] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`L:beal_pm`; `Y:idx->bool`; `c:beal_body`; `si:beal_sector`]
    BEAL_CONE_COSTS_FREE_LOW) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `d:real`) THEN
  SUBGOAL_THEN
   `!u. beal_cone_body (L:beal_pm) (ixprod (X:idx->bool) (Y:idx->bool)) (beal_cone_body_shift L
       (ixprod (X:idx->bool) (Y:idx->bool)) r u) /\
        beal_cone_body_sep L (ixprod (X:idx->bool) (Y:idx->bool))
          (beal_cone_body_add L (ixprod (X:idx->bool) (Y:idx->bool)) (beal_cone_body_shift L
              (ixprod (X:idx->bool) (Y:idx->bool)) r u) (beal_cone_body_comap (L:beal_pm) Y (ixprod
              (X:idx->bool) (Y:idx->bool)) c ixsnd))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_cone_body_shift; BEAL_CONE_BODY_MAP; BEAL_DEG_PENALTY_SEP;
     BEAL_CONE_BODY_ENCODES_MAP];
    ALL_TAC] THEN
  MP_TAC(GEN `t:real` (SPEC_ALL BEAL_DEG_PENALTY_DECOUPLE_AFFINE)) THEN
  ASM_SIMP_TAC[TR_BASIC_IXPROD_FST_SND] THEN DISCH_TAC THEN
  ABBREV_TAC `t0 = min (d - h) (&0)` THEN
  SUBGOAL_THEN `t0 <= d - h /\ t0 + t0 <= d - h` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t0" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `(ixprod (X:idx->bool) (Y:idx->bool))`; `&1 / &2`;
    `beal_cone_body_add (L:beal_pm) (ixprod (X:idx->bool) (Y:idx->bool))
       (beal_cone_body_shift L (ixprod (X:idx->bool) (Y:idx->bool)) r (vec 0))
           (beal_cone_body_comap (L:beal_pm) Y (ixprod (X:idx->bool) (Y:idx->bool)) c ixsnd)`;
    `beal_cone_body_add (L:beal_pm) (ixprod (X:idx->bool) (Y:idx->bool))
       (beal_cone_body_shift L (ixprod (X:idx->bool) (Y:idx->bool)) r (beal_cone_up (t0 + t0)))
           (beal_cone_body_comap (L:beal_pm) Y (ixprod (X:idx->bool) (Y:idx->bool)) c ixsnd)`;
    `beal_cone_body_add (L:beal_pm) (ixprod (X:idx->bool) (Y:idx->bool))
       (beal_cone_body_shift L (ixprod (X:idx->bool) (Y:idx->bool)) r
          ((&1 - &1 / &2) % vec 0 + &1 / &2 % beal_cone_up (t0 + t0))) (beal_cone_body_comap
              (L:beal_pm) Y (ixprod (X:idx->bool) (Y:idx->bool)) c ixsnd)`;
    `(beal_cone_env_prod (A:beal_env) (B:beal_env))`] BEAL_CONE_COSTS_COST_SLIDE) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_SLIDE_RULES; TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&1 - &1 / &2) % vec 0 + &1 / &2 % beal_cone_up (t0 + t0) =
    beal_cone_up t0`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_UP_MUL; VECTOR_MUL_RZERO; VECTOR_ADD_LID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_SHIFT_ZERO] THEN
  MP_TAC(ISPECL [`A:beal_env`; `&1`; `&1`; `beal_cone_up t0`;
                 `beal_cone_up t0`] BEAL_CONE_COSTS_DRIFT_MIX) THEN
  ASM_SIMP_TAC[VECTOR_MUL_LID; GSYM BEAL_CONE_UP_ADD] THEN
  DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Transfer.                                                                 *)
(* ------------------------------------------------------------------------- *)

(* Translating the penalized series to y when raw powers of y - z are        *)
(* present                                                                   *)
let BEAL_DEG_PENALTY_TRANSLATE = prove
 (`!(L:beal_pm) X z y pen.
        beal_cone_price_model L /\ FINITE X /\
        (!x. x IN X ==> z x IN beal_cone_pm_int L) /\
        (!x. x IN X ==> y x IN beal_cone_pm_int L) /\
        pen 0 = &0 /\ (!(m:num) (n:num). m <= n ==> pen m <= pen n)
        ==> beal_cone_leg_add L X
              (beal_cone_leg_power L X
                 (\x. ring_sub (beal_cone_pm_ring L) (y x) (z x)))
              (beal_cone_leg_series L X y pen) SUBSET
            beal_cone_leg_add L X
              (beal_cone_leg_series L X z pen)
              (beal_cone_leg_power L X
                 (\x. ring_sub (beal_cone_pm_ring L) (y x) (z x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN X
        ==> (z:idx->A) x IN ring_carrier (beal_cone_pm_ring (L:beal_pm)) /\
            (y:idx->A) x IN ring_carrier (beal_cone_pm_ring L)`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[beal_cone_pm_int; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `Q = beal_cone_leg_power (L:beal_pm) X
          (\x. ring_sub (beal_cone_pm_ring L) ((y:idx->A) x) ((z:idx->A) x))` THEN
  SUBGOAL_THEN
   `beal_cone_leg (L:beal_pm) X Q /\ beal_cone_leg_closed L X Q /\
    beal_cone_leg L X (beal_cone_leg_series L X (z:idx->A) pen) /\
    beal_cone_leg L X (beal_cone_leg_series L X (y:idx->A) pen)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_LEG_POWER; BEAL_CONE_LEG_CLOSED_POWER; BEAL_CONE_LEG_SERIES];
    ALL_TAC] THEN
  ABBREV_TAC
   `N = beal_cone_leg_add (L:beal_pm) X (beal_cone_leg_series L X (z:idx->A) pen) Q` THEN
  SUBGOAL_THEN `beal_cone_leg (L:beal_pm) X N` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN ASM_SIMP_TAC[BEAL_CONE_LEG_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_deg_load (L:beal_pm) {0} N (\i:num. (y:idx->A)) (\k. pen (k 0))`
  ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN MATCH_MP_TAC BEAL_DEG_LOAD_TRANSLATE THEN
    EXISTS_TAC `\i:num. (z:idx->A)` THEN
    ASM_SIMP_TAC[FINITE_SING; IN_SING] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[beal_deg_load] THEN X_GEN_TAC `k:num->num` THEN
      MATCH_MP_TAC BEAL_CONE_LEG_SPANS_LEG_CONGR THEN
      MAP_EVERY EXISTS_TAC
       [`L:beal_pm`; `X:idx->bool`;
        `\x:idx. ring_mul (beal_cone_pm_ring (L:beal_pm))
                   (beal_cone_pm_scl L (pen ((k:num->num) 0)))
                   (ring_pow (beal_cone_pm_ring L) ((z:idx->A) x) (k 0))`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[BEAL_CONE_LEG_GEN_SERIES; BEAL_CONE_LEG_GEN_MEM; IN_UNIV];
        ASM_SIMP_TAC[RING_PRODUCT_SING; RING_POW]];
      ASM_SMT_TAC[];
      ASM_SMT_TAC[BEAL_CONE_LEG_MEM_POWER; IN_SUBRING_SUB; BEAL_CONE_PM_INT_SUBRING]];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_cone_leg_series (L:beal_pm) X (y:idx->A) pen SUBSET N`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`; `y:idx->A`; `pen:num->real`]
      BEAL_CONE_LEG_GEN_SERIES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (ONCE_REWRITE_RULE[IMP_CONJ] BEAL_CONE_LEG_GEN_LE)) THEN
    ASM_REWRITE_TAC[IN_UNIV] THEN X_GEN_TAC `i:num` THEN
    MATCH_MP_TAC BEAL_CONE_LEG_SPANS_LEG_CONGR THEN
    MAP_EVERY EXISTS_TAC
     [`L:beal_pm`; `X:idx->bool`;
      `\x:idx. ring_mul (beal_cone_pm_ring (L:beal_pm)) (beal_cone_pm_scl L (pen (i:num)))
                 (ring_product (beal_cone_pm_ring (L:beal_pm)) {0} (\j:num. ring_pow
                     (beal_cone_pm_ring (L:beal_pm)) ((y:idx->A) x) i))`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `\j:num. (i:num)` o
        GEN_REWRITE_RULE I [beal_deg_load]) THEN
      REWRITE_TAC[];
      ASM_SIMP_TAC[RING_PRODUCT_SING; RING_POW]];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_CONE_LEG_ADD_MONO; BEAL_CONE_LEG_ADD_SYM;
    BEAL_CONE_LEG_ADD_ASSOC; beal_cone_leg_closed]);;

(* A leg is closed under differences                                         *)
let BEAL_DEG_PENALTY_LEG_SUB_MEM = prove
 (`!(L:beal_pm) X M f g.
        beal_cone_price_model L /\ beal_cone_leg L X M /\ f IN M /\ g IN M
        ==> (\x. ring_sub (beal_cone_pm_ring (L:beal_pm)) (f x) (g x)) IN M`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. ring_mul (beal_cone_pm_ring (L:beal_pm))
           (ring_neg (beal_cone_pm_ring L) (ring_1 (beal_cone_pm_ring L)))
           ((g:idx->A) x)) IN M`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_LEG_SMUL; BEAL_CONE_PM_INT_SUBRING; subring_of];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CONE_LEG_SPANS_LEG_CLAUSES) THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPANS_LEG_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_pm`; `X:idx->bool`;
    `\x:idx. ring_add (beal_cone_pm_ring (L:beal_pm)) ((f:idx->A) x)
               (ring_mul (beal_cone_pm_ring L)
                  (ring_neg (beal_cone_pm_ring L) (ring_1 (beal_cone_pm_ring L)))
                  ((g:idx->A) x))`] THEN
  ASM_SIMP_TAC[RING_RULE
   `!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r
              ==> ring_sub r a b =
                  ring_add r a (ring_mul r (ring_neg r (ring_1 r)) b)`]);;

(* One inclusion of BEAL_DEG_PENALTY_LATCH, for any integral w               *)
let BEAL_DEG_PENALTY_LATCH_LE = prove
 (`!(L:beal_pm) X w y E.
        beal_cone_price_model L /\ FINITE X /\
        (!x. x IN X ==> w x IN beal_cone_pm_int L) /\
        (!x. x IN X ==> y x IN beal_cone_pm_int L) /\
        beal_cone_leg L X E /\ beal_cone_leg_closed L X E /\ y IN E
        ==> beal_cone_leg_add L X
              (beal_cone_leg_power L X (\x. ring_sub (beal_cone_pm_ring (L:beal_pm)) (y x) (w x))) E SUBSET
            beal_cone_leg_add L X (beal_cone_leg_power L X w) E`,
  ASM_SMT_TAC[BEAL_CONE_LEG_POWER; BEAL_CONE_LEG_CLOSED_POWER; BEAL_CONE_LEG_ADD;
    BEAL_CONE_LEG_CLOSED_ADD; BEAL_CONE_LEG_LE_ADD_LEFT; BEAL_CONE_LEG_LE_ADD_RIGHT;
    BEAL_CONE_LEG_CLOSED_ADD_LE; BEAL_CONE_LEG_CLOSED_POWER_LE; BEAL_DEG_PENALTY_LEG_SUB_MEM;
    BEAL_CONE_LEG_MEM_POWER]);;

(* With y latched, powers of z are equivalent to powers of y - z             *)
let BEAL_DEG_PENALTY_LATCH = prove
 (`!(L:beal_pm) X z y E.
        beal_cone_price_model L /\ FINITE X /\
        (!x. x IN X ==> z x IN beal_cone_pm_int L) /\
        (!x. x IN X ==> y x IN beal_cone_pm_int L) /\
        beal_cone_leg L X E /\ beal_cone_leg_closed L X E /\ y IN E
        ==> beal_cone_leg_add L X
              (beal_cone_leg_power L X
                 (\x. ring_sub (beal_cone_pm_ring L) (y x) (z x))) E =
            beal_cone_leg_add L X (beal_cone_leg_power L X z) E`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_DEG_PENALTY_LATCH_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`;
    `\x:idx. ring_sub (beal_cone_pm_ring (L:beal_pm)) ((y:idx->A) x) ((z:idx->A) x)`; `y:idx->A`;
    `E:(idx->A)->bool`] BEAL_DEG_PENALTY_LATCH_LE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[IN_SUBRING_SUB; BEAL_CONE_PM_INT_SUBRING];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC BEAL_CONE_LEG_POWER_CONGR THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_cone_pm_int; IN_ELIM_THM]) THEN
  ASM_SIMP_TAC[RING_RULE
   `!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r
              ==> ring_sub r a (ring_sub r a b) = b`]);;

(* Lemmas for BEAL_DEG_PENALTY_TRANSFER. Associativity, commutativity and    *)
(* left commutativity of the sum of bodies as conditional rewrite rules,     *)
(* and the tactic that normalizes sums of bodies with them                   *)
let BEAL_DEG_PENALTY_BODY_AC = prove
 (`!(L:beal_pm) X.
        beal_cone_price_model L
        ==> (!a b c. beal_cone_body L X a /\ beal_cone_body L X b /\
                     beal_cone_body L X c
                     ==> beal_cone_body_add L X (beal_cone_body_add L X a b) c =
                         beal_cone_body_add L X a (beal_cone_body_add L X b c)) /\
            (!a b. beal_cone_body L X a /\ beal_cone_body L X b
                   ==> beal_cone_body_add L X a b = beal_cone_body_add L X b a) /\
            (!a b c. beal_cone_body L X a /\ beal_cone_body L X b /\
                     beal_cone_body L X c
                     ==> beal_cone_body_add L X a (beal_cone_body_add L X b c) =
                         beal_cone_body_add L X b (beal_cone_body_add L X a c))`,
  ASM_SMT_TAC[BEAL_CONE_BODY_ADD_ASSOC; BEAL_CONE_BODY_ADD_SYM]);;

let BEAL_DEG_PENALTY_AC_TAC =
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[BEAL_CONE_BODY_ADD; MATCH_MP BEAL_DEG_PENALTY_BODY_AC th]);;

(* A ring identity                                                           *)
let BEAL_DEG_PENALTY_SUB_ADD = prove
 (`!(r:A ring) a b c.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_sub r a b = ring_add r (ring_sub r (ring_sub r a b) c) c`,
  RING_TAC);;

(* The permutation (x,v) |-> (x, sg (z x) v) is an isomorphism of the        *)
(* product environment                                                       *)
let BEAL_DEG_PENALTY_TRANSFER_ISO = prove
 (`!(L:beal_pm) X Y A S (z:idx->A) (sg:A->idx->idx).
        beal_cone_env_carrier A = X /\
        (!x. x IN X ==> z x IN ring_carrier (beal_cone_pm_ring (L:beal_pm))) /\
        beal_cone_env_typed A S z /\
        (!t. t IN ring_carrier (beal_cone_pm_ring (L:beal_pm)) ==> BIJ (sg t) Y Y)
        ==> beal_cone_env_is_iso (beal_cone_env_prod (A:beal_env) (beal_cone_env_atom S
            (Y:idx->bool))) (beal_cone_env_prod (A:beal_env) (beal_cone_env_atom S (Y:idx->bool)))
            (\u:idx. ixpair (ixfst u) ((sg:A->idx->idx) ((z:idx->A) (ixfst u)) (ixsnd u)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x v v'. x IN X /\ v IN Y /\ v' IN Y
             ==> (sg:A->idx->idx) ((z:idx->A) x) v IN Y /\
                 (sg (z x) v = sg (z x) v' <=> v = v') /\
                 ?w. w IN Y /\ sg (z x) w = v`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BIJ; INJ; SURJ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_cone_env_is_iso; BEAL_CONE_ENV_PROD; BEAL_CONE_ENV_ATOM] THEN CONJ_TAC THENL
   [REWRITE_TAC[BIJ; INJ; SURJ; TR_BASIC_FORALL_IN_IXPROD; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    REWRITE_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[];
      ASM_SMT_TAC[];
      ASM_MESON_TAC[];
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      MAP_EVERY X_GEN_TAC [`v:idx`] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:idx`; `v:idx`; `v:idx`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:idx` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
      EXISTS_TAC `ixpair x (w:idx)` THEN
      ASM_REWRITE_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD]];
    ALL_TAC] THEN
  X_GEN_TAC `si:beal_sector` THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  X_GEN_TAC `x:idx` THEN DISCH_TAC THEN X_GEN_TAC `v:idx` THEN DISCH_TAC THEN
  X_GEN_TAC `x':idx` THEN DISCH_TAC THEN X_GEN_TAC `v':idx` THEN DISCH_TAC THEN
  REWRITE_TAC[TR_BASIC_IXPAIR; BEAL_CONE_ENV_PROD; BEAL_CONE_ENV_ATOM] THEN
  ASM_SMT_TAC[BEAL_CONE_ENV_TYPED_MONO; beal_cone_env_typed]);;

(* The frame inequality over legs M1 .. M5 and bodies t1, t2, t3, t of any   *)
(* index set: from the error wire (t with M5 at the site is framed by t), by *)
(* the sandwich and the monoid laws of bodies                                *)
let BEAL_DEG_PENALTY_FRAME_LEGS = prove
 (`!(L:beal_pm) X M1 M2 M3 M4 M5 t1 t2 t3 t p e.
        beal_cone_price_model L /\
        beal_cone_leg L X M1 /\ beal_cone_leg L X M2 /\ beal_cone_leg L X M3 /\
        beal_cone_leg L X M4 /\ beal_cone_leg L X M5 /\
        beal_cone_body L X t1 /\ beal_cone_body L X t2 /\ beal_cone_body L X t3 /\
        beal_cone_body L X t /\
        beal_cone_body_frame_le L X
          (beal_cone_body_add L X t (beal_cone_leg_at_site L X M5 p)) t e /\
        t1 SUBSET t /\ beal_cone_body_add L X t2 t3 = t /\
        beal_cone_leg_add L X M1 M2 SUBSET beal_cone_leg_add L X M3 M1 /\
        M1 SUBSET beal_cone_leg_add L X M5 M4
        ==> beal_cone_body_frame_le L X
              (beal_cone_body_add L X (beal_cone_leg_at_site L X M1 p)
                 (beal_cone_body_add L X t1 (beal_cone_leg_at_site L X M2 p)))
              (beal_cone_body_add L X (beal_cone_leg_at_site L X M3 p)
                 (beal_cone_body_add L X t2
                    (beal_cone_body_add L X t3 (beal_cone_leg_at_site L X M4 p))))
              e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_cone_body (L:beal_pm) X (beal_cone_leg_at_site L X M1 p) /\
    beal_cone_body L X (beal_cone_leg_at_site L X M2 p) /\
    beal_cone_body L X (beal_cone_leg_at_site L X M3 p) /\
    beal_cone_body L X (beal_cone_leg_at_site L X M4 p) /\
    beal_cone_body L X (beal_cone_leg_at_site L X M5 p)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[BEAL_CONE_LEG_AT_SITE]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CONE_BODY_FRAME_LE_SANDWICH THEN
  MAP_EVERY EXISTS_TAC
   [`beal_cone_body_add (L:beal_pm) X
       (beal_cone_body_add L X t (beal_cone_leg_at_site L X M5 p))
       (beal_cone_body_add L X (beal_cone_leg_at_site L X M3 p)
          (beal_cone_leg_at_site L X M4 p))`;
    `beal_cone_body_add (L:beal_pm) X t
       (beal_cone_body_add L X (beal_cone_leg_at_site L X M3 p)
          (beal_cone_leg_at_site L X M4 p))`] THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_FRAME_LE_ADD_RIGHT] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `beal_cone_body_add (L:beal_pm) X (beal_cone_leg_at_site L X M1 p)
        (beal_cone_body_add L X t1 (beal_cone_leg_at_site L X M2 p)) =
      beal_cone_body_add L X t1
        (beal_cone_leg_at_site L X (beal_cone_leg_add L X M1 M2) p) /\
      beal_cone_body_add L X
        (beal_cone_body_add L X t (beal_cone_leg_at_site L X M5 p))
        (beal_cone_body_add L X (beal_cone_leg_at_site L X M3 p)
           (beal_cone_leg_at_site L X M4 p)) =
      beal_cone_body_add L X t
        (beal_cone_leg_at_site L X
           (beal_cone_leg_add L X M3 (beal_cone_leg_add L X M5 M4)) p)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_SIMP_TAC[BEAL_CONE_LEG_AT_SITE_ADD; BEAL_CONE_LEG_ADD] THEN
      CONJ_TAC THEN BEAL_DEG_PENALTY_AC_TAC;
      ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_CONE_SEPARATION_ADD_MONO2; BEAL_CONE_LEG_AT_SITE; BEAL_CONE_LEG_ADD;
      BEAL_CONE_LEG_AT_SITE_MONO; SUBSET_TRANS; BEAL_CONE_LEG_ADD_MONO];
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    MATCH_MP_TAC(SET_RULE `(s:Z->bool) = t ==> s SUBSET t`) THEN
    BEAL_DEG_PENALTY_AC_TAC]);;

(* The frame inequality of the proof of BEAL_DEG_PENALTY_TRANSFER, after     *)
(* the common context is removed: BEAL_CONE_BODY_WIRE_POWER for the error,   *)
(* sandwiched                                                                *)
let BEAL_DEG_PENALTY_TRANSFER_FRAME = prove
 (`!(L:beal_pm) X Y (z:idx->A) y pen b (sg:A->idx->idx) d h.
        beal_cone_price_model L /\ FINITE X /\ FINITE Y /\
        (!x. x IN X ==> z x IN beal_cone_pm_int L) /\
        (!v. v IN Y ==> y v IN beal_cone_pm_int L) /\
        pen 0 = &0 /\ (!(m:num) (n:num). m <= n ==> pen m <= pen n) /\
        &0 < b /\
        (!t. t IN ring_carrier (beal_cone_pm_ring (L:beal_pm)) ==> BIJ (sg t) Y Y) /\
        (!x v. x IN X /\ v IN Y
               ==> (beal_cone_pm_av (L:beal_pm)) (ring_sub (beal_cone_pm_ring (L:beal_pm))
                   (ring_sub (beal_cone_pm_ring (L:beal_pm)) (y v) (z x)) (y (sg (z x) v)))
                   <= exp(--b))
        ==> beal_cone_body_frame_le L (ixprod (X:idx->bool) (Y:idx->bool))
              (beal_cone_body_add L (ixprod (X:idx->bool) (Y:idx->bool)) (beal_cone_leg_at_site
                  (L:beal_pm) (ixprod (X:idx->bool) (Y:idx->bool)) (beal_cone_leg_power L (ixprod
                  (X:idx->bool) (Y:idx->bool)) (\u:idx. ring_sub (beal_cone_pm_ring (L:beal_pm))
                  ((y:idx->A) (ixsnd u)) ((z:idx->A) (ixfst u)))) (beal_cone_up h))
                  (beal_cone_body_add L (ixprod (X:idx->bool) (Y:idx->bool)) (beal_cone_body_tap
                  (L:beal_pm) (ixprod (X:idx->bool) (Y:idx->bool)) d ixsnd) (beal_cone_leg_at_site
                  (L:beal_pm) (ixprod (X:idx->bool) (Y:idx->bool)) (beal_cone_leg_series L (ixprod
                  (X:idx->bool) (Y:idx->bool)) (\u:idx. (y:idx->A) (ixsnd u)) pen) (beal_cone_up
                  h))))
              (beal_cone_body_add L (ixprod (X:idx->bool) (Y:idx->bool)) (beal_cone_leg_at_site
                  (L:beal_pm) (ixprod (X:idx->bool) (Y:idx->bool)) (beal_cone_leg_series L (ixprod
                  (X:idx->bool) (Y:idx->bool)) (\u:idx. (z:idx->A) (ixfst u)) pen) (beal_cone_up
                  h))
                 (beal_cone_body_add L (ixprod (X:idx->bool) (Y:idx->bool)) (beal_cone_body_tap
                     (L:beal_pm) (ixprod (X:idx->bool) (Y:idx->bool)) d (\u:idx. (z:idx->A) (ixfst
                     u)))
                    (beal_cone_body_add L (ixprod (X:idx->bool) (Y:idx->bool)) (beal_cone_body_tap
                        (L:beal_pm) (ixprod (X:idx->bool) (Y:idx->bool)) d (\u:idx.
                        (sg:A->idx->idx) ((z:idx->A) (ixfst u)) (ixsnd u))) (beal_cone_leg_at_site
                        (L:beal_pm) (ixprod (X:idx->bool) (Y:idx->bool)) (beal_cone_leg_power L
                        (ixprod (X:idx->bool) (Y:idx->bool)) (\u:idx. (y:idx->A) ((sg:A->idx->idx)
                        ((z:idx->A) (ixfst u)) (ixsnd u)))) (beal_cone_up h)))))
              (beal_bose_cost (dist(d,(beal_cone_up h))) b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (ixprod (X:idx->bool) (Y:idx->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN (ixprod (X:idx->bool) (Y:idx->bool))
        ==> ixfst u IN X /\ ixsnd u IN Y /\
            (z:idx->A) (ixfst u) IN beal_cone_pm_int L /\
            z (ixfst u) IN ring_carrier (beal_cone_pm_ring (L:beal_pm)) /\
            (y:idx->A) (ixsnd u) IN beal_cone_pm_int L /\
            y (ixsnd u) IN ring_carrier (beal_cone_pm_ring (L:beal_pm)) /\
            (sg:A->idx->idx) (z (ixfst u)) (ixsnd u) IN Y /\
            y (sg (z (ixfst u)) (ixsnd u)) IN beal_cone_pm_int L /\
            y (sg (z (ixfst u)) (ixsnd u)) IN ring_carrier (beal_cone_pm_ring (L:beal_pm))`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!a:A. a IN beal_cone_pm_int L ==> a IN ring_carrier (beal_cone_pm_ring (L:beal_pm))`
    ASSUME_TAC THENL [SIMP_TAC[beal_cone_pm_int; IN_ELIM_THM]; ALL_TAC] THEN
    ASM_SMT_TAC[BIJ; INJ; TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN (ixprod (X:idx->bool) (Y:idx->bool))
        ==> ring_sub (beal_cone_pm_ring (L:beal_pm))
              (ring_sub (beal_cone_pm_ring L) ((y:idx->A) (ixsnd u)) ((z:idx->A) (ixfst u)))
              (y ((sg:A->idx->idx) (z (ixfst u)) (ixsnd u))) IN
            ring_carrier (beal_cone_pm_ring L) /\
            beal_cone_pm_av L
              (ring_sub (beal_cone_pm_ring L)
                 (ring_sub (beal_cone_pm_ring L) (y (ixsnd u)) (z (ixfst u)))
                 (y (sg (z (ixfst u)) (ixsnd u)))) <= exp(--b) /\
            ring_sub (beal_cone_pm_ring L)
              (ring_sub (beal_cone_pm_ring L) (y (ixsnd u)) (z (ixfst u)))
              (y (sg (z (ixfst u)) (ixsnd u))) IN beal_cone_pm_int L`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `b /\ (b ==> a /\ c) ==> a /\ b /\ c`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    REWRITE_TAC[beal_cone_pm_int; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_SUB; REAL_LE_TRANS; REAL_EXP_0; REAL_EXP_MONO_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_DEG_PENALTY_FRAME_LEGS THEN
  MAP_EVERY EXISTS_TAC
   [`beal_cone_leg_power (L:beal_pm) (ixprod X Y)
       (\u:idx. ring_sub (beal_cone_pm_ring L)
                  (ring_sub (beal_cone_pm_ring L) ((y:idx->A) (ixsnd u)) ((z:idx->A) (ixfst u)))
                  (y ((sg:A->idx->idx) (z (ixfst u)) (ixsnd u))))`;
    `beal_cone_body_tap (L:beal_pm) (ixprod X Y) d
       (\u:idx. (z:idx->A) (ixfst u),(sg:A->idx->idx) (z (ixfst u)) (ixsnd u))`] THEN
  ASM_SIMP_TAC[BEAL_CONE_LEG_POWER; BEAL_CONE_LEG_SERIES; BEAL_CONE_BODY_TAP;
               BEAL_DEG_PENALTY_TRANSLATE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_WIRE_POWER; BIJ; INJ];
    ASM_SMT_TAC[BEAL_CONE_BODY_TAP_MONO; BIJ; INJ];
    ASM_SIMP_TAC[BEAL_CONE_BODY_TAP_PAIR];
    W(MP_TAC o PART_MATCH (rand o rand) BEAL_CONE_LEG_POWER_ADD_LE o rand o snd) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(SET_RULE `(s:Z->bool) = s' ==> s' SUBSET t ==> s SUBSET t`) THEN
    ASM_SMT_TAC[BEAL_CONE_LEG_POWER_CONGR; BEAL_DEG_PENALTY_SUB_ADD]]);;

(* The cost part of the proof of BEAL_DEG_PENALTY_TRANSFER, for any bodies b,  *)
(* c on the model side, b', c' on the target side, a mixed body r and an       *)
(* isomorphism e of the product environment: BEAL_DEG_PENALTY_DECOUPLE, the    *)
(* cost laws BEAL_CONE_COSTS_COST_PROD and _COST_ISO, and                      *)
(* BEAL_CONE_BODY_FRAME_LE_COST                                                *)
let BEAL_DEG_PENALTY_TRANSFER_COST = prove
 (`!(L:beal_pm) X Y A B b c b' c' r e k h.
        beal_cone_price_model L /\ FINITE X /\ FINITE Y /\
        ~(X = {}) /\ ~(Y = {}) /\
        beal_cone_env_carrier A = X /\ beal_cone_env_carrier B = Y /\
        beal_cone_body L X b /\ beal_cone_body_sep L X b /\
        beal_cone_body L Y c /\ beal_cone_body_sep L Y c /\
        beal_cone_body L X b' /\ beal_cone_body_sep L X b' /\
        beal_cone_body L Y c' /\ beal_cone_body_sep L Y c' /\
        beal_cone_body L (ixprod X Y) r /\
        beal_cone_body_encodes L (ixprod X Y) r ixfst /\
        beal_cone_body_add L (ixprod X Y) r
          (beal_cone_body_tap L (ixprod X Y) (beal_cone_up h) ixsnd) =
        beal_cone_body_add L (ixprod X Y)
          (beal_cone_body_comap L X (ixprod X Y) b ixfst)
          (beal_cone_body_tap L (ixprod X Y) (beal_cone_up h) ixsnd) /\
        beal_cone_env_is_iso (beal_cone_env_prod A B) (beal_cone_env_prod A B) e /\
        beal_cone_body_frame_le L (ixprod X Y)
          (beal_cone_body_add L (ixprod X Y) r
             (beal_cone_body_comap L Y (ixprod X Y) c ixsnd))
          (beal_cone_body_add L (ixprod X Y)
             (beal_cone_body_comap L X (ixprod X Y) b' (\u. ixfst (e u)))
             (beal_cone_body_comap L Y (ixprod X Y) c' (\u. ixsnd (e u)))) k
        ==> beal_cone_body_cost L X b A + beal_cone_body_cost L Y c B <=
            beal_cone_body_cost L X b' A + beal_cone_body_cost L Y c' B + k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [beal_cone_env_is_iso]) THEN
  ASM_SIMP_TAC[BIJ; INJ; BEAL_CONE_ENV_PROD] THEN STRIP_TAC THEN
  ABBREV_TAC
   `q = beal_cone_body_add (L:beal_pm) (ixprod X Y)
          (beal_cone_body_comap L X (ixprod X Y) b' ixfst)
          (beal_cone_body_comap L Y (ixprod X Y) c' ixsnd)` THEN
  SUBGOAL_THEN
   `beal_cone_body_comap (L:beal_pm) (ixprod X Y) (ixprod X Y) q e =
    beal_cone_body_add L (ixprod X Y)
      (beal_cone_body_comap L X (ixprod X Y) b' (\u. ixfst (e u)))
      (beal_cone_body_comap L Y (ixprod X Y) c' (\u. ixsnd (e u)))`
  (SUBST_ALL_TAC o SYM) THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_COMAP_ADD; BEAL_CONE_BODY_COMAP_COMAP; BEAL_CONE_BODY_COMAP;
     TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_DEG_PENALTY_DECOUPLE) THEN
  ASM_SMT_TAC[BEAL_CONE_COSTS_COST_PROD; BEAL_CONE_COSTS_COST_ISO; BEAL_CONE_BODY_FRAME_LE_COST;
    BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_COMAP; BEAL_DEG_PENALTY_SEP; BEAL_CONE_BODY_SEP_COMAP;
      BEAL_CONE_BODY_SEP_PROD; TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY; BEAL_CONE_ENV_PROD;
        TR_BASIC_IXPROD_FST_SND]);;

(* Transfer from the model y to the target z. The translate y - z must be    *)
(* realized up to high precision by a permutation of y (depending on z).     *)
(* The model penalty-price drop covers the target price drop, up to an       *)
(* error wire                                                                *)
let BEAL_DEG_PENALTY_TRANSFER = prove
 (`!(L:beal_pm) X Y A S c z y pen b sg d h.
        beal_cone_price_model L /\ FINITE X /\ FINITE Y /\
        ~(X = {}) /\ ~(Y = {}) /\
        beal_cone_env_carrier A = X /\
        beal_cone_body L X c /\ beal_cone_body_sep L X c /\
        (!x. x IN X ==> z x IN beal_cone_pm_int L) /\
        beal_cone_env_typed A S z /\
        (!v. v IN Y ==> y v IN beal_cone_pm_int L) /\
        pen 0 = &0 /\ (!(m:num) (n:num). m <= n ==> pen m <= pen n) /\
        &0 < b /\
        (!t. t IN ring_carrier (beal_cone_pm_ring L) ==> BIJ (sg t) Y Y) /\
        (!x v. x IN X /\ v IN Y
               ==> beal_cone_pm_av L
                     (ring_sub (beal_cone_pm_ring L)
                        (ring_sub (beal_cone_pm_ring L) (y v) (z x))
                        (y (sg (z x) v))) <= exp(--b))
        ==> beal_cone_body_cost L X
              (beal_cone_body_add L X c
                 (beal_cone_leg_at_site L X
                    (beal_cone_leg_series L X z (\n. &0)) (beal_cone_up h))) A +
            beal_cone_body_cost L Y
              (beal_cone_body_add L Y
                 (beal_cone_body_tap L Y d (\x:idx. x))
                 (beal_cone_leg_at_site L Y
                    (beal_cone_leg_series L Y y pen) (beal_cone_up h)))
              (beal_cone_env_atom S Y) <=
            beal_cone_body_cost L X
              (beal_cone_body_add L X
                 (beal_cone_body_add L X c
                    (beal_cone_leg_at_site L X
                       (beal_cone_leg_series L X z pen) (beal_cone_up h)))
                 (beal_cone_body_tap L X d z)) A +
            beal_cone_body_cost L Y
              (beal_cone_body_add L Y
                 (beal_cone_body_tap L Y d (\x:idx. x))
                 (beal_cone_leg_at_site L Y
                    (beal_cone_leg_power L Y y) (beal_cone_up h)))
              (beal_cone_env_atom S Y) +
            beal_bose_cost (dist(d,beal_cone_up h)) b`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_CONE_LEG_SERIES_ZERO_PEN] THEN
  SUBGOAL_THEN
   `FINITE (ixprod (X:idx->bool) (Y:idx->bool)) /\
    (!x. x IN X ==> (z:idx->A) x IN ring_carrier (beal_cone_pm_ring (L:beal_pm))) /\
    (!v. v IN Y ==> (y:idx->A) v IN ring_carrier (beal_cone_pm_ring L)) /\
    (!u. u IN ixprod X Y ==> ixfst u IN X /\ ixsnd u IN Y)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[beal_cone_pm_int; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD] THEN MESON_TAC[TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN ixprod X Y
        ==> (z:idx->A) (ixfst u) IN beal_cone_pm_int L /\
            z (ixfst u) IN ring_carrier (beal_cone_pm_ring (L:beal_pm)) /\
            (y:idx->A) (ixsnd u) IN beal_cone_pm_int L /\
            y (ixsnd u) IN ring_carrier (beal_cone_pm_ring L) /\
            (sg:A->idx->idx) (z (ixfst u)) (ixsnd u) IN Y`
  ASSUME_TAC THENL [ASM_SMT_TAC[BIJ; INJ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_leg (L:beal_pm) X (beal_cone_leg_series L X (z:idx->A) pen) /\
    beal_cone_leg L Y (beal_cone_leg_series L Y (y:idx->A) pen) /\
    beal_cone_leg L (ixprod X Y) (beal_cone_leg_series L (ixprod X Y) (\u. z (ixfst u)) pen) /\
    beal_cone_leg L (ixprod X Y) (beal_cone_leg_series L (ixprod X Y) (\u. y (ixsnd u)) pen) /\
    (!f:idx->A. beal_cone_leg L (ixprod X Y) (beal_cone_leg_power L (ixprod X Y) f))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_LEG_SERIES; BEAL_CONE_LEG_POWER]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_DEG_PENALTY_TRANSFER_COST THEN
  MAP_EVERY EXISTS_TAC
   [`beal_cone_body_add (L:beal_pm) (ixprod X Y)
       (beal_cone_body_comap L X (ixprod X Y) c ixfst)
       (beal_cone_leg_at_site L (ixprod X Y)
          (beal_cone_leg_power L (ixprod X Y)
             (\u:idx. ring_sub (beal_cone_pm_ring L) ((y:idx->A) (ixsnd u)) ((z:idx->A) (ixfst u))))
          (beal_cone_up h))`;
    `\u:idx. ixpair (ixfst u) ((sg:A->idx->idx) ((z:idx->A) (ixfst u)) (ixsnd u))`;
    `h:real`] THEN
  ASM_SIMP_TAC[BEAL_CONE_ENV_ATOM; BEAL_CONE_BODY_ADD; BEAL_CONE_LEG_AT_SITE; BEAL_CONE_LEG_POWER;
               BEAL_CONE_BODY_TAP; BEAL_CONE_BODY_SEP_ADD_RIGHT; BEAL_CONE_BODY_SEP_TAP;
               BEAL_CONE_BODY_COMAP; BEAL_CONE_BODY_ENCODES_ADD_RIGHT;
               BEAL_CONE_BODY_SEP_ENCODES_COMAP; TR_BASIC_IXPAIR; ETA_AX] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP_ADD; BEAL_CONE_LEG_COMAP_AT_SITE; BEAL_CONE_LEG_COMAP_POWER;
                 BEAL_CONE_LEG_AT_SITE; BEAL_CONE_LEG_POWER; GSYM BEAL_CONE_LEG_TAP_AT_SITE;
                 BEAL_CONE_BODY_ADD_ASSOC; BEAL_CONE_BODY_COMAP; BEAL_CONE_LEG_TAP;
                 GSYM BEAL_CONE_LEG_AT_SITE_ADD; BEAL_DEG_PENALTY_LATCH; BEAL_CONE_LEG_CLOSED_TAP;
                 BEAL_CONE_LEG_MEM_TAP];
    MATCH_MP_TAC BEAL_DEG_PENALTY_TRANSFER_ISO THEN
    MAP_EVERY EXISTS_TAC [`L:beal_pm`; `X:idx->bool`] THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP_ADD; BEAL_CONE_BODY_COMAP_TAP; BEAL_CONE_LEG_COMAP_AT_SITE;
                 BEAL_CONE_LEG_COMAP_POWER; BEAL_CONE_LEG_COMAP_SERIES; BEAL_CONE_BODY_ADD;
                 BEAL_CONE_LEG_AT_SITE; BEAL_CONE_LEG_POWER; BEAL_CONE_BODY_TAP;
                 BEAL_CONE_BODY_COMAP; ETA_AX; BEAL_CONE_BODY_ADD_ASSOC] THEN
    MATCH_MP_TAC BEAL_CONE_BODY_FRAME_LE_ADD_LEFT THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_ADD; BEAL_CONE_LEG_AT_SITE; BEAL_CONE_BODY_TAP;
                 BEAL_CONE_BODY_COMAP] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_CONE_BODY_ADD; BEAL_CONE_LEG_AT_SITE; BEAL_CONE_BODY_TAP];
      MATCH_MP_TAC BEAL_DEG_PENALTY_TRANSFER_FRAME THEN ASM_REWRITE_TAC[]]]);;

type_invention_error := false;;
