(* ========================================================================= *)
(* A clock correction job in a tag test (RH_CLOCK_JOB_TAG). The integral     *)
(* trace is transported through the evaluation map of the test, the fan      *)
(* cuts the spectral algebra into bins, and RH_CLOCK_TAG_SPEED_TRACE_TAG     *)
(* gives the tag postcondition.                                              *)
(*                                                                           *)
(* Encoding (RH/rh_clock_job_tag.ml, RH/rh_clock_geometry_scene.ml,          *)
(* RH/rh_clock_tag_compare.ml, RH/rh_clock_integer_run.ml).                  *)
(*  - A fan is the fan data n x y cut with rh_fan n x y cut; the cells are   *)
(*    the bins rh_fan_bins n; the times, the ends and the walls are          *)
(*    functions and a set on rh_fan_bin, with ends SUBSET rh_fan_bins n and  *)
(*    rh_cell (walls i) for bins i.                                          *)
(*  - The speed data are forward, target with                                *)
(*    rh_clock_tag_speed p (rh_fan_bins n) (rh_clock_pitch_scene             *)
(*    (rh_clock_job_pitch jb) n x y cut time ends walls) forward target.     *)
(*  - The correction formula f is used through the criterion in the ring of  *)
(*    endomorphisms of the spectral algebra, so the hypothesis is            *)
(*    rh_clock_is_correction p (rh_fan_bins n) time f (:B->B) for the        *)
(*    carrier type B of the tag postcondition rh_clock_job_tag ... (:K)      *)
(*    (:B), as in RH_CLOCK_TAG_SPEED_TRACE_TAG.                              *)
(*  - The trace of integral signals follows the convention of                *)
(*    RH/rh_clock_peel_job.ml: the ring product_ring (rh_view_carrier V)     *)
(*    (\v. integer_ring), letters and anchor restricted to the label set.    *)
(*  - The theorem assumes rh_clock_params p, the job predicate on the        *)
(*    carrier of V and the fan predicate.                                    *)
(*                                                                           *)
(* Priority: prioritize_real (stated in the preamble).                       *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 6 theorems of this file are kept.    *)

type_invention_error := false;;
needs "RH/rh_clock_job_tag.ml";;
needs "RH/rh_clock_geometry_scene.ml";;
needs "RH/rh_clock_integer_run.ml";;
needs "RH/rh_clock_formula_api.ml";;
needs "RH/rh_clock_tag_compare.ml";;
needs "RH/rh_reflection_fan_spectral.ml";;
needs "RH/rh_resonance_seed_rigid_support.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: the evaluation of a core test on integral signals.       *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_TAG_JOB_EVAL_RESTRICT = prove
 (`!(k:K ring) (A:B ring) alg Es red ph x.
        rh_core_test k A alg Es red ph
        ==> rh_core_test_eval red ph (RESTRICTION Es x) =
            rh_core_test_eval red ph x`,
  REWRITE_TAC[rh_core_test; rh_core_test_eval] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN SIMP_TAC[RESTRICTION]);;

let RH_CLOCK_TAG_JOB_EVAL_SUB = prove
 (`!(k:K ring) (A:B ring) alg Es red ph x y.
        ring_homomorphism (k,A) alg /\ rh_core_test k A alg Es red ph
        ==> rh_core_test_eval red ph (\e. x e - y e) =
            ring_sub A (rh_core_test_eval red ph x) (rh_core_test_eval red ph y)`,
  MATCH_ACCEPT_TAC RH_RESONANCE_LOW_EVAL_SUB);;

let RH_CLOCK_TAG_JOB_EVAL_RING_HOM = prove
 (`!(k:K ring) (A:B ring) alg Es red ph.
        ring_homomorphism (k,A) alg /\ rh_core_test k A alg Es red ph
        ==> ring_homomorphism (product_ring Es (\v. integer_ring), A)
                              (rh_core_test_eval red ph)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_CORE_TEST_EVAL_HOM; RING_HOMOMORPHISM; PRODUCT_RING; INTEGER_RING; SUBSET;
    FORALL_IN_IMAGE; RH_CLOCK_TAG_JOB_EVAL_RESTRICT]);;

let RH_CLOCK_TAG_JOB_EVAL_CONG = prove
 (`!(k:K ring) (A:B ring) alg Es red ph x y.
        rh_core_test k A alg Es red ph /\ (!e. e IN Es ==> x e = y e)
        ==> rh_core_test_eval red ph x = rh_core_test_eval red ph y`,
  REWRITE_TAC[rh_core_test; rh_core_test_eval] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let RH_CLOCK_JOB_TAG = prove
 (`!p gm jb n x y cut time ends walls
    (f:(rh_fan_bin,rh_clock_letter)rh_clock_expr) V r forward target
    (kty:K->bool) (aty:B->bool).
        rh_clock_params p /\ rh_clock_job p (rh_view_carrier V) jb /\
        rh_fan n x y cut /\ ends SUBSET rh_fan_bins n /\
        (!i. i IN rh_fan_bins n ==> rh_cell (walls i)) /\
        rh_clock_tag_speed p (rh_fan_bins n)
          (rh_clock_pitch_scene (rh_clock_job_pitch jb) n x y cut time ends
                                walls)
          forward target /\
        rh_clock_is_correction p (rh_fan_bins n) time f (:B->B) /\
        rh_clock_job_held p gm jb V /\
        rh_clock_trace (product_ring (rh_view_carrier V) (\v. integer_ring))
          (rh_fan_bins n)
          (\i z. rh_view_holds_on (rh_view_center V) (walls i) z)
          (\l. RESTRICTION (rh_view_carrier V) (rh_clock_job_letter gm jb l))
          (RESTRICTION (rh_view_carrier V) (rh_clock_job_y jb)) f ends r
        ==> rh_clock_job_tag p gm jb V r kty aty`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rh_clock_job_tag]) THEN
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_TAG_FIELD_HOM) THEN
  (MP_TAC(ISPECL [`n:num`; `x:real^2`; `y:real^2`; `cut:num->real`; `k:K ring`;
                 `rh_clock_params_m p`; `A:B ring`; `alg:K->B`;
                 `spec:num->B->momentum->bool`] RH_FAN_DECOMPOSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `pj:rh_fan_bin->B->B` STRIP_ASSUME_TAC)) THEN
  (ABBREV_TAC `s = rh_clock_pitch_scene (rh_clock_job_pitch jb) n x y cut time ends walls`) THEN
  (SUBGOAL_THEN
   `rh_clock_tag_cuts (k:K ring) (A:B ring) alg spec (rh_fan_bins n)
      (rh_clock_tag_scene_cone s) pj`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[rh_clock_tag_cuts; rh_clock_pitch_scene; rh_clock_tag_scene_cone] THEN
    ASM_SMT_TAC[RH_FAN_BIN_CARD];
    ALL_TAC]) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CORE_TEST_RED o CONJUNCT1 o
    GEN_REWRITE_RULE I [rh_core_test])) THEN
  (MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`; `rh_view_carrier (V:(real^2)view)`;
                 `red:int->K`; `ph:(idx->K)->B`] RH_CORE_TEST_EVAL_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN
   `rh_clock_tag_scene_time s = (time:rh_fan_bin->real) /\
    rh_clock_tag_scene_ends s = ends /\
    rh_clock_tag_scene_safe s =
      (\i P. eventually
               (\z. rh_pl_fun (rh_cell_support ((walls:rh_fan_bin->real^2->bool) i)) z
                    <= &3 / &4)
               (rh_momentum_rigid P)) /\
    rh_clock_tag_scene_anchor s =
      (\P. eventually
             (\z. rh_pl_fun (rh_cell_support (rh_clock_pitch_uy (rh_clock_job_pitch jb))) z <=
                  &3 / &4)
             (rh_momentum_rigid P)) /\
    rh_clock_tag_scene_letter s =
      (\P. eventually
             (\z. rh_pl_fun (rh_cell_support (rh_clock_pitch_ux (rh_clock_job_pitch jb))) z <=
                  &3 / &4)
             (rh_momentum_rigid P)) /\
    rh_clock_tag_scene_endpoint s =
      (\P. rh_clock_sector_endpoint (rh_clock_pitch_iw (rh_clock_job_pitch jb)) P) /\
    rh_clock_tag_scene_rest s =
      (\P. rh_momentum_clock_horiz P /\
           ~rh_clock_sector_endpoint (rh_clock_pitch_iw (rh_clock_job_pitch jb)) P)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[rh_clock_pitch_scene; rh_clock_tag_scene_time; rh_clock_tag_scene_ends;
                rh_clock_tag_scene_safe; rh_clock_tag_scene_anchor;
                rh_clock_tag_scene_letter; rh_clock_tag_scene_endpoint;
                rh_clock_tag_scene_rest];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `rh_cell (rh_clock_pitch_ux (rh_clock_job_pitch jb)) /\
    rh_cell (rh_clock_pitch_uy (rh_clock_job_pitch jb))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `rh_clock_job p (rh_view_carrier (V:(real^2)view)) jb` THEN
    SIMP_TAC[rh_clock_job; rh_clock_pitch];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!U z P. rh_cell U /\ rh_view_holds_on (rh_view_center V) U z /\
            P IN (spec:num->B->momentum->bool) (rh_clock_params_m p)
                   (rh_core_test_eval (red:int->K) (ph:(idx->K)->B) z)
            ==> eventually (\q. rh_pl_fun (rh_cell_support U) q <= &3 / &4)
                           (rh_momentum_rigid P)`
  (LABEL_TAC "supp") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RH_CORE_TEST_AVAILABLE_EVENTUALLY_SUPPORT_LE THEN
    ASM_MESON_TAC[];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`product_ring (rh_view_carrier (V:(real^2)view)) (\v:idx. integer_ring)`;
                 `A:B ring`; `rh_fan_bins n`;
                 `\i (z:idx->int). rh_view_holds_on (rh_view_center (V:(real^2)view))
                          ((walls:rh_fan_bin->real^2->bool) i) z`;
                 `rh_clock_tag_safe_hold (s:(rh_fan_bin)rh_clock_tag_scene)
                    (spec:num->B->momentum->bool) (rh_clock_params_m p)`;
                 `\l. RESTRICTION (rh_view_carrier (V:(real^2)view))
                        (rh_clock_job_letter gm jb l)`;
                 `RESTRICTION (rh_view_carrier (V:(real^2)view)) (rh_clock_job_y jb)`;
                 `f:(rh_fan_bin,rh_clock_letter)rh_clock_expr`; `ends:rh_fan_bin->bool`;
                 `r:idx->int`; `rh_core_test_eval (red:int->K) (ph:(idx->K)->B)`]
    RH_CLOCK_TRACE_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RH_FAN_BIN_CARD] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_CLOCK_TAG_JOB_EVAL_RING_HOM];
      REWRITE_TAC[PRODUCT_RING; INTEGER_RING; RESTRICTION_IN_CARTESIAN_PRODUCT;
                  IN_UNIV];
      ASM_SIMP_TAC[rh_clock_tag_safe_hold; SUBSET; IN]];
    REWRITE_TAC[] THEN DISCH_TAC]) THEN
  (FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE
    [MATCH_MP RH_CLOCK_TAG_JOB_EVAL_RESTRICT th]))) THEN
  (UNDISCH_TAC `rh_clock_job_held p gm jb V` THEN REWRITE_TAC[rh_clock_job_held] THEN
  STRIP_TAC) THEN
  (MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`; `spec:num->B->momentum->bool`;
                 `p:rh_clock_params`; `rh_fan_bins n`; `s:(rh_fan_bin)rh_clock_tag_scene`;
                 `forward:num->momentum->bool`; `target:num->momentum->bool`;
                 `pj:rh_fan_bin->B->B`; `f:(rh_fan_bin,rh_clock_letter)rh_clock_expr`;
                 `(red:int->K) gm`;
                 `\l. rh_core_test_eval (red:int->K) (ph:(idx->K)->B)
                        (rh_clock_job_letter gm jb l)`;
                 `rh_core_test_eval (red:int->K) (ph:(idx->K)->B) (rh_clock_job_y jb)`;
                 `rh_core_test_eval (red:int->K) (ph:(idx->K)->B) r`]
    RH_CLOCK_TAG_SPEED_TRACE_TAG) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC) THENL
  [(CONJ_TAC THENL
   [ASM_REWRITE_TAC[rh_clock_tag_letter_conditions] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `l:rh_clock_letter` THEN DISCH_TAC THEN REWRITE_TAC[SUBSET] THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[rh_clock_job_letter] THEN
      TRANS_TAC EQ_TRANS
       `rh_core_test_eval (red:int->K) (ph:(idx->K)->B)
          (\e. rh_clock_job_bit jb e * rh_clock_job_bit jb e)` THEN
      ASM_SMT_TAC[RH_CLOCK_TAG_JOB_EVAL_CONG; rh_clock_job];
      X_GEN_TAC `c:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[rh_clock_job_letter; rh_clock_job_low] THEN
      MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`; `rh_view_carrier (V:(real^2)view)`;
                     `red:int->K`; `ph:(idx->K)->B`; `gm:int`; `rh_clock_job_bit jb`]
        RH_CORE_TEST_EVAL_SMUL) THEN
      ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
      RING_TAC THEN
      ASM_SMT_TAC[RING_MUL; RING_HOMOMORPHISM_IN_CARRIER];
      EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[rh_clock_job_letter]];
    ASM_SIMP_TAC[SUBSET; IN]]);
   (SUBGOAL_THEN
   `rh_core_test_eval (red:int->K) (ph:(idx->K)->B)
      (\e. gm pow rh_clock_params_d p * rh_clock_job_bit jb e * rh_clock_job_y jb e -
           r e) =
    ring_sub A
      (ring_mul A ((alg:K->B) (ring_pow k (red gm) (rh_clock_params_d p)))
         (ring_mul A
            (rh_core_test_eval red ph (rh_clock_job_letter gm jb rh_clock_letter_bit))
            (rh_core_test_eval red ph (rh_clock_job_y jb))))
      (rh_core_test_eval red ph r)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RH_CLOCK_TAG_JOB_EVAL_SUB; ETA_AX; rh_clock_job_letter;
      RH_CORE_TEST_EVAL_CONST] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM INTEGER_RING_POW] THEN
    SUBGOAL_THEN `ring_homomorphism (integer_ring,k:K ring) red` ASSUME_TAC THENL
     [ASM_SMT_TAC[rh_core_test]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_POW; INTEGER_RING];
    ALL_TAC]) THEN
   (REWRITE_TAC[rh_spectral_algebra_pass; SUBSET; IN_DIFF; IN_UNIV; IN] THEN MESON_TAC[])]);;
