(* ========================================================================= *)
(* A clock correction job in a tag test, over a general number field K       *)
(* (ERH_CLOCK_JOB_TAG). The integral trace is transported through the        *)
(* evaluation map of the test, the fan cuts the spectral algebra into bins,  *)
(* and RH_CLOCK_TAG_SPEED_TRACE_TAG gives the tag postcondition. General     *)
(* version of RH/rh_clock_tag_job.ml (K = Q).                                *)
(*                                                                           *)
(* Encoding (RH/erh_clock_job_tag.ml, RH/rh_clock_geometry_scene.ml,         *)
(* RH/rh_clock_tag_compare.ml, RH/rh_clock_integer_run.ml).                  *)
(*  - The number field K is kh:A ring with number_field kh, O_K is           *)
(*    ring_of_integers kh; a job is jb with                                  *)
(*    erh_clock_job kh p gm (rh_view_carrier V) jb.                          *)
(*  - A fan is the fan data n x y cut with rh_fan n x y cut; the cells are   *)
(*    the bins rh_fan_bins n; the times, the ends and the walls are          *)
(*    functions and a set on rh_fan_bin, with ends SUBSET rh_fan_bins n and  *)
(*    rh_cell (walls i) for bins i.                                          *)
(*  - The speed data are forward, target with                                *)
(*    rh_clock_tag_speed p (rh_fan_bins n) (rh_clock_pitch_scene             *)
(*    (erh_clock_job_pitch jb) n x y cut time ends walls) forward target.    *)
(*  - The correction formula f is used through the criterion in the ring of  *)
(*    endomorphisms of the spectral algebra, so the hypothesis is            *)
(*    rh_clock_is_correction p (rh_fan_bins n) time f (:B->B) for the        *)
(*    carrier type B of the tag postcondition erh_clock_job_tag ... (:K)     *)
(*    (:B), as in RH_CLOCK_TAG_SPEED_TRACE_TAG.                              *)
(*  - The trace of integral signals follows the convention of                *)
(*    RH/erh_clock_peel_job.ml: the ring product_ring (rh_view_carrier V)    *)
(*    (\v. ring_of_integers kh), letters and anchor restricted to the label  *)
(*    set.                                                                   *)
(*  - Auxiliary lemmas: congruence, restriction, differences and the ring    *)
(*    map property of the evaluation of a core test on integral signals      *)
(*    (ERH_CLOCK_TAG_JOB_EVAL_CONG, _EVAL_RESTRICT, _INT_SUB, _EVAL_SUB,     *)
(*    _EVAL_RING_HOM), traces have outputs in the carrier (_TRACE_IN). The   *)
(*    letters of the trace are made integral off the alphabet with           *)
(*    ERH_CLOCK_PEEL_JOB_TRACE_LETTERS of RH/erh_clock_peel_job.ml before    *)
(*    the transport through the evaluation map.                              *)
(*  - The theorem assumes rh_clock_params p, the job predicate on the        *)
(*    carrier of V and the fan predicate.                                    *)
(*                                                                           *)
(* Priority: prioritize_real (stated in the preamble).                       *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 20 phrases of this file are kept.   *)

type_invention_error := false;;
needs "RH/erh_clock_job_tag.ml";;
needs "RH/rh_clock_geometry_scene.ml";;
needs "RH/rh_clock_integer_run.ml";;
needs "RH/rh_clock_formula_api.ml";;
needs "RH/rh_clock_tag_compare.ml";;
needs "RH/rh_reflection_fan_spectral.ml";;
needs "RH/erh_resonance_seed_rigid_support.ml";;
needs "RH/erh_clock_peel_job.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: evaluation of a core test on integral signals (a ring   *)
(* map on the label product ring), and the shape of a mapped trace.          *)
(* ------------------------------------------------------------------------- *)

let ERH_CLOCK_TAG_JOB_EVAL_CONG = prove
 (`!(kh:A ring) (k:K ring) (A:B ring) alg Es red ph x y.
        erh_core_test kh k A alg Es red ph /\ (!e. e IN Es ==> x e = y e)
        ==> erh_core_test_eval red ph x = erh_core_test_eval red ph y`,
  REWRITE_TAC[erh_core_test; erh_core_test_eval] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let ERH_CLOCK_TAG_JOB_EVAL_RESTRICT = prove
 (`!(kh:A ring) (k:K ring) (A:B ring) alg Es red ph x.
        erh_core_test kh k A alg Es red ph
        ==> erh_core_test_eval red ph (RESTRICTION Es x) =
            erh_core_test_eval red ph x`,
  ASM_SMT_TAC[ERH_CLOCK_TAG_JOB_EVAL_CONG; RESTRICTION]);;

let ERH_CLOCK_TAG_JOB_INT_SUB = prove
 (`!(kh:A ring) x y.
        x IN ring_carrier(ring_of_integers kh) /\
        y IN ring_carrier(ring_of_integers kh)
        ==> ring_sub kh x y IN ring_carrier(ring_of_integers kh)`,
  ASM_SMT_TAC[RING_OF_INTEGERS; RING_SUB]);;

let ERH_CLOCK_TAG_JOB_EVAL_SUB = prove
 (`!(kh:A ring) (k:K ring) (A:B ring) alg Es red ph x y.
        ring_homomorphism (k,A) alg /\ erh_core_test kh k A alg Es red ph /\
        (!e. e IN Es ==> x e IN ring_carrier(ring_of_integers kh)) /\
        (!e. e IN Es ==> y e IN ring_carrier(ring_of_integers kh))
        ==> erh_core_test_eval red ph (\e. ring_sub kh (x e) (y e)) =
            ring_sub A (erh_core_test_eval red ph x)
                       (erh_core_test_eval red ph y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_CORE_TEST_EVAL_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `erh_core_test_eval (red:A->K) (ph:(idx->K)->B) x =
    ring_add (A:B ring)
      (erh_core_test_eval red ph (\e. ring_sub (kh:A ring) (x e) (y e)))
      (erh_core_test_eval red ph y)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
        (\e. ring_add (kh:A ring) ((\e. ring_sub kh (x e) (y e)) e) (y e))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ERH_CLOCK_TAG_JOB_EVAL_CONG THEN
      MAP_EVERY EXISTS_TAC [`kh:A ring`; `k:K ring`; `A:B ring`; `alg:K->B`;
                            `Es:idx->bool`] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:idx->A) e IN ring_carrier kh /\ (y:idx->A) e IN ring_carrier kh`
      MP_TAC THENL
       [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; RING_TAC];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[ERH_CLOCK_TAG_JOB_INT_SUB]];
    W(MATCH_MP_TAC o RING_RULE o snd) THEN
    ASM_SIMP_TAC[ERH_CLOCK_TAG_JOB_INT_SUB]]);;

let ERH_CLOCK_TAG_JOB_EVAL_RING_HOM = prove
 (`!(kh:A ring) (k:K ring) (A:B ring) alg Es red ph.
        ring_homomorphism (k,A) alg /\ erh_core_test kh k A alg Es red ph
        ==> ring_homomorphism (product_ring Es (\v. ring_of_integers kh), A)
                              (erh_core_test_eval red ph)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_CORE_TEST_EVAL_HOM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM; PRODUCT_RING; SUBSET; FORALL_IN_IMAGE; cartesian_product;
    IN_ELIM_THM; RING_OF_INTEGERS; ERH_CLOCK_TAG_JOB_EVAL_RESTRICT]);;

let ERH_CLOCK_TAG_JOB_TRACE_IN = prove
 (`!(k:R ring) (c:C->bool) hold (letters:L->R) anchor e ends r.
        rh_clock_trace k c hold letters anchor e ends r
        ==> r IN ring_carrier k`,
  REWRITE_TAC[rh_clock_trace] THEN MESON_TAC[RING_SUM]);;

let ERH_CLOCK_JOB_TAG = prove
 (`!p (kh:A ring) gm jb n x y cut time ends walls
    (f:(rh_fan_bin,rh_clock_letter)rh_clock_expr) V r forward target
    (kty:K->bool) (bty:B->bool).
        number_field kh /\
        rh_clock_params p /\ erh_clock_job kh p gm (rh_view_carrier V) jb /\
        rh_fan n x y cut /\ ends SUBSET rh_fan_bins n /\
        (!i. i IN rh_fan_bins n ==> rh_cell (walls i)) /\
        rh_clock_tag_speed p (rh_fan_bins n)
          (rh_clock_pitch_scene (erh_clock_job_pitch jb) n x y cut time ends
                                walls)
          forward target /\
        rh_clock_is_correction p (rh_fan_bins n) time f (:B->B) /\
        erh_clock_job_held p kh gm jb V /\
        rh_clock_trace
          (product_ring (rh_view_carrier V) (\v. ring_of_integers kh))
          (rh_fan_bins n)
          (\i z. rh_view_holds_on (rh_view_center V) (walls i) z)
          (\l. RESTRICTION (rh_view_carrier V)
                 (erh_clock_job_letter kh gm jb l))
          (RESTRICTION (rh_view_carrier V) (erh_clock_job_y jb)) f ends r
        ==> erh_clock_job_tag p kh gm jb V r kty bty`,
  ((REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[erh_clock_job_tag]) THEN
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_TAG_FIELD_HOM) THEN
  (MP_TAC(ISPECL [`n:num`; `x:real^2`; `y:real^2`; `cut:num->real`; `k:K ring`;
                 `rh_clock_params_m p`; `A:B ring`; `alg:K->B`;
                 `spec:num->B->momentum->bool`] RH_FAN_DECOMPOSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `pj:rh_fan_bin->B->B` STRIP_ASSUME_TAC)) THEN
  (ABBREV_TAC `s = rh_clock_pitch_scene (erh_clock_job_pitch (jb:(A)erh_clock_job))
                     n x y cut time ends walls`) THEN
  (SUBGOAL_THEN
   `rh_clock_tag_cuts (k:K ring) (A:B ring) alg spec (rh_fan_bins n)
      (rh_clock_tag_scene_cone s) pj`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[rh_clock_tag_cuts; rh_clock_pitch_scene; rh_clock_tag_scene_cone] THEN
    ASM_SMT_TAC[RH_FAN_BIN_CARD];
    ALL_TAC])) THEN
  ((FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ERH_CORE_TEST_RED o CONJUNCT1 o
    GEN_REWRITE_RULE I [erh_core_test])) THEN
  (MP_TAC(ISPECL [`kh:A ring`; `k:K ring`; `A:B ring`; `alg:K->B`;
                 `rh_view_carrier (V:(real^2)view)`;
                 `red:A->K`; `ph:(idx->K)->B`] ERH_CORE_TEST_EVAL_HOM) THEN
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
             (\z. rh_pl_fun (rh_cell_support (rh_clock_pitch_uy
                    (erh_clock_job_pitch (jb:(A)erh_clock_job)))) z <=
                  &3 / &4)
             (rh_momentum_rigid P)) /\
    rh_clock_tag_scene_letter s =
      (\P. eventually
             (\z. rh_pl_fun (rh_cell_support (rh_clock_pitch_ux
                    (erh_clock_job_pitch jb))) z <=
                  &3 / &4)
             (rh_momentum_rigid P)) /\
    rh_clock_tag_scene_endpoint s =
      (\P. rh_clock_sector_endpoint (rh_clock_pitch_iw (erh_clock_job_pitch jb)) P) /\
    rh_clock_tag_scene_rest s =
      (\P. rh_momentum_clock_horiz P /\
           ~rh_clock_sector_endpoint (rh_clock_pitch_iw (erh_clock_job_pitch jb)) P)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[rh_clock_pitch_scene; rh_clock_tag_scene_time; rh_clock_tag_scene_ends;
                rh_clock_tag_scene_safe; rh_clock_tag_scene_anchor;
                rh_clock_tag_scene_letter; rh_clock_tag_scene_endpoint;
                rh_clock_tag_scene_rest];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `rh_cell (rh_clock_pitch_ux (erh_clock_job_pitch (jb:(A)erh_clock_job))) /\
    rh_cell (rh_clock_pitch_uy (erh_clock_job_pitch jb))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `erh_clock_job (kh:A ring) p gm (rh_view_carrier (V:(real^2)view)) jb` THEN
    SIMP_TAC[erh_clock_job; rh_clock_pitch];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!U z P. rh_cell U /\
            (!e. e IN rh_view_carrier V
                 ==> (z:idx->A) e IN ring_carrier(ring_of_integers (kh:A ring))) /\
            rh_view_holds_on (rh_view_center V) U z /\
            P IN (spec:num->B->momentum->bool) (rh_clock_params_m p)
                   (erh_core_test_eval (red:A->K) (ph:(idx->K)->B) z)
            ==> eventually (\q. rh_pl_fun (rh_cell_support U) q <= &3 / &4)
                           (rh_momentum_rigid P)`
  (LABEL_TAC "supp") THENL
   [REPEAT STRIP_TAC THEN
    ASM_SMT_TAC[ERH_CORE_TEST_AVAILABLE_EVENTUALLY_SUPPORT_LE];
    ALL_TAC])) THEN
  ((SUBGOAL_THEN `!e. e IN rh_view_carrier (V:(real^2)view)
                    ==> (r:idx->A) e IN ring_carrier(ring_of_integers (kh:A ring))`
   ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP ERH_CLOCK_TAG_JOB_TRACE_IN) THEN
    SIMP_TAC[PRODUCT_RING; cartesian_product; IN_ELIM_THM];
    ALL_TAC]) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_is_correction])) THEN
  (SUBGOAL_THEN
    `rh_clock_trace
       (product_ring (rh_view_carrier (V:(real^2)view))
                     (\v:idx. ring_of_integers (kh:A ring))) (rh_fan_bins n)
       (\i z. rh_view_holds_on (rh_view_center V)
                ((walls:rh_fan_bin->real^2->bool) i) z)
       (\l. if l IN rh_clock_letters (rh_clock_params_big_b p)
            then RESTRICTION (rh_view_carrier V) (erh_clock_job_letter kh gm jb l)
            else RESTRICTION (rh_view_carrier V) (\e:idx. ring_0 kh))
       (RESTRICTION (rh_view_carrier V) (erh_clock_job_y jb)) f ends r`
   ASSUME_TAC THENL
   [MATCH_MP_TAC ERH_CLOCK_PEEL_JOB_TRACE_LETTERS THEN
    ASM_SMT_TAC[];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`product_ring (rh_view_carrier (V:(real^2)view))
                    (\v:idx. ring_of_integers (kh:A ring))`;
                 `A:B ring`; `rh_fan_bins n`;
                 `\i (z:idx->A). rh_view_holds_on (rh_view_center (V:(real^2)view))
                          ((walls:rh_fan_bin->real^2->bool) i) z`;
                 `rh_clock_tag_safe_hold (s:(rh_fan_bin)rh_clock_tag_scene)
                    (spec:num->B->momentum->bool) (rh_clock_params_m p)`;
                 `\l. if l IN rh_clock_letters (rh_clock_params_big_b p)
                      then RESTRICTION (rh_view_carrier (V:(real^2)view))
                             (erh_clock_job_letter (kh:A ring) gm jb l)
                      else RESTRICTION (rh_view_carrier V) (\e:idx. ring_0 kh)`;
                 `RESTRICTION (rh_view_carrier (V:(real^2)view))
                    (erh_clock_job_y (jb:(A)erh_clock_job))`;
                 `f:(rh_fan_bin,rh_clock_letter)rh_clock_expr`; `ends:rh_fan_bin->bool`;
                 `r:idx->A`; `erh_core_test_eval (red:A->K) (ph:(idx->K)->B)`]
    RH_CLOCK_TRACE_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RH_FAN_BIN_CARD] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[ERH_CLOCK_TAG_JOB_EVAL_RING_HOM];
      X_GEN_TAC `l:rh_clock_letter` THEN COND_CASES_TAC THEN
      REWRITE_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT] THENL
       [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ERH_CLOCK_JOB_LETTER_IN];
        REWRITE_TAC[REWRITE_RULE[RING_OF_INTEGERS]
          (ISPEC `ring_of_integers (kh:A ring)` RING_0)]];
      MAP_EVERY X_GEN_TAC [`b:rh_fan_bin`; `z:idx->A`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[rh_clock_tag_safe_hold; SUBSET] THEN
      X_GEN_TAC `P:momentum` THEN DISCH_TAC THEN REWRITE_TAC[IN] THEN
      USE_THEN "supp" MATCH_MP_TAC THEN
      EXISTS_TAC `z:idx->A` THEN ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `(z:idx->A) IN ring_carrier
         (product_ring (rh_view_carrier (V:(real^2)view))
            (\v:idx. ring_of_integers (kh:A ring)))` THEN
      SIMP_TAC[PRODUCT_RING; cartesian_product; IN_ELIM_THM]];
    REWRITE_TAC[] THEN DISCH_TAC])) THEN
  ((FIRST_ASSUM(fun th ->
     let th' = MATCH_MP ERH_CLOCK_TAG_JOB_EVAL_RESTRICT th in
     RULE_ASSUM_TAC(REWRITE_RULE[th']) THEN ASSUME_TAC th')) THEN
  (SUBGOAL_THEN
    `rh_clock_trace (A:B ring) (rh_fan_bins n)
       (rh_clock_tag_safe_hold (s:(rh_fan_bin)rh_clock_tag_scene)
          (spec:num->B->momentum->bool) (rh_clock_params_m p))
       (\l. erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
              (erh_clock_job_letter (kh:A ring) gm jb l))
       (erh_core_test_eval red ph (erh_clock_job_y jb)) f ends
       (erh_core_test_eval red ph r)`
   ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_CLOCK_PEEL_JOB_TRACE_LETTERS];
    ALL_TAC])) THEN
  ((FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [erh_clock_job])) THEN
  (SUBGOAL_THEN
    `!l e. l IN rh_clock_letters (rh_clock_params_big_b p) /\
           e IN rh_view_carrier (V:(real^2)view)
           ==> erh_clock_job_letter (kh:A ring) gm jb l e IN
               ring_carrier(ring_of_integers kh)`
   ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ERH_CLOCK_JOB_LETTER_IN];
    ALL_TAC]) THEN
  (UNDISCH_TAC `erh_clock_job_held p (kh:A ring) gm jb V` THEN
   REWRITE_TAC[erh_clock_job_held] THEN STRIP_TAC) THEN
  (MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`; `spec:num->B->momentum->bool`;
                 `p:rh_clock_params`; `rh_fan_bins n`; `s:(rh_fan_bin)rh_clock_tag_scene`;
                 `forward:num->momentum->bool`; `target:num->momentum->bool`;
                 `pj:rh_fan_bin->B->B`; `f:(rh_fan_bin,rh_clock_letter)rh_clock_expr`;
                 `(red:A->K) gm`;
                 `\l. erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
                        (erh_clock_job_letter (kh:A ring) gm jb l)`;
                 `erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
                    (erh_clock_job_y (jb:(A)erh_clock_job))`;
                 `erh_core_test_eval (red:A->K) (ph:(idx->K)->B) (r:idx->A)`]
    RH_CLOCK_TAG_SPEED_TRACE_TAG) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC)) THENL
  [(REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[rh_clock_tag_letter_conditions] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `l:rh_clock_letter` THEN DISCH_TAC THEN REWRITE_TAC[SUBSET] THEN
      X_GEN_TAC `P:momentum` THEN DISCH_TAC THEN REWRITE_TAC[IN] THEN
      USE_THEN "supp" MATCH_MP_TAC THEN
      EXISTS_TAC `erh_clock_job_letter (kh:A ring) gm jb l` THEN ASM_SIMP_TAC[];
      REWRITE_TAC[erh_clock_job_letter] THEN
      TRANS_TAC EQ_TRANS
       `erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
          (\e. ring_mul (kh:A ring) (erh_clock_job_bit jb e) (erh_clock_job_bit jb e))` THEN
      ASM_SMT_TAC[ERH_CLOCK_TAG_JOB_EVAL_CONG];
      X_GEN_TAC `c:num` THEN DISCH_TAC THEN
      REWRITE_TAC[erh_clock_job_letter; erh_clock_job_low] THEN
      (ASM_SIMP_TAC[ERH_CORE_TEST_EVAL_CONST; ETA_AX; REWRITE_RULE[RING_OF_INTEGERS]
        (ISPEC `ring_of_integers (kh:A ring)` RING_MUL)] THEN
  MATCH_MP_TAC(RING_RULE
   `!a b:B. a IN ring_carrier A /\ b IN ring_carrier A
            ==> ring_sub A (ring_add A a b) b = a`) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_HOMOMORPHISM_IN_CARRIER];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);
      EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[erh_clock_job_letter]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `P:momentum` THEN ASM_SMT_TAC[]]);
   (SUBGOAL_THEN
   `!e. e IN rh_view_carrier (V:(real^2)view)
        ==> ring_mul (kh:A ring) (erh_clock_job_bit (jb:(A)erh_clock_job) e)
              (erh_clock_job_y jb e) IN ring_carrier(ring_of_integers kh)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (kh:A ring) gm (rh_clock_params_d p) IN
    ring_carrier(ring_of_integers kh)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[RING_OF_INTEGERS]
       (ISPEC `ring_of_integers (kh:A ring)` RING_POW)) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
      (\e. ring_sub (kh:A ring)
             (ring_mul kh (ring_pow kh gm (rh_clock_params_d p))
                (ring_mul kh (erh_clock_job_bit (jb:(A)erh_clock_job) e)
                             (erh_clock_job_y jb e)))
             (r e)) =
    ring_sub (A:B ring)
      (ring_mul A ((alg:K->B) (ring_pow (k:K ring) (red gm) (rh_clock_params_d p)))
         (ring_mul A
            (erh_core_test_eval red ph
               (erh_clock_job_letter kh gm jb rh_clock_letter_bit))
            (erh_core_test_eval red ph (erh_clock_job_y jb))))
      (erh_core_test_eval red ph r)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`kh:A ring`; `k:K ring`; `A:B ring`; `alg:K->B`;
                   `rh_view_carrier (V:(real^2)view)`; `red:A->K`; `ph:(idx->K)->B`;
                   `\e. ring_mul (kh:A ring) (ring_pow kh gm (rh_clock_params_d p))
                          (ring_mul kh (erh_clock_job_bit (jb:(A)erh_clock_job) e)
                                       (erh_clock_job_y jb e))`;
                   `r:idx->A`] ERH_CLOCK_TAG_JOB_EVAL_SUB) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS; RING_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`kh:A ring`; `k:K ring`; `A:B ring`; `alg:K->B`;
                   `rh_view_carrier (V:(real^2)view)`; `red:A->K`; `ph:(idx->K)->B`;
                   `ring_pow (kh:A ring) gm (rh_clock_params_d p)`;
                   `\e. ring_mul (kh:A ring) (erh_clock_job_bit (jb:(A)erh_clock_job) e)
                                 (erh_clock_job_y jb e)`]
      ERH_CORE_TEST_EVAL_SMUL) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    BINOP_TAC THENL
     [AP_TERM_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers (kh:A ring)`; `k:K ring`; `red:A->K`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_SMT_TAC[erh_core_test; RING_OF_INTEGERS];
      ASM_SMT_TAC[erh_clock_job_letter]];
    ALL_TAC] THEN
  REWRITE_TAC[rh_spectral_algebra_pass; SUBSET; IN_DIFF; IN_UNIV; IN] THEN SMT_TAC[])]);;
