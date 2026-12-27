(* ========================================================================= *)
(* Putting together a clock job for a general number field K, with the fan   *)
(* splitting theorem (ERH_CLOCK_JOB_THM): a fan and timings by the geometry  *)
(* theorem (RH_CLOCK_PITCH_EXISTS_GEOMETRY), the correction formula by the   *)
(* formula theorem (RH_CLOCK_FORMULA_THM), the integral computation by the   *)
(* realization (ERH_CLOCK_REALIZATION), and on the computed trace both the   *)
(* tag and the peel postconditions. General version of                       *)
(* RH/rh_clock_job_theorem.ml (K = Q).                                       *)
(*                                                                           *)
(* Encoding. ERH_CLOCK_JOB_THM is stated with erh_clock_job_conclusion of    *)
(* RH/erh_clock_job_success.ml, under the binders aty, kty, bty, hty, lty    *)
(* of its five phantom types. The fan splitting theorem is not a             *)
(* hypothesis: ERH_FAN_SPLITTING is cited where it is used, in               *)
(* ERH_CLOCK_REALIZATION of RH/erh_clock_integer_realization.ml. The         *)
(* phantom types: A is the type of the number fields (the theorem            *)
(* quantifies over the number fields on the type A), K and B are the field   *)
(* and spectral algebra carrier types of the tag postcondition, H and L the  *)
(* cold price types of the births (shared with the splitting theorem). The   *)
(* proof uses the formula theorem at the cell type rh_fan_bin and the ring   *)
(* type B->B of the tag comparison, as in RH/rh_clock_job_theorem.ml.        *)
(*  - Internal: ERH_CLOCK_JOB_THM_TAG_CONG and ERH_CLOCK_JOB_THM_PEEL_CONG   *)
(*    (the postconditions only see the output on the labels of the view).    *)
(*                                                                           *)
(* Priority: prioritize_real (stated in the preamble).                       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_clock_job_success.ml";;
needs "RH/erh_reflection_fan_splitting.ml";;
needs "RH/rh_clock_formula_theorem.ml";;
needs "RH/rh_clock_geometry_theorem.ml";;
needs "RH/erh_clock_integer_realization.ml";;
needs "RH/erh_clock_peel_job.ml";;
needs "RH/erh_clock_tag_job.ml";;
needs "RH/rh_reflection_fan_tree.ml";;
needs "RH/rh_resonance_birth_can.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: the tag and peel postconditions only see the signal on   *)
(* the labels of the view.                                                   *)
(* ------------------------------------------------------------------------- *)

let ERH_CLOCK_JOB_THM_TAG_CONG = prove
 (`!p (kh:A ring) gm jb (V:(real^2)view) r r' (kty:K->bool) (bty:B->bool).
        (!e. e IN rh_view_carrier V ==> r' e = r e) /\
        erh_clock_job_tag p kh gm jb V r' kty bty
        ==> erh_clock_job_tag p kh gm jb V r kty bty`,
  ASM_SMT_TAC[erh_clock_job_tag; ERH_CLOCK_TAG_JOB_EVAL_CONG]);;

let ERH_CLOCK_JOB_THM_PEEL_CONG = prove
 (`!p (kh:A ring) jb (V:(real^2)view) r r'.
        (!e. e IN rh_view_carrier V ==> r' e = r e) /\
        erh_clock_job_peel p kh jb V r'
        ==> erh_clock_job_peel p kh jb V r`,
  ASM_SMT_TAC[erh_clock_job_peel; RH_VIEW_KNOWS_CONGR; RH_VIEW_HOLDS_LE_CARRIER;
    RH_VIEW_REL_CENTER]);;

let ERH_CLOCK_JOB_THM = prove
 (`!(aty:A->bool) (kty:K->bool) (bty:B->bool) (hty:H->bool) (lty:L->bool).
    !kh:A ring.
       number_field kh
       ==> ?b. !p. rh_clock_params p /\ b <= rh_clock_params_big_b p
                   ==> erh_clock_job_conclusion kh p kty bty hty lty`,
  (REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`kh:A ring`; `hty:H->bool`; `lty:L->bool`; `(:B->B)`]
    ERH_CLOCK_REALIZATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `B0:num`) THEN
  EXISTS_TAC `B0:num` THEN
  X_GEN_TAC `p:rh_clock_params` THEN STRIP_TAC THEN
  REWRITE_TAC[erh_clock_job_conclusion] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`p:rh_clock_params`; `erh_clock_job_pitch (jb:(A)erh_clock_job)`]
    RH_CLOCK_PITCH_EXISTS_GEOMETRY) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[erh_clock_job]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `h:real^2->real`)
    (LABEL_TAC "speed")) THEN
  MP_TAC(ISPECL [`(:rh_fan_bin)`; `(:B->B)`] RH_CLOCK_FORMULA_THM) THEN
  REWRITE_TAC[rh_clock_formula_thm] THEN
  DISCH_THEN(MP_TAC o SPECL [`p:rh_clock_params`; `rh_fan_bins n`;
                             `time:rh_fan_bin->real`]) THEN
  ASM_REWRITE_TAC[RH_FAN_BIN_CARD] THEN
  DISCH_THEN(X_CHOOSE_TAC `e:(rh_fan_bin,rh_clock_letter)rh_clock_expr`) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`p:rh_clock_params`; `n:num`; `x:real^2`; `y:real^2`; `cut:num->real`;
    `time:rh_fan_bin->real`; `e:(rh_fan_bin,rh_clock_letter)rh_clock_expr`;
    `ends:rh_fan_bin->bool`; `eta_r:real`; `S:(real^2)view`;
    `erh_clock_job_letter (kh:A ring) gm jb`; `erh_clock_job_y (jb:(A)erh_clock_job)`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[erh_clock_job_small];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `wall:rh_fan_bin->real^2->bool`
    STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "speed" (MP_TAC o SPEC `wall:rh_fan_bin->real^2->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `forward:num->momentum->bool`
    (X_CHOOSE_TAC `target:num->momentum->bool`))) THEN
  (FIRST_X_ASSUM(fun th ->
    let c,args = strip_comb(concl th) in
    if is_const c && fst(dest_const c) = "rh_birth_can" then
      MATCH_MP_TAC RH_BIRTH_CAN_WEAKEN THEN EXISTS_TAC (el 2 args) THEN
      REWRITE_TAC[th]
    else failwith "not can") THEN
  MAP_EVERY X_GEN_TAC [`Tv:(real^2)view`; `f:idx->idx`; `r:idx->A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `erh_clock_job (kh:A ring) p gm (rh_view_carrier (Tv:(real^2)view))
                   (erh_clock_job_comap (f:idx->idx) jb)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_CLOCK_JOB_COMAP; rh_birth_hom];
    ALL_TAC] THEN
  SUBGOAL_THEN `erh_clock_job_held p (kh:A ring) gm
                   (erh_clock_job_comap (f:idx->idx) jb) (Tv:(real^2)view)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_CLOCK_JOB_HELD_COMAP; rh_birth_hom];
    ALL_TAC] THEN
  REWRITE_TAC[erh_clock_job_success] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[rh_clock_job_width_goal];
    MATCH_MP_TAC ERH_CLOCK_JOB_THM_TAG_CONG THEN
    EXISTS_TAC `RESTRICTION (rh_view_carrier (Tv:(real^2)view)) (r:idx->A)` THEN
    CONJ_TAC THENL [SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
    MATCH_MP_TAC ERH_CLOCK_JOB_TAG THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `x:real^2`; `y:real^2`; `cut:num->real`;
      `time:rh_fan_bin->real`; `ends:rh_fan_bin->bool`;
      `wall:rh_fan_bin->real^2->bool`;
      `e:(rh_fan_bin,rh_clock_letter)rh_clock_expr`;
      `forward:num->momentum->bool`; `target:num->momentum->bool`] THEN
    ASM_SIMP_TAC[ERH_CLOCK_JOB_COMAP_LETTER; erh_clock_job_comap; erh_clock_job_y;
      erh_clock_job_pitch];
    MATCH_MP_TAC ERH_CLOCK_JOB_THM_PEEL_CONG THEN
    EXISTS_TAC `RESTRICTION (rh_view_carrier (Tv:(real^2)view)) (r:idx->A)` THEN
    CONJ_TAC THENL [SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL
     [`p:rh_clock_params`; `kh:A ring`; `gm:A`; `erh_clock_job_comap f (jb:(A)erh_clock_job)`;
      `rh_fan_bins n`; `rh_fan_inside n x y cut`; `time:rh_fan_bin->real`;
      `ends:rh_fan_bin->bool`; `h:real^2->real`;
      `wall:rh_fan_bin->real^2->bool`;
      `e:(rh_fan_bin,rh_clock_letter)rh_clock_expr`;
      `Tv:(real^2)view`; `RESTRICTION (rh_view_carrier (Tv:(real^2)view)) (r:idx->A)`;
      `(:B->B)`] ERH_CLOCK_JOB_PEEL) THEN
    ASM_SIMP_TAC[RH_FAN_BIN_CARD; ERH_CLOCK_JOB_COMAP_LETTER; erh_clock_job_comap;
      erh_clock_job_y; erh_clock_job_pitch] THEN
    ASM_SMT_TAC[RH_FAN_UNIQUE; RH_FAN_INSIDE_SUBSET_COVER]]));;
