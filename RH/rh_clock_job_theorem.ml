(* ========================================================================= *)
(* Putting together a clock job (K = Q), with the fan splitting theorem      *)
(* (RH_CLOCK_JOB_THM): a fan and timings by the geometry theorem             *)
(* (RH_CLOCK_PITCH_EXISTS_GEOMETRY), the correction formula by the formula   *)
(* theorem (RH_CLOCK_FORMULA_THM), the integral computation by the           *)
(* realization (RH_CLOCK_REALIZATION), and on the computed trace both the    *)
(* tag and the peel postconditions.                                          *)
(*                                                                           *)
(* Encoding. RH_CLOCK_JOB_THM is stated with rh_clock_job_conclusion of      *)
(* RH/rh_clock_job_success.ml, under the binders kty, aty, hty, lty of its   *)
(* four phantom types. The fan splitting theorem is not a hypothesis:        *)
(* RH_FAN_SPLITTING is cited where it is used, in RH_CLOCK_REALIZATION of    *)
(* RH/rh_clock_integer_realization.ml. The theorem holds for all phantom     *)
(* types: K and B are the field and spectral algebra carrier types of the    *)
(* tag postcondition, H and L the cold price types of the births (shared     *)
(* with the splitting theorem). The proof uses the formula theorem at the    *)
(* cell type rh_fan_bin and the ring type B->B of the tag comparison.        *)
(*                                                                           *)
(* Priority: prioritize_real (stated in the preamble).                       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_clock_job_success.ml";;
needs "RH/rh_reflection_fan_splitting.ml";;
needs "RH/rh_clock_formula_theorem.ml";;
needs "RH/rh_clock_geometry_theorem.ml";;
needs "RH/rh_clock_integer_realization.ml";;
needs "RH/rh_clock_peel_job.ml";;
needs "RH/rh_clock_tag_job.ml";;
needs "RH/rh_reflection_fan_tree.ml";;
needs "RH/rh_resonance_birth_can.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: the tag and peel postconditions only see the signal on   *)
(* the labels of the view.                                                   *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_JOB_THM_TAG_CONG = prove
 (`!p gm jb (V:(real^2)view) r r' (kty:K->bool) (aty:B->bool).
        (!e. e IN rh_view_carrier V ==> r' e = r e) /\
        rh_clock_job_tag p gm jb V r' kty aty
        ==> rh_clock_job_tag p gm jb V r kty aty`,
  ASM_SMT_TAC[rh_clock_job_tag; RH_CLOCK_TAG_JOB_EVAL_CONG]);;

let RH_CLOCK_JOB_THM_PEEL_CONG = prove
 (`!p jb (V:(real^2)view) r r'.
        (!e. e IN rh_view_carrier V ==> r' e = r e) /\
        rh_clock_job_peel p jb V r'
        ==> rh_clock_job_peel p jb V r`,
  ASM_SMT_TAC[rh_clock_job_peel; RH_VIEW_KNOWS_CONGR; RH_VIEW_HOLDS_LE_CARRIER;
    RH_VIEW_REL_CENTER]);;

let RH_CLOCK_JOB_THM = prove
 (`!(kty:K->bool) (aty:B->bool) (hty:H->bool) (lty:L->bool).
    ?b. !p. rh_clock_params p /\ b <= rh_clock_params_big_b p
            ==> rh_clock_job_conclusion p kty aty hty lty`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`hty:H->bool`; `lty:L->bool`; `(:B->B)`]
    RH_CLOCK_REALIZATION) THEN
  DISCH_THEN(X_CHOOSE_TAC `B0:num`) THEN
  EXISTS_TAC `B0:num` THEN
  X_GEN_TAC `p:rh_clock_params` THEN STRIP_TAC THEN
  REWRITE_TAC[rh_clock_job_conclusion] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`p:rh_clock_params`; `rh_clock_job_pitch jb`]
    RH_CLOCK_PITCH_EXISTS_GEOMETRY) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[rh_clock_job]; ALL_TAC] THEN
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
    `rh_clock_job_letter gm jb`; `rh_clock_job_y jb`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_clock_job_small];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `wall:rh_fan_bin->real^2->bool`
    STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "speed" (MP_TAC o SPEC `wall:rh_fan_bin->real^2->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `forward:num->momentum->bool`
    (X_CHOOSE_TAC `target:num->momentum->bool`)) THEN
  FIRST_X_ASSUM(fun th ->
    let c,args = strip_comb(concl th) in
    if is_const c && fst(dest_const c) = "rh_birth_can" then
      MATCH_MP_TAC RH_BIRTH_CAN_WEAKEN THEN EXISTS_TAC (el 2 args) THEN
      REWRITE_TAC[th]
    else failwith "not can") THEN
  MAP_EVERY X_GEN_TAC [`Tv:(real^2)view`; `f:idx->idx`; `r:idx->int`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `rh_clock_job p (rh_view_carrier (Tv:(real^2)view))
                   (rh_clock_job_comap (f:idx->idx) jb)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_JOB_COMAP; rh_birth_hom];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_clock_job_held p gm (rh_clock_job_comap (f:idx->idx) jb)
                                   (Tv:(real^2)view)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_JOB_HELD_COMAP; rh_birth_hom];
    ALL_TAC] THEN
  REWRITE_TAC[rh_clock_job_success] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[rh_clock_job_width_goal];
    MATCH_MP_TAC RH_CLOCK_JOB_THM_TAG_CONG THEN
    EXISTS_TAC `RESTRICTION (rh_view_carrier (Tv:(real^2)view)) (r:idx->int)` THEN
    CONJ_TAC THENL [SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
    MATCH_MP_TAC RH_CLOCK_JOB_TAG THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `x:real^2`; `y:real^2`; `cut:num->real`;
      `time:rh_fan_bin->real`; `ends:rh_fan_bin->bool`;
      `wall:rh_fan_bin->real^2->bool`;
      `e:(rh_fan_bin,rh_clock_letter)rh_clock_expr`;
      `forward:num->momentum->bool`; `target:num->momentum->bool`] THEN
    ASM_SIMP_TAC[RH_CLOCK_JOB_COMAP_LETTER; rh_clock_job_comap; rh_clock_job_y;
      rh_clock_job_pitch];
    MATCH_MP_TAC RH_CLOCK_JOB_THM_PEEL_CONG THEN
    EXISTS_TAC `RESTRICTION (rh_view_carrier (Tv:(real^2)view)) (r:idx->int)` THEN
    CONJ_TAC THENL [SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL
     [`p:rh_clock_params`; `gm:int`; `rh_clock_job_comap f jb`;
      `rh_fan_bins n`; `rh_fan_inside n x y cut`; `time:rh_fan_bin->real`;
      `ends:rh_fan_bin->bool`; `h:real^2->real`;
      `wall:rh_fan_bin->real^2->bool`;
      `e:(rh_fan_bin,rh_clock_letter)rh_clock_expr`;
      `Tv:(real^2)view`; `RESTRICTION (rh_view_carrier (Tv:(real^2)view)) (r:idx->int)`;
      `(:B->B)`] RH_CLOCK_JOB_PEEL) THEN
    ASM_SIMP_TAC[RH_FAN_BIN_CARD; RH_CLOCK_JOB_COMAP_LETTER; rh_clock_job_comap;
      rh_clock_job_y; rh_clock_job_pitch] THEN
    ASM_SMT_TAC[RH_FAN_UNIQUE; RH_FAN_INSIDE_SUBSET_COVER]]);;
