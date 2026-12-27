(* ========================================================================= *)
(* Verification of the peel postcondition rh_clock_job_peel for one clock    *)
(* job (RH_CLOCK_JOB_PEEL; K = Q). Given a realization over the integer      *)
(* labels, the trace maps to a trace in the residue ring of the              *)
(* postcondition (any depth N), where knowledge propagates by                *)
(* RH_CLOCK_PEEL_GEOM_PEEL_TRACE.                                            *)
(*                                                                           *)
(* Encoding (RH/rh_clock_job_peel.ml, RH/rh_clock_integer_run.ml,            *)
(* RH/rh_clock_peel_geometry.ml, RH/rh_clock_formula_api.ml).                *)
(*  - The cells are a finite set c:C->bool; the insides, the times, the      *)
(*    ends, h and the walls are ins:C->real^2->bool, time, a set             *)
(*    ends SUBSET c, h and wall:C->real^2->bool with rh_cell (wall i) for    *)
(*    cells i in c. The geometry is                                          *)
(*    rh_clock_peel_geom p (rh_pl_fun (rh_cell_support Ux)) c ins time ends  *)
(*    h, with Ux = rh_clock_pitch_ux (rh_clock_job_pitch jb). The            *)
(*    correction formula e has rh_clock_is_correction p c time e rty for     *)
(*    any phantom rty; only its typing and forcing conjuncts are used here.  *)
(*  - Traces of integral signals. A trace of label signals is                *)
(*    rh_clock_trace over the ring                                           *)
(*    product_ring (rh_view_carrier V) (\v. integer_ring), whose elements    *)
(*    are the signals restricted to the label set: the letters and the       *)
(*    anchor of the job enter as RESTRICTION (rh_view_carrier V) of the job  *)
(*    signals (rh_clock_job_letter and rh_clock_job_y); the hold predicate   *)
(*    of a cell i is holding at the center of V on the wall i. This          *)
(*    convention is shared by RH/rh_clock_tag_job.ml,                        *)
(*    RH/rh_clock_integer_realization.ml and RH/rh_clock_job_theorem.ml.     *)
(*  - RH_CLOCK_PEEL_JOB_HORIZ (P$1 <= rh_clock_params_z p * norm P) is an    *)
(*    auxiliary lemma.                                                       *)
(*  - The theorem assumes rh_clock_params p, the job predicate on the        *)
(*    carrier of V, FINITE c and ends SUBSET c; the disjointness of the      *)
(*    insides and the wall condition are for cells in c.                     *)
(*                                                                           *)
(* Priority: prioritize_real (stated in the preamble).                       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_clock_job_peel.ml";;
needs "RH/rh_clock_formula_api.ml";;
needs "RH/rh_clock_peel_geometry.ml";;
needs "RH/rh_clock_integer_run.ml";;
needs "RH/rh_clock_peel_propagate.ml";;
needs "RH/rh_read_polytope.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: RH_CLOCK_PEEL_JOB_HORIZ, the residue map and knowledge  *)
(* of a holding.                                                             *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_PEEL_JOB_HORIZ = prove
 (`!p. rh_clock_params p ==> !P:real^2. P$1 <= rh_clock_params_z p * norm P`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_PARAMS_LOWER) THEN
  SUBGOAL_THEN `&1 <= rh_clock_params_z p` ASSUME_TAC THENL
   [REWRITE_TAC[rh_clock_params_z] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SMT_TAC[EXP_EQ_0];
    ALL_TAC] THEN
  X_GEN_TAC `P:real^2` THEN
  MP_TAC(ISPECL [`P:real^2`; `1`] COMPONENT_LE_NORM) THEN
  MP_TAC(ISPEC `P:real^2` NORM_POS_LE) THEN
  MP_TAC(ISPECL [`&1`; `rh_clock_params_z p`; `norm(P:real^2)`] REAL_LE_RMUL) THEN
  ASM_SIMP_TAC[] THEN REAL_ARITH_TAC);;

let RH_CLOCK_PEEL_JOB_RESTRICT_HOM = prove
 (`!(Es:idx->bool) Fs (R:A ring) red.
        Fs SUBSET Es /\ ring_homomorphism (integer_ring,R) red
        ==> ring_homomorphism
              (product_ring Es (\v. integer_ring),product_ring Fs (\v. R))
              (\x. RESTRICTION Fs (\e. red (x e)))`,
  ASM_SIMP_TAC[ring_homomorphism; INTEGER_RING; SUBSET; FORALL_IN_IMAGE; IN_UNIV;
    PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION; RESTRICTION]);;

let RH_CLOCK_PEEL_JOB_KNOWS = prove
 (`!(V:(real^2)view) U q (R:A ring) red Uc (x:idx->int).
        rh_view_le (rh_view_center V) (rh_view_center U) /\
        ring_homomorphism (integer_ring,R) red /\
        rh_cell Uc /\ rh_view_holds_on (rh_view_center V) Uc x
        ==> rh_view_knows U q (ring_additive_group R)
              (RESTRICTION (rh_view_carrier U) (\e. red (x e)))
              (rh_pl_fun (rh_cell_support Uc))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_HOLDS_ON_KNOWS THEN
  ASM_REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RESTRICTION; RING_HOMOMORPHISM_IN_CARRIER; INTEGER_RING];
    MATCH_MP_TAC RH_VIEW_HOLDS_ON_CONGR THEN
    EXISTS_TAC `\e:idx. (red:int->A) ((x:idx->int) e)` THEN
    ASM_SIMP_TAC[RH_VIEW_HOLDS_ON_MAP; RH_VIEW_HOLDS_ON_MONO; RH_VIEW_REL_CENTER;
      RESTRICTION]]);;

let RH_CLOCK_JOB_PEEL = prove
 (`!p gm jb (c:C->bool) ins time ends h wall e V r (rty:R->bool).
        rh_clock_params p /\ rh_clock_job p (rh_view_carrier V) jb /\
        FINITE c /\ ends SUBSET c /\
        (!i i' P. i IN c /\ i' IN c /\ P IN ins i /\ P IN ins i' ==> i = i') /\
        rh_clock_peel_geom p
          (rh_pl_fun (rh_cell_support (rh_clock_pitch_ux (rh_clock_job_pitch jb))))
          c ins time ends h /\
        (!i. i IN c ==> rh_cell (wall i)) /\
        (!i P. i IN c /\ ~(P IN ins i)
               ==> rh_clock_params_z p * norm P <=
                   rh_pl_fun (rh_cell_support (wall i)) P) /\
        rh_clock_is_correction p c time e rty /\
        rh_clock_job_held p gm jb V /\
        rh_clock_trace (product_ring (rh_view_carrier V) (\v. integer_ring)) c
          (\i x. rh_view_holds_on (rh_view_center V) (wall i) x)
          (\l. RESTRICTION (rh_view_carrier V) (rh_clock_job_letter gm jb l))
          (RESTRICTION (rh_view_carrier V) (rh_clock_job_y jb)) e ends r
        ==> rh_clock_job_peel p jb V r`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rh_clock_job_peel]) THEN
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `rh_view_carrier (U:(real^2)view) SUBSET rh_view_carrier (V:(real^2)view)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_HOLDS_LE_CARRIER; RH_VIEW_REL_CENTER];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`product_ring (rh_view_carrier (V:(real^2)view)) (\v:idx. integer_ring)`;
                 `product_ring (rh_view_carrier (U:(real^2)view))
                    (\v:idx. integer_mod_ring (rh_clock_params_q p EXP N))`;
                 `c:C->bool`;
                 `\i (z:idx->int). rh_view_holds_on (rh_view_center (V:(real^2)view))
                                     ((wall:C->real^2->bool) i) z`;
                 `\i (z:idx->int). rh_view_knows (U:(real^2)view) (rh_clock_params_q p)
                     (ring_additive_group (integer_mod_ring (rh_clock_params_q p EXP N))) z
                     (rh_pl_fun (rh_cell_support ((wall:C->real^2->bool) i)))`;
                 `\l. RESTRICTION (rh_view_carrier (V:(real^2)view))
                        (rh_clock_job_letter gm jb l)`;
                 `RESTRICTION (rh_view_carrier (V:(real^2)view)) (rh_clock_job_y jb)`;
                 `e:(C,rh_clock_letter)rh_clock_expr`; `ends:C->bool`; `r:idx->int`;
                 `\x:idx->int. RESTRICTION (rh_view_carrier (U:(real^2)view))
                                 (\e. (red:int->int) (x e))`]
    RH_CLOCK_TRACE_MAP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_CLOCK_PEEL_JOB_RESTRICT_HOM; PRODUCT_RING; INTEGER_RING;
      RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV; RH_CLOCK_PEEL_JOB_KNOWS];
    REWRITE_TAC[] THEN DISCH_TAC]) THEN
  (MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
  EXISTS_TAC `RESTRICTION (rh_view_carrier (U:(real^2)view))
                (\e. (red:int->int) (r e))` THEN
  CONJ_TAC THENL [ALL_TAC; SIMP_TAC[RESTRICTION]]) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_is_correction])) THEN
  (UNDISCH_TAC `rh_clock_job_held p gm jb V` THEN REWRITE_TAC[rh_clock_job_held] THEN
  STRIP_TAC) THEN
  (SUBGOAL_THEN `rh_cell (rh_clock_pitch_ux (rh_clock_job_pitch jb))` ASSUME_TAC THENL
   [UNDISCH_TAC `rh_clock_job p (rh_view_carrier (V:(real^2)view)) jb` THEN
    SIMP_TAC[rh_clock_job; rh_clock_pitch];
    ALL_TAC]) THEN
  (MATCH_MP_TAC RH_CLOCK_PEEL_GEOM_PEEL_TRACE THEN
  MAP_EVERY EXISTS_TAC
   [`rh_pl_fun (rh_cell_support (rh_clock_pitch_ux (rh_clock_job_pitch jb)))`;
    `c:C->bool`; `ins:C->real^2->bool`; `time:C->real`; `ends:C->bool`;
    `h:real^2->real`;
    `\i. rh_pl_fun (rh_cell_support ((wall:C->real^2->bool) i))`;
    `\l. RESTRICTION (rh_view_carrier (U:(real^2)view))
           (\x. (red:int->int)
                  (RESTRICTION (rh_view_carrier (V:(real^2)view))
                     (rh_clock_job_letter gm jb l) x))`;
    `e:(C,rh_clock_letter)rh_clock_expr`;
    `RESTRICTION (rh_view_carrier (U:(real^2)view))
       (\x. (red:int->int)
              (RESTRICTION (rh_view_carrier (V:(real^2)view))
                 (rh_clock_job_y jb) x))`] THEN
  ASM_REWRITE_TAC[]) THEN
  (REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ];
    ASM_SIMP_TAC[RH_CELL_SUPPORT_NONNEG_APPLY];
    X_GEN_TAC `l:rh_clock_letter` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_CLOCK_PEEL_JOB_KNOWS THEN ASM_SMT_TAC[RH_VIEW_HOLDS_ON_CONGR;
      RH_VIEW_REL_CENTER; RESTRICTION];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[rh_clock_job_letter] THEN
    MATCH_MP_TAC RH_VIEW_KNOWS_WEAKEN THEN
    EXISTS_TAC `\P:real^2. max (vector[rh_clock_params_v p; &0] dot P) (&0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_VIEW_KNOWS_OF_HOLDS_SINGLE THEN
      REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RESTRICTION; RING_HOMOMORPHISM_IN_CARRIER; INTEGER_RING];
        MATCH_MP_TAC RH_VIEW_HOLDS_CONGR THEN
        EXISTS_TAC `\x:idx. (red:int->int) (rh_clock_job_pad jb j x)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RH_VIEW_HOLDS_MAP THEN ASM_SIMP_TAC[ETA_AX];
          REWRITE_TAC[RH_VIEW_REL_CENTER; RESTRICTION] THEN ASM SET_TAC[]]];
      REWRITE_TAC[DOT_2; VECTOR_2] THEN REAL_ARITH_TAC];
    MATCH_MP_TAC RH_CLOCK_PEEL_JOB_HORIZ THEN ASM_REWRITE_TAC[]]));;
