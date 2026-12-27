(* ========================================================================= *)
(* Verification of the peel postcondition erh_clock_job_peel for one clock   *)
(* job over a general number field K (ERH_CLOCK_JOB_PEEL). Given a           *)
(* realization over the integral labels, the trace maps to a trace in the    *)
(* residue ring of the postcondition (any depth N), where knowledge          *)
(* propagates by RH_CLOCK_PEEL_GEOM_PEEL_TRACE. General version of           *)
(* RH/rh_clock_peel_job.ml (K = Q).                                          *)
(*                                                                           *)
(* Encoding (RH/erh_clock_job_peel.ml, RH/rh_clock_integer_run.ml,           *)
(* RH/rh_clock_peel_geometry.ml, RH/rh_clock_formula_api.ml).                *)
(*  - The field K is kh:A ring, O_K is ring_of_integers kh; a job is jb      *)
(*    with erh_clock_job kh p gm (rh_view_carrier V) jb (on the label set    *)
(*    of the view V).                                                        *)
(*  - The cells are a finite set c:C->bool; the insides, the times, the      *)
(*    ends, h and the walls are ins:C->real^2->bool, time, a set             *)
(*    ends SUBSET c, h and wall:C->real^2->bool with rh_cell (wall i) for    *)
(*    cells i in c. The geometry is                                          *)
(*    rh_clock_peel_geom p (rh_pl_fun (rh_cell_support Ux)) c ins time ends  *)
(*    h, with Ux = rh_clock_pitch_ux (erh_clock_job_pitch jb). The           *)
(*    correction formula e has rh_clock_is_correction p c time e rty for     *)
(*    any phantom rty; only its typing and forcing conjuncts are used here.  *)
(*  - Traces of integral signals. A trace of label signals is                *)
(*    rh_clock_trace over the ring                                           *)
(*    product_ring (rh_view_carrier V) (\v. ring_of_integers kh), whose      *)
(*    elements are the signals restricted to the label set: the letters and  *)
(*    the anchor of the job enter as RESTRICTION (rh_view_carrier V) of the  *)
(*    job signals (erh_clock_job_letter and erh_clock_job_y); the hold       *)
(*    predicate of a cell i is holding at the center of V on the wall i.     *)
(*    This convention is shared by RH/erh_clock_tag_job.ml,                  *)
(*    RH/erh_clock_integer_realization.ml and RH/erh_clock_job_theorem.ml.   *)
(*  - Auxiliary lemmas: runs and traces depend only on the letters of the    *)
(*    formula (ERH_CLOCK_PEEL_JOB_RUN_LETTERS, _TRACE_LETTERS), so the       *)
(*    letters outside the alphabet are replaced by 0 before transporting     *)
(*    the trace; the restricted residue map is a ring map of the label       *)
(*    product rings (_RESTRICT_HOM); knowledge of a mapped holding (_KNOWS). *)
(*    RH_CLOCK_PEEL_JOB_HORIZ of RH/rh_clock_peel_job.ml, which does not     *)
(*    depend on K, is reused.                                                *)
(*  - The theorem assumes rh_clock_params p, the job predicate on the        *)
(*    carrier of V, FINITE c and ends SUBSET c; the disjointness of the      *)
(*    insides and the wall condition are for cells in c. No field            *)
(*    hypothesis on kh is needed.                                            *)
(*                                                                           *)
(* Priority: prioritize_real (stated in the preamble).                       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_clock_job_peel.ml";;
needs "RH/rh_clock_formula_api.ml";;
needs "RH/rh_clock_peel_geometry.ml";;
needs "RH/rh_clock_integer_run.ml";;
needs "RH/rh_clock_peel_propagate.ml";;
needs "RH/rh_read_polytope.ml";;
needs "RH/rh_clock_peel_job.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: runs and traces only see the letters of the formula;    *)
(* the restriction of a residue map to a smaller label set is a ring map of  *)
(* the label product rings; knowledge of a mapped holding.                   *)
(* ------------------------------------------------------------------------- *)

let ERH_CLOCK_PEEL_JOB_RUN_LETTERS = prove
 (`!(k:R ring) (c:C->bool) hold (letters:L->R) e x y.
        rh_clock_run k c hold letters e x y
        ==> !X letters'. rh_clock_formula_over c X e /\
                         (!l. l IN X ==> letters' l = letters l)
                         ==> rh_clock_run k c hold letters' e x y`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC rh_clock_run_INDUCT THEN
  REWRITE_TAC[rh_clock_formula_over] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [DISCH_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RH_CLOCK_RUN_DIAG_RULE THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RH_CLOCK_RUN_BLOCK_RULE THEN
    EXISTS_TAC `ys:C->R` THEN ASM_SIMP_TAC[];
    STRIP_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RH_CLOCK_RUN_ADD_RULE THEN
    MAP_EVERY EXISTS_TAC [`y:C->R`; `z:C->R`] THEN ASM_SMT_TAC[];
    STRIP_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RH_CLOCK_RUN_MUL_RULE THEN
    EXISTS_TAC `y:C->R` THEN ASM_SMT_TAC[]]);;

let ERH_CLOCK_PEEL_JOB_TRACE_LETTERS = prove
 (`!(k:R ring) (c:C->bool) hold (letters:L->R) letters' anchor e ends r X.
        rh_clock_trace k c hold letters anchor e ends r /\
        rh_clock_formula_over c X e /\
        (!l. l IN X ==> letters' l = letters l)
        ==> rh_clock_trace k c hold letters' anchor e ends r`,
  ASM_SMT_TAC[rh_clock_trace; ERH_CLOCK_PEEL_JOB_RUN_LETTERS]);;

let ERH_CLOCK_PEEL_JOB_RESTRICT_HOM = prove
 (`!(kh:A ring) (Es:idx->bool) Fs (R:B ring) red.
        Fs SUBSET Es /\ ring_homomorphism (ring_of_integers kh,R) red
        ==> ring_homomorphism
              (product_ring Es (\v. ring_of_integers kh),
               product_ring Fs (\v. R))
              (\x. RESTRICTION Fs (\e. red (x e)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  REWRITE_TAC[ring_homomorphism; PRODUCT_RING; SUBSET; FORALL_IN_IMAGE;
              RESTRICTION_EXTENSION;
              cartesian_product; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RESTRICTION; IN; RESTRICTION_IN_EXTENSIONAL]);;

let ERH_CLOCK_PEEL_JOB_KNOWS = prove
 (`!(V:(real^2)view) U q (kh:A ring) (R:B ring) red Uc (x:idx->A).
        rh_view_le (rh_view_center V) (rh_view_center U) /\
        ring_homomorphism (ring_of_integers kh,R) red /\
        (!e. e IN rh_view_carrier V
             ==> x e IN ring_carrier(ring_of_integers kh)) /\
        rh_cell Uc /\ rh_view_holds_on (rh_view_center V) Uc x
        ==> rh_view_knows U q (ring_additive_group R)
              (RESTRICTION (rh_view_carrier U) (\e. red (x e)))
              (rh_pl_fun (rh_cell_support Uc))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_HOLDS_ON_KNOWS THEN
  ASM_REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RESTRICTION; RING_HOMOMORPHISM_IN_CARRIER; RH_VIEW_HOLDS_LE_CARRIER;
      RH_VIEW_REL_CENTER];
    MATCH_MP_TAC RH_VIEW_HOLDS_ON_CONGR THEN
    EXISTS_TAC `\e:idx. (red:A->B) ((x:idx->A) e)` THEN ASM_SIMP_TAC[RH_VIEW_HOLDS_ON_MAP;
      RH_VIEW_HOLDS_ON_MONO; RH_VIEW_REL_CENTER; RESTRICTION]]);;

let ERH_CLOCK_PEEL_JOB_TRACE_ARGS th =
  let hd,args = strip_comb(concl th) in
  if is_const hd && fst(dest_const hd) = "rh_clock_trace" &&
     can (find_term (fun t -> is_const t && fst(dest_const t) = "rh_view_knows"))
         (el 2 args)
  then el 3 args, el 4 args else failwith "ERH_CLOCK_PEEL_JOB_TRACE_ARGS";;

let ERH_CLOCK_JOB_PEEL = prove
 (`!p (kh:A ring) gm jb (c:C->bool) ins time ends h wall e V r
    (rty:R->bool).
        rh_clock_params p /\ erh_clock_job kh p gm (rh_view_carrier V) jb /\
        FINITE c /\ ends SUBSET c /\
        (!i i' P. i IN c /\ i' IN c /\ P IN ins i /\ P IN ins i' ==> i = i') /\
        rh_clock_peel_geom p
          (rh_pl_fun (rh_cell_support
                        (rh_clock_pitch_ux (erh_clock_job_pitch jb))))
          c ins time ends h /\
        (!i. i IN c ==> rh_cell (wall i)) /\
        (!i P. i IN c /\ ~(P IN ins i)
               ==> rh_clock_params_z p * norm P <=
                   rh_pl_fun (rh_cell_support (wall i)) P) /\
        rh_clock_is_correction p c time e rty /\
        erh_clock_job_held p kh gm jb V /\
        rh_clock_trace
          (product_ring (rh_view_carrier V) (\v. ring_of_integers kh)) c
          (\i x. rh_view_holds_on (rh_view_center V) (wall i) x)
          (\l. RESTRICTION (rh_view_carrier V)
                 (erh_clock_job_letter kh gm jb l))
          (RESTRICTION (rh_view_carrier V) (erh_clock_job_y jb)) e ends r
        ==> erh_clock_job_peel p kh jb V r`,
  ((REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[erh_clock_job_peel]) THEN
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `rh_view_carrier (U:(real^2)view) SUBSET rh_view_carrier (V:(real^2)view)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_HOLDS_LE_CARRIER; RH_VIEW_REL_CENTER];
    ALL_TAC]) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_is_correction])) THEN
  (SUBGOAL_THEN
    `rh_clock_trace
       (product_ring (rh_view_carrier (V:(real^2)view))
                     (\v:idx. ring_of_integers (kh:A ring))) (c:C->bool)
       (\i x. rh_view_holds_on (rh_view_center V) ((wall:C->real^2->bool) i) x)
       (\l. if l IN rh_clock_letters (rh_clock_params_big_b p)
            then RESTRICTION (rh_view_carrier V) (erh_clock_job_letter kh gm jb l)
            else RESTRICTION (rh_view_carrier V) (\e:idx. ring_0 kh))
       (RESTRICTION (rh_view_carrier V) (erh_clock_job_y jb)) e ends r`
   ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_CLOCK_PEEL_JOB_TRACE_LETTERS];
    ALL_TAC])) THEN
  ((MP_TAC(ISPECL [`product_ring (rh_view_carrier (V:(real^2)view)) (\v:idx. ring_of_integers (kh:A ring))`;
                 `product_ring (rh_view_carrier (U:(real^2)view))
                    (\v:idx. integer_mod_ring (rh_clock_params_q p EXP N))`;
                 `c:C->bool`;
                 `\i (z:idx->A). rh_view_holds_on (rh_view_center (V:(real^2)view))
                                     ((wall:C->real^2->bool) i) z`;
                 `\i (z:idx->int). rh_view_knows (U:(real^2)view) (rh_clock_params_q p)
                     (ring_additive_group (integer_mod_ring (rh_clock_params_q p EXP N))) z
                     (rh_pl_fun (rh_cell_support ((wall:C->real^2->bool) i)))`;
                 `\l. if l IN rh_clock_letters (rh_clock_params_big_b p)
                      then RESTRICTION (rh_view_carrier (V:(real^2)view))
                             (erh_clock_job_letter (kh:A ring) gm jb l)
                      else RESTRICTION (rh_view_carrier V) (\e:idx. ring_0 kh)`;
                 `RESTRICTION (rh_view_carrier (V:(real^2)view))
                    (erh_clock_job_y (jb:(A)erh_clock_job))`;
                 `e:(C,rh_clock_letter)rh_clock_expr`; `ends:C->bool`; `r:idx->A`;
                 `\x:idx->A. RESTRICTION (rh_view_carrier (U:(real^2)view))
                                 (\e. (red:A->int) (x e))`]
    RH_CLOCK_TRACE_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ERH_CLOCK_PEEL_JOB_RESTRICT_HOM THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT; ERH_CLOCK_JOB_LETTER_IN;
        RING_OF_INTEGERS; RING_0];
      MAP_EVERY X_GEN_TAC [`b:C`; `z:idx->A`] THEN STRIP_TAC THEN
      MATCH_MP_TAC ERH_CLOCK_PEEL_JOB_KNOWS THEN
      MAP_EVERY EXISTS_TAC [`V:(real^2)view`; `kh:A ring`] THEN ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `(z:idx->A) IN ring_carrier
         (product_ring (rh_view_carrier (V:(real^2)view)) (\v:idx. ring_of_integers (kh:A ring)))` THEN
      SIMP_TAC[PRODUCT_RING; cartesian_product; IN_ELIM_THM]];
    REWRITE_TAC[] THEN DISCH_TAC])) THEN
  ((MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
  EXISTS_TAC `RESTRICTION (rh_view_carrier (U:(real^2)view))
                (\e. (red:A->int) (r e))` THEN
  CONJ_TAC THENL [ALL_TAC; SIMP_TAC[RESTRICTION]]) THEN
  (UNDISCH_TAC `erh_clock_job_held p (kh:A ring) gm jb V` THEN
   REWRITE_TAC[erh_clock_job_held] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `rh_cell (rh_clock_pitch_ux (erh_clock_job_pitch (jb:(A)erh_clock_job)))`
   ASSUME_TAC THENL
   [UNDISCH_TAC `erh_clock_job (kh:A ring) p gm (rh_view_carrier (V:(real^2)view)) jb` THEN
    SIMP_TAC[erh_clock_job; rh_clock_pitch];
    ALL_TAC]) THEN
  (FIRST_ASSUM(fun th -> let op,anc = ERH_CLOCK_PEEL_JOB_TRACE_ARGS th in
    MP_TAC(ISPECL [`p:rh_clock_params`;
                 `rh_pl_fun (rh_cell_support (rh_clock_pitch_ux
                     (erh_clock_job_pitch (jb:(A)erh_clock_job))))`;
                 `c:C->bool`; `ins:C->real^2->bool`; `time:C->real`; `ends:C->bool`;
                 `h:real^2->real`;
                 `\i. rh_pl_fun (rh_cell_support ((wall:C->real^2->bool) i))`;
                 `U:(real^2)view`; `N:num`; op;
                 `e:(C,rh_clock_letter)rh_clock_expr`; anc;
                 `RESTRICTION (rh_view_carrier (U:(real^2)view))
                    (\x. (red:A->int) (r x))`]
    RH_CLOCK_PEEL_GEOM_PEEL_TRACE))) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) THEN
  (REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ];
    ASM_SIMP_TAC[RH_CELL_SUPPORT_NONNEG_APPLY];
    X_GEN_TAC `l:rh_clock_letter` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ERH_CLOCK_PEEL_JOB_KNOWS THEN
    ASM_SMT_TAC[RESTRICTION; ERH_CLOCK_JOB_LETTER_IN; RH_VIEW_HOLDS_ON_CONGR; RH_VIEW_REL_CENTER];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `rh_clock_letter_pad j IN rh_clock_letters (rh_clock_params_big_b p)`
      (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[rh_clock_letters];
      ALL_TAC] THEN
    REWRITE_TAC[erh_clock_job_letter] THEN
    MATCH_MP_TAC RH_VIEW_KNOWS_WEAKEN THEN
    EXISTS_TAC `\P:real^2. max (vector[rh_clock_params_v p; &0] dot P) (&0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_VIEW_KNOWS_OF_HOLDS_SINGLE THEN
      REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RESTRICTION; RING_HOMOMORPHISM_IN_CARRIER; erh_clock_job];
        MATCH_MP_TAC RH_VIEW_HOLDS_CONGR THEN
        EXISTS_TAC `\x:idx. (red:A->int) (erh_clock_job_pad jb j x)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RH_VIEW_HOLDS_MAP THEN ASM_SIMP_TAC[ETA_AX];
          REWRITE_TAC[RH_VIEW_REL_CENTER; RESTRICTION] THEN ASM SET_TAC[]]];
      REWRITE_TAC[DOT_2; VECTOR_2] THEN REAL_ARITH_TAC];
    MATCH_MP_TAC RH_CLOCK_PEEL_JOB_HORIZ THEN ASM_REWRITE_TAC[]]));;
