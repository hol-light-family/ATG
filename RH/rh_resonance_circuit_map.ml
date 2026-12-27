(* ========================================================================= *)
(* Changing the signal ring. A ring homomorphism is applied pointwise to a   *)
(* pulse certificate, passing at the same time to a more informative view    *)
(* (used to pass from an integer pulse to the leading signals in a residue   *)
(* field after low residue copies).                                          *)
(*                                                                           *)
(*   rh_resonance_setup_map ph s     the image of the setup s                *)
(*   rh_resonance_branch_map ph g    the image of the branch g               *)
(*   rh_resonance_fork_map ph f      the image of the fork f                 *)
(*   RH_RESONANCE_SETUP_MAP_VALID    the image of a valid setup is valid     *)
(*   RH_RESONANCE_BRANCH_MAP_OUT, RH_RESONANCE_FORK_MAP_RAW                  *)
(*                                   the outputs of the images are the       *)
(*                                   images of the outputs                   *)
(*   RH_RESONANCE_BRANCH_VALID_MAP, RH_RESONANCE_FORK_VALID_MAP,             *)
(*   RH_RESONANCE_GAP_MAP, RH_RESONANCE_RUN_MAP,                             *)
(*   RH_RESONANCE_FORK_FINAL_MAP,                                            *)
(*   RH_RESONANCE_PULSE_MAP          validity, gaps, runs, final forks and   *)
(*                                   pulses pass to the images               *)
(*                                                                           *)
(* Encoding: as in RH/rh_resonance_circuit.ml. The ring homomorphism is      *)
(* ph:R->S with ring_homomorphism (r,r') ph (r:R ring, r':S ring); it is     *)
(* applied to a signal by rh_resonance_sig_map ph. The more informative      *)
(* view V' comes with the hypotheses                                         *)
(* rh_view_le (rh_view_center V) (rh_view_center V') and                     *)
(* rh_view_carrier V' = rh_view_carrier V (same labels); the mapped setup    *)
(* rh_resonance_setup_map ph s does not depend on the views. Equations of    *)
(* signals (RH_RESONANCE_BRANCH_MAP_OUT, RH_RESONANCE_FORK_MAP_RAW) hold on  *)
(* the lanes and labels, with the typing of the branches                     *)
(* (rh_resonance_branch_typed) and of the controller as hypotheses. The      *)
(* setup validity is a hypothesis where the proof uses the conditions on s   *)
(* (the typing of the controller, for RH_RESONANCE_FORK_MAP_RAW).            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_circuit_ops.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Pointwise images.                                                         *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_setup_map = new_definition
 `rh_resonance_setup_map (ph:R->S) (s:(R)rh_resonance_setup) =
    rh_resonance_setup_mk (rh_resonance_setup_walls s)
      (rh_resonance_setup_ctrl s)
      (rh_resonance_sig_map ph (rh_resonance_setup_y s))`;;

let rh_resonance_branch_map = new_definition
 `rh_resonance_branch_map (ph:R->S) (g:(R)rh_resonance_branch) =
    rh_resonance_branch_mk
      (\i. rh_resonance_sig_map ph (rh_resonance_branch_x g i))
      (\j. rh_resonance_sig_map ph (rh_resonance_branch_y g j))
      (\i j l. rh_resonance_sig_map ph (rh_resonance_branch_w g i j l))`;;

let rh_resonance_fork_map = new_definition
 `rh_resonance_fork_map (ph:R->S)
     (f:(R)rh_resonance_branch#(R)rh_resonance_branch) =
    (rh_resonance_branch_map ph (FST f),rh_resonance_branch_map ph (SND f))`;;

let RH_RESONANCE_CIRCUIT_MAP_OUT_IN = prove
 (`!(r:R ring) (p:num#real) g d a e.
        rh_resonance_branch_out r p g d a e IN ring_carrier r`,
  REWRITE_TAC[rh_resonance_branch_out; RING_SUM]);;

let RH_RESONANCE_SETUP_MAP_VALID = prove
 (`!(r:R ring) (r':S ring) ph (p:num#real) (V:(real^2)view) (V':(real^2)view)
    n s.
        ring_homomorphism (r,r') ph /\
        rh_view_le (rh_view_center V) (rh_view_center V') /\
        rh_view_carrier V' = rh_view_carrier V /\
        rh_resonance_setup r p V n s
        ==> rh_resonance_setup r' p V' n (rh_resonance_setup_map ph s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_resonance_setup; rh_resonance_setup_map;
              rh_resonance_setup_walls; rh_resonance_setup_ctrl;
              rh_resonance_setup_y] THEN
  ASM_SIMP_TAC[rh_resonance_sig_map; ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
    RH_VIEW_HOLDS_ON_MONO; RH_RESONANCE_HELD_MONO_VIEW;
    RH_RESONANCE_HELD_SIG_MAP]);;

let RH_RESONANCE_BRANCH_MAP_OUT = prove
 (`!(r:R ring) (r':S ring) ph (p:num#real) Es n g d a e.
        ring_homomorphism (r,r') ph /\
        rh_resonance_branch_typed r p Es n g /\ a < n /\ e IN Es
        ==> rh_resonance_branch_out r' p (rh_resonance_branch_map ph g) d a e =
            rh_resonance_sig_map ph (rh_resonance_branch_out r p g d) a e`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_resonance_branch_out; rh_resonance_branch_map;
              rh_resonance_branch_w; rh_resonance_sig_map] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  ASM_SIMP_TAC[RING_SUM; RH_RESONANCE_CIRCUIT_MAP_FINITE_BIN; o_DEF] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:rh_fan_bin` THEN DISCH_TAC THEN
  BETA_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:rh_fan_bin` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!l. l IN rh_resonance_retained p d i j
        ==> rh_resonance_branch_w g i j l a e IN ring_carrier (r:R ring)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_MEM_RETAINED; rh_resonance_branch_typed];
    ASM_SIMP_TAC[RH_RESONANCE_RETAINED_FINITE; o_DEF]]);;

let RH_RESONANCE_FORK_MAP_RAW = prove
 (`!(r:R ring) (r':S ring) ph (p:num#real) Es n f (ctrl:idx->num->num) d a e.
        ring_homomorphism (r,r') ph /\
        rh_resonance_branch_typed r p Es n (FST f) /\
        rh_resonance_branch_typed r p Es n (SND f) /\
        (!e. e IN Es ==> ctrl e permutes {j | j < n}) /\
        a < n /\ e IN Es
        ==> rh_resonance_fork_raw r' p (rh_resonance_fork_map ph f) ctrl d a e =
            rh_resonance_sig_map ph (rh_resonance_fork_raw r p f ctrl d) a e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `inverse ((ctrl:idx->num->num) e) a < n` ASSUME_TAC THENL
   [ASM_SMT_TAC[PERMUTES_INVERSE; PERMUTES_IN_IMAGE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_resonance_fork_raw; rh_resonance_fork_map;
    rh_resonance_scramble; RH_RESONANCE_BRANCH_MAP_OUT; rh_resonance_sig_map] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_SUB;
    RH_RESONANCE_CIRCUIT_MAP_OUT_IN]);;

(* ------------------------------------------------------------------------- *)
(* Certificates map.                                                         *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_BRANCH_VALID_MAP = prove
 (`!(r:R ring) (r':S ring) ph (p:num#real) (V:(real^2)view) (V':(real^2)view)
    n g poly U X Y.
        ring_homomorphism (r,r') ph /\
        rh_view_le (rh_view_center V) (rh_view_center V') /\
        rh_view_carrier V' = rh_view_carrier V /\
        rh_resonance_branch_valid r p V n g poly U X Y
        ==> rh_resonance_branch_valid r' p V' n (rh_resonance_branch_map ph g)
              poly U (rh_resonance_sig_map ph X) (rh_resonance_sig_map ph Y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_resonance_branch_valid; rh_resonance_branch_typed;
              rh_resonance_branch_map; rh_resonance_branch_x;
              rh_resonance_branch_y; rh_resonance_branch_w] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  MP_TAC(ASSUME `ring_homomorphism ((r:R ring),(r':S ring)) (ph:R->S)`) THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[rh_resonance_sig_map];
    ASM_SIMP_TAC[rh_resonance_sig_map];
    ASM_SIMP_TAC[rh_resonance_sig_map];
    REWRITE_TAC[rh_resonance_sig_map] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(X:num->idx->R) a e =
                  ring_sum r (rh_resonance_params_bin p)
                    (\i. rh_resonance_branch_x g i a e)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RH_RESONANCE_CIRCUIT_MAP_FINITE_BIN; o_DEF];
    REWRITE_TAC[rh_resonance_sig_map] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(Y:num->idx->R) a e =
                  ring_sum r (rh_resonance_params_bin p)
                    (\j. rh_resonance_branch_y g j a e)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RH_RESONANCE_CIRCUIT_MAP_FINITE_BIN; o_DEF];
    REWRITE_TAC[rh_resonance_sig_map] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul (r':S ring) ((ph:R->S) (rh_resonance_branch_x g i a e))
        (ph (rh_resonance_branch_y g j a e)) =
      ph (ring_sum r (rh_resonance_params_bin p)
            (\l. rh_resonance_branch_w g i j l a e))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ASM_SIMP_TAC[RH_RESONANCE_CIRCUIT_MAP_FINITE_BIN; o_DEF]];
    ASM_SMT_TAC[RH_RESONANCE_HELD_MONO_VIEW; RH_RESONANCE_HELD_SIG_MAP];
    ASM_SMT_TAC[RH_RESONANCE_HELD_MONO_VIEW; RH_RESONANCE_HELD_SIG_MAP];
    ASM_SMT_TAC[RH_RESONANCE_HELD_MONO_VIEW; RH_RESONANCE_HELD_SIG_MAP]]);;

let RH_RESONANCE_FORK_VALID_MAP = prove
 (`!(r:R ring) (r':S ring) ph (p:num#real) (V:(real^2)view) (V':(real^2)view)
    n s f a v.
        ring_homomorphism (r,r') ph /\
        rh_view_le (rh_view_center V) (rh_view_center V') /\
        rh_view_carrier V' = rh_view_carrier V /\
        rh_resonance_fork_valid r p V n f s a v
        ==> rh_resonance_fork_valid r' p V' n (rh_resonance_fork_map ph f)
              (rh_resonance_setup_map ph s) (rh_resonance_sig_map ph a)
              (rh_resonance_sig_map ph v)`,
  REWRITE_TAC[rh_resonance_fork_valid; rh_resonance_fork_map;
              rh_resonance_setup_map; rh_resonance_setup_walls;
              rh_resonance_setup_ctrl; rh_resonance_setup_y] THEN
  ASM_SMT_TAC[RH_RESONANCE_SIG_MAP_SCRAMBLE; RH_RESONANCE_BRANCH_VALID_MAP]);;

let RH_RESONANCE_GAP_MAP = prove
 (`!(r:R ring) (r':S ring) ph (p:num#real) (V:(real^2)view) (V':(real^2)view)
    n x u a.
        ring_homomorphism (r,r') ph /\
        rh_view_le (rh_view_center V) (rh_view_center V') /\
        rh_view_carrier V' = rh_view_carrier V /\
        rh_resonance_gap r p V n x u a
        ==> rh_resonance_gap r' p V' n (rh_resonance_sig_map ph x)
              (rh_resonance_sig_map ph u) (rh_resonance_sig_map ph a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_resonance_gap] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "typ")
      (CONJUNCTS_THEN2 (LABEL_TAC "up") (LABEL_TAC "down")))))) THEN
  MP_TAC(ASSUME `ring_homomorphism ((r:R ring),(r':S ring)) (ph:R->S)`) THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[rh_resonance_sig_map];
    ASM_SIMP_TAC[RH_RESONANCE_HELD_MONO_VIEW; RH_RESONANCE_HELD_SIG_MAP];
    ASM_SIMP_TAC[RH_RESONANCE_HELD_MONO_VIEW; RH_RESONANCE_HELD_SIG_MAP]]);;

let RH_RESONANCE_CIRCUIT_MAP_RUN_LEMMA = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s u a d v.
        rh_resonance_run r p V n s u a d v
        ==> !(r':S ring) ph (V':(real^2)view).
              ring_homomorphism (r,r') ph /\
              rh_view_le (rh_view_center V) (rh_view_center V') /\
              rh_view_carrier V' = rh_view_carrier V /\
              rh_resonance_setup r p V n s
              ==> rh_resonance_run r' p V' n (rh_resonance_setup_map ph s)
                    (rh_resonance_sig_map ph u) (rh_resonance_sig_map ph a) d
                    (rh_resonance_sig_map ph v)`,
  MATCH_MP_TAC RH_RESONANCE_RUN_INDUCT THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_RUN_RULES; rh_resonance_setup_b;
     rh_resonance_setup_map; rh_resonance_setup_ctrl; rh_resonance_setup_y;
     RH_RESONANCE_SIG_MAP_SCRAMBLE; RH_RESONANCE_GAP_MAP];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(CONJUNCT2 RH_RESONANCE_RUN_RULES) THEN
    MAP_EVERY EXISTS_TAC
     [`rh_resonance_sig_map (ph:R->S) (v:num->idx->R)`;
      `rh_resonance_sig_map (ph:R->S) (a':num->idx->R)`;
      `rh_resonance_fork_map (ph:R->S)
         (f:(R)rh_resonance_branch#(R)rh_resonance_branch)`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RH_RESONANCE_FORK_VALID_MAP];
      MATCH_MP_TAC RH_RESONANCE_CIRCUIT_MAP_GAP_CONGR THEN
      EXISTS_TAC `rh_resonance_sig_map (ph:R->S)
                    (rh_resonance_fork_raw (r:R ring) (p:num#real)
                       (f:(R)rh_resonance_branch#(R)rh_resonance_branch)
                       (rh_resonance_setup_ctrl (s:(R)rh_resonance_setup))
                       (d + 1))` THEN
      ASM_SMT_TAC[RH_RESONANCE_GAP_MAP; rh_resonance_setup_map;
        rh_resonance_setup_ctrl; RH_RESONANCE_FORK_MAP_RAW;
        rh_resonance_fork_valid; rh_resonance_branch_valid;
        rh_resonance_setup]]]);;

let RH_RESONANCE_RUN_MAP = prove
 (`!(r:R ring) (r':S ring) ph (p:num#real) (V:(real^2)view) (V':(real^2)view)
    n s u a d v.
        ring_homomorphism (r,r') ph /\
        rh_view_le (rh_view_center V) (rh_view_center V') /\
        rh_view_carrier V' = rh_view_carrier V /\
        rh_resonance_setup r p V n s /\
        rh_resonance_run r p V n s u a d v
        ==> rh_resonance_run r' p V' n (rh_resonance_setup_map ph s)
              (rh_resonance_sig_map ph u) (rh_resonance_sig_map ph a) d
              (rh_resonance_sig_map ph v)`,
  SMT_TAC[RH_RESONANCE_CIRCUIT_MAP_RUN_LEMMA]);;

let RH_RESONANCE_FORK_FINAL_MAP = prove
 (`!(r:R ring) (r':S ring) ph (p:num#real) (V:(real^2)view) (V':(real^2)view)
    n s f.
        ring_homomorphism (r,r') ph /\
        rh_view_le (rh_view_center V) (rh_view_center V') /\
        rh_view_carrier V' = rh_view_carrier V /\
        rh_resonance_setup r p V n s /\
        rh_resonance_fork_final r p V n f s
        ==> rh_resonance_fork_final r' p V' n (rh_resonance_fork_map ph f)
              (rh_resonance_setup_map ph s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_resonance_fork_final] THEN STRIP_TAC THEN
  ASM_MESON_TAC[RH_RESONANCE_RUN_MAP; RH_RESONANCE_FORK_VALID_MAP]);;

let RH_RESONANCE_PULSE_MAP = prove
 (`!(r:R ring) (r':S ring) ph (p:num#real) (V:(real^2)view) (V':(real^2)view)
    n s out.
        ring_homomorphism (r,r') ph /\
        rh_view_le (rh_view_center V) (rh_view_center V') /\
        rh_view_carrier V' = rh_view_carrier V /\
        rh_resonance_setup r p V n s /\
        rh_resonance_pulse r p V n s out
        ==> rh_resonance_pulse r' p V' n (rh_resonance_setup_map ph s)
              (rh_resonance_sig_map ph out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_resonance_pulse] THEN STRIP_TAC THEN
  EXISTS_TAC `rh_resonance_fork_map (ph:R->S)
                (f:(R)rh_resonance_branch#(R)rh_resonance_branch)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_FORK_FINAL_MAP];
    REWRITE_TAC[rh_resonance_setup_map; rh_resonance_setup_ctrl] THEN
    SUBGOAL_THEN
     `rh_resonance_branch_typed (r:R ring) (p:num#real)
        (rh_view_carrier (V:(real^2)view)) n
        (FST (f:(R)rh_resonance_branch#(R)rh_resonance_branch)) /\
      rh_resonance_branch_typed r p (rh_view_carrier V) n (SND f)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[rh_resonance_fork_final; rh_resonance_fork_valid;
       rh_resonance_branch_valid];
      ALL_TAC] THEN
    ASM_SMT_TAC[RH_RESONANCE_FORK_MAP_RAW; rh_resonance_setup;
      rh_resonance_sig_map]]);;
