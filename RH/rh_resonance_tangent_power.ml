(* ========================================================================= *)
(* Recovering the power. Filtered multiplication at each pair of bins,       *)
(* linearity across the fans and controller compatibility across the two     *)
(* branches, then cancellation of the lower packet in the graded quotient:   *)
(* in the quotient the pulse computes the k-th power of a single             *)
(* representative (the power lemma of the ERH paper, final degree).          *)
(*                                                                           *)
(*   rh_resonance_tangent_restrict Es n x   a circuit signal as an element   *)
(*                                          of the ring of signals           *)
(*   rh_resonance_tangent_context q p V n s iota has                         *)
(*                                          the context of the power         *)
(*                                          argument                         *)
(*   RH_RESONANCE_TANGENT_CONTEXT_POWER     the power in the graded quotient *)
(*                                                                           *)
(* Encoding (RH/rh_resonance_tangent_split.ml,                               *)
(* RH/rh_resonance_tangent_action.ml, RH/rh_resonance_tangent_multiply.ml;   *)
(* circuits of RH/rh_resonance_circuit.ml over the ring                      *)
(* integer_mod_ring q).                                                      *)
(* - A depth model on the labels of V is the data (r, iota, has) with        *)
(*   rh_probes_depth q (rh_view_carrier V) r iota has; the ring of vectors   *)
(*   is rh_resonance_tangent_vec r n, the lift is                            *)
(*   rh_resonance_tangent_lift iota n, deep, ready, congruent and the        *)
(*   representative are rh_resonance_tangent_deep, _ready, _cong, _rep; a    *)
(*   tangent is a triple l with                                              *)
(*   rh_resonance_tangent q p (rh_resonance_params_psi q p) l.               *)
(* - Circuit signals num->idx->int are arbitrary off the lanes and labels;   *)
(*   the tangent machinery works in the ring of signals                      *)
(*   rh_resonance_tangent_sig_ring (restricted functions), so a circuit      *)
(*   signal x enters it as                                                   *)
(*   rh_resonance_tangent_restrict (rh_view_carrier V) n x (the restriction  *)
(*   to the lanes a < n of the restrictions of the lanes to the labels);     *)
(*   its lift at lane a < n is iota of the restriction of x a to the         *)
(*   labels, as in rh_resonance_setup_seeded                                 *)
(*   (RH/rh_resonance_propagate_probe_spec.ml) and in the statement of       *)
(*   RH_RESONANCE_DEPTH_TRANSFER (RH/rh_resonance_tangent_transfer.ml).      *)
(* - rh_resonance_tangent_context is the conjunction of two conditions,      *)
(*   cell and ready (RH_RESONANCE_TANGENT_POWER_CONTEXT_CELL,                *)
(*   _CONTEXT_READY); cell is stated for cells U (rh_cell U) and signals     *)
(*   with values in integer_mod_ring q on the lanes and labels; the support  *)
(*   function of U is rh_pl_fun (rh_cell_support U). The depth ring r is     *)
(*   not an argument of rh_resonance_tangent_context (only iota and has).    *)
(* - In RH_RESONANCE_TANGENT_CONTEXT_POWER the typing of p, s, the depth     *)
(*   model and l is explicit; the power x ^ k in the ring of vectors is      *)
(*   ring_pow (rh_resonance_tangent_vec r n) x k; the output of the pulse    *)
(*   is out. The other theorems RH_RESONANCE_TANGENT_POWER_... (among them   *)
(*   _PERM_WALL, _WALL_OFF, _SLOPE_TIGHT, _SLOPE_UP, _SLOPE_DOWN, _BRANCH,   *)
(*   _FORK, _GAP, _STEP, _RUN, _RAW) are the steps of the proof.             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_tangent_multiply.ml";;
needs "RH/rh_resonance_tangent_action.ml";;
needs "RH/rh_resonance_circuit.ml";;
needs "RH/rh_resonance_derived.ml";;
needs "RH/rh_resonance_geometry_support.ml";;
needs "RH/rh_resonance_geometry_tactic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Circuit signals in the ring of signals, and the context of the power      *)
(* argument.                                                                 *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_tangent_restrict = new_definition
 `rh_resonance_tangent_restrict (Es:E->bool) (n:num) (x:num->E->int) =
    RESTRICTION {a:num | a < n} (\a. RESTRICTION Es (x a))`;;

let rh_resonance_tangent_context = new_definition
 `rh_resonance_tangent_context (q:num) (p:num#real) (V:(real^2)view) (n:num)
      (s:(int)rh_resonance_setup) (iota:(idx->int)->A)
      (has:A->(real^2->real)->bool) <=>
    (!U x. rh_cell U /\
           (!a e. a < n /\ e IN rh_view_carrier V
                  ==> x a e IN ring_carrier (integer_mod_ring q)) /\
           rh_resonance_held V U n x
           ==> rh_resonance_tangent_deep p has n
                 (rh_resonance_tangent_lift iota n
                    (rh_resonance_tangent_restrict (rh_view_carrier V) n x))
                 (rh_pl_fun (rh_cell_support U))) /\
    (!i h x. rh_resonance_derived (integer_mod_ring q) p V n s i h x /\
             i <= rh_resonance_params_k p /\
             h <= 4 * rh_resonance_params_k p
             ==> rh_resonance_tangent_ready q p iota has n i
                   (rh_resonance_tangent_restrict (rh_view_carrier V) n x))`;;

(* ------------------------------------------------------------------------- *)
(* Power in the graded quotient.                                             *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_TANGENT_POWER_RESTRICT_IN = prove
 (`!q (Es:E->bool) n (x:num->E->int).
        (!a e. a < n /\ e IN Es ==> x a e IN ring_carrier (integer_mod_ring q))
        ==> rh_resonance_tangent_restrict Es n x IN
            ring_carrier (rh_resonance_tangent_sig_ring q Es n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_resonance_tangent_restrict; rh_resonance_tangent_sig_ring;
              rh_probes_signal_ring; PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN
  ASM_SMT_TAC[IN; RESTRICTION_IN_EXTENSIONAL; RESTRICTION]);;

let RH_RESONANCE_TANGENT_POWER_RESTRICT_CONGR = prove
 (`!(Es:E->bool) n (x:num->E->int) y.
        (!a e. a < n /\ e IN Es ==> x a e = y a e)
        ==> rh_resonance_tangent_restrict Es n x =
            rh_resonance_tangent_restrict Es n y`,
  ASM_SMT_TAC[rh_resonance_tangent_restrict; RESTRICTION_EXTENSION]);;

let RH_RESONANCE_TANGENT_POWER_RESTRICT_SUB = prove
 (`!q (Es:E->bool) n (x:num->E->int) y.
        rh_resonance_tangent_restrict Es n
          (\a e. ring_sub (integer_mod_ring q) (x a e) (y a e)) =
        ring_sub (rh_resonance_tangent_sig_ring q Es n)
          (rh_resonance_tangent_restrict Es n x)
          (rh_resonance_tangent_restrict Es n y)`,
  ASM_SIMP_TAC[ring_sub; rh_resonance_tangent_restrict; rh_resonance_tangent_sig_ring;
    rh_probes_signal_ring; PRODUCT_RING; RESTRICTION_EXTENSION; RESTRICTION]);;

let RH_RESONANCE_TANGENT_POWER_RESTRICT_MUL = prove
 (`!q (Es:E->bool) n (x:num->E->int) y.
        rh_resonance_tangent_restrict Es n
          (\a e. ring_mul (integer_mod_ring q) (x a e) (y a e)) =
        ring_mul (rh_resonance_tangent_sig_ring q Es n)
          (rh_resonance_tangent_restrict Es n x)
          (rh_resonance_tangent_restrict Es n y)`,
  ASM_SIMP_TAC[rh_resonance_tangent_restrict; rh_resonance_tangent_sig_ring; rh_probes_signal_ring;
    PRODUCT_RING; RESTRICTION_EXTENSION; RESTRICTION]);;

let RH_RESONANCE_TANGENT_POWER_RESTRICT_SUM = prove
 (`!q (Es:E->bool) n (t:I->bool) (x:I->num->E->int).
        FINITE t /\
        (!l a e. l IN t /\ a < n /\ e IN Es
                 ==> x l a e IN ring_carrier (integer_mod_ring q))
        ==> rh_resonance_tangent_restrict Es n
              (\a e. ring_sum (integer_mod_ring q) t (\l. x l a e)) =
            ring_sum (rh_resonance_tangent_sig_ring q Es n) t
              (\l. rh_resonance_tangent_restrict Es n (x l))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_tangent_sig_ring] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_PRODUCT_RING o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_resonance_tangent_sig_ring; RH_RESONANCE_TANGENT_POWER_RESTRICT_IN];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[rh_resonance_tangent_restrict; RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; rh_probes_signal_ring] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_PRODUCT_RING o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT; IN; RESTRICTION_IN_EXTENSIONAL; RESTRICTION];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION]);;

let RH_RESONANCE_TANGENT_POWER_RESTRICT_SCRAMBLE = prove
 (`!(Es:E->bool) n (pm:E->num->num) (x:num->E->int).
        (!e. e IN Es ==> pm e permutes {j | j < n})
        ==> rh_resonance_tangent_restrict Es n (rh_resonance_scramble pm x) =
            rh_resonance_tangent_sig_scramble Es n pm
              (rh_resonance_tangent_restrict Es n x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_resonance_tangent_restrict; rh_resonance_tangent_sig_scramble;
    rh_resonance_scramble; RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  X_GEN_TAC `e:E` THEN DISCH_TAC THEN
  SUBGOAL_THEN `inverse ((pm:E->num->num) e) a < n` ASSUME_TAC THENL
   [ASM_SMT_TAC[PERMUTES_IN_IMAGE; PERMUTES_INVERSE];
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM]]);;

let RH_RESONANCE_TANGENT_POWER_LIFT_COL = prove
 (`!q (Es:E->bool) (iota:(E->int)->A) n (pm:E->num->num) j.
        rh_resonance_tangent_lift iota n
          (rh_resonance_tangent_restrict Es n
             (\a. rh_resonance_perm_entry (integer_mod_ring q) pm a j)) =
        rh_resonance_tangent_col q Es iota n pm j`,
  ASM_SIMP_TAC[rh_resonance_tangent_lift; rh_resonance_tangent_restrict; rh_resonance_tangent_col;
    RESTRICTION_EXTENSION; RESTRICTION]);;

let RH_RESONANCE_TANGENT_POWER_ETA_LE = prove
 (`!q p. rh_resonance_params q p ==> rh_resonance_params_eta p <= &1`,
  REPEAT STRIP_TAC THEN RH_RESONANCE_PULSE_BOUND_TAC `q:num` `p:num#real` THEN
  ASM_SMT_TAC[REAL_INV_LE_1; REAL_POW_LE_1]);;

let RH_RESONANCE_TANGENT_POWER_CONTEXT_CELL = prove
 (`!q p (V:(real^2)view) n s (iota:(idx->int)->A) has U x.
        rh_resonance_tangent_context q p V n s iota has /\ rh_cell U /\
        (!a e. a < n /\ e IN rh_view_carrier V
               ==> x a e IN ring_carrier (integer_mod_ring q)) /\
        rh_resonance_held V U n x
        ==> rh_resonance_tangent_deep p has n
              (rh_resonance_tangent_lift iota n
                 (rh_resonance_tangent_restrict (rh_view_carrier V) n x))
              (rh_pl_fun (rh_cell_support U))`,
  REWRITE_TAC[rh_resonance_tangent_context] THEN MESON_TAC[]);;

let RH_RESONANCE_TANGENT_POWER_CONTEXT_READY = prove
 (`!q p (V:(real^2)view) n s (iota:(idx->int)->A) has i h x.
        rh_resonance_tangent_context q p V n s iota has /\
        rh_resonance_derived (integer_mod_ring q) p V n s i h x /\
        i <= rh_resonance_params_k p /\ h <= 4 * rh_resonance_params_k p
        ==> rh_resonance_tangent_ready q p iota has n i
              (rh_resonance_tangent_restrict (rh_view_carrier V) n x)`,
  REWRITE_TAC[rh_resonance_tangent_context] THEN MESON_TAC[]);;

let RH_RESONANCE_TANGENT_POWER_SETUP_HCTRL = prove
 (`!(r:R ring) p (V:(real^2)view) n s.
        rh_resonance_setup r p V n s
        ==> rh_view_holds_on (rh_view_center V) (rh_resonance_params_s p)
                             (rh_resonance_setup_ctrl s)`,
  REWRITE_TAC[rh_resonance_setup] THEN MESON_TAC[]);;

let RH_RESONANCE_TANGENT_POWER_PERM_WALL = prove
 (`!q p (V:(real^2)view) n s (r:A ring) iota has.
        rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_resonance_tangent_context q p V n s iota has
        ==> rh_resonance_tangent_perm_wall q p (rh_view_carrier V) iota has n
              (rh_resonance_setup_ctrl s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_tangent_perm_wall] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM RH_RESONANCE_TANGENT_POWER_LIFT_COL] THEN
  ABBREV_TAC `z = \a. rh_resonance_perm_entry (integer_mod_ring q)
                        (rh_resonance_setup_ctrl (s:(int)rh_resonance_setup)) a j` THEN
  SUBGOAL_THEN `rh_resonance_held V (rh_resonance_params_s p) n (z:num->idx->int)`
  ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[rh_resonance_held; rh_resonance_perm_entry] THEN
    X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`rh_view_center (V:(real^2)view)`; `rh_resonance_params_s p`;
                   `rh_resonance_setup_ctrl (s:(int)rh_resonance_setup)`;
                   `\pm:num->num. if j = inverse pm a
                                  then ring_1 (integer_mod_ring q)
                                  else ring_0 (integer_mod_ring q)`]
           RH_VIEW_HOLDS_ON_MAP) THEN
    ASM_SIMP_TAC[RH_RESONANCE_TANGENT_POWER_SETUP_HCTRL];
    ALL_TAC] THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_DEEP_MONO THEN
  EXISTS_TAC `rh_pl_fun (rh_cell_support (rh_resonance_params_s p))` THEN
  ASM_SMT_TAC[rh_resonance_tangent_ctrl; RH_RESONANCE_TANGENT_SPLIT_LIFT_IN;
    RH_RESONANCE_TANGENT_POWER_RESTRICT_IN; RH_RESONANCE_PARAMS_S_LOWER;
      RH_RESONANCE_TANGENT_POWER_CONTEXT_CELL; RH_RESONANCE_PARAMS_CELLS; rh_resonance_perm_entry;
        RING_0; RING_1]);;

let RH_RESONANCE_TANGENT_POWER_SETUP_WALLS = prove
 (`!(r:R ring) p (V:(real^2)view) n s b.
        rh_resonance_setup r p V n s /\ b IN rh_resonance_params_bin p
        ==> rh_cell (rh_resonance_setup_walls s b) /\
            rh_resonance_params_bin_wall p b (rh_resonance_setup_walls s b)`,
  REWRITE_TAC[rh_resonance_setup; rh_resonance_walls] THEN MESON_TAC[]);;

let RH_RESONANCE_TANGENT_POWER_LIFT_IN = prove
 (`!q (Es:E->bool) (r:A ring) iota has n x.
        rh_probes_depth q Es r iota has /\
        (!a e. a < n /\ e IN Es ==> x a e IN ring_carrier (integer_mod_ring q))
        ==> rh_resonance_tangent_lift iota n (rh_resonance_tangent_restrict Es n x)
            IN ring_carrier (rh_resonance_tangent_vec r n)`,
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_SPLIT_LIFT_IN; RH_RESONANCE_TANGENT_POWER_RESTRICT_IN]);;

let RH_RESONANCE_TANGENT_POWER_WALL_OFF = prove
 (`!q p (V:(real^2)view) n s (r:A ring) iota has U b x.
        rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_resonance_tangent_context q p V n s iota has /\
        b IN rh_resonance_params_bin p /\
        (!a e. a < n /\ e IN rh_view_carrier V
               ==> x a e IN ring_carrier (integer_mod_ring q)) /\
        rh_resonance_held V (rh_cell_sup U (rh_resonance_setup_walls s b)) n x
        ==> rh_resonance_tangent_high p has n
              (rh_resonance_tangent_lift iota n
                 (rh_resonance_tangent_restrict (rh_view_carrier V) n x))
              (rh_resonance_tangent_off p b)`,
  REPEAT STRIP_TAC THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_DEEP_HIGH THEN
  EXISTS_TAC `rh_pl_fun (rh_cell_support (rh_resonance_setup_walls
                 (s:(int)rh_resonance_setup) b))` THEN
  ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_POWER_LIFT_IN];
    ALL_TAC] THEN
  REWRITE_TAC[rh_resonance_tangent_off; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_POWER_CONTEXT_CELL; RH_RESONANCE_HELD_MONO; RH_CELL_LE_SUP;
    RH_RESONANCE_TANGENT_POWER_SETUP_WALLS; rh_resonance_params_bin_wall]);;

let RH_RESONANCE_TANGENT_POWER_SLOPE_TIGHT = prove
 (`!q p (V:(real^2)view) n s (r:A ring) iota has l i U x S.
        rh_resonance_params q p /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        rh_resonance_tangent_context q p V n s iota has /\
        rh_cell U /\
        (!a e. a < n /\ e IN rh_view_carrier V
               ==> x a e IN ring_carrier (integer_mod_ring q)) /\
        rh_resonance_tangent_ready q p iota has n i
          (rh_resonance_tangent_restrict (rh_view_carrier V) n x) /\
        rh_resonance_held V U n x /\
        (!P. rh_resonance_params_eta p <= P$1 /\
             rh_pl_fun (rh_cell_support U) P <= rh_resonance_params_b p pow 4
             ==> P IN S)
        ==> rh_resonance_tangent_tight p l has i n
              (rh_resonance_tangent_rep q r iota has p l i n
                 (rh_resonance_tangent_restrict (rh_view_carrier V) n x)) S`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n x IN
    ring_carrier (rh_resonance_tangent_sig_ring q (rh_view_carrier V) n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_RESONANCE_TANGENT_POWER_RESTRICT_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_TIGHT_ENLARGE THEN
  EXISTS_TAC `rh_resonance_tangent_zone p l i INTER S` THEN
  ASM_SIMP_TAC[INTER_SUBSET; RH_RESONANCE_TANGENT_REP_IN] THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_READY_TIGHTEN THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_POWER_CONTEXT_CELL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_DEEP_HIGH THEN
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_POWER_LIFT_IN; RH_RESONANCE_TANGENT_POWER_ETA_LE;
    RH_RESONANCE_TANGENT_ZONE_ONE; rh_resonance_tangent_ready]);;

let RH_RESONANCE_TANGENT_POWER_SLOPE_UP = prove
 (`!q p (V:(real^2)view) n s (r:A ring) iota has l i x.
        rh_resonance_params q p /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        rh_resonance_tangent_context q p V n s iota has /\
        (!a e. a < n /\ e IN rh_view_carrier V
               ==> x a e IN ring_carrier (integer_mod_ring q)) /\
        rh_resonance_tangent_ready q p iota has n i
          (rh_resonance_tangent_restrict (rh_view_carrier V) n x) /\
        rh_resonance_held V (rh_resonance_params_kup p) n x
        ==> rh_resonance_tangent_tight p l has i n
              (rh_resonance_tangent_rep q r iota has p l i n
                 (rh_resonance_tangent_restrict (rh_view_carrier V) n x))
              (rh_resonance_tangent_up p)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_RESONANCE_TANGENT_POWER_SLOPE_TIGHT THEN
  MAP_EVERY EXISTS_TAC [`s:(int)rh_resonance_setup`; `rh_resonance_params_kup p`] THEN
  ASM_REWRITE_TAC[RH_RESONANCE_PARAMS_CELLS; rh_resonance_tangent_up; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[REAL_LT_IMP_LE; RH_RESONANCE_PARAMS_KUP_SLOPE]);;

let RH_RESONANCE_TANGENT_POWER_SLOPE_DOWN = prove
 (`!q p (V:(real^2)view) n s (r:A ring) iota has l i U x.
        rh_resonance_params q p /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        rh_resonance_tangent_context q p V n s iota has /\
        (U = rh_resonance_params_kin p \/ U = rh_resonance_params_kdown p) /\
        (!a e. a < n /\ e IN rh_view_carrier V
               ==> x a e IN ring_carrier (integer_mod_ring q)) /\
        rh_resonance_tangent_ready q p iota has n i
          (rh_resonance_tangent_restrict (rh_view_carrier V) n x) /\
        rh_resonance_held V U n x
        ==> rh_resonance_tangent_tight p l has i n
              (rh_resonance_tangent_rep q r iota has p l i n
                 (rh_resonance_tangent_restrict (rh_view_carrier V) n x))
              (rh_resonance_tangent_down p)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC RH_RESONANCE_TANGENT_POWER_SLOPE_TIGHT THEN
  MAP_EVERY EXISTS_TAC [`s:(int)rh_resonance_setup`; `U:real^2->bool`] THEN
  ASM_REWRITE_TAC[rh_resonance_tangent_down; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_CELLS; RH_RESONANCE_PARAMS_KIN_SLOPE;
    RH_RESONANCE_PARAMS_KDOWN_SLOPE]);;

let RH_RESONANCE_TANGENT_POWER_UPPER = prove
 (`!q p (V:(real^2)view) n s (r:A ring) iota has l i x.
        rh_resonance_params q p /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        rh_resonance_tangent_context q p V n s iota has /\
        (!a e. a < n /\ e IN rh_view_carrier V
               ==> x a e IN ring_carrier (integer_mod_ring q)) /\
        rh_resonance_tangent_ready q p iota has n i
          (rh_resonance_tangent_restrict (rh_view_carrier V) n x) /\
        rh_resonance_held V (rh_resonance_params_kup p) n x
        ==> rh_resonance_tangent_tight p l has i n
              (rh_resonance_tangent_rep q r iota has p l i n
                 (rh_resonance_tangent_restrict (rh_view_carrier V) n x))
              {P:real^2 | &0 <= P$2}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n x IN
    ring_carrier (rh_resonance_tangent_sig_ring q (rh_view_carrier V) n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_RESONANCE_TANGENT_POWER_RESTRICT_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_TIGHT_ENLARGE THEN
  EXISTS_TAC `rh_resonance_tangent_zone p l i INTER rh_resonance_tangent_up p` THEN
  ASM_SIMP_TAC[RH_RESONANCE_TANGENT_REP_IN] THEN CONJ_TAC THENL
   [RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_TIGHT_INTER THEN
    ASM_SIMP_TAC[RH_RESONANCE_TANGENT_REP_IN] THEN ASM_SMT_TAC[RH_RESONANCE_TANGENT_READY_TIGHT;
      RH_RESONANCE_TANGENT_POWER_SLOPE_UP];
    REWRITE_TAC[SUBSET; IN_INTER; rh_resonance_tangent_up; IN_ELIM_THM;
                rh_resonance_slope] THEN
    X_GEN_TAC `P:real^2` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < (P:real^2)$1` ASSUME_TAC THENL
     [ASM_SMT_TAC[RH_RESONANCE_TANGENT_ZONE_POS; rh_resonance_tangent_ready];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (P:real^2)$2 / P$1` MP_TAC THENL
     [ASM_SMT_TAC[RH_RESONANCE_PARAMS_G_POS];
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LZERO]]]);;

let RH_RESONANCE_TANGENT_POWER_LOWER = prove
 (`!q p (V:(real^2)view) n s (r:A ring) iota has l i x.
        rh_resonance_params q p /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        rh_resonance_tangent_context q p V n s iota has /\
        (!a e. a < n /\ e IN rh_view_carrier V
               ==> x a e IN ring_carrier (integer_mod_ring q)) /\
        rh_resonance_tangent_ready q p iota has n i
          (rh_resonance_tangent_restrict (rh_view_carrier V) n x) /\
        rh_resonance_held V (rh_resonance_params_kdown p) n x
        ==> rh_resonance_tangent_tight p l has i n
              (rh_resonance_tangent_rep q r iota has p l i n
                 (rh_resonance_tangent_restrict (rh_view_carrier V) n x))
              {P:real^2 | P$2 < &0}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n x IN
    ring_carrier (rh_resonance_tangent_sig_ring q (rh_view_carrier V) n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_RESONANCE_TANGENT_POWER_RESTRICT_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_TIGHT_ENLARGE THEN
  EXISTS_TAC `rh_resonance_tangent_zone p l i INTER rh_resonance_tangent_down p` THEN
  ASM_SIMP_TAC[RH_RESONANCE_TANGENT_REP_IN] THEN CONJ_TAC THENL
   [RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_TIGHT_INTER THEN
    ASM_SIMP_TAC[RH_RESONANCE_TANGENT_REP_IN] THEN ASM_SMT_TAC[RH_RESONANCE_TANGENT_READY_TIGHT;
      RH_RESONANCE_TANGENT_POWER_SLOPE_DOWN];
    REWRITE_TAC[SUBSET; IN_INTER; rh_resonance_tangent_down; IN_ELIM_THM;
                rh_resonance_slope] THEN
    X_GEN_TAC `P:real^2` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < (P:real^2)$1` ASSUME_TAC THENL
     [ASM_SMT_TAC[RH_RESONANCE_TANGENT_ZONE_POS; rh_resonance_tangent_ready];
      ALL_TAC] THEN
    SUBGOAL_THEN `(P:real^2)$2 / P$1 < &0` MP_TAC THENL
     [ASM_SMT_TAC[RH_RESONANCE_PARAMS_G_POS];
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_MUL_LZERO]]]);;

let RH_RESONANCE_TANGENT_POWER_BRANCH_TYPED = prove
 (`!(r:R ring) p (V:(real^2)view) n g poly U X Y.
        rh_resonance_branch_valid r p V n g poly U X Y
        ==> (!i a e. i IN rh_resonance_params_bin p /\ a < n /\
                     e IN rh_view_carrier V
                     ==> rh_resonance_branch_x g i a e IN ring_carrier r) /\
            (!j a e. j IN rh_resonance_params_bin p /\ a < n /\
                     e IN rh_view_carrier V
                     ==> rh_resonance_branch_y g j a e IN ring_carrier r) /\
            (!i j l a e. i IN rh_resonance_params_bin p /\
                         j IN rh_resonance_params_bin p /\
                         l IN rh_resonance_params_bin p /\ a < n /\
                         e IN rh_view_carrier V
                         ==> rh_resonance_branch_w g i j l a e IN ring_carrier r)`,
  SIMP_TAC[rh_resonance_branch_valid; rh_resonance_branch_typed]);;

let RH_RESONANCE_TANGENT_POWER_BRANCH_X_SUM = prove
 (`!q p (V:(real^2)view) n g poly U X Y.
        rh_resonance_branch_valid (integer_mod_ring q) p V n g poly U X Y
        ==> rh_resonance_tangent_restrict (rh_view_carrier V) n X =
            ring_sum (rh_resonance_tangent_sig_ring q (rh_view_carrier V) n)
              (rh_resonance_params_bin p)
              (\b. rh_resonance_tangent_restrict (rh_view_carrier V) n
                     (rh_resonance_branch_x g b))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_POWER_BRANCH_TYPED) THEN
  TRANS_TAC EQ_TRANS `rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (\a e.
    ring_sum (integer_mod_ring q) (rh_resonance_params_bin p) (\b. rh_resonance_branch_x
    (g:(int)rh_resonance_branch) b a e))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_POWER_RESTRICT_CONGR; rh_resonance_branch_valid];
    MATCH_MP_TAC RH_RESONANCE_TANGENT_POWER_RESTRICT_SUM THEN
    ASM_SIMP_TAC[RH_RESONANCE_DERIVED_FINITE_BIN]]);;

let RH_RESONANCE_TANGENT_POWER_BRANCH_Y_SUM = prove
 (`!q p (V:(real^2)view) n g poly U X Y.
        rh_resonance_branch_valid (integer_mod_ring q) p V n g poly U X Y
        ==> rh_resonance_tangent_restrict (rh_view_carrier V) n Y =
            ring_sum (rh_resonance_tangent_sig_ring q (rh_view_carrier V) n)
              (rh_resonance_params_bin p)
              (\c. rh_resonance_tangent_restrict (rh_view_carrier V) n
                     (rh_resonance_branch_y g c))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_POWER_BRANCH_TYPED) THEN
  TRANS_TAC EQ_TRANS `rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (\a e.
    ring_sum (integer_mod_ring q) (rh_resonance_params_bin p) (\c. rh_resonance_branch_y
    (g:(int)rh_resonance_branch) c a e))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_POWER_RESTRICT_CONGR; rh_resonance_branch_valid];
    MATCH_MP_TAC RH_RESONANCE_TANGENT_POWER_RESTRICT_SUM THEN
    ASM_SIMP_TAC[RH_RESONANCE_DERIVED_FINITE_BIN]]);;

let RH_RESONANCE_TANGENT_POWER_BRANCH_W_SUM = prove
 (`!q p (V:(real^2)view) n g poly U X Y b c.
        rh_resonance_branch_valid (integer_mod_ring q) p V n g poly U X Y /\
        b IN rh_resonance_params_bin p /\ c IN rh_resonance_params_bin p
        ==> ring_sum (rh_resonance_tangent_sig_ring q (rh_view_carrier V) n)
              (rh_resonance_params_bin p)
              (\w. rh_resonance_tangent_restrict (rh_view_carrier V) n
                     (rh_resonance_branch_w g b c w)) =
            ring_mul (rh_resonance_tangent_sig_ring q (rh_view_carrier V) n)
              (rh_resonance_tangent_restrict (rh_view_carrier V) n
                 (rh_resonance_branch_x g b))
              (rh_resonance_tangent_restrict (rh_view_carrier V) n
                 (rh_resonance_branch_y g c))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_POWER_BRANCH_TYPED) THEN
  REWRITE_TAC[GSYM RH_RESONANCE_TANGENT_POWER_RESTRICT_MUL] THEN
  TRANS_TAC EQ_TRANS `rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (\a e.
    ring_sum (integer_mod_ring q) (rh_resonance_params_bin p) (\w. rh_resonance_branch_w
    (g:(int)rh_resonance_branch) b c w a e))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RH_RESONANCE_TANGENT_POWER_RESTRICT_SUM THEN
    ASM_SIMP_TAC[RH_RESONANCE_DERIVED_FINITE_BIN];
    ASM_SMT_TAC[RH_RESONANCE_TANGENT_POWER_RESTRICT_CONGR; rh_resonance_branch_valid]]);;

let RH_RESONANCE_TANGENT_POWER_BRANCH_OUT_SUM = prove
 (`!q p (V:(real^2)view) n g poly U X Y d.
        rh_resonance_branch_valid (integer_mod_ring q) p V n g poly U X Y
        ==> rh_resonance_tangent_restrict (rh_view_carrier V) n
              (rh_resonance_branch_out (integer_mod_ring q) p g d) =
            ring_sum (rh_resonance_tangent_sig_ring q (rh_view_carrier V) n)
              (rh_resonance_params_bin p)
              (\b. ring_sum (rh_resonance_tangent_sig_ring q (rh_view_carrier V) n)
                     (rh_resonance_params_bin p)
                     (\c. ring_sum
                            (rh_resonance_tangent_sig_ring q (rh_view_carrier V) n)
                            (rh_resonance_retained p d b c)
                            (\w. rh_resonance_tangent_restrict (rh_view_carrier V) n
                                   (rh_resonance_branch_w g b c w))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_POWER_BRANCH_TYPED) THEN
  REWRITE_TAC[rh_resonance_branch_out] THEN
  MP_TAC(ISPECL [`q:num`; `rh_view_carrier (V:(real^2)view)`; `n:num`;
                 `rh_resonance_params_bin p`;
                 `\b a e. ring_sum (integer_mod_ring q) (rh_resonance_params_bin p)
                            (\c. ring_sum (integer_mod_ring q)
                                   (rh_resonance_retained p d b c)
                                   (\w. rh_resonance_branch_w
                                          (g:(int)rh_resonance_branch) b c w a e))`]
         RH_RESONANCE_TANGENT_POWER_RESTRICT_SUM) THEN
  REWRITE_TAC[RH_RESONANCE_DERIVED_FINITE_BIN; RING_SUM] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:rh_fan_bin` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`q:num`; `rh_view_carrier (V:(real^2)view)`; `n:num`;
                 `rh_resonance_params_bin p`;
                 `\c a e. ring_sum (integer_mod_ring q)
                            (rh_resonance_retained p d b c)
                            (\w. rh_resonance_branch_w
                                   (g:(int)rh_resonance_branch) b c w a e)`]
         RH_RESONANCE_TANGENT_POWER_RESTRICT_SUM) THEN
  REWRITE_TAC[RH_RESONANCE_DERIVED_FINITE_BIN; RING_SUM] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:rh_fan_bin` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC RH_RESONANCE_TANGENT_POWER_RESTRICT_SUM THEN
  ASM_SMT_TAC[RH_RESONANCE_RETAINED_FINITE]);;

let RH_RESONANCE_TANGENT_POWER_BRANCH_PAIR = prove
 (`!q p (V:(real^2)view) n s (r:A ring) iota has l i h U g x y b c.
        rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        rh_resonance_tangent_context q p V n s iota has /\
        i + 1 <= rh_resonance_params_k p /\ h + 1 <= 4 * rh_resonance_params_k p /\
        (U = rh_resonance_params_kin p \/ U = rh_resonance_params_kdown p) /\
        rh_resonance_branch_valid (integer_mod_ring q) p V n g
          (rh_resonance_setup_walls s) U x y /\
        rh_resonance_derived (integer_mod_ring q) p V n s 1 h x /\
        rh_resonance_derived (integer_mod_ring q) p V n s i h y /\
        b IN rh_resonance_params_bin p /\ c IN rh_resonance_params_bin p
        ==> rh_resonance_tangent_cong r p l has (i + 1) n
              (ring_sum (rh_resonance_tangent_vec r n)
                 (rh_resonance_retained p (i + 1) b c)
                 (\w. rh_resonance_tangent_rep q r iota has p l (i + 1) n
                        (rh_resonance_tangent_restrict (rh_view_carrier V) n
                           (rh_resonance_branch_w g b c w))))
              (ring_mul (rh_resonance_tangent_vec r n)
                 (rh_resonance_tangent_rep q r iota has p l 1 n
                    (rh_resonance_tangent_restrict (rh_view_carrier V) n
                       (rh_resonance_branch_x g b)))
                 (rh_resonance_tangent_rep q r iota has p l i n
                    (rh_resonance_tangent_restrict (rh_view_carrier V) n
                       (rh_resonance_branch_y g c))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_POWER_BRANCH_TYPED) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_resonance_branch_valid]) THEN
  SUBGOAL_THEN
   `rh_resonance_derived (integer_mod_ring q) p V n s 1 h
      (rh_resonance_branch_x (g:(int)rh_resonance_branch) b) /\
    rh_resonance_derived (integer_mod_ring q) p V n s i h
      (rh_resonance_branch_y (g:(int)rh_resonance_branch) c) /\
    (!w. w IN rh_resonance_params_bin p /\
         rh_resonance_params_bin_retain p b c w (i + 1)
         ==> rh_resonance_derived (integer_mod_ring q) p V n s (i + 1) (h + 1)
               (rh_resonance_branch_w (g:(int)rh_resonance_branch) b c w)) /\
    1 <= rh_resonance_params_k p /\ i <= rh_resonance_params_k p /\
    h <= 4 * rh_resonance_params_k p`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_BRANCH_VALID_DERIVED_X; RH_RESONANCE_BRANCH_VALID_DERIVED_Y;
                RH_RESONANCE_BRANCH_VALID_DERIVED_W; RH_RESONANCE_PARAMS_KCOM_LE_KIN;
                  RH_RESONANCE_PARAMS_KCOM_LE_KDOWN];
    ALL_TAC] THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_MULTIPLY THEN
  MAP_EVERY EXISTS_TAC [`b:rh_fan_bin`; `c:rh_fan_bin`] THEN
  ASM_SIMP_TAC[RH_RESONANCE_RETAINED_FINITE; RH_RESONANCE_MEM_RETAINED;
               RH_RESONANCE_TANGENT_POWER_RESTRICT_IN;
               RH_RESONANCE_TANGENT_POWER_BRANCH_W_SUM;
               RH_RESONANCE_TANGENT_POWER_CONTEXT_READY] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_POWER_WALL_OFF];
    ASM_SMT_TAC[RH_RESONANCE_TANGENT_POWER_WALL_OFF];
    ASM_SMT_TAC[RH_RESONANCE_TANGENT_POWER_SLOPE_DOWN; RH_RESONANCE_TANGENT_POWER_CONTEXT_READY;
      RH_RESONANCE_HELD_MONO; RH_CELL_LE_SUP];
    ASM_SMT_TAC[RH_RESONANCE_TANGENT_POWER_SLOPE_UP; RH_RESONANCE_TANGENT_POWER_CONTEXT_READY;
      RH_RESONANCE_HELD_MONO; RH_CELL_LE_SUP];
    ASM_SMT_TAC[RH_RESONANCE_TANGENT_POWER_CONTEXT_READY];
    ASM_SMT_TAC[RH_RESONANCE_TANGENT_POWER_WALL_OFF]]);;

let RH_RESONANCE_TANGENT_POWER_BRANCH_SIG = prove
 (`!q p (V:(real^2)view) n s (r:A ring) iota has l i h U g x y.
        rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        rh_resonance_tangent_context q p V n s iota has /\
        i + 1 <= rh_resonance_params_k p /\ h + 1 <= 4 * rh_resonance_params_k p /\
        (U = rh_resonance_params_kin p \/ U = rh_resonance_params_kdown p) /\
        rh_resonance_branch_valid (integer_mod_ring q) p V n g
          (rh_resonance_setup_walls s) U x y /\
        rh_resonance_derived (integer_mod_ring q) p V n s 1 h x /\
        rh_resonance_derived (integer_mod_ring q) p V n s i h y
        ==> (rh_resonance_tangent_restrict (rh_view_carrier V) n x) IN ring_carrier (rh_resonance_tangent_sig_ring q (rh_view_carrier V) n) /\
            (rh_resonance_tangent_restrict (rh_view_carrier V) n y) IN ring_carrier (rh_resonance_tangent_sig_ring q (rh_view_carrier V) n) /\
            (rh_resonance_tangent_restrict (rh_view_carrier V) n (rh_resonance_branch_out (integer_mod_ring q) p g (i + 1))) IN ring_carrier (rh_resonance_tangent_sig_ring q (rh_view_carrier V) n) /\
            (!b. b IN rh_resonance_params_bin p
                 ==> (rh_resonance_tangent_restrict (rh_view_carrier V) n (rh_resonance_branch_x g b)) IN ring_carrier (rh_resonance_tangent_sig_ring q (rh_view_carrier V) n)) /\
            (!c. c IN rh_resonance_params_bin p
                 ==> (rh_resonance_tangent_restrict (rh_view_carrier V) n (rh_resonance_branch_y g c)) IN ring_carrier (rh_resonance_tangent_sig_ring q (rh_view_carrier V) n)) /\
            (!b c w. b IN rh_resonance_params_bin p /\
                     c IN rh_resonance_params_bin p /\
                     w IN rh_resonance_params_bin p
                     ==> (rh_resonance_tangent_restrict (rh_view_carrier V) n (rh_resonance_branch_w g b c w)) IN ring_carrier (rh_resonance_tangent_sig_ring q (rh_view_carrier V) n))`,
  ASM_SIMP_TAC[RH_RESONANCE_TANGENT_POWER_BRANCH_TYPED; RH_RESONANCE_TANGENT_POWER_RESTRICT_IN;
    rh_resonance_branch_out; RING_SUM; RH_RESONANCE_DERIVED_TYPED]);;

let RH_RESONANCE_TANGENT_POWER_BRANCH_READY = prove
 (`!q p (V:(real^2)view) n s (r:A ring) iota has l i h U g x y.
        rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        rh_resonance_tangent_context q p V n s iota has /\
        i + 1 <= rh_resonance_params_k p /\ h + 1 <= 4 * rh_resonance_params_k p /\
        (U = rh_resonance_params_kin p \/ U = rh_resonance_params_kdown p) /\
        rh_resonance_branch_valid (integer_mod_ring q) p V n g
          (rh_resonance_setup_walls s) U x y /\
        rh_resonance_derived (integer_mod_ring q) p V n s 1 h x /\
        rh_resonance_derived (integer_mod_ring q) p V n s i h y
        ==> rh_resonance_tangent_ready q p iota has n 1 (rh_resonance_tangent_restrict (rh_view_carrier V) n x) /\
            rh_resonance_tangent_ready q p iota has n i (rh_resonance_tangent_restrict (rh_view_carrier V) n y) /\
            rh_resonance_tangent_ready q p iota has n (i + 1) (rh_resonance_tangent_restrict (rh_view_carrier V) n (rh_resonance_branch_out (integer_mod_ring q) p g (i + 1))) /\
            (!b. b IN rh_resonance_params_bin p
                 ==> rh_resonance_tangent_ready q p iota has n 1 (rh_resonance_tangent_restrict (rh_view_carrier V) n (rh_resonance_branch_x g b))) /\
            (!c. c IN rh_resonance_params_bin p
                 ==> rh_resonance_tangent_ready q p iota has n i (rh_resonance_tangent_restrict (rh_view_carrier V) n (rh_resonance_branch_y g c))) /\
            (!b c w. b IN rh_resonance_params_bin p /\
                     c IN rh_resonance_params_bin p /\
                     w IN rh_resonance_retained p (i + 1) b c
                     ==> rh_resonance_tangent_ready q p iota has n (i + 1) (rh_resonance_tangent_restrict (rh_view_carrier V) n (rh_resonance_branch_w g b c w)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `rh_resonance_params_kcom p SUBSET U` ASSUME_TAC THENL
   [FIRST_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[RH_RESONANCE_PARAMS_KCOM_LE_KIN; RH_RESONANCE_PARAMS_KCOM_LE_KDOWN];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_POWER_BRANCH_TYPED) THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_RESONANCE_TANGENT_POWER_CONTEXT_READY THEN
  EXISTS_TAC `s:(int)rh_resonance_setup` THENL
   [EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    EXISTS_TAC `h + 1` THEN ASM_SMT_TAC[RH_RESONANCE_BRANCH_VALID_DERIVED_OUT];
    EXISTS_TAC `h:num` THEN ASM_SMT_TAC[RH_RESONANCE_BRANCH_VALID_DERIVED_X];
    EXISTS_TAC `h:num` THEN ASM_SMT_TAC[RH_RESONANCE_BRANCH_VALID_DERIVED_Y];
    EXISTS_TAC `h + 1` THEN ASM_SMT_TAC[RH_RESONANCE_BRANCH_VALID_DERIVED_W;
      RH_RESONANCE_MEM_RETAINED]]);;

let RH_RESONANCE_TANGENT_POWER_RING_SUM_MUL = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) f g.
        FINITE s /\ FINITE t /\
        (!a. a IN s ==> f a IN ring_carrier r) /\
        (!b. b IN t ==> g b IN ring_carrier r)
        ==> ring_mul r (ring_sum r s f) (ring_sum r t g) =
            ring_sum r s (\a. ring_sum r t (\b. ring_mul r (f a) (g b)))`,
  MATCH_ACCEPT_TAC RING_SUM_MUL_SUMS);;

let RH_RESONANCE_TANGENT_POWER_BRANCH = prove
 (`!q p (V:(real^2)view) n s (r:A ring) iota has l i h U g x y.
        rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        rh_resonance_tangent_context q p V n s iota has /\
        i + 1 <= rh_resonance_params_k p /\ h + 1 <= 4 * rh_resonance_params_k p /\
        (U = rh_resonance_params_kin p \/ U = rh_resonance_params_kdown p) /\
        rh_resonance_branch_valid (integer_mod_ring q) p V n g
          (rh_resonance_setup_walls s) U x y /\
        rh_resonance_derived (integer_mod_ring q) p V n s 1 h x /\
        rh_resonance_derived (integer_mod_ring q) p V n s i h y
        ==> rh_resonance_tangent_cong r p l has (i + 1) n
              (rh_resonance_tangent_rep q r iota has p l (i + 1) n (rh_resonance_tangent_restrict (rh_view_carrier V) n (rh_resonance_branch_out (integer_mod_ring q) p g (i + 1))))
              (ring_mul (rh_resonance_tangent_vec r n)
                 (rh_resonance_tangent_rep q r iota has p l 1 n (rh_resonance_tangent_restrict (rh_view_carrier V) n x))
                 (rh_resonance_tangent_rep q r iota has p l i n (rh_resonance_tangent_restrict (rh_view_carrier V) n y)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_POWER_BRANCH_SIG) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_POWER_BRANCH_READY) THEN
  SUBGOAL_THEN
   `!d z. z IN ring_carrier (rh_resonance_tangent_sig_ring q (rh_view_carrier (V:(real^2)view)) n)
          ==> rh_resonance_tangent_rep q (r:A ring) iota has p l d n z IN
              ring_carrier (rh_resonance_tangent_vec r n)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_TANGENT_REP_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d z. z IN ring_carrier (rh_resonance_tangent_sig_ring q (rh_view_carrier (V:(real^2)view)) n) /\
          rh_resonance_tangent_ready q p iota has n d z
          ==> rh_resonance_tangent_models (r:A ring) iota has p l d n z
                (rh_resonance_tangent_rep q r iota has p l d n z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_RESONANCE_TANGENT_READY_MODELS]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`q:num`; `rh_view_carrier (V:(real^2)view)`; `r:A ring`; `iota:(idx->int)->A`] RH_RESONANCE_TANGENT_CONG_TRANS) THEN
  EXISTS_TAC `ring_sum (rh_resonance_tangent_vec (r:A ring) n) (rh_resonance_params_bin p)
                (\b. ring_sum (rh_resonance_tangent_vec r n) (rh_resonance_params_bin p)
                       (\c. ring_sum (rh_resonance_tangent_vec r n)
                              (rh_resonance_retained p (i + 1) b c)
                              (\w. (rh_resonance_tangent_rep q r iota has p l (i + 1) n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (rh_resonance_branch_w (g:(int)rh_resonance_branch) b c w))))))` THEN
  ASM_SIMP_TAC[RING_SUM; RING_MUL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RH_RESONANCE_TANGENT_READY_CONG THEN
    EXISTS_TAC `rh_view_carrier (V:(real^2)view)` THEN
    ASM_SIMP_TAC[RING_SUM; RH_RESONANCE_TANGENT_POWER_BRANCH_OUT_SUM] THEN
    MATCH_MP_TAC RH_RESONANCE_TANGENT_MODELS_SUM THEN
    ASM_SIMP_TAC[RING_SUM; RH_RESONANCE_DERIVED_FINITE_BIN] THEN
    X_GEN_TAC `b:rh_fan_bin` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_RESONANCE_TANGENT_MODELS_SUM THEN
    ASM_SIMP_TAC[RING_SUM; RH_RESONANCE_DERIVED_FINITE_BIN] THEN
    X_GEN_TAC `c:rh_fan_bin` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_RESONANCE_TANGENT_MODELS_SUM THEN
    ASM_SMT_TAC[RH_RESONANCE_RETAINED_FINITE];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`q:num`; `rh_view_carrier (V:(real^2)view)`; `r:A ring`; `iota:(idx->int)->A`] RH_RESONANCE_TANGENT_CONG_TRANS) THEN
  EXISTS_TAC `ring_sum (rh_resonance_tangent_vec (r:A ring) n) (rh_resonance_params_bin p)
                (\b. ring_sum (rh_resonance_tangent_vec r n) (rh_resonance_params_bin p)
                       (\c. ring_mul (rh_resonance_tangent_vec r n)
                              (rh_resonance_tangent_rep q r iota has p l 1 n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (rh_resonance_branch_x (g:(int)rh_resonance_branch) b)))
                              (rh_resonance_tangent_rep q r iota has p l i n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (rh_resonance_branch_y (g:(int)rh_resonance_branch) c)))))` THEN
  ASM_SIMP_TAC[RING_SUM; RING_MUL] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_CONG_SUM; RING_SUM; RING_MUL; RH_RESONANCE_DERIVED_FINITE_BIN;
                RH_RESONANCE_TANGENT_POWER_BRANCH_PAIR]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sum (rh_resonance_tangent_vec (r:A ring) n) (rh_resonance_params_bin p)
                (\b. ring_sum (rh_resonance_tangent_vec r n) (rh_resonance_params_bin p)
                       (\c. ring_mul (rh_resonance_tangent_vec r n)
                              (rh_resonance_tangent_rep q r iota has p l 1 n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (rh_resonance_branch_x (g:(int)rh_resonance_branch) b)))
                              (rh_resonance_tangent_rep q r iota has p l i n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (rh_resonance_branch_y (g:(int)rh_resonance_branch) c))))) = ring_mul (rh_resonance_tangent_vec (r:A ring) n)
                (ring_sum (rh_resonance_tangent_vec r n) (rh_resonance_params_bin p)
                   (\b. (rh_resonance_tangent_rep q r iota has p l 1 n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (rh_resonance_branch_x (g:(int)rh_resonance_branch) b)))))
                (ring_sum (rh_resonance_tangent_vec r n) (rh_resonance_params_bin p)
                   (\c. (rh_resonance_tangent_rep q r iota has p l i n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (rh_resonance_branch_y (g:(int)rh_resonance_branch) c)))))` SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_POWER_RING_SUM_MUL; RH_RESONANCE_DERIVED_FINITE_BIN];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_CONG_SYMM; RING_SUM; RH_RESONANCE_TANGENT_CONG_MUL;
    RH_RESONANCE_TANGENT_READY_CONG; RH_RESONANCE_TANGENT_POWER_BRANCH_X_SUM;
    RH_RESONANCE_TANGENT_MODELS_SUM; RH_RESONANCE_DERIVED_FINITE_BIN;
    RH_RESONANCE_TANGENT_POWER_BRANCH_Y_SUM]);;

let RH_RESONANCE_TANGENT_POWER_FORK_DERIVED = prove
 (`!q p (V:(real^2)view) n s u a i v
    (f:(int)rh_resonance_branch#(int)rh_resonance_branch).
        rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_resonance_run (integer_mod_ring q) p V n s u a i v /\
        rh_resonance_fork_valid (integer_mod_ring q) p V n f s a v
        ==> 1 <= i /\
            rh_resonance_derived (integer_mod_ring q) p V n s 1 (3 * i + 1)
              (rh_resonance_setup_y s) /\
            rh_resonance_derived (integer_mod_ring q) p V n s i (3 * i + 1)
              (rh_resonance_scramble (\e. inverse (rh_resonance_setup_ctrl s e)) v) /\
            rh_resonance_derived (integer_mod_ring q) p V n s 1 (3 * i + 1) a /\
            rh_resonance_derived (integer_mod_ring q) p V n s i (3 * i) v /\
            rh_resonance_derived (integer_mod_ring q) p V n s i (3 * i + 1) v /\
            rh_resonance_derived (integer_mod_ring q) p V n s 1 1 u /\
            rh_resonance_derived (integer_mod_ring q) p V n s 1 1
              (rh_resonance_setup_b s) /\
            rh_resonance_derived (integer_mod_ring q) p V n s (i + 1) (3 * i + 2)
              (rh_resonance_branch_out (integer_mod_ring q) p (FST f) (i + 1)) /\
            rh_resonance_derived (integer_mod_ring q) p V n s (i + 1) (3 * i + 3)
              (rh_resonance_scramble (rh_resonance_setup_ctrl s)
                 (rh_resonance_branch_out (integer_mod_ring q) p (FST f) (i + 1))) /\
            rh_resonance_derived (integer_mod_ring q) p V n s (i + 1) (3 * i + 2)
              (rh_resonance_branch_out (integer_mod_ring q) p (SND f) (i + 1)) /\
            rh_resonance_derived (integer_mod_ring q) p V n s (i + 1) (3 * (i + 1))
              (rh_resonance_fork_raw (integer_mod_ring q) p f
                 (rh_resonance_setup_ctrl s) (i + 1)) /\
            rh_resonance_gap (integer_mod_ring q) p V n (rh_resonance_setup_b s) u a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_resonance_derived (integer_mod_ring q) p V n s i (3 * i) (v:num->idx->int)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_RUN_DERIVED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_resonance_derived (integer_mod_ring q) p V n s 1 1 (a:num->idx->int)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_RUN_DERIVED_A]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN rh_view_carrier (V:(real^2)view)
        ==> rh_resonance_setup_ctrl (s:(int)rh_resonance_setup) e permutes
            {j | j < n}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_resonance_setup];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_resonance_derived (integer_mod_ring q) p V n s i (3 * i + 1)
      (rh_resonance_scramble (\e. inverse (rh_resonance_setup_ctrl s e))
                             (v:num->idx->int))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_DERIVED_PERM_LEMMA; PERMUTES_INVERSE;
                RH_RESONANCE_SETUP_HCTRL_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_resonance_derived (integer_mod_ring q) p V n s 1 (3 * i + 1)
      (rh_resonance_setup_y (s:(int)rh_resonance_setup))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_RESONANCE_DERIVED_MONO_LEMMA THEN EXISTS_TAC `0` THEN
    REWRITE_TAC[RH_RESONANCE_DERIVED_INPUT_LEMMA; LE_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_resonance_derived (integer_mod_ring q) p V n s 1 (3 * i + 1)
      (a:num->idx->int) /\
    rh_resonance_derived (integer_mod_ring q) p V n s i (3 * i + 1)
      (v:num->idx->int)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_DERIVED_MONO_LEMMA];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_resonance_fork_valid]) THEN
  SUBGOAL_THEN
   `rh_resonance_derived (integer_mod_ring q) p V n s (i + 1) (3 * i + 2)
      (rh_resonance_branch_out (integer_mod_ring q) p
         (FST (f:(int)rh_resonance_branch#(int)rh_resonance_branch)) (i + 1))`
  ASSUME_TAC THENL
   [SUBST1_TAC(ARITH_RULE `3 * i + 2 = (3 * i + 1) + 1`) THEN
    ASM_SIMP_TAC[RH_RESONANCE_BRANCH_VALID_DERIVED_OUT; RH_RESONANCE_PARAMS_KCOM_LE_KIN];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_DERIVED_POS];
    ASM_SIMP_TAC[RH_RESONANCE_RUN_DERIVED_U];
    MATCH_MP_TAC RH_RESONANCE_SETUP_DERIVED_B THEN ASM_REWRITE_TAC[];
    SUBST1_TAC(ARITH_RULE `3 * i + 3 = (3 * i + 2) + 1`) THEN
    ASM_SMT_TAC[RH_RESONANCE_DERIVED_PERM_LEMMA; RH_RESONANCE_TANGENT_POWER_SETUP_HCTRL];
    SUBST1_TAC(ARITH_RULE `3 * i + 2 = (3 * i + 1) + 1`) THEN
    ASM_SIMP_TAC[RH_RESONANCE_BRANCH_VALID_DERIVED_OUT; RH_RESONANCE_PARAMS_KCOM_LE_KDOWN];
    ASM_SIMP_TAC[RH_RESONANCE_RUN_DERIVED_RAW];
    ASM_SIMP_TAC[RH_RESONANCE_RUN_INITIAL]]);;

let RH_RESONANCE_TANGENT_POWER_DERIVED_REP = prove
 (`!q p (V:(real^2)view) n s (r:A ring) iota has l d h x.
        rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        rh_resonance_tangent_context q p V n s iota has /\
        rh_resonance_derived (integer_mod_ring q) p V n s d h x /\
        d <= rh_resonance_params_k p /\ h <= 4 * rh_resonance_params_k p
        ==> rh_resonance_tangent_restrict (rh_view_carrier V) n x IN
            ring_carrier (rh_resonance_tangent_sig_ring q (rh_view_carrier V) n) /\
            rh_resonance_tangent_ready q p iota has n d
              (rh_resonance_tangent_restrict (rh_view_carrier V) n x) /\
            rh_resonance_tangent_rep q r iota has p l d n
              (rh_resonance_tangent_restrict (rh_view_carrier V) n x) IN
            ring_carrier (rh_resonance_tangent_vec r n) /\
            rh_resonance_tangent_models r iota has p l d n
              (rh_resonance_tangent_restrict (rh_view_carrier V) n x)
              (rh_resonance_tangent_rep q r iota has p l d n
                 (rh_resonance_tangent_restrict (rh_view_carrier V) n x)) /\
            rh_resonance_tangent_tight p l has d n
              (rh_resonance_tangent_rep q r iota has p l d n
                 (rh_resonance_tangent_restrict (rh_view_carrier V) n x))
              (rh_resonance_tangent_zone p l d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n x IN
    ring_carrier (rh_resonance_tangent_sig_ring q (rh_view_carrier V) n) /\
    rh_resonance_tangent_ready q p (iota:(idx->int)->A)
      (has:A->(real^2->real)->bool) n d
      (rh_resonance_tangent_restrict (rh_view_carrier V) n x)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_RESONANCE_TANGENT_POWER_RESTRICT_IN;
                  RH_RESONANCE_DERIVED_TYPED;
                  RH_RESONANCE_TANGENT_POWER_CONTEXT_READY];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_RESONANCE_TANGENT_REP_IN; RH_RESONANCE_TANGENT_READY_MODELS;
               RH_RESONANCE_TANGENT_READY_TIGHT]);;

let RH_RESONANCE_TANGENT_POWER_ACT_FACTS = prove
 (`!q p (V:(real^2)view) n s (r:A ring) iota has.
        rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_resonance_tangent_context q p V n s iota has
        ==> (!e. e IN rh_view_carrier V
                 ==> rh_resonance_setup_ctrl s e permutes {j | j < n}) /\
            (!e. e IN rh_view_carrier V
                 ==> inverse (rh_resonance_setup_ctrl s e) permutes {j | j < n}) /\
            rh_resonance_tangent_perm_wall q p (rh_view_carrier V) iota has n
              (rh_resonance_setup_ctrl s) /\
            rh_resonance_tangent_perm_wall q p (rh_view_carrier V) iota has n
              (\e. inverse (rh_resonance_setup_ctrl s e)) /\
            ring_homomorphism
              (rh_resonance_tangent_vec r n, rh_resonance_tangent_vec r n)
              (rh_resonance_tangent_act q (rh_view_carrier V) r iota n
                 (rh_resonance_setup_ctrl s)) /\
            (!z. z IN ring_carrier (rh_resonance_tangent_vec r n)
                 ==> rh_resonance_tangent_act q (rh_view_carrier V) r iota n
                       (rh_resonance_setup_ctrl s) z IN
                     ring_carrier (rh_resonance_tangent_vec r n) /\
                     rh_resonance_tangent_act q (rh_view_carrier V) r iota n
                       (\e. inverse (rh_resonance_setup_ctrl s e)) z IN
                     ring_carrier (rh_resonance_tangent_vec r n) /\
                     rh_resonance_tangent_act q (rh_view_carrier V) r iota n
                       (rh_resonance_setup_ctrl s)
                       (rh_resonance_tangent_act q (rh_view_carrier V) r iota n
                          (\e. inverse (rh_resonance_setup_ctrl s e)) z) = z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!e. e IN rh_view_carrier (V:(real^2)view)
        ==> rh_resonance_setup_ctrl (s:(int)rh_resonance_setup) e permutes
            {j | j < n}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_resonance_setup];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `rh_view_carrier (V:(real^2)view)`; `r:A ring`;
                 `iota:(idx->int)->A`; `has:A->(real^2->real)->bool`; `n:num`;
                 `rh_resonance_setup_ctrl (s:(int)rh_resonance_setup)`]
         RH_RESONANCE_TANGENT_ACT_INV) THEN
  ASM_SIMP_TAC[ring_isomorphisms; RH_RESONANCE_TANGENT_POWER_PERM_WALL; PERMUTES_INVERSE;
    RH_RESONANCE_TANGENT_PERM_WALL_INV; ETA_AX; RING_HOMOMORPHISM_IN_CARRIER]);;

(* Add the facts of _FORK_DERIVED and _ACT_FACTS (variables as in the fork lemmas). *)

let RH_RESONANCE_TANGENT_POWER_FORK_FACTS_TAC =
  MP_TAC(ISPECL [`q:num`; `p:num#real`; `V:(real^2)view`; `n:num`;
                 `s:(int)rh_resonance_setup`; `u:num->idx->int`; `a:num->idx->int`;
                 `i:num`; `v:num->idx->int`;
                 `f:(int)rh_resonance_branch#(int)rh_resonance_branch`]
         RH_RESONANCE_TANGENT_POWER_FORK_DERIVED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `p:num#real`; `V:(real^2)view`; `n:num`;
                 `s:(int)rh_resonance_setup`; `r:A ring`; `iota:(idx->int)->A`;
                 `has:A->(real^2->real)->bool`] RH_RESONANCE_TANGENT_POWER_ACT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

(* Add the facts of _DERIVED_REP for each (d,h,x): x derived at stage d, height h. *)

let RH_RESONANCE_TANGENT_POWER_REPS_TAC =
  MAP_EVERY (fun (d,h,x) ->
    MP_TAC(ISPECL [`q:num`; `p:num#real`; `V:(real^2)view`; `n:num`;
                   `s:(int)rh_resonance_setup`; `r:A ring`; `iota:(idx->int)->A`;
                   `has:A->(real^2->real)->bool`; `l:real#real#real`; d; h; x]
           RH_RESONANCE_TANGENT_POWER_DERIVED_REP) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC]);;

let RH_RESONANCE_TANGENT_POWER_FORK_FIRST = prove
 (`!q p (V:(real^2)view) n s (r:A ring) iota has l u a i v f.
        rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        rh_resonance_tangent_context q p V n s iota has /\
        rh_resonance_run (integer_mod_ring q) p V n s u a i v /\
        rh_resonance_fork_valid (integer_mod_ring q) p V n f s a v /\
        i + 1 <= rh_resonance_params_k p
        ==> rh_resonance_tangent_cong (r:A ring) p (l:real#real#real) (has:A->(real^2->real)->bool) (i + 1) n (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) (i + 1) n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (rh_resonance_scramble (rh_resonance_setup_ctrl (s:(int)rh_resonance_setup)) (rh_resonance_branch_out (integer_mod_ring q) p (FST (f:(int)rh_resonance_branch#(int)rh_resonance_branch)) (i + 1))))) (ring_mul (rh_resonance_tangent_vec (r:A ring) n) (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) 1 n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (rh_resonance_setup_b (s:(int)rh_resonance_setup)))) (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) i n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (v:num->idx->int))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  RH_RESONANCE_TANGENT_POWER_FORK_FACTS_TAC THEN
  RH_RESONANCE_TANGENT_POWER_REPS_TAC
   [`(i:num) + 1`,`3 * (i:num) + 2`,
    `rh_resonance_branch_out (integer_mod_ring q) p (FST
       (f:(int)rh_resonance_branch#(int)rh_resonance_branch)) (i + 1)`;
    `(i:num) + 1`,`3 * (i:num) + 3`,
    `rh_resonance_scramble (rh_resonance_setup_ctrl (s:(int)rh_resonance_setup))
       (rh_resonance_branch_out (integer_mod_ring q) p (FST
       (f:(int)rh_resonance_branch#(int)rh_resonance_branch)) (i + 1))`;
    `1`,`3 * (i:num) + 1`,`rh_resonance_setup_y (s:(int)rh_resonance_setup)`;
    `1`,`1`,`rh_resonance_setup_b (s:(int)rh_resonance_setup)`;
    `i:num`,`3 * (i:num)`,`v:num->idx->int`;
    `i:num`,`3 * (i:num) + 1`,
    `rh_resonance_scramble (\e. inverse (rh_resonance_setup_ctrl (s:(int)rh_resonance_setup) e))
       (v:num->idx->int)`] THEN
  SUBGOAL_THEN `(rh_resonance_tangent_sig_scramble (rh_view_carrier (V:(real^2)view)) n (rh_resonance_setup_ctrl (s:(int)rh_resonance_setup)) (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (rh_resonance_branch_out (integer_mod_ring q) p (FST (f:(int)rh_resonance_branch#(int)rh_resonance_branch)) (i + 1)))) = (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (rh_resonance_scramble (rh_resonance_setup_ctrl (s:(int)rh_resonance_setup)) (rh_resonance_branch_out (integer_mod_ring q) p (FST (f:(int)rh_resonance_branch#(int)rh_resonance_branch)) (i + 1)))) /\ (rh_resonance_tangent_sig_scramble (rh_view_carrier (V:(real^2)view)) n (rh_resonance_setup_ctrl (s:(int)rh_resonance_setup)) (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (rh_resonance_setup_y (s:(int)rh_resonance_setup)))) = (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (rh_resonance_setup_b (s:(int)rh_resonance_setup))) /\ (rh_resonance_tangent_sig_scramble (rh_view_carrier (V:(real^2)view)) n (\e. inverse (rh_resonance_setup_ctrl (s:(int)rh_resonance_setup) e)) (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (v:num->idx->int))) = (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (rh_resonance_scramble (\e. inverse (rh_resonance_setup_ctrl (s:(int)rh_resonance_setup) e)) (v:num->idx->int)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_resonance_setup_b; RH_RESONANCE_TANGENT_POWER_RESTRICT_SCRAMBLE]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`q:num`; `rh_view_carrier (V:(real^2)view)`; `r:A ring`; `iota:(idx->int)->A`] RH_RESONANCE_TANGENT_CONG_TRANS) THEN EXISTS_TAC `(rh_resonance_tangent_act q (rh_view_carrier (V:(real^2)view)) (r:A ring) (iota:(idx->int)->A) n (rh_resonance_setup_ctrl (s:(int)rh_resonance_setup)) (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) (i + 1) n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (rh_resonance_branch_out (integer_mod_ring q) p (FST (f:(int)rh_resonance_branch#(int)rh_resonance_branch)) (i + 1)))))` THEN ASM_SIMP_TAC[RING_MUL] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_READY_ACTION];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`q:num`; `rh_view_carrier (V:(real^2)view)`; `r:A ring`;
    `iota:(idx->int)->A`] RH_RESONANCE_TANGENT_CONG_TRANS) THEN EXISTS_TAC
    `(rh_resonance_tangent_act q (rh_view_carrier (V:(real^2)view)) (r:A ring) (iota:(idx->int)->A)
    n (rh_resonance_setup_ctrl (s:(int)rh_resonance_setup)) (ring_mul (rh_resonance_tangent_vec (r:A
    ring) n) (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A)
    (has:A->(real^2->real)->bool) p (l:real#real#real) 1 n (rh_resonance_tangent_restrict
    (rh_view_carrier (V:(real^2)view)) n (rh_resonance_setup_y (s:(int)rh_resonance_setup))))
    (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p
    (l:real#real#real) i n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n
    (rh_resonance_scramble (\e. inverse (rh_resonance_setup_ctrl (s:(int)rh_resonance_setup) e))
    (v:num->idx->int))))))` THEN
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_CONG_ACTION; RING_MUL; RH_RESONANCE_TANGENT_POWER_BRANCH;
    rh_resonance_fork_valid; RING_HOMOMORPHISM_MUL; RH_RESONANCE_TANGENT_CONG_MUL;
    RH_RESONANCE_TANGENT_CONG_SYMM; RH_RESONANCE_TANGENT_READY_ACTION]);;

let RH_RESONANCE_TANGENT_POWER_GAP_SUB = prove
 (`!q p (V:(real^2)view) n x u a.
        rh_resonance_gap (integer_mod_ring q) p V n x u a
        ==> rh_resonance_tangent_restrict (rh_view_carrier V) n u =
            ring_sub (rh_resonance_tangent_sig_ring q (rh_view_carrier V) n)
              (rh_resonance_tangent_restrict (rh_view_carrier V) n x)
              (rh_resonance_tangent_restrict (rh_view_carrier V) n a)`,
  REWRITE_TAC[rh_resonance_gap] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM RH_RESONANCE_TANGENT_POWER_RESTRICT_SUB] THEN
  MATCH_MP_TAC RH_RESONANCE_TANGENT_POWER_RESTRICT_CONGR THEN
  X_GEN_TAC `b:num` THEN X_GEN_TAC `e:idx` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`b:num`; `e:idx`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC(RING_RULE `ring_sub (r:int ring) (ring_add r x y) y = x`) THEN
  ASM_REWRITE_TAC[]);;

let RH_RESONANCE_TANGENT_POWER_FORK = prove
 (`!q p (V:(real^2)view) n s (r:A ring) iota has l u a i v f.
        rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        rh_resonance_tangent_context q p V n s iota has /\
        rh_resonance_run (integer_mod_ring q) p V n s u a i v /\
        rh_resonance_fork_valid (integer_mod_ring q) p V n f s a v /\
        i + 1 <= rh_resonance_params_k p
        ==> rh_resonance_tangent_cong (r:A ring) p (l:real#real#real) (has:A->(real^2->real)->bool) (i + 1) n (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) (i + 1) n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (rh_resonance_fork_raw (integer_mod_ring q) p (f:(int)rh_resonance_branch#(int)rh_resonance_branch) (rh_resonance_setup_ctrl (s:(int)rh_resonance_setup)) (i + 1)))) (ring_mul (rh_resonance_tangent_vec (r:A ring) n) (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) 1 n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (u:num->idx->int))) (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) i n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (v:num->idx->int))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  RH_RESONANCE_TANGENT_POWER_FORK_FACTS_TAC THEN
  RH_RESONANCE_TANGENT_POWER_REPS_TAC
   [`(i:num) + 1`,`3 * ((i:num) + 1)`,
    `rh_resonance_fork_raw (integer_mod_ring q) p
       (f:(int)rh_resonance_branch#(int)rh_resonance_branch) (rh_resonance_setup_ctrl
       (s:(int)rh_resonance_setup)) (i + 1)`;
    `(i:num) + 1`,`3 * (i:num) + 3`,
    `rh_resonance_scramble (rh_resonance_setup_ctrl (s:(int)rh_resonance_setup))
       (rh_resonance_branch_out (integer_mod_ring q) p (FST
       (f:(int)rh_resonance_branch#(int)rh_resonance_branch)) (i + 1))`;
    `(i:num) + 1`,`3 * (i:num) + 2`,
    `rh_resonance_branch_out (integer_mod_ring q) p (SND
       (f:(int)rh_resonance_branch#(int)rh_resonance_branch)) (i + 1)`;
    `1`,`1`,`rh_resonance_setup_b (s:(int)rh_resonance_setup)`;
    `1`,`3 * (i:num) + 1`,`a:num->idx->int`;
    `i:num`,`3 * (i:num)`,`v:num->idx->int`;
    `1`,`1`,`u:num->idx->int`] THEN
  MATCH_MP_TAC(ISPECL [`q:num`; `rh_view_carrier (V:(real^2)view)`; `r:A ring`; `iota:(idx->int)->A`] RH_RESONANCE_TANGENT_CONG_TRANS) THEN EXISTS_TAC `(ring_sub (rh_resonance_tangent_vec (r:A ring) n) (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) (i + 1) n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (rh_resonance_scramble (rh_resonance_setup_ctrl (s:(int)rh_resonance_setup)) (rh_resonance_branch_out (integer_mod_ring q) p (FST (f:(int)rh_resonance_branch#(int)rh_resonance_branch)) (i + 1))))) (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) (i + 1) n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (rh_resonance_branch_out (integer_mod_ring q) p (SND (f:(int)rh_resonance_branch#(int)rh_resonance_branch)) (i + 1)))))` THEN ASM_SIMP_TAC[RING_MUL; RING_SUB] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_TANGENT_READY_CONG; RING_SUB; rh_resonance_fork_raw;
      RH_RESONANCE_TANGENT_POWER_RESTRICT_SUB; ETA_AX; RH_RESONANCE_TANGENT_MODELS_SUB];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`q:num`; `rh_view_carrier (V:(real^2)view)`; `r:A ring`; `iota:(idx->int)->A`] RH_RESONANCE_TANGENT_CONG_TRANS) THEN EXISTS_TAC `(ring_sub (rh_resonance_tangent_vec (r:A ring) n) (ring_mul (rh_resonance_tangent_vec (r:A ring) n) (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) 1 n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (rh_resonance_setup_b (s:(int)rh_resonance_setup)))) (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) i n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (v:num->idx->int)))) (ring_mul (rh_resonance_tangent_vec (r:A ring) n) (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) 1 n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (a:num->idx->int))) (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) i n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (v:num->idx->int)))))` THEN ASM_SIMP_TAC[RING_MUL; RING_SUB] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_CONG_SUB; RING_MUL; RH_RESONANCE_TANGENT_POWER_FORK_FIRST;
      RH_RESONANCE_TANGENT_POWER_BRANCH; rh_resonance_fork_valid];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_SUB_RDISTRIB; RH_RESONANCE_TANGENT_CONG_MUL; RING_SUB;
    RH_RESONANCE_TANGENT_CONG_SYMM; RH_RESONANCE_TANGENT_READY_CONG;
    RH_RESONANCE_TANGENT_POWER_GAP_SUB; RH_RESONANCE_TANGENT_MODELS_SUB]);;

let RH_RESONANCE_TANGENT_POWER_GAP_TYPED = prove
 (`!q p (V:(real^2)view) n z x y.
        rh_resonance_gap (integer_mod_ring q) p V n z x y
        ==> rh_resonance_tangent_restrict (rh_view_carrier V) n x IN
            ring_carrier (rh_resonance_tangent_sig_ring q (rh_view_carrier V) n) /\
            rh_resonance_tangent_restrict (rh_view_carrier V) n y IN
            ring_carrier (rh_resonance_tangent_sig_ring q (rh_view_carrier V) n) /\
            rh_resonance_tangent_restrict (rh_view_carrier V) n z IN
            ring_carrier (rh_resonance_tangent_sig_ring q (rh_view_carrier V) n) /\
            (!a e. a < n /\ e IN rh_view_carrier V
                   ==> x a e IN ring_carrier (integer_mod_ring q)) /\
            (!a e. a < n /\ e IN rh_view_carrier V
                   ==> y a e IN ring_carrier (integer_mod_ring q)) /\
            rh_resonance_held V (rh_resonance_params_kup p) n x /\
            rh_resonance_held V (rh_resonance_params_kdown p) n y`,
  ASM_SMT_TAC[rh_resonance_gap; RH_RESONANCE_TANGENT_POWER_RESTRICT_IN; RING_ADD]);;

let RH_RESONANCE_TANGENT_POWER_GAP_EQ = prove
 (`!q p (V:(real^2)view) n z x y.
        rh_resonance_gap (integer_mod_ring q) p V n z x y
        ==> rh_resonance_tangent_restrict (rh_view_carrier V) n y =
            ring_sub (rh_resonance_tangent_sig_ring q (rh_view_carrier V) n)
              (rh_resonance_tangent_restrict (rh_view_carrier V) n z)
              (rh_resonance_tangent_restrict (rh_view_carrier V) n x)`,
  REWRITE_TAC[rh_resonance_gap] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM RH_RESONANCE_TANGENT_POWER_RESTRICT_SUB] THEN
  MATCH_MP_TAC RH_RESONANCE_TANGENT_POWER_RESTRICT_CONGR THEN
  X_GEN_TAC `b:num` THEN X_GEN_TAC `e:idx` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`b:num`; `e:idx`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC(RING_RULE `ring_sub (r:int ring) (ring_add r x y) x = y`) THEN
  ASM_REWRITE_TAC[]);;

let RH_RESONANCE_TANGENT_POWER_GAP = prove
 (`!q p (V:(real^2)view) n s (r:A ring) iota has l i z x y.
        rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        rh_resonance_tangent_context q p V n s iota has /\
        rh_resonance_tangent_ready q p iota has n i
          (rh_resonance_tangent_restrict (rh_view_carrier V) n z) /\
        rh_resonance_tangent_ready q p iota has n i
          (rh_resonance_tangent_restrict (rh_view_carrier V) n x) /\
        rh_resonance_tangent_ready q p iota has n i
          (rh_resonance_tangent_restrict (rh_view_carrier V) n y) /\
        rh_resonance_gap (integer_mod_ring q) p V n z x y /\
        rh_resonance_tangent_tight p l has i n
          (rh_resonance_tangent_rep q r iota has p l i n
             (rh_resonance_tangent_restrict (rh_view_carrier V) n z))
          {P:real^2 | &0 <= P$2}
        ==> rh_resonance_tangent_cong (r:A ring) p (l:real#real#real) (has:A->(real^2->real)->bool) i n (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) i n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (x:num->idx->int))) (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) i n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (z:num->idx->int)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_POWER_GAP_TYPED) THEN
  SUBGOAL_THEN
   `!w. w IN ring_carrier (rh_resonance_tangent_sig_ring q (rh_view_carrier (V:(real^2)view)) n)
        ==> rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A)
              (has:A->(real^2->real)->bool) p (l:real#real#real) i n w IN
            ring_carrier (rh_resonance_tangent_vec r n) /\
            (rh_resonance_tangent_ready q p iota has n i w
             ==> rh_resonance_tangent_models r iota has p l i n w
                   (rh_resonance_tangent_rep q r iota has p l i n w))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_TANGENT_REP_IN; RH_RESONANCE_TANGENT_READY_MODELS];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_resonance_tangent_cong (r:A ring) p (l:real#real#real) (has:A->(real^2->real)->bool) i n (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) i n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (y:num->idx->int))) (ring_sub (rh_resonance_tangent_vec (r:A ring) n) (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) i n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (z:num->idx->int))) (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) i n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (x:num->idx->int))))` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_READY_CONG; RING_SUB; RH_RESONANCE_TANGENT_POWER_GAP_EQ;
     RH_RESONANCE_TANGENT_MODELS_SUB];
    ALL_TAC] THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_CONG_SYMM THEN
  ASM_SIMP_TAC[rh_resonance_tangent_cong] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[RH_RESONANCE_TANGENT_TIGHT_UNIV]; ALL_TAC] THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_TIGHT_ENLARGE THEN
  EXISTS_TAC `{P:real^2 | P$2 < &0} INTER {P:real^2 | &0 <= P$2}` THEN
  ASM_SMT_TAC[RING_SUB; RH_RESONANCE_TANGENT_TIGHT_INTER; RH_RESONANCE_TANGENT_CONG_TIGHT;
    RH_RESONANCE_TANGENT_POWER_LOWER; RH_RESONANCE_TANGENT_TIGHT_SUB;
    RH_RESONANCE_TANGENT_POWER_UPPER]);;

let RH_RESONANCE_TANGENT_POWER_STEP = prove
 (`!q p (V:(real^2)view) n s (r:A ring) iota has l u a i v f x y.
        rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        rh_resonance_tangent_context q p V n s iota has /\
        rh_resonance_run (integer_mod_ring q) p V n s u a i v /\
        rh_resonance_fork_valid (integer_mod_ring q) p V n f s a v /\
        i + 1 <= rh_resonance_params_k p /\
        rh_resonance_gap (integer_mod_ring q) p V n
          (rh_resonance_fork_raw (integer_mod_ring q) p f
             (rh_resonance_setup_ctrl s) (i + 1)) x y
        ==> rh_resonance_tangent_cong (r:A ring) p (l:real#real#real) (has:A->(real^2->real)->bool) (i + 1) n (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) (i + 1) n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (x:num->idx->int))) (ring_mul (rh_resonance_tangent_vec (r:A ring) n) (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) 1 n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (u:num->idx->int))) (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) i n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (v:num->idx->int))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  RH_RESONANCE_TANGENT_POWER_FORK_FACTS_TAC THEN
  SUBGOAL_THEN
   `rh_resonance_derived (integer_mod_ring q) p V n s ((i:num) + 1) (3 * (i + 1)) (x:num->idx->int) /\
    rh_resonance_derived (integer_mod_ring q) p V n s ((i:num) + 1) (3 * (i + 1)) (y:num->idx->int)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_DERIVED_GAP_LEMMA; RH_RESONANCE_DERIVED_GAP_DOWN];
    ALL_TAC] THEN
  RH_RESONANCE_TANGENT_POWER_REPS_TAC
   [`(i:num) + 1`,`3 * ((i:num) + 1)`,
    `rh_resonance_fork_raw (integer_mod_ring q) p
       (f:(int)rh_resonance_branch#(int)rh_resonance_branch) (rh_resonance_setup_ctrl
       (s:(int)rh_resonance_setup)) (i + 1)`;
    `(i:num) + 1`,`3 * ((i:num) + 1)`,`x:num->idx->int`;
    `(i:num) + 1`,`3 * ((i:num) + 1)`,`y:num->idx->int`;
    `1`,`1`,`u:num->idx->int`;
    `i:num`,`3 * (i:num)`,`v:num->idx->int`] THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_POWER_FORK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL [`q:num`; `rh_view_carrier (V:(real^2)view)`; `r:A ring`; `iota:(idx->int)->A`] RH_RESONANCE_TANGENT_CONG_TRANS) THEN EXISTS_TAC `(rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) (i + 1) n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (rh_resonance_fork_raw (integer_mod_ring q) p (f:(int)rh_resonance_branch#(int)rh_resonance_branch) (rh_resonance_setup_ctrl (s:(int)rh_resonance_setup)) (i + 1))))` THEN ASM_SIMP_TAC[RING_MUL] THEN
  MATCH_MP_TAC RH_RESONANCE_TANGENT_POWER_GAP THEN
  MAP_EVERY EXISTS_TAC [`s:(int)rh_resonance_setup`; `y:num->idx->int`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL [`q:num`; `rh_view_carrier (V:(real^2)view)`; `r:A ring`;
    `iota:(idx->int)->A`] RH_RESONANCE_TANGENT_CONG_TIGHT) THEN EXISTS_TAC `(ring_mul
    (rh_resonance_tangent_vec (r:A ring) n) (rh_resonance_tangent_rep q (r:A ring)
    (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) 1 n
    (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (u:num->idx->int)))
    (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p
    (l:real#real#real) i n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n
    (v:num->idx->int))))` THEN
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_CONG_SYMM; RING_MUL; RH_RESONANCE_TANGENT_TIGHT_MUL;
    RH_RESONANCE_TANGENT_POWER_UPPER; RH_RESONANCE_TANGENT_POWER_GAP_TYPED;
    RH_RESONANCE_DERIVED_TYPED; RH_RESONANCE_RUN_HELD; VECTOR_ADD_COMPONENT]);;

let RH_RESONANCE_TANGENT_POWER_RUN = prove
 (`!q p (V:(real^2)view) n s (r:A ring) iota has l.
        rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        rh_resonance_tangent_context q p V n s iota has
        ==> !u a d v. rh_resonance_run (integer_mod_ring q) p V n s u a d v /\
                      d <= rh_resonance_params_k p
                      ==> rh_resonance_tangent_cong (r:A ring) p (l:real#real#real) (has:A->(real^2->real)->bool) d n (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) d n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (v:num->idx->int))) (ring_pow (rh_resonance_tangent_vec (r:A ring) n) (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) 1 n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (u:num->idx->int))) d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!R' p' V' n' s' u a d v.
        rh_resonance_run R' p' V' n' s' u a d v
        ==> R' = integer_mod_ring q /\ p' = p /\ V' = (V:(real^2)view) /\
            n' = n /\ s' = (s:(int)rh_resonance_setup)
            ==> d <= rh_resonance_params_k p
            ==> rh_resonance_tangent_cong (r:A ring) p (l:real#real#real) (has:A->(real^2->real)->bool) d n (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) d n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (v:num->idx->int))) (ring_pow (rh_resonance_tangent_vec (r:A ring) n) (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) 1 n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (u:num->idx->int))) d)`
  (fun th -> SMT_TAC[th]) THEN
  MATCH_MP_TAC(derive_strong_induction(RH_RESONANCE_RUN_RULES,
                                       RH_RESONANCE_RUN_INDUCT)) THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC) THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `rh_resonance_derived (integer_mod_ring q) p V n s 1 1 (u:num->idx->int)`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[RH_RESONANCE_DERIVED_GAP_LEMMA; RH_RESONANCE_SETUP_DERIVED_B]; ALL_TAC] THEN
  RH_RESONANCE_TANGENT_POWER_REPS_TAC
   [`1`,`1`,`u:num->idx->int`] THEN
    ASM_SMT_TAC[RING_POW_1; RH_RESONANCE_TANGENT_TIGHT_REFL_CONG]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`R':(int)ring`; `p':num#real`; `V':(real^2)view`; `n':num`;
                       `s':(int)rh_resonance_setup`; `u:num->idx->int`;
                       `a:num->idx->int`; `d:num`; `v:num->idx->int`;
                       `v':num->idx->int`; `a':num->idx->int`;
                       `f:(int)rh_resonance_branch#(int)rh_resonance_branch`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `p:num#real`; `V:(real^2)view`; `n:num`;
                 `s:(int)rh_resonance_setup`; `u:num->idx->int`; `a:num->idx->int`;
                 `d:num`; `v:num->idx->int`;
                 `f:(int)rh_resonance_branch#(int)rh_resonance_branch`]
         RH_RESONANCE_TANGENT_POWER_FORK_DERIVED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RH_RESONANCE_TANGENT_POWER_REPS_TAC
   [`1`,`1`,`u:num->idx->int`;
    `d:num`,`3 * (d:num)`,`v:num->idx->int`] THEN
  SUBGOAL_THEN
   `rh_resonance_derived (integer_mod_ring q) p V n s ((d:num) + 1) (3 * (d + 1))
      (v':num->idx->int)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_DERIVED_GAP_LEMMA]; ALL_TAC] THEN
  RH_RESONANCE_TANGENT_POWER_REPS_TAC
   [`(d:num) + 1`,`3 * ((d:num) + 1)`,`v':num->idx->int`] THEN
  MATCH_MP_TAC(ISPECL [`q:num`; `rh_view_carrier (V:(real^2)view)`; `r:A ring`;
    `iota:(idx->int)->A`] RH_RESONANCE_TANGENT_CONG_TRANS) THEN EXISTS_TAC `(ring_mul
    (rh_resonance_tangent_vec (r:A ring) n) (rh_resonance_tangent_rep q (r:A ring)
    (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) 1 n
    (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (u:num->idx->int)))
    (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p
    (l:real#real#real) d n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n
    (v:num->idx->int))))` THEN ASM_SMT_TAC[RING_MUL; RING_POW;
    RH_RESONANCE_TANGENT_POWER_STEP; ring_pow; RH_RESONANCE_TANGENT_CONG_MUL;
      RH_RESONANCE_TANGENT_TIGHT_REFL_CONG]);;

let RH_RESONANCE_TANGENT_POWER_RAW = prove
 (`!q p (V:(real^2)view) n s (r:A ring) iota has l u a i v f.
        rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        rh_resonance_tangent_context q p V n s iota has /\
        rh_resonance_run (integer_mod_ring q) p V n s u a i v /\
        rh_resonance_fork_valid (integer_mod_ring q) p V n f s a v /\
        i + 1 <= rh_resonance_params_k p
        ==> rh_resonance_tangent_cong (r:A ring) p (l:real#real#real) (has:A->(real^2->real)->bool) (i + 1) n (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) (i + 1) n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (rh_resonance_fork_raw (integer_mod_ring q) p (f:(int)rh_resonance_branch#(int)rh_resonance_branch) (rh_resonance_setup_ctrl (s:(int)rh_resonance_setup)) (i + 1)))) (ring_pow (rh_resonance_tangent_vec (r:A ring) n) (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) 1 n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (u:num->idx->int))) (i + 1))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  RH_RESONANCE_TANGENT_POWER_FORK_FACTS_TAC THEN
  RH_RESONANCE_TANGENT_POWER_REPS_TAC
   [`1`,`1`,`u:num->idx->int`;
    `i:num`,`3 * (i:num)`,`v:num->idx->int`;
    `(i:num) + 1`,`3 * ((i:num) + 1)`,
    `rh_resonance_fork_raw (integer_mod_ring q) p
       (f:(int)rh_resonance_branch#(int)rh_resonance_branch) (rh_resonance_setup_ctrl
       (s:(int)rh_resonance_setup)) (i + 1)`] THEN
  MATCH_MP_TAC(ISPECL [`q:num`; `rh_view_carrier (V:(real^2)view)`; `r:A ring`;
    `iota:(idx->int)->A`] RH_RESONANCE_TANGENT_CONG_TRANS) THEN EXISTS_TAC `(ring_mul
    (rh_resonance_tangent_vec (r:A ring) n) (rh_resonance_tangent_rep q (r:A ring)
    (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) 1 n
    (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (u:num->idx->int)))
    (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p
    (l:real#real#real) i n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n
    (v:num->idx->int))))` THEN ASM_SMT_TAC[RING_MUL; RING_POW;
    RH_RESONANCE_TANGENT_POWER_FORK; ring_pow; RH_RESONANCE_TANGENT_CONG_MUL;
      RH_RESONANCE_TANGENT_TIGHT_REFL_CONG; RH_RESONANCE_TANGENT_POWER_RUN]);;

let RH_RESONANCE_TANGENT_CONTEXT_POWER = prove
 (`!q (p:num#real) (V:(real^2)view) n s (r:A ring) iota has
    (l:real#real#real) (out:num->idx->int).
        rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        rh_resonance_tangent_context q p V n s iota has /\
        rh_resonance_pulse (integer_mod_ring q) p V n s out
        ==> rh_resonance_tangent_ready q p iota has n
              (rh_resonance_params_k p)
              (rh_resonance_tangent_restrict (rh_view_carrier V) n out) /\
            ?u a. rh_resonance_gap (integer_mod_ring q) p V n
                    (rh_resonance_setup_b s) u a /\
                  rh_resonance_tangent_ready q p iota has n 1
                    (rh_resonance_tangent_restrict (rh_view_carrier V) n u) /\
                  rh_resonance_tangent_cong r p l has
                    (rh_resonance_params_k p) n
                    (rh_resonance_tangent_rep q r iota has p l
                       (rh_resonance_params_k p) n
                       (rh_resonance_tangent_restrict (rh_view_carrier V) n
                          out))
                    (ring_pow (rh_resonance_tangent_vec r n)
                       (rh_resonance_tangent_rep q r iota has p l 1 n
                          (rh_resonance_tangent_restrict (rh_view_carrier V)
                             n u))
                       (rh_resonance_params_k p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_POWER_CONTEXT_READY; RH_RESONANCE_PULSE_DERIVED];
    ALL_TAC] THEN
  UNDISCH_TAC `rh_resonance_pulse (integer_mod_ring q) p (V:(real^2)view) n s out` THEN
  REWRITE_TAC[rh_resonance_pulse; rh_resonance_fork_final] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(int)rh_resonance_branch#(int)rh_resonance_branch`
    (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->idx->int` (X_CHOOSE_THEN `a:num->idx->int`
    (X_CHOOSE_THEN `v:num->idx->int` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`u:num->idx->int`; `a:num->idx->int`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_RUN_INITIAL];
    ASM_SMT_TAC[RH_RESONANCE_TANGENT_POWER_CONTEXT_READY; RH_RESONANCE_RUN_DERIVED_U;
      RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n out =
    rh_resonance_tangent_restrict (rh_view_carrier V) n
      (rh_resonance_fork_raw (integer_mod_ring q) p
         (f:(int)rh_resonance_branch#(int)rh_resonance_branch)
         (rh_resonance_setup_ctrl (s:(int)rh_resonance_setup))
         (rh_resonance_params_k p))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RH_RESONANCE_TANGENT_POWER_RESTRICT_CONGR THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_POWER_RAW; RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS]);;
