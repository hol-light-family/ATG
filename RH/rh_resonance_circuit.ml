(* ========================================================================= *)
(* Pulse certificates (The circuit, in A filtered power of one signal of     *)
(* the ERH paper): the setup of a pulse (walls, controller, input),          *)
(* branches and forks of a multiplication stage with their exact circuit     *)
(* equations, gap splits, runs of stages, the pulse output, and the          *)
(* main-node closure rh_resonance_derived used for propagation.              *)
(*                                                                           *)
(*   rh_resonance_held V U n x            x is held on the cell U            *)
(*   rh_resonance_setup r p V n s         s is a valid setup                 *)
(*   rh_resonance_setup_walls, _ctrl, _y  its walls, controller and input    *)
(*   rh_resonance_setup_b s               the input scrambled by the         *)
(*                                        controller                         *)
(*   rh_resonance_branch_x, _y, _w        the components of a branch         *)
(*   rh_resonance_branch_typed r p Es n g the typing of a branch             *)
(*   rh_resonance_retained p d i j        the set of the retained bins       *)
(*   rh_resonance_branch_out r p g d      the output of g: w summed over the *)
(*                                        retained bins                      *)
(*   rh_resonance_fork_raw r p f ctrl d   the scrambled output of FST f      *)
(*                                        minus the output of SND f          *)
(*   rh_resonance_branch_valid r p V n g poly U X Y                          *)
(*                                        the circuit equations of a branch  *)
(*   rh_resonance_fork_valid r p V n f s a v                                 *)
(*                                        those of the two branches of f     *)
(*   rh_resonance_gap r p V n x u a       the gap split of x into u and a    *)
(*   rh_resonance_run r p V n s u a d v   a run of stages ending at d with v *)
(*   rh_resonance_fork_final r p V n f s  f is valid after a run with        *)
(*                                        d = rh_resonance_params_k p - 1    *)
(*   rh_resonance_pulse r p V n s out     out is the pulse output: the raw   *)
(*                                        output of a final fork             *)
(*   rh_resonance_derived r p V n s d h x the main-node closure              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The parameters are p:num#real (RH/rh_resonance_params.ml); cells,       *)
(*   bins, walls, retention: RH/rh_resonance_geometry_defs.ml and            *)
(*   RH/rh_resonance_geometry_bins.ml (the bins are the set                  *)
(*   rh_resonance_params_bin p of rh_fan_bin, the sup of two cells is        *)
(*   rh_cell_sup U W, the walls are a function                               *)
(*   poly:rh_fan_bin->real^2->bool with rh_resonance_walls p poly). Views    *)
(*   and holding: RH/rh_label_holds.ml; the labels of V are the carrier      *)
(*   rh_view_carrier V (a set of idx).                                       *)
(* - A signal with n lanes is num->idx->R (RH/rh_resonance_sig.ml), and      *)
(*   only the lanes a < n and the labels of V matter: every equation         *)
(*   between signals is stated on those lanes and labels, and the            *)
(*   predicates depend only on those values. The coefficients are a ring     *)
(*   r:R ring of Library/ringtheory.ml (always commutative); the typing of   *)
(*   signals is membership in ring_carrier r on the lanes and labels.        *)
(*   Signal operations are pointwise: zero, differences, products and sums   *)
(*   over bins are \a e. ring_0 r, ring_sub, ring_mul, ring_sum r over       *)
(*   rh_resonance_params_bin p (a finite set). Scrambling is                 *)
(*   rh_resonance_scramble; a controller is pm:idx->num->num with pm e       *)
(*   permutes the lanes for the labels e of V, and its inverse is            *)
(*   \e. inverse (pm e).                                                     *)
(* - rh_resonance_held takes the number n of lanes.                          *)
(* - A setup (data walls, ctrl, Y) is the record type                        *)
(*   (R)rh_resonance_setup (constructor rh_resonance_setup_mk poly ctrl Y)   *)
(*   with the validity predicate rh_resonance_setup r p V n s: the typing    *)
(*   (walls valid, ctrl permutes the lanes, Y with values in the ring) and   *)
(*   the two holding conditions (ctrl on rh_resonance_params_s p, Y on       *)
(*   rh_resonance_params_kin p). A branch (data x, y, w) is the record type  *)
(*   (R)rh_resonance_branch; its typing is rh_resonance_branch_typed, a      *)
(*   conjunct of rh_resonance_branch_valid. A fork is the pair type          *)
(*   (R)rh_resonance_branch # (R)rh_resonance_branch: its branches are       *)
(*   FST f, SND f (no new type).                                             *)
(* - rh_resonance_retained p d i j is a set of bins:                         *)
(*   RH_RESONANCE_MEM_RETAINED has the conjunct                              *)
(*   l IN rh_resonance_params_bin p.                                         *)
(* - rh_resonance_gap includes the typing of u and a. The validity of p and  *)
(*   of the setup are hypotheses of the theorems, not conjuncts of           *)
(*   rh_resonance_run, rh_resonance_pulse or rh_resonance_derived.           *)
(* - rh_resonance_derived is inductive. Its last rule: a signal equal on     *)
(*   the lanes and labels to a derived signal is derived (signals are        *)
(*   identified when they agree there). The rule for a summand z i of a      *)
(*   derived sum over the bins and the rule for the retained summand z l of  *)
(*   a product require the typing of z and bins i, j, l in                   *)
(*   rh_resonance_params_bin p; the rule for a scrambled signal requires     *)
(*   that pm e permutes the lanes.                                           *)
(* - The output of a pulse is named out (o is a HOL constant).               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_sig.ml";;
needs "RH/rh_resonance_geometry_defs.ml";;
needs "RH/rh_label_holds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Holding a lane vector on a cell.                                          *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_held = new_definition
 `rh_resonance_held (V:(real^2)view) (U:real^2->bool) (n:num)
                    (x:num->idx->R) <=>
    !a. a < n ==> rh_view_holds_on (rh_view_center V) U (x a)`;;

(* ------------------------------------------------------------------------- *)
(* The setup of a pulse.                                                     *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_setup_INDUCT,rh_resonance_setup_RECURSION = define_type
 "rh_resonance_setup =
    rh_resonance_setup_mk (rh_fan_bin->real^2->bool) (idx->num->num)
                          (num->idx->R)";;

let rh_resonance_setup_walls = define
 `rh_resonance_setup_walls (rh_resonance_setup_mk poly ctrl (y:num->idx->R)) =
    poly`;;

let rh_resonance_setup_ctrl = define
 `rh_resonance_setup_ctrl (rh_resonance_setup_mk poly ctrl (y:num->idx->R)) =
    ctrl`;;

let rh_resonance_setup_y = define
 `rh_resonance_setup_y (rh_resonance_setup_mk poly ctrl (y:num->idx->R)) = y`;;

let rh_resonance_setup = new_definition
 `rh_resonance_setup (r:R ring) (p:num#real) (V:(real^2)view) (n:num)
                     (s:(R)rh_resonance_setup) <=>
    rh_resonance_walls p (rh_resonance_setup_walls s) /\
    (!e. e IN rh_view_carrier V
         ==> rh_resonance_setup_ctrl s e permutes {j | j < n}) /\
    (!a e. a < n /\ e IN rh_view_carrier V
           ==> rh_resonance_setup_y s a e IN ring_carrier r) /\
    rh_view_holds_on (rh_view_center V) (rh_resonance_params_s p)
                     (rh_resonance_setup_ctrl s) /\
    rh_resonance_held V (rh_resonance_params_kin p) n (rh_resonance_setup_y s)`;;

let rh_resonance_setup_b = new_definition
 `rh_resonance_setup_b (s:(R)rh_resonance_setup) =
    rh_resonance_scramble (rh_resonance_setup_ctrl s) (rh_resonance_setup_y s)`;;

(* ------------------------------------------------------------------------- *)
(* Branches and forks.                                                       *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_branch_INDUCT,rh_resonance_branch_RECURSION = define_type
 "rh_resonance_branch =
    rh_resonance_branch_mk (rh_fan_bin->num->idx->R) (rh_fan_bin->num->idx->R)
                           (rh_fan_bin->rh_fan_bin->rh_fan_bin->num->idx->R)";;

let rh_resonance_branch_x = define
 `rh_resonance_branch_x
    (rh_resonance_branch_mk x y (w:rh_fan_bin->rh_fan_bin->rh_fan_bin->num->idx->R)) =
    x`;;

let rh_resonance_branch_y = define
 `rh_resonance_branch_y
    (rh_resonance_branch_mk x y (w:rh_fan_bin->rh_fan_bin->rh_fan_bin->num->idx->R)) =
    y`;;

let rh_resonance_branch_w = define
 `rh_resonance_branch_w
    (rh_resonance_branch_mk x y (w:rh_fan_bin->rh_fan_bin->rh_fan_bin->num->idx->R)) =
    w`;;

let rh_resonance_branch_typed = new_definition
 `rh_resonance_branch_typed (r:R ring) (p:num#real) (Es:idx->bool) (n:num)
                            (g:(R)rh_resonance_branch) <=>
    (!i a e. i IN rh_resonance_params_bin p /\ a < n /\ e IN Es
             ==> rh_resonance_branch_x g i a e IN ring_carrier r) /\
    (!j a e. j IN rh_resonance_params_bin p /\ a < n /\ e IN Es
             ==> rh_resonance_branch_y g j a e IN ring_carrier r) /\
    (!i j l a e. i IN rh_resonance_params_bin p /\
                 j IN rh_resonance_params_bin p /\
                 l IN rh_resonance_params_bin p /\ a < n /\ e IN Es
                 ==> rh_resonance_branch_w g i j l a e IN ring_carrier r)`;;

let rh_resonance_retained = new_definition
 `rh_resonance_retained (p:num#real) (d:num) (i:rh_fan_bin) (j:rh_fan_bin) =
    {l | l IN rh_resonance_params_bin p /\
         rh_resonance_params_bin_retain p i j l d}`;;

let RH_RESONANCE_MEM_RETAINED = prove
 (`!(p:num#real) d i j l.
        l IN rh_resonance_retained p d i j <=>
        l IN rh_resonance_params_bin p /\
        rh_resonance_params_bin_retain p i j l d`,
  REWRITE_TAC[rh_resonance_retained; IN_ELIM_THM]);;

let RH_RESONANCE_RETAINED_FINITE = prove
 (`!(p:num#real) d i j.
        FINITE (rh_resonance_retained p d i j) /\
        rh_resonance_retained p d i j SUBSET rh_resonance_params_bin p`,
  ASM_SMT_TAC[RH_RESONANCE_MEM_RETAINED; FINITE_SUBSET;
    rh_resonance_params_bin; RH_FAN_BIN_CARD]);;

let rh_resonance_branch_out = new_definition
 `rh_resonance_branch_out (r:R ring) (p:num#real) (g:(R)rh_resonance_branch)
                          (d:num) =
    \a e. ring_sum r (rh_resonance_params_bin p)
            (\i. ring_sum r (rh_resonance_params_bin p)
                   (\j. ring_sum r (rh_resonance_retained p d i j)
                          (\l. rh_resonance_branch_w g i j l a e)))`;;

let rh_resonance_fork_raw = new_definition
 `rh_resonance_fork_raw (r:R ring) (p:num#real)
     (f:(R)rh_resonance_branch#(R)rh_resonance_branch) (ctrl:idx->num->num)
     (d:num) =
    \a e. ring_sub r
            (rh_resonance_scramble ctrl (rh_resonance_branch_out r p (FST f) d)
                                   a e)
            (rh_resonance_branch_out r p (SND f) d a e)`;;

(* ------------------------------------------------------------------------- *)
(* Exact circuit equations.                                                  *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_branch_valid = new_definition
 `rh_resonance_branch_valid (r:R ring) (p:num#real) (V:(real^2)view) (n:num)
     (g:(R)rh_resonance_branch) (poly:rh_fan_bin->real^2->bool)
     (U:real^2->bool) (X:num->idx->R) (Y:num->idx->R) <=>
    rh_resonance_branch_typed r p (rh_view_carrier V) n g /\
    (!a e. a < n /\ e IN rh_view_carrier V
           ==> ring_sum r (rh_resonance_params_bin p)
                 (\i. rh_resonance_branch_x g i a e) = X a e) /\
    (!a e. a < n /\ e IN rh_view_carrier V
           ==> ring_sum r (rh_resonance_params_bin p)
                 (\j. rh_resonance_branch_y g j a e) = Y a e) /\
    (!i j a e. i IN rh_resonance_params_bin p /\
               j IN rh_resonance_params_bin p /\
               a < n /\ e IN rh_view_carrier V
               ==> ring_sum r (rh_resonance_params_bin p)
                     (\l. rh_resonance_branch_w g i j l a e) =
                   ring_mul r (rh_resonance_branch_x g i a e)
                              (rh_resonance_branch_y g j a e)) /\
    (!i. i IN rh_resonance_params_bin p
         ==> rh_resonance_held V (rh_cell_sup U (poly i)) n
                               (rh_resonance_branch_x g i)) /\
    (!j. j IN rh_resonance_params_bin p
         ==> rh_resonance_held V
               (rh_cell_sup (rh_resonance_params_kup p) (poly j)) n
               (rh_resonance_branch_y g j)) /\
    (!i j l. i IN rh_resonance_params_bin p /\
             j IN rh_resonance_params_bin p /\
             l IN rh_resonance_params_bin p
             ==> rh_resonance_held V
                   (rh_cell_sup (rh_resonance_params_kcom p) (poly l)) n
                   (rh_resonance_branch_w g i j l))`;;

let rh_resonance_fork_valid = new_definition
 `rh_resonance_fork_valid (r:R ring) (p:num#real) (V:(real^2)view) (n:num)
     (f:(R)rh_resonance_branch#(R)rh_resonance_branch)
     (s:(R)rh_resonance_setup) (a:num->idx->R) (v:num->idx->R) <=>
    rh_resonance_branch_valid r p V n (FST f) (rh_resonance_setup_walls s)
      (rh_resonance_params_kin p) (rh_resonance_setup_y s)
      (rh_resonance_scramble (\e. inverse (rh_resonance_setup_ctrl s e)) v) /\
    rh_resonance_branch_valid r p V n (SND f) (rh_resonance_setup_walls s)
      (rh_resonance_params_kdown p) a v`;;

let rh_resonance_gap = new_definition
 `rh_resonance_gap (r:R ring) (p:num#real) (V:(real^2)view) (n:num)
                   (x:num->idx->R) (u:num->idx->R) (a:num->idx->R) <=>
    (!b e. b < n /\ e IN rh_view_carrier V
           ==> u b e IN ring_carrier r /\ a b e IN ring_carrier r /\
               ring_add r (u b e) (a b e) = x b e) /\
    rh_resonance_held V (rh_resonance_params_kup p) n u /\
    rh_resonance_held V (rh_resonance_params_kdown p) n a`;;

(* ------------------------------------------------------------------------- *)
(* Runs, final forks and pulses.                                             *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_RUN_RULES,RH_RESONANCE_RUN_INDUCT,RH_RESONANCE_RUN_CASES =
  new_inductive_definition
 `(!(r:R ring) (p:num#real) (V:(real^2)view) (n:num)
    (s:(R)rh_resonance_setup) (u:num->idx->R) (a:num->idx->R).
      rh_resonance_gap r p V n (rh_resonance_setup_b s) u a
      ==> rh_resonance_run r p V n s u a 1 u) /\
  (!(r:R ring) (p:num#real) (V:(real^2)view) (n:num)
    (s:(R)rh_resonance_setup) (u:num->idx->R) (a:num->idx->R) (d:num)
    (v:num->idx->R) (v':num->idx->R) (a':num->idx->R)
    (f:(R)rh_resonance_branch#(R)rh_resonance_branch).
      rh_resonance_run r p V n s u a d v /\
      rh_resonance_fork_valid r p V n f s a v /\
      rh_resonance_gap r p V n
        (rh_resonance_fork_raw r p f (rh_resonance_setup_ctrl s) (d + 1)) v' a'
      ==> rh_resonance_run r p V n s u a (d + 1) v')`;;

let rh_resonance_fork_final = new_definition
 `rh_resonance_fork_final (r:R ring) (p:num#real) (V:(real^2)view) (n:num)
     (f:(R)rh_resonance_branch#(R)rh_resonance_branch)
     (s:(R)rh_resonance_setup) <=>
    ?u a v. rh_resonance_run r p V n s u a (rh_resonance_params_k p - 1) v /\
            rh_resonance_fork_valid r p V n f s a v`;;

let rh_resonance_pulse = new_definition
 `rh_resonance_pulse (r:R ring) (p:num#real) (V:(real^2)view) (n:num)
     (s:(R)rh_resonance_setup) (out:num->idx->R) <=>
    ?f. rh_resonance_fork_final r p V n f s /\
        !a e. a < n /\ e IN rh_view_carrier V
              ==> rh_resonance_fork_raw r p f (rh_resonance_setup_ctrl s)
                    (rh_resonance_params_k p) a e = out a e`;;

(* ------------------------------------------------------------------------- *)
(* Main-node closure.                                                        *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_DERIVED_RULES,RH_RESONANCE_DERIVED_INDUCT,
    RH_RESONANCE_DERIVED_CASES = new_inductive_definition
 `(!(r:R ring) (p:num#real) (V:(real^2)view) (n:num)
    (s:(R)rh_resonance_setup).
      rh_resonance_derived r p V n s 1 0 (rh_resonance_setup_y s)) /\
  (!(r:R ring) (p:num#real) (V:(real^2)view) (n:num)
    (s:(R)rh_resonance_setup) d h h' (x:num->idx->R).
      rh_resonance_derived r p V n s d h x /\ h <= h'
      ==> rh_resonance_derived r p V n s d h' x) /\
  (!(r:R ring) (p:num#real) (V:(real^2)view) (n:num)
    (s:(R)rh_resonance_setup) d h.
      0 < d ==> rh_resonance_derived r p V n s d h (\a e. ring_0 r)) /\
  (!(r:R ring) (p:num#real) (V:(real^2)view) (n:num)
    (s:(R)rh_resonance_setup) d h (x:num->idx->R) (y:num->idx->R).
      rh_resonance_derived r p V n s d h x /\
      rh_resonance_derived r p V n s d h y
      ==> rh_resonance_derived r p V n s d h
            (\a e. ring_sub r (x a e) (y a e))) /\
  (!(r:R ring) (p:num#real) (V:(real^2)view) (n:num)
    (s:(R)rh_resonance_setup) d h (x:num->idx->R) (pm:idx->num->num).
      rh_resonance_derived r p V n s d h x /\
      (!e. e IN rh_view_carrier V ==> pm e permutes {j | j < n}) /\
      rh_view_holds_on (rh_view_center V) (rh_resonance_params_s p) pm
      ==> rh_resonance_derived r p V n s d (h + 1)
            (rh_resonance_scramble pm x)) /\
  (!(r:R ring) (p:num#real) (V:(real^2)view) (n:num)
    (s:(R)rh_resonance_setup) d h (x:num->idx->R) (u:num->idx->R)
    (a:num->idx->R).
      rh_resonance_derived r p V n s d h x /\ rh_resonance_gap r p V n x u a
      ==> rh_resonance_derived r p V n s d h u) /\
  (!(r:R ring) (p:num#real) (V:(real^2)view) (n:num)
    (s:(R)rh_resonance_setup) d h (z:rh_fan_bin->num->idx->R) i.
      rh_resonance_derived r p V n s d h
        (\a e. ring_sum r (rh_resonance_params_bin p) (\j. z j a e)) /\
      (!j a e. j IN rh_resonance_params_bin p /\ a < n /\
               e IN rh_view_carrier V
               ==> z j a e IN ring_carrier r) /\
      (!j. j IN rh_resonance_params_bin p
           ==> rh_resonance_held V
                 (rh_cell_sup (rh_resonance_params_kcom p)
                              (rh_resonance_setup_walls s j)) n (z j)) /\
      i IN rh_resonance_params_bin p
      ==> rh_resonance_derived r p V n s d h (z i)) /\
  (!(r:R ring) (p:num#real) (V:(real^2)view) (n:num)
    (s:(R)rh_resonance_setup) d h (x:num->idx->R) (y:num->idx->R)
    (z:rh_fan_bin->num->idx->R) i j l.
      rh_resonance_derived r p V n s 1 h x /\
      rh_resonance_derived r p V n s d h y /\
      i IN rh_resonance_params_bin p /\ j IN rh_resonance_params_bin p /\
      l IN rh_resonance_params_bin p /\
      rh_resonance_held V
        (rh_cell_sup (rh_resonance_params_kcom p)
                     (rh_resonance_setup_walls s i)) n x /\
      rh_resonance_held V
        (rh_cell_sup (rh_resonance_params_kcom p)
                     (rh_resonance_setup_walls s j)) n y /\
      (!m a e. m IN rh_resonance_params_bin p /\ a < n /\
               e IN rh_view_carrier V
               ==> z m a e IN ring_carrier r) /\
      (!a e. a < n /\ e IN rh_view_carrier V
             ==> ring_sum r (rh_resonance_params_bin p) (\m. z m a e) =
                 ring_mul r (x a e) (y a e)) /\
      (!m. m IN rh_resonance_params_bin p
           ==> rh_resonance_held V
                 (rh_cell_sup (rh_resonance_params_kcom p)
                              (rh_resonance_setup_walls s m)) n (z m)) /\
      rh_resonance_params_bin_retain p i j l (d + 1)
      ==> rh_resonance_derived r p V n s (d + 1) (h + 1) (z l)) /\
  (!(r:R ring) (p:num#real) (V:(real^2)view) (n:num)
    (s:(R)rh_resonance_setup) d h (x:num->idx->R) (y:num->idx->R).
      rh_resonance_derived r p V n s d h x /\
      (!a e. a < n /\ e IN rh_view_carrier V ==> y a e = x a e)
      ==> rh_resonance_derived r p V n s d h y)`;;
