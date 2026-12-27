(* ========================================================================= *)
(* Controller operations. The action of the genuine controller permutation   *)
(* on formal vectors respects congruences; modulo the graded ideal it also   *)
(* commutes with taking representatives (matching near the tangent with a    *)
(* buffer absorbing the small horizontal perturbation of the controller).    *)
(*                                                                           *)
(*   rh_resonance_tangent_act q Es r iota n pm                               *)
(*                               the action of the controller pm on vectors  *)
(*   rh_resonance_tangent_sig_scramble Es n pm x                             *)
(*                               rh_resonance_scramble pm x as an element of *)
(*                               the ring of signals                         *)
(*   rh_resonance_tangent_col q Es iota n pm j                               *)
(*                               column j of the controller                  *)
(*   rh_resonance_tangent_perm_wall q p Es iota has n pm                     *)
(*                               every column has depth                      *)
(*                               rh_resonance_tangent_ctrl p                 *)
(*   RH_RESONANCE_TANGENT_ACT_INV, _ACT_LIFT, _PERM_WALL_INV,                *)
(*   _PERM_WALL_TIGHT, _PERM_WALL_HIGH, _TIGHT_ACTION, _CONG_ACTION,         *)
(*   _READY_ACTION                                                           *)
(*                                                                           *)
(* Encoding: as in RH/rh_resonance_tangent_split.ml (a depth model is the    *)
(* data (r, iota, has) with rh_probes_depth q Es r iota has, label set       *)
(* Es:E->bool; the ring of vectors is rh_resonance_tangent_vec r n, the      *)
(* ring of signals is rh_resonance_tangent_sig_ring q Es n).                 *)
(* - A controller is pm:E->num->num with pm e permuting the lanes for        *)
(*   e IN Es (a hypothesis); its inverse is \e. inverse (pm e).              *)
(* - rh_resonance_tangent_act is rh_resonance_scramble_over                  *)
(*   (RH/rh_resonance_sig.ml) with the map f to iota of the restriction of   *)
(*   f to Es (the signals are the functions restricted to Es); it is a       *)
(*   function on lane vectors num->A. RH_RESONANCE_TANGENT_ACT_INV: the      *)
(*   actions of pm and of its inverse are mutually inverse ring              *)
(*   isomorphisms of the ring of vectors.                                    *)
(* - rh_resonance_tangent_sig_scramble Es n pm x is the restriction of       *)
(*   rh_resonance_scramble pm x to the lanes and to Es (so that it is again  *)
(*   in the ring of signals).                                                *)
(* - The column entries are iota of the restricted permutation entries       *)
(*   rh_resonance_perm_entry (integer_mod_ring q) pm a j on the lanes        *)
(*   a < n; rh_resonance_tangent_ctrl p and rh_resonance_tangent_ctrl_zone p *)
(*   are those of RH/rh_resonance_tangent_locate.ml; the complement of a     *)
(*   set of the plane is its difference from (:real^2).                      *)
(* - The theorems assume the depth model axioms, rh_resonance_params q p,    *)
(*   the tangent validity rh_resonance_tangent q p (rh_resonance_params_psi  *)
(*   q p) l, vectors in the carrier of the ring of vectors and signals in    *)
(*   the ring of signals. The lemmas RH_RESONANCE_TANGENT_ACTION_... are     *)
(*   internal.                                                               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_tangent_split.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The action of a controller and its columns.                               *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_tangent_act = new_definition
 `rh_resonance_tangent_act (q:num) (Es:E->bool) (r:A ring) (iota:(E->int)->A)
                           (n:num) (pm:E->num->num) =
    rh_resonance_scramble_over (integer_mod_ring q) r n
      (\f. iota (RESTRICTION Es f)) pm`;;

let rh_resonance_tangent_sig_scramble = new_definition
 `rh_resonance_tangent_sig_scramble (Es:E->bool) (n:num) (pm:E->num->num)
                                    (x:num->E->int) =
    RESTRICTION {a:num | a < n}
      (\a. RESTRICTION Es (rh_resonance_scramble pm x a))`;;

let rh_resonance_tangent_col = new_definition
 `rh_resonance_tangent_col (q:num) (Es:E->bool) (iota:(E->int)->A) (n:num)
                           (pm:E->num->num) (j:num) =
    RESTRICTION {a:num | a < n}
      (\a. iota (RESTRICTION Es
                   (rh_resonance_perm_entry (integer_mod_ring q) pm a j)))`;;

let rh_resonance_tangent_perm_wall = new_definition
 `rh_resonance_tangent_perm_wall (q:num) (p:num#real) (Es:E->bool)
     (iota:(E->int)->A) (has:A->(real^2->real)->bool) (n:num)
     (pm:E->num->num) <=>
    !j. j < n
        ==> rh_resonance_tangent_deep p has n
              (rh_resonance_tangent_col q Es iota n pm j)
              (rh_resonance_tangent_ctrl p)`;;

let RH_RESONANCE_TANGENT_ACTION_PH_HOM = prove
 (`!q (Es:E->bool) (r:A ring) iota has.
        rh_probes_depth q Es r iota has
        ==> ring_homomorphism (product_ring (:E) (\e. integer_mod_ring q),r)
                              (\f. iota (RESTRICTION Es f))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_probes_depth] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\f. (iota:(E->int)->A) (RESTRICTION Es f)) =
                iota o RESTRICTION Es`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `rh_probes_signal_ring q (Es:E->bool)` THEN
  ASM_REWRITE_TAC[rh_probes_signal_ring; RING_HOMOMORPHISM_COMPONENTWISE; SUBSET;
    FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `e:E` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_PRODUCT_PROJECTION]);;

let RH_RESONANCE_TANGENT_ACTION_ENTRY_EQ = prove
 (`!(R:R ring) (Es:E->bool) f g a j.
        (!e. e IN Es ==> f e = g e)
        ==> RESTRICTION Es (rh_resonance_perm_entry R f a j) =
            RESTRICTION Es (rh_resonance_perm_entry R g a j)`,
  SIMP_TAC[RESTRICTION_EXTENSION; rh_resonance_perm_entry]);;

let RH_RESONANCE_TANGENT_ACTION_ACT_CONGR = prove
 (`!q (Es:E->bool) (r:A ring) iota n pm pm'.
        (!e. e IN Es ==> pm e = pm' e)
        ==> rh_resonance_tangent_act q Es r iota n pm =
            rh_resonance_tangent_act q Es r iota n pm'`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_resonance_tangent_act; FUN_EQ_THM;
              rh_resonance_scramble_over] THEN
  GEN_TAC THEN SUBGOAL_THEN
   `!i j. RESTRICTION (Es:E->bool)
            (rh_resonance_perm_entry (integer_mod_ring q) (pm:E->num->num) i j) =
          RESTRICTION Es (rh_resonance_perm_entry (integer_mod_ring q) pm' i j)`
   (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN ASM_MESON_TAC[RH_RESONANCE_TANGENT_ACTION_ENTRY_EQ]]);;

let RH_RESONANCE_TANGENT_ACT_INV = prove
 (`!q (Es:E->bool) (r:A ring) iota has n pm.
        rh_probes_depth q Es r iota has /\
        (!e. e IN Es ==> pm e permutes {j | j < n})
        ==> ring_isomorphisms (rh_resonance_tangent_vec r n,
                               rh_resonance_tangent_vec r n)
              (rh_resonance_tangent_act q Es r iota n pm,
               rh_resonance_tangent_act q Es r iota n (\e. inverse (pm e)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_resonance_tangent_act q Es (r:A ring) iota n pm =
  rh_resonance_tangent_act q Es r iota n
    (\e. if e IN Es then (pm:E->num->num) e else I) /\
  rh_resonance_tangent_act q Es r iota n (\e. inverse (pm e)) =
  rh_resonance_tangent_act q Es r iota n
    (\e. inverse (if e IN Es then (pm:E->num->num) e else I))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_ACTION_ACT_CONGR];
  ALL_TAC] THEN
  ASM_SMT_TAC[rh_resonance_tangent_act; rh_resonance_tangent_vec;
    RH_RESONANCE_SCRAMBLE_OVER_INV; RH_RESONANCE_TANGENT_ACTION_PH_HOM;
      PERMUTES_I]);;

let RH_RESONANCE_TANGENT_ACT_LIFT = prove
 (`!q (Es:E->bool) (r:A ring) iota has n pm x.
        rh_probes_depth q Es r iota has /\
        (!e. e IN Es ==> pm e permutes {j | j < n}) /\
        x IN ring_carrier (rh_resonance_tangent_sig_ring q Es n)
        ==> rh_resonance_tangent_act q Es r iota n pm
              (rh_resonance_tangent_lift iota n x) =
            rh_resonance_tangent_lift iota n
              (rh_resonance_tangent_sig_scramble Es n pm x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_resonance_tangent_act q Es (r:A ring) iota n pm =
  rh_resonance_tangent_act q Es r iota n
    (\e. if e IN Es then (pm:E->num->num) e else I)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RH_RESONANCE_TANGENT_ACTION_ACT_CONGR THEN SIMP_TAC[];
  ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a < n ==> (x:num->E->int) a IN
                cartesian_product Es (\e. ring_carrier (integer_mod_ring q))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_resonance_tangent_sig_ring; rh_probes_signal_ring; PRODUCT_RING;
                IN_CARTESIAN_PRODUCT];
  ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
  [`integer_mod_ring q`; `r:A ring`; `n:num`;
   `\f. (iota:(E->int)->A) (RESTRICTION Es f)`;
   `\e. if e IN Es then (pm:E->num->num) e else I`;
   `\a (e:E). if e IN Es then (x:num->E->int) a e
              else ring_0 (integer_mod_ring q)`]
  RH_RESONANCE_MAP_SCRAMBLE)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_ACTION_PH_HOM; PERMUTES_I; RING_0;
     IN_CARTESIAN_PRODUCT];
  ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION {i | i < n}
   (\i. (iota:(E->int)->A)
        (RESTRICTION Es (\e. if e IN Es then (x:num->E->int) i e
                             else ring_0 (integer_mod_ring q)))) =
  rh_resonance_tangent_lift iota n x`
  SUBST1_TAC THENL
   [REWRITE_TAC[rh_resonance_tangent_lift; RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN ASM_SMT_TAC[IN;
    IN_EXTENSIONAL_UNDEFINED];
  ALL_TAC] THEN
  REWRITE_TAC[rh_resonance_tangent_act] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[rh_resonance_tangent_lift; rh_resonance_tangent_sig_scramble;
            RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED; IN_ELIM_THM] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[RESTRICTION_EXTENSION; RH_RESONANCE_SCRAMBLE_APPLY]);;

(* ------------------------------------------------------------------------- *)
(* Depth of the controller entries.                                          *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_TANGENT_ACTION_COL_IN = prove
 (`!q (Es:E->bool) (r:A ring) iota has n pm j.
        rh_probes_depth q Es r iota has
        ==> rh_resonance_tangent_col q Es iota n pm j IN
            ring_carrier (rh_resonance_tangent_vec r n)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[rh_resonance_tangent_col; rh_resonance_tangent_vec; PRODUCT_RING;
    IN_CARTESIAN_PRODUCT; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
    RESTRICTION_DEFINED] THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
    [`integer_mod_ring q`; `r:A ring`;
     `\f. (iota:(E->int)->A) (RESTRICTION Es f)`; `pm:E->num->num`;
     `a:num`; `j:num`] RH_RESONANCE_MAT_IN)) THEN
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_ACTION_PH_HOM]);;

let RH_RESONANCE_TANGENT_ACTION_CONST_IN = prove
 (`!(r:A ring) n x j.
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\ j < n
        ==> RESTRICTION {a:num | a < n} (\a. x j) IN
            ring_carrier (rh_resonance_tangent_vec r n)`,
  ASM_SMT_TAC[rh_resonance_tangent_vec; PRODUCT_RING; IN_CARTESIAN_PRODUCT; IN;
    RESTRICTION_IN_EXTENSIONAL; RESTRICTION_DEFINED]);;

let RH_RESONANCE_TANGENT_PERM_WALL_INV = prove
 (`!q (p:num#real) (Es:E->bool) (r:A ring) iota has n pm.
        rh_probes_depth q Es r iota has /\
        (!e. e IN Es ==> pm e permutes {j | j < n}) /\
        rh_resonance_tangent_perm_wall q p Es iota has n pm
        ==> rh_resonance_tangent_perm_wall q p Es iota has n
              (\e. inverse (pm e))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_resonance_tangent_perm_wall; rh_resonance_tangent_deep;
            rh_resonance_tangent_col] THEN
  STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `RESTRICTION Es (rh_resonance_perm_entry (integer_mod_ring q)
                    (\e. inverse ((pm:E->num->num) e)) a j) =
  RESTRICTION Es (rh_resonance_perm_entry (integer_mod_ring q) pm j a)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RESTRICTION_EXTENSION; rh_resonance_perm_entry;
     PERMUTES_INVERSE_INVERSE; PERMUTES_INVERSE_EQ];
  ALL_TAC] THEN
  ASM_SMT_TAC[RESTRICTION_DEFINED]);;

let RH_RESONANCE_TANGENT_PERM_WALL_TIGHT = prove
 (`!q (p:num#real) (l:real#real#real) (Es:E->bool) (r:A ring) iota has n pm
    j.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        (!e. e IN Es ==> pm e permutes {j | j < n}) /\
        rh_resonance_tangent_perm_wall q p Es iota has n pm /\ j < n
        ==> rh_resonance_tangent_tight p l has 0 n
              (rh_resonance_tangent_col q Es iota n pm j)
              (rh_resonance_tangent_ctrl_zone p)`,
  ASM_SMT_TAC[rh_resonance_tangent_tight; RH_RESONANCE_TANGENT_DEEP_MONO;
    RH_RESONANCE_TANGENT_ACTION_COL_IN; rh_resonance_tangent_perm_wall;
    RH_RESONANCE_TANGENT_ASK_ON; RH_RESONANCE_TANGENT_ASK_OFF;
    RH_RESONANCE_TANGENT_CTRL_DOMINATES;
    RH_RESONANCE_TANGENT_CTRL_DOMINATES_PRIME]);;

let RH_RESONANCE_TANGENT_PERM_WALL_HIGH = prove
 (`!q (p:num#real) (Es:E->bool) (r:A ring) iota has n pm j.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        (!e. e IN Es ==> pm e permutes {j | j < n}) /\
        rh_resonance_tangent_perm_wall q p Es iota has n pm /\ j < n
        ==> rh_resonance_tangent_high p has n
              (rh_resonance_tangent_col q Es iota n pm j)
              ((:real^2) DIFF rh_resonance_tangent_ctrl_zone p)`,
  REPEAT STRIP_TAC THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_DEEP_HIGH THEN
                        EXISTS_TAC `rh_resonance_tangent_ctrl p` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_ACTION_COL_IN];
  ASM_SMT_TAC[rh_resonance_tangent_perm_wall];
  REWRITE_TAC[IN_DIFF; IN_UNIV; rh_resonance_tangent_ctrl_zone; IN_ELIM_THM;
              REAL_NOT_LT]]);;

(* ------------------------------------------------------------------------- *)
(* The action on tight vectors, congruences and representatives.             *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_TANGENT_ACTION_ACT_HOM = prove
 (`!q (Es:E->bool) (r:A ring) iota has n pm.
        rh_probes_depth q Es r iota has /\
        (!e. e IN Es ==> pm e permutes {j | j < n})
        ==> ring_homomorphism (rh_resonance_tangent_vec r n,
                               rh_resonance_tangent_vec r n)
              (rh_resonance_tangent_act q Es r iota n pm)`,
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_ACT_INV; ring_isomorphisms]);;

let RH_RESONANCE_TANGENT_ACTION_ACT_EQ = prove
 (`!q (Es:E->bool) (r:A ring) iota has n pm x.
        rh_probes_depth q Es r iota has /\
        x IN ring_carrier (rh_resonance_tangent_vec r n)
        ==> rh_resonance_tangent_act q Es r iota n pm x =
            ring_sum (rh_resonance_tangent_vec r n) {j | j < n}
              (\j. ring_mul (rh_resonance_tangent_vec r n)
                     (rh_resonance_tangent_col q Es iota n pm j)
                     (RESTRICTION {a:num | a < n} (\a. x j)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `{a:num | a < n}` THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_resonance_tangent_act; rh_resonance_scramble_over;
                RESTRICTION_IN_EXTENSIONAL];
    ASM_SMT_TAC[RING_SUM; rh_resonance_tangent_vec; PRODUCT_RING;
      IN_CARTESIAN_PRODUCT; IN];
    X_GEN_TAC `a:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[rh_resonance_tangent_act; RH_RESONANCE_SCRAMBLE_OVER_APPLY] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RH_RESONANCE_TANGENT_VEC_SUM_LANE o
      rand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_MUL; RH_RESONANCE_TANGENT_ACTION_COL_IN;
                  RH_RESONANCE_TANGENT_ACTION_CONST_IN];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[IN_ELIM_THM; RH_RESONANCE_TANGENT_VEC_LANE;
      rh_resonance_tangent_col; RESTRICTION_DEFINED]]);;

let RH_RESONANCE_TANGENT_ACTION_SIG_SCRAMBLE_IN = prove
 (`!q (Es:E->bool) n pm x.
        (!e. e IN Es ==> pm e permutes {j | j < n}) /\
        x IN ring_carrier (rh_resonance_tangent_sig_ring q Es n)
        ==> rh_resonance_tangent_sig_scramble Es n pm x IN
            ring_carrier (rh_resonance_tangent_sig_ring q Es n)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_resonance_tangent_sig_ring; rh_probes_signal_ring;
    rh_resonance_tangent_sig_scramble; PRODUCT_RING; IN_CARTESIAN_PRODUCT;
    REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  SIMP_TAC[RESTRICTION_DEFINED; IN_ELIM_THM; RH_RESONANCE_SCRAMBLE_APPLY] THEN
  ASM_SMT_TAC[IN; RESTRICTION_IN_EXTENSIONAL; PERMUTES_IN_IMAGE;
    PERMUTES_INVERSE]);;

let RH_RESONANCE_TANGENT_ACTION_HIGH_BUFFER = prove
 (`!q (p:num#real) (l:real#real#real) (Es:E->bool) (r:A ring) iota has i n
    pm x.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        (!e. e IN Es ==> pm e permutes {j | j < n}) /\ 1 <= i /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_high p has n x (rh_resonance_tangent_strip p l i) /\
        rh_resonance_tangent_perm_wall q p Es iota has n pm
        ==> rh_resonance_tangent_high p has n
              (rh_resonance_tangent_act q Es r iota n pm x)
              (rh_resonance_tangent_buffer p l i)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_RESONANCE_TANGENT_ACTION_ACT_EQ; rh_resonance_tangent_high] THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_DEEP_SUM THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `rh_resonance_tangent_col q (Es:E->bool) (iota:(E->int)->A) n
      (pm:E->num->num) j IN
    ring_carrier (rh_resonance_tangent_vec (r:A ring) n) /\
    RESTRICTION {a:num | a < n} (\a. (x:num->A) j) IN
    ring_carrier (rh_resonance_tangent_vec r n)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_RESONANCE_TANGENT_ACTION_COL_IN;
                  RH_RESONANCE_TANGENT_ACTION_CONST_IN];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  REWRITE_TAC[GSYM rh_resonance_tangent_high] THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_HIGH_MUL THEN
  MAP_EVERY EXISTS_TAC [`(:real^2) DIFF rh_resonance_tangent_ctrl_zone p`;
                        `rh_resonance_tangent_strip p l i`] THEN
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_PERM_WALL_HIGH; rh_resonance_tangent_high;
    rh_resonance_tangent_deep; RESTRICTION_DEFINED;
      RH_RESONANCE_TANGENT_BUFFER_SHIFT]);;

let RH_RESONANCE_TANGENT_ACTION_SUB_SUB = prove
 (`!(V:B ring) a b c.
        a IN ring_carrier V /\ b IN ring_carrier V /\ c IN ring_carrier V
        ==> ring_sub V a b = ring_sub V (ring_sub V c b) (ring_sub V c a)`,
  RING_TAC);;

let RH_RESONANCE_TANGENT_TIGHT_ACTION = prove
 (`!q (p:num#real) (l:real#real#real) (Es:E->bool) (r:A ring) iota has i n
    pm x S S'.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        (!e. e IN Es ==> pm e permutes {j | j < n}) /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_tight p l has i n x S /\
        rh_resonance_tangent_perm_wall q p Es iota has n pm /\
        (!P Q. P IN rh_resonance_tangent_ctrl_zone p /\ Q IN S ==> P + Q IN S')
        ==> rh_resonance_tangent_tight p l has i n
              (rh_resonance_tangent_act q Es r iota n pm x) S'`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_RESONANCE_TANGENT_ACTION_ACT_EQ] THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_TIGHT_SUM THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `rh_resonance_tangent_col q (Es:E->bool) (iota:(E->int)->A) n
     (pm:E->num->num) j IN
  ring_carrier (rh_resonance_tangent_vec (r:A ring) n) /\
  RESTRICTION {a:num | a < n} (\a. (x:num->A) j) IN
  ring_carrier (rh_resonance_tangent_vec r n)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_RESONANCE_TANGENT_ACTION_COL_IN;
                RH_RESONANCE_TANGENT_ACTION_CONST_IN];
  ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `Es:E->bool`; `r:A ring`; `iota:(E->int)->A`;
               `has:A->(real^2->real)->bool`; `p:num#real`;
               `l:real#real#real`; `0`; `i:num`; `n:num`;
               `rh_resonance_tangent_col q (Es:E->bool) (iota:(E->int)->A) n
                  (pm:E->num->num) j`;
               `RESTRICTION {a:num | a < n} (\a. (x:num->A) j)`;
               `rh_resonance_tangent_ctrl_zone p`; `S:real^2->bool`;
               `S':real^2->bool`] RH_RESONANCE_TANGENT_TIGHT_MUL) THEN
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_PERM_WALL_TIGHT; rh_resonance_tangent_tight;
    rh_resonance_tangent_deep; RESTRICTION_DEFINED]);;

let RH_RESONANCE_TANGENT_CONG_ACTION = prove
 (`!q (p:num#real) (l:real#real#real) (Es:E->bool) (r:A ring) iota has i n
    pm x y.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        (!e. e IN Es ==> pm e permutes {j | j < n}) /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        y IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_cong r p l has i n x y /\
        rh_resonance_tangent_perm_wall q p Es iota has n pm
        ==> rh_resonance_tangent_cong r p l has i n
              (rh_resonance_tangent_act q Es r iota n pm x)
              (rh_resonance_tangent_act q Es r iota n pm y)`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `rh_resonance_tangent_cong r p l has i n (x:num->A) y` THEN
  REWRITE_TAC[rh_resonance_tangent_cong] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (rh_resonance_tangent_vec r n,rh_resonance_tangent_vec r n)
    (rh_resonance_tangent_act q (Es:E->bool) (r:A ring) iota n pm)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_TANGENT_ACTION_ACT_HOM]; ALL_TAC] THEN
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_TIGHT_ACTION; RING_HOMOMORPHISM_SUB;
    RING_SUB]);;

let RH_RESONANCE_TANGENT_READY_ACTION = prove
 (`!q (p:num#real) (l:real#real#real) (Es:E->bool) (r:A ring) iota has i n
    pm x.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        (!e. e IN Es ==> pm e permutes {j | j < n}) /\
        x IN ring_carrier (rh_resonance_tangent_sig_ring q Es n) /\
        rh_resonance_tangent_ready q p iota has n i x /\
        rh_resonance_tangent_ready q p iota has n i
          (rh_resonance_tangent_sig_scramble Es n pm x) /\
        rh_resonance_tangent_perm_wall q p Es iota has n pm
        ==> rh_resonance_tangent_cong r p l has i n
              (rh_resonance_tangent_rep q r iota has p l i n
                 (rh_resonance_tangent_sig_scramble Es n pm x))
              (rh_resonance_tangent_act q Es r iota n pm
                 (rh_resonance_tangent_rep q r iota has p l i n x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_resonance_tangent_sig_scramble (Es:E->bool) n pm x IN
    ring_carrier (rh_resonance_tangent_sig_ring q Es n) /\
    1 <= i /\ i <= rh_resonance_params_k p`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_TANGENT_ACTION_SIG_SCRAMBLE_IN] THEN
    ASM_MESON_TAC[rh_resonance_tangent_ready];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (rh_resonance_tangent_vec r n,rh_resonance_tangent_vec r n)
     (rh_resonance_tangent_act q (Es:E->bool) (r:A ring) iota n pm)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_TANGENT_ACTION_ACT_HOM]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_TIGHT_PATCH THEN
  EXISTS_TAC `rh_resonance_tangent_buffer p l i` THEN
  ASM_SIMP_TAC[RH_RESONANCE_TANGENT_REP_IN] THEN REPEAT CONJ_TAC THENL
   [RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_TIGHT_ENLARGE THEN
    EXISTS_TAC `rh_resonance_tangent_zone p l i` THEN
    ASM_SIMP_TAC[RH_RESONANCE_TANGENT_REP_IN; RH_RESONANCE_TANGENT_ZONE_BUFFER;
                 RH_RESONANCE_TANGENT_READY_TIGHT];
    RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_TIGHT_ACTION THEN
    EXISTS_TAC `rh_resonance_tangent_zone p l i` THEN
    ASM_SIMP_TAC[RH_RESONANCE_TANGENT_REP_IN; RH_RESONANCE_TANGENT_READY_TIGHT] THEN
    ASM_MESON_TAC[RH_RESONANCE_TANGENT_CTRL_ADD_BUFFER];
    ASM_MESON_TAC[RH_RESONANCE_TANGENT_BUFFER_PAID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (rh_resonance_tangent_vec r n)
      (rh_resonance_tangent_rep q (r:A ring) iota has p l i n
         (rh_resonance_tangent_sig_scramble (Es:E->bool) n pm x))
      (rh_resonance_tangent_act q Es r iota n pm
         (rh_resonance_tangent_rep q r iota has p l i n x)) =
    ring_sub (rh_resonance_tangent_vec r n)
      (rh_resonance_tangent_act q Es r iota n pm
         (rh_resonance_tangent_rem q r iota has p l i n x))
      (rh_resonance_tangent_rem q r iota has p l i n
         (rh_resonance_tangent_sig_scramble Es n pm x))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[rh_resonance_tangent_rem; RING_HOMOMORPHISM_SUB;
     RH_RESONANCE_TANGENT_ACT_LIFT; RH_RESONANCE_TANGENT_REP_IN;
     RH_RESONANCE_TANGENT_SPLIT_LIFT_IN; RH_RESONANCE_TANGENT_ACTION_SUB_SUB];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_resonance_tangent_high; RH_RESONANCE_TANGENT_DEEP_SUB;
    RH_RESONANCE_TANGENT_REP_IN; RH_RESONANCE_TANGENT_ACTION_HIGH_BUFFER;
    RH_RESONANCE_TANGENT_READY_REM_HIGH; RH_RESONANCE_TANGENT_HIGH_RESTRICT;
    RH_RESONANCE_TANGENT_BUFFER_STRIP]);;
