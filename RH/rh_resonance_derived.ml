(* ========================================================================= *)
(* Main nodes of an abstract pulse. Every run vector is derived at its       *)
(* stage degree, with height at most three times the degree; similar facts   *)
(* for the branch packets.                                                   *)
(*                                                                           *)
(*   RH_RESONANCE_DERIVED_POS, _HELD, _NEG, _ADD, _SUM, _GAP_DOWN            *)
(*   RH_RESONANCE_DERIVED_TYPED (derived signals take values in the ring on  *)
(*                              the lanes and labels)                        *)
(*   RH_RESONANCE_SETUP_DERIVED_B                                            *)
(*   RH_RESONANCE_BRANCH_VALID_DERIVED_X, _Y, _W, _OUT                       *)
(*   RH_RESONANCE_FORK_VALID_DERIVED_RAW                                     *)
(*   RH_RESONANCE_RUN_DERIVED_U, _A, RH_RESONANCE_RUN_DERIVED,               *)
(*   RH_RESONANCE_RUN_DERIVED_RAW, RH_RESONANCE_PULSE_DERIVED                *)
(*                                                                           *)
(* Encoding: as in RH/rh_resonance_circuit.ml (signals num->idx->R on the    *)
(* lanes a < n and the labels of V, ring r:R ring, pointwise operations;     *)
(* the negative of x is \a e. ring_neg r (x a e); sums over a finite index   *)
(* set are ring_sum over a FINITE set t:I->bool; the order of cells is       *)
(* SUBSET, as in rh_resonance_params_kcom p SUBSET U; bins are elements of   *)
(* rh_resonance_params_bin p). The setup validity                            *)
(* rh_resonance_setup r p V n s is a hypothesis where the proof uses the     *)
(* conditions on s or the typing of derived signals (ring identities need    *)
(* values in the carrier); RH_RESONANCE_PULSE_DERIVED assumes                *)
(* rh_resonance_params q p (for RH_RESONANCE_PARAMS_K_POS).                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 34 of the 35 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_resonance_circuit_ops.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The derived closure.                                                      *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_DERIVED_ZERO_LEMMA = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s d h.
        0 < d ==> rh_resonance_derived r p V n s d h (\a e. ring_0 r)`,
  REWRITE_TAC[RH_RESONANCE_DERIVED_RULES]);;

let RH_RESONANCE_DERIVED_SUB_LEMMA = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s d h x y.
        rh_resonance_derived r p V n s d h x /\
        rh_resonance_derived r p V n s d h y
        ==> rh_resonance_derived r p V n s d h
              (\a e. ring_sub r (x a e) (y a e))`,
  REWRITE_TAC[RH_RESONANCE_DERIVED_RULES]);;

let RH_RESONANCE_DERIVED_CONGR_LEMMA = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s d h x y.
        rh_resonance_derived r p V n s d h x /\
        (!a e. a < n /\ e IN rh_view_carrier V ==> y a e = x a e)
        ==> rh_resonance_derived r p V n s d h y`,
  MATCH_ACCEPT_TAC(el 8 (CONJUNCTS RH_RESONANCE_DERIVED_RULES)));;

let RH_RESONANCE_DERIVED_MONO_LEMMA = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s d h h' x.
        rh_resonance_derived r p V n s d h x /\ h <= h'
        ==> rh_resonance_derived r p V n s d h' x`,
  MATCH_ACCEPT_TAC(el 1 (CONJUNCTS RH_RESONANCE_DERIVED_RULES)));;

let RH_RESONANCE_DERIVED_GAP_LEMMA = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s d h x u a.
        rh_resonance_derived r p V n s d h x /\ rh_resonance_gap r p V n x u a
        ==> rh_resonance_derived r p V n s d h u`,
  MATCH_ACCEPT_TAC(el 5 (CONJUNCTS RH_RESONANCE_DERIVED_RULES)));;

let RH_RESONANCE_DERIVED_PERM_LEMMA = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s d h x (pm:idx->num->num).
        rh_resonance_derived r p V n s d h x /\
        (!e. e IN rh_view_carrier V ==> pm e permutes {j | j < n}) /\
        rh_view_holds_on (rh_view_center V) (rh_resonance_params_s p) pm
        ==> rh_resonance_derived r p V n s d (h + 1)
              (rh_resonance_scramble pm x)`,
  MATCH_ACCEPT_TAC(el 4 (CONJUNCTS RH_RESONANCE_DERIVED_RULES)));;

let RH_RESONANCE_DERIVED_INVERSE_LANE = prove
 (`!(pm:idx->num->num) n e a.
        pm e permutes {j | j < n} /\ a < n ==> inverse (pm e) a < n`,
  MATCH_ACCEPT_TAC RH_RESONANCE_BUILD_INVERSE_LANE);;

let RH_RESONANCE_DERIVED_TYPED_LEMMA = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s d h x.
        rh_resonance_derived r p V n s d h x
        ==> rh_resonance_setup r p V n s
            ==> !a e. a < n /\ e IN rh_view_carrier V
                      ==> x a e IN ring_carrier r`,
  MATCH_MP_TAC RH_RESONANCE_DERIVED_INDUCT THEN ASM_SIMP_TAC[rh_resonance_setup; RING_0;
    RING_SUB; rh_resonance_scramble; RH_RESONANCE_DERIVED_INVERSE_LANE;
    rh_resonance_gap]);;

let RH_RESONANCE_DERIVED_HELD_CONGR = prove
 (`!(V:(real^2)view) U n (x:num->idx->R) y.
        rh_resonance_held V U n x /\
        (!a e. a < n /\ e IN rh_view_carrier V ==> y a e = x a e)
        ==> rh_resonance_held V U n y`,
  MATCH_ACCEPT_TAC RH_RESONANCE_BUILD_HELD_CONGR);;

let RH_RESONANCE_DERIVED_HELD_LEMMA = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s d h x.
        rh_resonance_derived r p V n s d h x
        ==> rh_resonance_setup r p V n s
            ==> rh_resonance_held V (rh_resonance_params_kcom p) n x`,
  MATCH_MP_TAC RH_RESONANCE_DERIVED_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_resonance_setup] THEN
    ASM_SIMP_TAC[RH_RESONANCE_HELD_MONO; RH_RESONANCE_PARAMS_KCOM_LE_KIN];
    MESON_TAC[];
    REWRITE_TAC[RH_RESONANCE_HELD_ZERO];
    SMT_TAC[RH_RESONANCE_HELD_SUB];
    ASM_SMT_TAC[RH_RESONANCE_HELD_SCRAMBLE; RH_VIEW_HOLDS_ON_SUBSET;
      RH_RESONANCE_PARAMS_KCOM_LE_S];
    ASM_SMT_TAC[rh_resonance_gap; RH_RESONANCE_HELD_MONO; RH_RESONANCE_PARAMS_KCOM_LE_KUP];
    ASM_SMT_TAC[RH_RESONANCE_HELD_MONO; RH_CELL_LE_SUP];
    ASM_SMT_TAC[RH_RESONANCE_HELD_MONO; RH_CELL_LE_SUP];
    SMT_TAC[RH_RESONANCE_DERIVED_HELD_CONGR]]);;
let RH_RESONANCE_DERIVED_FAN_LEMMA = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s d h
    (z:rh_fan_bin->num->idx->R) i.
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
      ==> rh_resonance_derived r p V n s d h (z i)`,
  MATCH_ACCEPT_TAC(el 6 (CONJUNCTS RH_RESONANCE_DERIVED_RULES)));;

let RH_RESONANCE_DERIVED_FILTERED_LEMMA = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s d h (x:num->idx->R)
    (y:num->idx->R) (z:rh_fan_bin->num->idx->R) i j l.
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
      ==> rh_resonance_derived r p V n s (d + 1) (h + 1) (z l)`,
  MATCH_ACCEPT_TAC(el 7 (CONJUNCTS RH_RESONANCE_DERIVED_RULES)));;

let RH_RESONANCE_DERIVED_INPUT_LEMMA = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s.
      rh_resonance_derived r p V n s 1 0 (rh_resonance_setup_y s)`,
  REWRITE_TAC[RH_RESONANCE_DERIVED_RULES]);;

let RH_RESONANCE_DERIVED_SUP_MONO = prove
 (`!(K:real^2->bool) K' L. K SUBSET K' ==> rh_cell_sup K L SUBSET rh_cell_sup K' L`,
  ASM_SMT_TAC[rh_cell_sup; HULL_MONO]);;
let RH_RESONANCE_DERIVED_FINITE_BIN = prove
 (`!p:num#real. FINITE (rh_resonance_params_bin p)`,
  MATCH_ACCEPT_TAC RH_RESONANCE_CIRCUIT_MAP_FINITE_BIN);;

let RH_RESONANCE_DERIVED_POS = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s d h x.
        rh_resonance_derived r p V n s d h x ==> 0 < d`,
  MATCH_MP_TAC RH_RESONANCE_DERIVED_INDUCT THEN ASM_SMT_TAC[]);;

let RH_RESONANCE_DERIVED_TYPED = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s d h x.
        rh_resonance_setup r p V n s /\ rh_resonance_derived r p V n s d h x
        ==> !a e. a < n /\ e IN rh_view_carrier V ==> x a e IN ring_carrier r`,
  SMT_TAC[RH_RESONANCE_DERIVED_TYPED_LEMMA]);;

let RH_RESONANCE_DERIVED_HELD = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s d h x.
        rh_resonance_setup r p V n s /\ rh_resonance_derived r p V n s d h x
        ==> rh_resonance_held V (rh_resonance_params_kcom p) n x`,
  MESON_TAC[RH_RESONANCE_DERIVED_HELD_LEMMA]);;

let RH_RESONANCE_DERIVED_NEG = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s d h x.
        rh_resonance_setup r p V n s /\ rh_resonance_derived r p V n s d h x
        ==> rh_resonance_derived r p V n s d h (\a e. ring_neg r (x a e))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_RESONANCE_DERIVED_CONGR_LEMMA THEN
  EXISTS_TAC `\a e. ring_sub (r:R ring) (ring_0 r) ((x:num->idx->R) a e)` THEN
  ASM_SIMP_TAC[RH_RESONANCE_DERIVED_SUB_LEMMA; RH_RESONANCE_DERIVED_ZERO_LEMMA;
    RH_RESONANCE_DERIVED_POS; RING_SUB_LZERO; RH_RESONANCE_DERIVED_TYPED]);;

let RH_RESONANCE_DERIVED_ADD = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s d h x y.
        rh_resonance_setup r p V n s /\
        rh_resonance_derived r p V n s d h x /\
        rh_resonance_derived r p V n s d h y
        ==> rh_resonance_derived r p V n s d h
              (\a e. ring_add r (x a e) (y a e))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_RESONANCE_DERIVED_CONGR_LEMMA THEN
  EXISTS_TAC `\a e. ring_sub (r:R ring) ((x:num->idx->R) a e)
                      (ring_neg r ((y:num->idx->R) a e))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_RESONANCE_DERIVED_SUB_LEMMA THEN ASM_SMT_TAC[RH_RESONANCE_DERIVED_NEG];
    REPEAT STRIP_TAC THEN BETA_TAC THEN
    RING_TAC THEN
    ASM_SMT_TAC[RH_RESONANCE_DERIVED_TYPED]]);;

let RH_RESONANCE_DERIVED_SUM = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s d h (t:I->bool) z.
        rh_resonance_setup r p V n s /\ FINITE t /\ 0 < d /\
        (!i. i IN t ==> rh_resonance_derived r p V n s d h (z i))
        ==> rh_resonance_derived r p V n s d h
              (\a e. ring_sum r t (\i. z i a e))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`t:I->bool`,`t:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_CLAUSES; RH_RESONANCE_DERIVED_ZERO_LEMMA];
    MAP_EVERY X_GEN_TAC [`i:I`; `t:I->bool`] THEN STRIP_TAC THEN
    REPEAT DISCH_TAC THEN
    MATCH_MP_TAC RH_RESONANCE_DERIVED_CONGR_LEMMA THEN
    EXISTS_TAC `\a e. ring_add (r:R ring) ((z:I->num->idx->R) i a e)
                        (ring_sum r t (\j. z j a e))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_RESONANCE_DERIVED_ADD THEN REWRITE_TAC[ETA_AX] THEN
      ASM_SMT_TAC[];
      MAP_EVERY X_GEN_TAC [`b:num`; `e:idx`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(z:I->num->idx->R) i b e IN ring_carrier r` ASSUME_TAC THENL
       [ASM_SMT_TAC[RH_RESONANCE_DERIVED_TYPED];
        ASM_SIMP_TAC[RING_SUM_CLAUSES]]]]);;

let RH_RESONANCE_DERIVED_GAP_DOWN = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s d h x u a.
        rh_resonance_derived r p V n s d h x /\
        rh_resonance_gap r p V n x u a
        ==> rh_resonance_derived r p V n s d h a`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[rh_resonance_gap]) THEN
  MATCH_MP_TAC RH_RESONANCE_DERIVED_CONGR_LEMMA THEN
  EXISTS_TAC `\b e. ring_sub (r:R ring) ((x:num->idx->R) b e)
                      ((u:num->idx->R) b e)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_DERIVED_SUB_LEMMA; RH_RESONANCE_DERIVED_GAP_LEMMA];
    MAP_EVERY X_GEN_TAC [`b:num`; `e:idx`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`b:num`; `e:idx`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN RING_TAC]);;

let RH_RESONANCE_SETUP_DERIVED_B = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s.
        rh_resonance_setup r p V n s
        ==> rh_resonance_derived r p V n s 1 1 (rh_resonance_setup_b s)`,
  ASM_SMT_TAC[rh_resonance_setup_b; RH_RESONANCE_DERIVED_PERM_LEMMA;
    RH_RESONANCE_DERIVED_INPUT_LEMMA; rh_resonance_setup]);;

(* ------------------------------------------------------------------------- *)
(* Branch packets.                                                           *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_BRANCH_VALID_DERIVED_X = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s g U X Y h i.
        rh_resonance_branch_valid r p V n g (rh_resonance_setup_walls s) U X Y /\
        rh_resonance_params_kcom p SUBSET U /\
        rh_resonance_derived r p V n s 1 h X /\
        i IN rh_resonance_params_bin p
        ==> rh_resonance_derived r p V n s 1 h (rh_resonance_branch_x g i)`,
  ASM_SMT_TAC[rh_resonance_branch_valid; rh_resonance_branch_typed;
    RH_RESONANCE_DERIVED_FAN_LEMMA; RH_RESONANCE_DERIVED_CONGR_LEMMA;
    RH_RESONANCE_HELD_MONO; RH_RESONANCE_DERIVED_SUP_MONO]);;

let RH_RESONANCE_BRANCH_VALID_DERIVED_Y = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s g U X Y d h j.
        rh_resonance_branch_valid r p V n g (rh_resonance_setup_walls s) U X Y /\
        rh_resonance_derived r p V n s d h Y /\
        j IN rh_resonance_params_bin p
        ==> rh_resonance_derived r p V n s d h (rh_resonance_branch_y g j)`,
  ASM_SMT_TAC[rh_resonance_branch_valid; rh_resonance_branch_typed;
    RH_RESONANCE_DERIVED_FAN_LEMMA; RH_RESONANCE_DERIVED_CONGR_LEMMA;
    RH_RESONANCE_HELD_MONO; RH_RESONANCE_DERIVED_SUP_MONO;
    RH_RESONANCE_PARAMS_KCOM_LE_KUP]);;

let RH_RESONANCE_BRANCH_VALID_DERIVED_W = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s g U X Y d h i j l.
        rh_resonance_branch_valid r p V n g (rh_resonance_setup_walls s) U X Y /\
        rh_resonance_params_kcom p SUBSET U /\
        rh_resonance_derived r p V n s 1 h X /\
        rh_resonance_derived r p V n s d h Y /\
        i IN rh_resonance_params_bin p /\ j IN rh_resonance_params_bin p /\
        l IN rh_resonance_params_bin p /\
        rh_resonance_params_bin_retain p i j l (d + 1)
        ==> rh_resonance_derived r p V n s (d + 1) (h + 1)
              (rh_resonance_branch_w g i j l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN MP_TAC(CONJUNCT1 th)) THEN
  REWRITE_TAC[rh_resonance_branch_valid; rh_resonance_branch_typed] THEN
  STRIP_TAC THEN MATCH_MP_TAC RH_RESONANCE_DERIVED_FILTERED_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`rh_resonance_branch_x (g:(R)rh_resonance_branch) i`;
    `rh_resonance_branch_y (g:(R)rh_resonance_branch) j`;
    `i:rh_fan_bin`; `j:rh_fan_bin`] THEN
  ASM_SIMP_TAC[RH_RESONANCE_BRANCH_VALID_DERIVED_X;
               RH_RESONANCE_BRANCH_VALID_DERIVED_Y] THEN
  ASM_SMT_TAC[RH_RESONANCE_HELD_MONO; RH_RESONANCE_DERIVED_SUP_MONO;
    RH_RESONANCE_PARAMS_KCOM_LE_KUP]);;

let RH_RESONANCE_BRANCH_VALID_DERIVED_OUT = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s g U X Y d h.
        rh_resonance_setup r p V n s /\
        rh_resonance_branch_valid r p V n g (rh_resonance_setup_walls s) U X Y /\
        rh_resonance_params_kcom p SUBSET U /\
        rh_resonance_derived r p V n s 1 h X /\
        rh_resonance_derived r p V n s d h Y
        ==> rh_resonance_derived r p V n s (d + 1) (h + 1)
              (rh_resonance_branch_out r p g (d + 1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_branch_out] THEN
  MATCH_MP_TAC RH_RESONANCE_DERIVED_SUM THEN
  ASM_REWRITE_TAC[RH_RESONANCE_DERIVED_FINITE_BIN; ARITH_RULE `0 < d + 1`] THEN
  X_GEN_TAC `i:rh_fan_bin` THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_RESONANCE_DERIVED_SUM THEN
  ASM_REWRITE_TAC[RH_RESONANCE_DERIVED_FINITE_BIN; ARITH_RULE `0 < d + 1`] THEN
  X_GEN_TAC `j:rh_fan_bin` THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_RESONANCE_DERIVED_SUM THEN
  ASM_REWRITE_TAC[RH_RESONANCE_RETAINED_FINITE; ARITH_RULE `0 < d + 1`;
    RH_RESONANCE_MEM_RETAINED; ETA_AX] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_RESONANCE_BRANCH_VALID_DERIVED_W]);;

(* ------------------------------------------------------------------------- *)
(* Forks, runs and pulses.                                                   *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_FORK_VALID_DERIVED_RAW = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s f a v d h.
        rh_resonance_setup r p V n s /\
        rh_resonance_fork_valid r p V n f s a v /\
        rh_resonance_derived r p V n s 1 (h + 1) a /\
        rh_resonance_derived r p V n s d h v
        ==> rh_resonance_derived r p V n s (d + 1) (h + 3)
              (rh_resonance_fork_raw r p f (rh_resonance_setup_ctrl s) (d + 1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_resonance_fork_valid] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_resonance_derived (r:R ring) (p:num#real) (V:(real^2)view) n s 1 (h + 1)
      (rh_resonance_setup_y (s:(R)rh_resonance_setup))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_RESONANCE_DERIVED_MONO_LEMMA THEN EXISTS_TAC `0` THEN
    REWRITE_TAC[RH_RESONANCE_DERIVED_INPUT_LEMMA; LE_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_resonance_derived (r:R ring) (p:num#real) (V:(real^2)view) n s (d + 1) ((h + 1) + 1)
      (rh_resonance_branch_out r p
         (SND (f:(R)rh_resonance_branch#(R)rh_resonance_branch)) (d + 1))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_BRANCH_VALID_DERIVED_OUT; RH_RESONANCE_PARAMS_KCOM_LE_KDOWN;
      RH_RESONANCE_DERIVED_MONO_LEMMA];
    ALL_TAC] THEN
  REWRITE_TAC[rh_resonance_fork_raw] THEN
  MATCH_MP_TAC RH_RESONANCE_DERIVED_SUB_LEMMA THEN REWRITE_TAC[ETA_AX] THEN
  CONJ_TAC THEN MATCH_MP_TAC RH_RESONANCE_DERIVED_MONO_LEMMA THENL
   [EXISTS_TAC `((h + 1) + 1) + 1` THEN ASM_SMT_TAC[RH_RESONANCE_DERIVED_PERM_LEMMA;
     rh_resonance_setup; RH_RESONANCE_BRANCH_VALID_DERIVED_OUT;
       RH_RESONANCE_PARAMS_KCOM_LE_KIN; RH_RESONANCE_SETUP_HCTRL_INV; PERMUTES_INVERSE];
    ASM_SMT_TAC[]]);;

let RH_RESONANCE_RUN_DERIVED_U = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s u a d v.
        rh_resonance_setup r p V n s /\ rh_resonance_run r p V n s u a d v
        ==> rh_resonance_derived r p V n s 1 1 u`,
  ASM_SMT_TAC[RH_RESONANCE_DERIVED_GAP_LEMMA; RH_RESONANCE_SETUP_DERIVED_B;
    RH_RESONANCE_RUN_INITIAL]);;

let RH_RESONANCE_RUN_DERIVED_A = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s u a d v.
        rh_resonance_setup r p V n s /\ rh_resonance_run r p V n s u a d v
        ==> rh_resonance_derived r p V n s 1 1 a`,
  ASM_SMT_TAC[RH_RESONANCE_DERIVED_GAP_DOWN; RH_RESONANCE_SETUP_DERIVED_B;
    RH_RESONANCE_RUN_INITIAL]);;

let RH_RESONANCE_DERIVED_RUN_LEMMA = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s u a d v.
        rh_resonance_run r p V n s u a d v
        ==> rh_resonance_setup r p V n s
            ==> rh_resonance_derived r p V n s d (3 * d) v /\
                rh_resonance_gap r p V n (rh_resonance_setup_b s) u a`,
  MATCH_MP_TAC RH_RESONANCE_RUN_INDUCT THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_DERIVED_MONO_LEMMA; RH_RESONANCE_DERIVED_GAP_LEMMA;
     RH_RESONANCE_SETUP_DERIVED_B];
    REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RH_RESONANCE_DERIVED_GAP_LEMMA THEN
    MAP_EVERY EXISTS_TAC
     [`rh_resonance_fork_raw (r:R ring) (p:num#real)
         (f:(R)rh_resonance_branch#(R)rh_resonance_branch)
         (rh_resonance_setup_ctrl (s:(R)rh_resonance_setup)) (d + 1)`;
      `a':num->idx->R`] THEN
    ASM_REWRITE_TAC[ARITH_RULE `3 * (d + 1) = 3 * d + 3`] THEN
    ASM_SMT_TAC[RH_RESONANCE_FORK_VALID_DERIVED_RAW; RH_RESONANCE_DERIVED_MONO_LEMMA;
      RH_RESONANCE_DERIVED_GAP_DOWN; RH_RESONANCE_SETUP_DERIVED_B]]);;

let RH_RESONANCE_RUN_DERIVED = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s u a d v.
        rh_resonance_setup r p V n s /\ rh_resonance_run r p V n s u a d v
        ==> rh_resonance_derived r p V n s d (3 * d) v`,
  MESON_TAC[RH_RESONANCE_DERIVED_RUN_LEMMA]);;

let RH_RESONANCE_RUN_DERIVED_RAW = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n s u a d v f.
        rh_resonance_setup r p V n s /\ rh_resonance_run r p V n s u a d v /\
        rh_resonance_fork_valid r p V n f s a v
        ==> rh_resonance_derived r p V n s (d + 1) (3 * (d + 1))
              (rh_resonance_fork_raw r p f (rh_resonance_setup_ctrl s) (d + 1))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `3 * (d + 1) = 3 * d + 3`] THEN
  ASM_SMT_TAC[RH_RESONANCE_FORK_VALID_DERIVED_RAW; RH_RESONANCE_DERIVED_MONO_LEMMA;
    RH_RESONANCE_RUN_DERIVED_A; RH_RESONANCE_RUN_DERIVED]);;

let RH_RESONANCE_PULSE_DERIVED = prove
 (`!q (r:R ring) (p:num#real) (V:(real^2)view) n s out.
        rh_resonance_params q p /\ rh_resonance_setup r p V n s /\
        rh_resonance_pulse r p V n s out
        ==> rh_resonance_derived r p V n s (rh_resonance_params_k p)
              (3 * rh_resonance_params_k p) out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_resonance_pulse; rh_resonance_fork_final] THEN
  STRIP_TAC THEN MATCH_MP_TAC RH_RESONANCE_DERIVED_CONGR_LEMMA THEN
  EXISTS_TAC `rh_resonance_fork_raw (r:R ring) (p:num#real)
                (f:(R)rh_resonance_branch#(R)rh_resonance_branch)
                (rh_resonance_setup_ctrl (s:(R)rh_resonance_setup))
                (rh_resonance_params_k p)` THEN
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_K_POS; RH_RESONANCE_RUN_DERIVED_RAW]);;
