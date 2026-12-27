(* ========================================================================= *)
(* The propagation induction. A propagator is an invariant good i x U        *)
(* (attaining the target of degree i for the signal x throughout the region  *)
(* U of the momentum plane) with the operations needed by the pulse circuit: *)
(* monotonicity and unions of regions, zero and differences, attainment by   *)
(* support alone outside the thin region of a holding cell                   *)
(* (RH_RESONANCE_PROPAGATE_WALL_FIELD), products at retained packets         *)
(* (RH_RESONANCE_PROPAGATE_MUL_FIELD) and products with 0/1 controller       *)
(* coefficients held on a wide cell (RH_RESONANCE_PROPAGATE_BIT_FIELD).      *)
(* Proved once: if the input attains the target, every derived signal of     *)
(* degree at most k attains it on its band                                   *)
(* (RH_RESONANCE_PROPAGATE_PROPAGATOR_PROPAGATE). Also three estimates on    *)
(* target-depth indicators shared by the knowledge and probe-depth variants  *)
(* (RH/rh_resonance_propagate_low.ml, RH/rh_resonance_propagate_probe.ml).   *)
(*                                                                           *)
(*   rh_resonance_propagate_thin p K       the thin region of the cell K     *)
(*   rh_resonance_propagate_wide p K       the cell K is wide                *)
(*   RH_RESONANCE_PROPAGATE_WIDE_STEP      a step of the band at a wide cell *)
(*   rh_resonance_propagate_propagator p w V r good                          *)
(*                                         good is a propagator              *)
(*   RH_RESONANCE_PROPAGATE_PROPAGATOR_PROPAGATE  the propagation induction  *)
(*   RH_RESONANCE_PROPAGATE_INDICATOR_WALL,                                  *)
(*   RH_RESONANCE_PROPAGATE_VIA_SMALL      the estimates on indicators       *)
(*                                                                           *)
(* Encoding (pulse parameters of RH/rh_resonance_params.ml, windows and      *)
(* bands of RH/rh_resonance_propagate_band.ml, circuits of                   *)
(* RH/rh_resonance_circuit.ml).                                              *)
(* - The parameters are p:num#real with rh_resonance_params q p; a window    *)
(*   is w:real#real with rh_resonance_propagate_window q p w, and its band   *)
(*   is rh_resonance_propagate_window_band p w i h. Cells K are sets with    *)
(*   rh_cell K, the support of K at P is rh_pl_fun (rh_cell_support K) P,    *)
(*   the first coordinate of P is P$1, holding on the center of V is         *)
(*   rh_view_holds_on (rh_view_center V); complements of plane sets are      *)
(*   differences.                                                            *)
(* - A propagator is the predicate rh_resonance_propagate_propagator on      *)
(*   good:num->(idx->R)->(real^2->bool)->bool, the conjunction of eight      *)
(*   laws (the projections are RH_RESONANCE_PROPAGATE_CONGR_FIELD,           *)
(*   _SUBSET_FIELD, _UNION_FIELD, _ZERO_FIELD, _SUB_FIELD, _WALL_FIELD,      *)
(*   _MUL_FIELD, _BIT_FIELD). The first law says that good depends only on   *)
(*   the values of the signal on the labels of V (a signal idx->R matters    *)
(*   only on rh_view_carrier V; the closure rh_resonance_derived of          *)
(*   RH/rh_resonance_circuit.ml has the matching rule). The ring is          *)
(*   r:R ring, and the signals are typed: the laws from _SUBSET_FIELD on     *)
(*   quantify over signals with values in ring_carrier r on the labels of    *)
(*   V. Zero, differences and products of signals are \e. ring_0 r,          *)
(*   \e. ring_sub r (x e) (y e), \e. ring_mul r (x e) (y e); a 0/1           *)
(*   coefficient z has z e = ring_0 r or z e = ring_1 r on the labels of V.  *)
(*   The cells A, B, K of the laws satisfy rh_cell.                          *)
(* - RH_RESONANCE_PROPAGATE_PROPAGATOR_PROPAGATE: the validity of p, w and   *)
(*   of the setup s is assumed (rh_resonance_params q p,                     *)
(*   rh_resonance_propagate_window q p w, rh_resonance_setup r p V n s);     *)
(*   the lanes are a < n.                                                    *)
(* - The indicator of f on U at P is the conditional                         *)
(*   (if P IN U then f P else &0).                                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 24 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_resonance_propagate_band.ml";;
needs "RH/rh_resonance_circuit.ml";;
needs "RH/rh_resonance_derived.ml";;
needs "RH/rh_resonance_geometry_support.ml";;
needs "RH/rh_resonance_geometry_wall.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Thin regions and wide cells.                                              *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_propagate_thin = new_definition
 `rh_resonance_propagate_thin (p:num#real) (K:real^2->bool) =
    {P:real^2 | rh_pl_fun (rh_cell_support K) P <=
                rh_resonance_params_b p pow 4}`;;

let rh_resonance_propagate_wide = new_definition
 `rh_resonance_propagate_wide (p:num#real) (K:real^2->bool) <=>
    !P:real^2. rh_resonance_params_b p pow 6000 * abs(P$1) <=
               rh_pl_fun (rh_cell_support K) P`;;

let RH_RESONANCE_PROPAGATE_WIDE_STEP = prove
 (`!q (p:num#real) K w i h (X:real^2) (Y:real^2).
        rh_resonance_params q p /\ rh_resonance_propagate_wide p K /\
        0 < i /\
        X + Y IN rh_resonance_propagate_window_band p w i (h + 1) /\
        X IN rh_resonance_propagate_thin p K
        ==> Y IN rh_resonance_propagate_window_band p w i h`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_resonance_propagate_wide; rh_resonance_propagate_thin;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN MATCH_MP_TAC RH_RESONANCE_PROPAGATE_WINDOW_STEP_CONTROLLER THEN
  MAP_EVERY EXISTS_TAC [`q:num`; `X:real^2`] THEN
  ASM_MESON_TAC[REAL_LE_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* The propagation invariant and its operations.                             *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_propagate_propagator = new_definition
 `rh_resonance_propagate_propagator (p:num#real) (w:real#real)
      (V:(real^2)view) (r:R ring)
      (good:num->(idx->R)->(real^2->bool)->bool) <=>
    (!i x y U.
        good i x U /\ (!e. e IN rh_view_carrier V ==> y e = x e)
        ==> good i y U) /\
    (!i x U W.
        (!e. e IN rh_view_carrier V ==> x e IN ring_carrier r) /\
        good i x U /\ W SUBSET U
        ==> good i x W) /\
    (!i x U W.
        (!e. e IN rh_view_carrier V ==> x e IN ring_carrier r) /\
        good i x U /\ good i x W
        ==> good i x (U UNION W)) /\
    (!i U. good i (\e. ring_0 r) U) /\
    (!i x y U.
        (!e. e IN rh_view_carrier V
             ==> x e IN ring_carrier r /\ y e IN ring_carrier r) /\
        good i x U /\ good i y U
        ==> good i (\e. ring_sub r (x e) (y e)) U) /\
    (!K x i h.
        rh_cell K /\
        (!e. e IN rh_view_carrier V ==> x e IN ring_carrier r) /\
        rh_view_holds_on (rh_view_center V) K x /\
        i <= rh_resonance_params_k p
        ==> good i x (rh_resonance_propagate_window_band p w i h DIFF
                      rh_resonance_propagate_thin p K)) /\
    (!A B K x y i h.
        rh_cell A /\ rh_cell B /\ rh_cell K /\
        (!e. e IN rh_view_carrier V
             ==> x e IN ring_carrier r /\ y e IN ring_carrier r) /\
        rh_view_holds_on (rh_view_center V) A x /\
        rh_view_holds_on (rh_view_center V) B y /\
        good 1 x (rh_resonance_propagate_window_band p w 1 h) /\
        good i y (rh_resonance_propagate_window_band p w i h) /\
        0 < i /\ i + 1 <= rh_resonance_params_k p /\
        (!X Y:real^2.
            X + Y IN rh_resonance_propagate_window_band p w (i + 1) (h + 1)
                     INTER rh_resonance_propagate_thin p K /\
            X IN rh_resonance_propagate_thin p A /\
            Y IN rh_resonance_propagate_thin p B
            ==> X IN rh_resonance_propagate_window_band p w 1 h /\
                Y IN rh_resonance_propagate_window_band p w i h)
        ==> good (i + 1) (\e. ring_mul r (x e) (y e))
              (rh_resonance_propagate_window_band p w (i + 1) (h + 1)
               INTER rh_resonance_propagate_thin p K)) /\
    (!K z x i h.
        rh_cell K /\
        (!e. e IN rh_view_carrier V
             ==> z e IN ring_carrier r /\ x e IN ring_carrier r) /\
        rh_view_holds_on (rh_view_center V) K z /\
        rh_resonance_propagate_wide p K /\
        (!e. e IN rh_view_carrier V ==> z e = ring_0 r \/ z e = ring_1 r) /\
        good i x (rh_resonance_propagate_window_band p w i h) /\
        0 < i /\ i <= rh_resonance_params_k p
        ==> good i (\e. ring_mul r (z e) (x e))
              (rh_resonance_propagate_window_band p w i (h + 1)))`;;

(* ------------------------------------------------------------------------- *)
(* The shared propagation induction.                                         *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_PROPAGATE_CONGR_FIELD = prove
 (`!(p:num#real) w (V:(real^2)view) (r:R ring) good.
        rh_resonance_propagate_propagator p w V r good
        ==> !i x y U.
                good i x U /\ (!e. e IN rh_view_carrier V ==> y e = x e)
                ==> good i y U`,
  ASM_SMT_TAC[rh_resonance_propagate_propagator]);;

let RH_RESONANCE_PROPAGATE_SUBSET_FIELD = prove
 (`!(p:num#real) w (V:(real^2)view) (r:R ring) good.
        rh_resonance_propagate_propagator p w V r good
        ==> !i x U W.
                (!e. e IN rh_view_carrier V ==> x e IN ring_carrier r) /\
                good i x U /\ W SUBSET U
                ==> good i x W`,
  ASM_SMT_TAC[rh_resonance_propagate_propagator]);;

let RH_RESONANCE_PROPAGATE_UNION_FIELD = prove
 (`!(p:num#real) w (V:(real^2)view) (r:R ring) good.
        rh_resonance_propagate_propagator p w V r good
        ==> !i x U W.
                (!e. e IN rh_view_carrier V ==> x e IN ring_carrier r) /\
                good i x U /\ good i x W
                ==> good i x (U UNION W)`,
  ASM_SMT_TAC[rh_resonance_propagate_propagator]);;

let RH_RESONANCE_PROPAGATE_ZERO_FIELD = prove
 (`!(p:num#real) w (V:(real^2)view) (r:R ring) good.
        rh_resonance_propagate_propagator p w V r good
        ==> !i U. good i (\e. ring_0 r) U`,
  ASM_SMT_TAC[rh_resonance_propagate_propagator]);;

let RH_RESONANCE_PROPAGATE_SUB_FIELD = prove
 (`!(p:num#real) w (V:(real^2)view) (r:R ring) good.
        rh_resonance_propagate_propagator p w V r good
        ==> !i x y U.
                (!e. e IN rh_view_carrier V
                     ==> x e IN ring_carrier r /\ y e IN ring_carrier r) /\
                good i x U /\ good i y U
                ==> good i (\e. ring_sub r (x e) (y e)) U`,
  ASM_SMT_TAC[rh_resonance_propagate_propagator]);;

let RH_RESONANCE_PROPAGATE_WALL_FIELD = prove
 (`!(p:num#real) w (V:(real^2)view) (r:R ring) good.
        rh_resonance_propagate_propagator p w V r good
        ==> !K x i h.
                rh_cell K /\
                (!e. e IN rh_view_carrier V ==> x e IN ring_carrier r) /\
                rh_view_holds_on (rh_view_center V) K x /\
                i <= rh_resonance_params_k p
                ==> good i x (rh_resonance_propagate_window_band p w i h DIFF
                              rh_resonance_propagate_thin p K)`,
  ASM_SMT_TAC[rh_resonance_propagate_propagator]);;

let RH_RESONANCE_PROPAGATE_MUL_FIELD = prove
 (`!(p:num#real) w (V:(real^2)view) (r:R ring) good.
        rh_resonance_propagate_propagator p w V r good
        ==> !A B K x y i h.
                rh_cell A /\ rh_cell B /\ rh_cell K /\
                (!e. e IN rh_view_carrier V
                     ==> x e IN ring_carrier r /\ y e IN ring_carrier r) /\
                rh_view_holds_on (rh_view_center V) A x /\
                rh_view_holds_on (rh_view_center V) B y /\
                good 1 x (rh_resonance_propagate_window_band p w 1 h) /\
                good i y (rh_resonance_propagate_window_band p w i h) /\
                0 < i /\ i + 1 <= rh_resonance_params_k p /\
                (!X Y:real^2.
                    X + Y IN rh_resonance_propagate_window_band p w (i + 1)
                               (h + 1) INTER
                             rh_resonance_propagate_thin p K /\
                    X IN rh_resonance_propagate_thin p A /\
                    Y IN rh_resonance_propagate_thin p B
                    ==> X IN rh_resonance_propagate_window_band p w 1 h /\
                        Y IN rh_resonance_propagate_window_band p w i h)
                ==> good (i + 1) (\e. ring_mul r (x e) (y e))
                      (rh_resonance_propagate_window_band p w (i + 1) (h + 1)
                       INTER rh_resonance_propagate_thin p K)`,
  ASM_SMT_TAC[rh_resonance_propagate_propagator]);;

let RH_RESONANCE_PROPAGATE_BIT_FIELD = prove
 (`!(p:num#real) w (V:(real^2)view) (r:R ring) good.
        rh_resonance_propagate_propagator p w V r good
        ==> !K z x i h.
                rh_cell K /\
                (!e. e IN rh_view_carrier V
                     ==> z e IN ring_carrier r /\ x e IN ring_carrier r) /\
                rh_view_holds_on (rh_view_center V) K z /\
                rh_resonance_propagate_wide p K /\
                (!e. e IN rh_view_carrier V
                     ==> z e = ring_0 r \/ z e = ring_1 r) /\
                good i x (rh_resonance_propagate_window_band p w i h) /\
                0 < i /\ i <= rh_resonance_params_k p
                ==> good i (\e. ring_mul r (z e) (x e))
                      (rh_resonance_propagate_window_band p w i (h + 1))`,
  ASM_SMT_TAC[rh_resonance_propagate_propagator]);;

let RH_RESONANCE_PROPAGATE_ADD = prove
 (`!(p:num#real) w (V:(real^2)view) (r:R ring) good i x y U.
        rh_resonance_propagate_propagator p w V r good /\
        (!e. e IN rh_view_carrier V
             ==> x e IN ring_carrier r /\ y e IN ring_carrier r) /\
        good i x U /\ good i y U
        ==> good i (\e. ring_add r (x e) (y e)) U`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RH_RESONANCE_PROPAGATE_CONGR_FIELD) THEN
  EXISTS_TAC `\e. ring_sub (r:R ring) ((x:idx->R) e)
                    (ring_sub r (ring_0 r) ((y:idx->R) e))` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RH_RESONANCE_PROPAGATE_SUB_FIELD) THEN
    ASM_SIMP_TAC[RING_SUB; RING_0] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RH_RESONANCE_PROPAGATE_SUB_FIELD) THEN
    ASM_SMT_TAC[RING_0; RH_RESONANCE_PROPAGATE_ZERO_FIELD];
    X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:idx->R) e IN ring_carrier r /\
                  (y:idx->R) e IN ring_carrier r`
    MP_TAC THENL [ASM_MESON_TAC[]; CONV_TAC RING_RULE]]);;

let RH_RESONANCE_PROPAGATE_SUM = prove
 (`!(p:num#real) w (V:(real^2)view) (r:R ring) good i U (x:I->idx->R) t.
        rh_resonance_propagate_propagator p w V r good /\ FINITE t /\
        (!b. b IN t
             ==> (!e. e IN rh_view_carrier V ==> x b e IN ring_carrier r) /\
                 good i (x b) U)
        ==> good i (\e. ring_sum r t (\b. x b e)) U`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c ==> d <=> a ==> b ==> c ==> d`] THEN
  DISCH_TAC THEN SPEC_TAC(`t:I->bool`,`t:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_SUM_CLAUSES] THEN
   ASM_SMT_TAC[RH_RESONANCE_PROPAGATE_ZERO_FIELD];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:I`; `t:I->bool`] THEN
  REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(good:num->(idx->R)->(real^2->bool)->bool) i
      (\e. ring_add (r:R ring) ((x:I->idx->R) a e) (ring_sum r t (\b. x b e))) U`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_PROPAGATE_ADD; RING_SUM];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_RESONANCE_PROPAGATE_CONGR_FIELD; RING_SUM_CLAUSES]);;

let RH_RESONANCE_PROPAGATE_SPLIT = prove
 (`!(p:num#real) w (V:(real^2)view) (r:R ring) good (t:I->bool)
    (K:I->real^2->bool) (x:I->idx->R) i h a.
        rh_resonance_propagate_propagator p w V r good /\ FINITE t /\
        a IN t /\
        (!b. b IN t
             ==> rh_cell (K b) /\
                 (!e. e IN rh_view_carrier V ==> x b e IN ring_carrier r) /\
                 rh_view_holds_on (rh_view_center V) (K b) (x b)) /\
        i <= rh_resonance_params_k p /\
        (!P b c. P IN rh_resonance_propagate_window_band p w i h /\
                 b IN t /\ c IN t /\
                 P IN rh_resonance_propagate_thin p (K b) /\
                 P IN rh_resonance_propagate_thin p (K c)
                 ==> b = c) /\
        good i (\e. ring_sum r t (\b. x b e))
             (rh_resonance_propagate_window_band p w i h INTER
              rh_resonance_propagate_thin p (K a))
        ==> good i (x a) (rh_resonance_propagate_window_band p w i h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!b. b IN t
        ==> (good:num->(idx->R)->(real^2->bool)->bool) i ((x:I->idx->R) b)
              (rh_resonance_propagate_window_band (p:num#real) w i h DIFF
               rh_resonance_propagate_thin p ((K:I->real^2->bool) b))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_PROPAGATE_WALL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(good:num->(idx->R)->(real^2->bool)->bool) i
      (\e. ring_sum (r:R ring) ((t:I->bool) DELETE a) (\b. (x:I->idx->R) b e))
      (rh_resonance_propagate_window_band (p:num#real) w i h INTER
       rh_resonance_propagate_thin p ((K:I->real^2->bool) a))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_RESONANCE_PROPAGATE_SUM THEN
    MAP_EVERY EXISTS_TAC [`p:num#real`; `w:real#real`; `V:(real^2)view`] THEN
    ASM_SMT_TAC[FINITE_DELETE; RH_RESONANCE_PROPAGATE_SUBSET_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(good:num->(idx->R)->(real^2->bool)->bool) i ((x:I->idx->R) a)
      (rh_resonance_propagate_window_band (p:num#real) w i h INTER
       rh_resonance_propagate_thin p ((K:I->real^2->bool) a))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RH_RESONANCE_PROPAGATE_CONGR_FIELD) THEN
    EXISTS_TAC
     `\e. ring_sub (r:R ring) (ring_sum r (t:I->bool) (\b. (x:I->idx->R) b e))
            (ring_sum r (t DELETE a) (\b. x b e))` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RH_RESONANCE_PROPAGATE_SUB_FIELD) THEN
      ASM_REWRITE_TAC[RING_SUM];
      X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:I->idx->R) a e IN ring_carrier r` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUM_DELETE] THEN
      MP_TAC(ISPECL [`r:R ring`; `t:I->bool`; `\b. (x:I->idx->R) b e`]
                    RING_SUM) THEN
      UNDISCH_TAC `(x:I->idx->R) a e IN ring_carrier r` THEN
      CONV_TAC RING_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_resonance_propagate_window_band (p:num#real) w i h =
    (rh_resonance_propagate_window_band p w i h INTER
     rh_resonance_propagate_thin p ((K:I->real^2->bool) a)) UNION
    (rh_resonance_propagate_window_band p w i h DIFF
     rh_resonance_propagate_thin p (K a))`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RH_RESONANCE_PROPAGATE_UNION_FIELD) THEN
  ASM_SIMP_TAC[]);;

let RH_RESONANCE_PROPAGATE_SCRAMBLE_SUM = prove
 (`!(r:R ring) n (pm:idx->num->num) (x:num->idx->R) a e.
        pm e permutes {j | j < n} /\
        (!j. j < n ==> x j e IN ring_carrier r) /\ a < n
        ==> rh_resonance_scramble pm x a e =
            ring_sum r {j | j < n}
              (\j. ring_mul r (rh_resonance_perm_entry r pm a j e) (x j e))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_resonance_scramble; rh_resonance_perm_entry] THEN
  TRANS_TAC EQ_TRANS `ring_sum (r:R ring) {j | j < n} (\j. if j = inverse
    ((pm:idx->num->num) e) a then (x:num->idx->R) (inverse (pm e) a) e else ring_0
    r)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM; RH_RESONANCE_BUILD_INVERSE_LANE];
    ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LID; RING_MUL_LZERO]]);;

let RH_RESONANCE_PROPAGATE_RETAINED_STEP = prove
 (`!q (p:num#real) w (poly:rh_fan_bin->real^2->bool) i j l d h
    (X:real^2) (Y:real^2).
        rh_resonance_params q p /\ rh_resonance_propagate_window q p w /\
        rh_resonance_walls p poly /\
        i IN rh_resonance_params_bin p /\ j IN rh_resonance_params_bin p /\
        l IN rh_resonance_params_bin p /\
        rh_resonance_params_bin_retain p i j l (d + 1) /\ 0 < d /\
        d + 1 <= rh_resonance_params_k p /\
        X + Y IN rh_resonance_propagate_window_band p w (d + 1) (h + 1) /\
        X + Y IN rh_resonance_propagate_thin p (poly l) /\
        X IN rh_resonance_propagate_thin p (poly i) /\
        Y IN rh_resonance_propagate_thin p (poly j)
        ==> X IN rh_resonance_propagate_window_band p w 1 h /\
            Y IN rh_resonance_propagate_window_band p w d h`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_resonance_propagate_thin; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_resonance_params_eta p <= ((X:real^2) + Y)$1`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_PROPAGATE_WINDOW_ETA_LE];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `l:rh_fan_bin` o REWRITE_RULE[rh_resonance_walls]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `p:num#real`; `l:rh_fan_bin`; `(X:real^2) + Y`]
                RH_RESONANCE_PARAMS_BIN_REG_SECTOR) THEN
  ASM_SIMP_TAC[RH_RESONANCE_PARAMS_BIN_WALL_SECTOR] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[rh_resonance_params_bin_retain]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `p:num#real`; `i:rh_fan_bin`; `j:rh_fan_bin`;
                 `l:rh_fan_bin`; `d:num`; `(poly:rh_fan_bin->real^2->bool) i`;
                 `(poly:rh_fan_bin->real^2->bool) j`; `X:real^2`; `Y:real^2`;
                 `(X:real^2) + Y`] RH_RESONANCE_PARAMS_BIN_RETAIN_PIN) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_resonance_walls; RH_RESONANCE_PROPAGATE_WINDOW_DIV_LE;
      REAL_LE_LDIV_EQ; rh_resonance_params; REAL_LE_TRANS; REAL_POW_2; REAL_LE_MUL2];
      ALL_TAC] THEN
  UNDISCH_TAC `(X:real^2) + Y IN
               rh_resonance_propagate_window_band p w (d + 1) (h + 1)` THEN
  REWRITE_TAC[rh_resonance_propagate_window_band; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RH_RESONANCE_PROPAGATE_WINDOW_BACKSTEP; REAL_DIV_1]);;

let RH_RESONANCE_PROPAGATE_HELD_SUP_RIGHT = prove
 (`!(V:(real^2)view) K L n (x:num->idx->R) a.
        rh_resonance_held V (rh_cell_sup K L) n x /\ a < n
        ==> rh_view_holds_on (rh_view_center V) L (x a)`,
  SMT_TAC[RH_RESONANCE_HELD_MONO; RH_CELL_LE_SUP; rh_resonance_held]);;

let RH_RESONANCE_PROPAGATE_DERIVED_SINDUCT =
  derive_strong_induction(RH_RESONANCE_DERIVED_RULES,RH_RESONANCE_DERIVED_INDUCT);;

let rh_resonance_propagate_ih_tac lab hlab kth atm =
  USE_THEN hlab (fun hyp -> USE_THEN lab (fun ih ->
    MP_TAC (SPEC atm (MP (MP ih hyp) kth))));;

let RH_RESONANCE_PROPAGATE_LEMMA = prove
 (`!q w (good:num->(idx->R)->(real^2->bool)->bool)
    (r:R ring) (p:num#real) (V:(real^2)view) n s d h x.
     rh_resonance_derived r p V n s d h x
     ==> rh_resonance_params q p /\ rh_resonance_propagate_window q p w /\
         rh_resonance_setup r p V n s /\
         rh_resonance_propagate_propagator p w V r good /\
         (!a. a < n
              ==> good 1 (rh_resonance_setup_y s a)
                       (rh_resonance_propagate_window_band p w 1 0))
         ==> d <= rh_resonance_params_k p
             ==> !a. a < n
                     ==> good d (x a)
                              (rh_resonance_propagate_window_band p w d h)`,
  (* the split over the walls of the setup at depth d, level h and bin i,   *)
  (* for the packets z of lane b: it leaves the goal for their sum          *)
  let split_tac d h i =
    MP_TAC(ISPECL
     [`p:num#real`; `w:real#real`; `V:(real^2)view`; `r:R ring`;
      `good:num->(idx->R)->(real^2->bool)->bool`;
      `rh_resonance_params_bin (p:num#real)`;
      `rh_resonance_setup_walls (s:(R)rh_resonance_setup)`;
      `\j. (z:rh_fan_bin->num->idx->R) j b`; d; h; i]
      RH_RESONANCE_PROPAGATE_SPLIT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RH_RESONANCE_DERIVED_FINITE_BIN] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[rh_resonance_walls; RH_RESONANCE_PROPAGATE_HELD_SUP_RIGHT;
        rh_resonance_setup];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`P:real^2`; `m:rh_fan_bin`; `m':rh_fan_bin`] THEN
      REWRITE_TAC[rh_resonance_propagate_thin; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RH_RESONANCE_PARAMS_BIN_WALL_UNIQUE; rh_resonance_walls;
        RH_RESONANCE_PROPAGATE_WINDOW_ETA_LE; rh_resonance_setup];
      ALL_TAC] in
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC RH_RESONANCE_PROPAGATE_DERIVED_SINDUCT THEN
  REPEAT CONJ_TAC THENL
   [(* input *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[];
    (* mono *)
    ASM_SMT_TAC[RH_RESONANCE_PROPAGATE_SUBSET_FIELD;
      RH_RESONANCE_PROPAGATE_WINDOW_BAND_ANTITONE; RH_RESONANCE_DERIVED_TYPED];
    (* zero *)
    ASM_SMT_TAC[RH_RESONANCE_PROPAGATE_ZERO_FIELD];
    (* sub *)
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ihx"))
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ihy"))) THEN
    DISCH_THEN(fun th -> LABEL_TAC "hyp" th THEN STRIP_ASSUME_TAC th) THEN
    DISCH_THEN(LABEL_TAC "k") THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RH_RESONANCE_PROPAGATE_SUB_FIELD) THEN
    ASM_SIMP_TAC[RH_RESONANCE_DERIVED_TYPED; ETA_AX];
    (* perm *)
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih"))
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    DISCH_THEN(fun th -> LABEL_TAC "hyp" th THEN STRIP_ASSUME_TAC th) THEN
    DISCH_THEN(LABEL_TAC "k") THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!j e. j < n /\ e IN rh_view_carrier (V:(real^2)view)
            ==> (x:num->idx->R) j e IN ring_carrier (r:R ring)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RH_RESONANCE_DERIVED_TYPED]; ALL_TAC] THEN
    SUBGOAL_THEN `0 < d` ASSUME_TAC THENL
     [ASM_SMT_TAC[RH_RESONANCE_DERIVED_POS]; ALL_TAC] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RH_RESONANCE_PROPAGATE_CONGR_FIELD) THEN
    EXISTS_TAC
     `\e. ring_sum (r:R ring) {j | j < n}
            (\j. ring_mul r
                   (rh_resonance_perm_entry r (pm:idx->num->num) a j e)
                   ((x:num->idx->R) j e))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_SMT_TAC[RH_RESONANCE_PROPAGATE_SCRAMBLE_SUM]] THEN
    MP_TAC(ISPECL
     [`p:num#real`; `w:real#real`; `V:(real^2)view`; `r:R ring`;
      `good:num->(idx->R)->(real^2->bool)->bool`; `d:num`;
      `rh_resonance_propagate_window_band (p:num#real) w d (h + 1)`;
      `\j e. ring_mul (r:R ring)
               (rh_resonance_perm_entry r (pm:idx->num->num) a j e)
               ((x:num->idx->R) j e)`;
      `{j:num | j < n}`] RH_RESONANCE_PROPAGATE_SUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RH_RESONANCE_PERM_ENTRY_IN]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RH_RESONANCE_PROPAGATE_BIT_FIELD) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`rh_resonance_params_s (p:num#real)`;
      `rh_resonance_perm_entry (r:R ring) (pm:idx->num->num) a j`;
      `(x:num->idx->R) j`; `d:num`; `h:num`]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RH_RESONANCE_PARAMS_CELLS; RH_RESONANCE_PERM_ENTRY_IN] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`rh_view_center (V:(real^2)view)`;
                     `rh_resonance_params_s (p:num#real)`;
                     `pm:idx->num->num`;
                     `\pi:num->num. if j = inverse pi a then ring_1 (r:R ring)
                                    else ring_0 r`]
                    RH_VIEW_HOLDS_ON_MAP) THEN
      ASM_REWRITE_TAC[rh_resonance_perm_entry];
      ASM_SMT_TAC[rh_resonance_propagate_wide; RH_RESONANCE_PARAMS_S_HORIZONTAL];
      REWRITE_TAC[rh_resonance_perm_entry] THEN MESON_TAC[]];
    (* gap *)
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih"))
                               ASSUME_TAC) THEN
    DISCH_THEN(fun th -> LABEL_TAC "hyp" th THEN STRIP_ASSUME_TAC th) THEN
    DISCH_THEN(LABEL_TAC "k") THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
    USE_THEN "k" (fun kth ->
      rh_resonance_propagate_ih_tac "ih" "hyp" kth `b:num`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `0 < d` ASSUME_TAC THENL
     [ASM_SMT_TAC[RH_RESONANCE_DERIVED_POS]; ALL_TAC] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[rh_resonance_held] o
      GEN_REWRITE_RULE I [rh_resonance_gap]) THEN
    MP_TAC(ISPECL
     [`p:num#real`; `w:real#real`; `V:(real^2)view`; `r:R ring`;
      `good:num->(idx->R)->(real^2->bool)->bool`; `{T,F}`;
      `\c. if c then rh_resonance_params_kup (p:num#real)
           else rh_resonance_params_kdown p`;
      `\c. if c then (u:num->idx->R) b else (a:num->idx->R) b`;
      `d:num`; `h:num`; `T`] RH_RESONANCE_PROPAGATE_SPLIT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RH_RESONANCE_PARAMS_CELLS];
      MAP_EVERY X_GEN_TAC [`P:real^2`; `c:bool`; `c':bool`] THEN
      SUBGOAL_THEN `P IN rh_resonance_propagate_window_band (p:num#real) w d h
                    ==> rh_resonance_params_eta p <= (P:real^2)$1`
      MP_TAC THENL
       [DISCH_TAC THEN ASM_SIMP_TAC[RH_RESONANCE_PROPAGATE_WINDOW_ETA_LE];
        ALL_TAC] THEN
      MP_TAC(SPEC_ALL RH_RESONANCE_PARAMS_GAP_UNIQUE) THEN
      BOOL_CASES_TAC `c:bool` THEN BOOL_CASES_TAC `c':bool` THEN
      REWRITE_TAC[rh_resonance_propagate_thin; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RH_RESONANCE_PROPAGATE_CONGR_FIELD) THEN
      EXISTS_TAC `(x:num->idx->R) b` THEN CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RH_RESONANCE_PROPAGATE_SUBSET_FIELD) THEN
        EXISTS_TAC `rh_resonance_propagate_window_band (p:num#real) w d h` THEN
        ASM_SMT_TAC[RH_RESONANCE_DERIVED_TYPED];
        X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(u:num->idx->R) b e IN ring_carrier r /\
                      (a:num->idx->R) b e IN ring_carrier r /\
                      ring_add r (u b e) (a b e) = (x:num->idx->R) b e`
        MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        SIMP_TAC[RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
        ASM_SMT_TAC[RING_ADD_RZERO]]];
    (* fan *)
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih"))
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
    DISCH_THEN(fun th -> LABEL_TAC "hyp" th THEN STRIP_ASSUME_TAC th) THEN
    DISCH_THEN(LABEL_TAC "k") THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
    USE_THEN "k" (fun kth ->
      rh_resonance_propagate_ih_tac "ih" "hyp" kth `b:num`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `0 < d` ASSUME_TAC THENL
     [ASM_SMT_TAC[RH_RESONANCE_DERIVED_POS]; ALL_TAC] THEN
    split_tac `d:num` `h:num` `i:rh_fan_bin` THEN
    ASM_SMT_TAC[RH_RESONANCE_PROPAGATE_SUBSET_FIELD; RING_SUM];
    (* filtered *)
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ihx"))
      (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ihy"))
         STRIP_ASSUME_TAC)) THEN
    DISCH_THEN(fun th -> LABEL_TAC "hyp" th THEN STRIP_ASSUME_TAC th) THEN
    DISCH_THEN(LABEL_TAC "k") THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `0 < d` ASSUME_TAC THENL
     [ASM_SMT_TAC[RH_RESONANCE_DERIVED_POS]; ALL_TAC] THEN
    SUBGOAL_THEN `1 <= rh_resonance_params_k (p:num#real)` (LABEL_TAC "k1") THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `d <= rh_resonance_params_k (p:num#real)` (LABEL_TAC "kd") THENL
     [USE_THEN "k" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    USE_THEN "k1" (fun kth ->
      rh_resonance_propagate_ih_tac "ihx" "hyp" kth `b:num`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "kd" (fun kth ->
      rh_resonance_propagate_ih_tac "ihy" "hyp" kth `b:num`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    split_tac `d + 1` `h + 1` `l:rh_fan_bin` THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RH_RESONANCE_PROPAGATE_CONGR_FIELD) THEN
    EXISTS_TAC `\e. ring_mul (r:R ring) ((x:num->idx->R) b e)
                      ((y:num->idx->R) b e)` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_SMT_TAC[]] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RH_RESONANCE_PROPAGATE_MUL_FIELD) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`rh_resonance_setup_walls (s:(R)rh_resonance_setup) i`;
      `rh_resonance_setup_walls (s:(R)rh_resonance_setup) j`;
      `rh_resonance_setup_walls (s:(R)rh_resonance_setup) l`;
      `(x:num->idx->R) b`; `(y:num->idx->R) b`; `d:num`; `h:num`]) THEN
    ASM_SMT_TAC[rh_resonance_walls; RH_RESONANCE_DERIVED_TYPED;
      RH_RESONANCE_PROPAGATE_HELD_SUP_RIGHT; RH_RESONANCE_PROPAGATE_RETAINED_STEP;
        rh_resonance_setup];
    (* congr *)
    ASM_SMT_TAC[RH_RESONANCE_PROPAGATE_CONGR_FIELD]]);;

let RH_RESONANCE_PROPAGATE_PROPAGATOR_PROPAGATE = prove
 (`!q (p:num#real) w (V:(real^2)view) (r:R ring) good n s d h x.
        rh_resonance_params q p /\ rh_resonance_propagate_window q p w /\
        rh_resonance_setup r p V n s /\
        rh_resonance_propagate_propagator p w V r good /\
        rh_resonance_derived r p V n s d h x /\
        d <= rh_resonance_params_k p /\
        (!a. a < n
             ==> good 1 (rh_resonance_setup_y s a)
                      (rh_resonance_propagate_window_band p w 1 0))
        ==> !a. a < n
                ==> good d (x a) (rh_resonance_propagate_window_band p w d h)`,
  ASM_SMT_TAC[RH_RESONANCE_PROPAGATE_LEMMA]);;

(* ------------------------------------------------------------------------- *)
(* Target-depth indicators.                                                  *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_PROPAGATE_INDICATOR_WALL = prove
 (`!(p:num#real) (U:real^2->bool) (f:real^2->real) K P.
        rh_cell K /\ (!P. P IN U ==> f P <= rh_resonance_params_b p pow 4)
        ==> (if P IN U DIFF rh_resonance_propagate_thin p K then f P
             else &0) <=
            rh_pl_fun (rh_cell_support K) P`,
  REWRITE_TAC[IN_DIFF; rh_resonance_propagate_thin; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RH_CELL_SUPPORT_NONNEG_APPLY]);;

let RH_RESONANCE_PROPAGATE_VIA_SMALL = prove
 (`!(p:num#real) (U:real^2->bool) (f:real^2->real) P x y.
        (P IN U ==> f P <= rh_resonance_params_b p pow 4) /\
        &0 <= x /\ &0 <= y /\
        (P IN U /\ x <= rh_resonance_params_b p pow 4 /\
         y <= rh_resonance_params_b p pow 4
         ==> f P <= x + y)
        ==> (if P IN U then f P else &0) <= x + y`,
  ASM_SMT_TAC[]);;
