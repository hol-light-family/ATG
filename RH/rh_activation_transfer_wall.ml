(* ========================================================================= *)
(* Thin walls. A wall mask for the cut arrangement C at height H: a mask M,  *)
(* an assignment of a sign cell to each clause and a convex wall for each    *)
(* sign cell, high only inside its cell, nonnegative off the central cell,   *)
(* below the assigned clauses, with the mask profile negative at the         *)
(* origin. Wall masks of arbitrarily low cost exist (dominated convergence   *)
(* against a measure majorizing all Bose measures); the head clause is       *)
(* assigned the central cell; applying a wall mask to a signal tapped at the *)
(* origin resolves it.                                                       *)
(*                                                                           *)
(*   rh_transfer_wall_mask C H W          W is a wall mask for C at height H *)
(*   rh_transfer_wall_mask_m W, _assign W, _wall W                           *)
(*                                        its mask, assignment and walls     *)
(*   RH_TRANSFER_WALL_MASK_EXISTS_CHEAP   wall masks of low cost exist       *)
(*   RH_TRANSFER_WALL_MASK_ASSIGN_HEAD    the cell of the head clause        *)
(*   RH_TRANSFER_WALL_MASK_RESOLVE        applying a wall mask resolves      *)
(*                                                                           *)
(* Encoding (RH/rh_activation_transfer_cell.ml,                              *)
(* RH/rh_pressure_mask_basic.ml, RH/rh_pressure_mask_embedding.ml,           *)
(* RH/rh_pressure_measure_defs.ml).                                          *)
(*  - A wall mask is a triple W = (M, assign, wall) of type                  *)
(*    rh_mask # (idx->((real^2#real)->bool)) # (((real^2#real)->bool)->pl)   *)
(*    with the validity rh_transfer_wall_mask C H W: first the typing (M a   *)
(*    valid mask, the assigned cells subsets of C on the clause indices      *)
(*    ixoption (rh_mask_y M)), then the five conditions above in that        *)
(*    order, the cells s being the subsets of C. The clauses of M are        *)
(*    rh_mask_clause M c; for PL functions (type pl), convexity is           *)
(*    rh_pl_cvx f, the order is rh_pl_le and 0 is rh_pl_const (&0).          *)
(*  - Cut arrangements, rh_transfer_fits and rh_transfer_resolution as in    *)
(*    RH/rh_activation_transfer_cell.ml; the integral against the Bose       *)
(*    measure for t is rh_bose_integral t; the head clause is the clause of  *)
(*    index ixnone, and the central cell is the cell {}.                     *)
(*  - RH/rh_pressure_mask_read.ml is loaded for the proofs. The other        *)
(*    lemmas of the file (RH_TRANSFER_WALL_LEVEL to                          *)
(*    RH_TRANSFER_WALL_PL_CONTINUOUS, RH_TRANSFER_WALL_SUM_GROUP,            *)
(*    RH_TRANSFER_WALL_VANISHES_SUM) are internal.                           *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_transfer_cell.ml";;
needs "RH/rh_pressure_mask_approx.ml";;
needs "RH/rh_pressure_mask_embedding.ml";;
needs "RH/rh_pressure_mask_read.ml";;
needs "RH/rh_pressure_measure_radial.ml";;
needs "RH/rh_angular_radial.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Wall masks.                                                               *)
(* ------------------------------------------------------------------------- *)

let rh_transfer_wall_mask_m = new_definition
 `rh_transfer_wall_mask_m
    (W:rh_mask#(idx->((real^2#real)->bool))#(((real^2#real)->bool)->pl)) =
    FST W`;;

let rh_transfer_wall_mask_assign = new_definition
 `rh_transfer_wall_mask_assign
    (W:rh_mask#(idx->((real^2#real)->bool))#(((real^2#real)->bool)->pl)) =
    FST(SND W)`;;

let rh_transfer_wall_mask_wall = new_definition
 `rh_transfer_wall_mask_wall
    (W:rh_mask#(idx->((real^2#real)->bool))#(((real^2#real)->bool)->pl)) =
    SND(SND W)`;;

let rh_transfer_wall_mask = new_definition
 `rh_transfer_wall_mask (C:(real^2#real)->bool) (H:real)
    (W:rh_mask#(idx->((real^2#real)->bool))#(((real^2#real)->bool)->pl)) <=>
    rh_mask_valid (rh_transfer_wall_mask_m W) /\
    (!c. c IN ixoption (rh_mask_y (rh_transfer_wall_mask_m W))
         ==> rh_transfer_wall_mask_assign W c SUBSET C) /\
    (!s. s SUBSET C ==> rh_pl_cvx (rh_transfer_wall_mask_wall W s)) /\
    (!s P. s SUBSET C /\
           lib_ereal_le (rh_pl_eval (rh_transfer_wall_mask_wall W s) P)
                        (lib_ereal H)
           ==> rh_transfer_fits C s P) /\
    (!s. s SUBSET C /\ ~(s = {})
         ==> rh_pl_le (rh_pl_const (&0)) (rh_transfer_wall_mask_wall W s)) /\
    (!c. c IN ixoption (rh_mask_y (rh_transfer_wall_mask_m W))
         ==> rh_pl_le
               (rh_transfer_wall_mask_wall W (rh_transfer_wall_mask_assign W c))
               (rh_mask_clause (rh_transfer_wall_mask_m W) c)) /\
    rh_pl_fun (rh_mask_profile (rh_transfer_wall_mask_m W)) (vec 0) < &0`;;

let RH_TRANSFER_WALL_LEVEL = prove
 (`!(v:real^2->real) a.
        (lift o v) continuous_on (:real^2) /\ v (vec 0) < a
        ==> closed {x | a <= v x} /\
            lebesgue_measurable {x | a <= v x} /\
            vec 0 IN interior ((:real^2) DIFF {x | a <= v x})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `closed {x:real^2 | a <= v x}` ASSUME_TAC THENL
   [SUBGOAL_THEN `{x:real^2 | a <= v x} = {x | (lift o v) x IN {y:real^1 | y$1 >= a}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; o_THM; GSYM drop; LIFT_DROP; real_ge];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_CLOSED_PREIMAGE_UNIV THEN
    ASM_SMT_TAC[CLOSED_HALFSPACE_COMPONENT_GE; ETA_AX; CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV];
    ALL_TAC] THEN
  ASM_SMT_TAC[LEBESGUE_MEASURABLE_CLOSED; closed; INTERIOR_OPEN]);;

let RH_TRANSFER_WALL_RADIAL_CMUL = prove
 (`!(f:real^2->real) c.
        rh_radial_integrable f
        ==> rh_radial_integrable (\x. c * f x) /\
            rh_radial_integral (\x. c * f x) = c * rh_radial_integral f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_radial_integrable; rh_radial_integral] THEN
  SUBGOAL_THEN
   `(\x:real^2. lift(inv(&2 * norm x pow 3) * c * f x)) =
    (\x. c % lift(inv(&2 * norm x pow 3) * f x))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[LIFT_CMUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_CMUL; INTEGRAL_CMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE;
    DROP_CMUL]);;

let RH_TRANSFER_WALL_CHEAP = prove
 (`!(f:num->real^2->real) (v:real^2->real) (w:real^2->real) (Z:real^2->bool) H eps.
   &0 < H /\ &0 < eps /\ negligible Z /\
   (!n. (lift o f n) continuous_on (:real^2)) /\ (lift o v) continuous_on (:real^2) /\
   v (vec 0) < &0 /\ (!x. w x <= &0) /\ (!x. ~(x IN Z) ==> w x < &0) /\
   (!n x. f n x < &n * v x + (H + &1) + &1 / (&n + &1)) /\
   (!n x. f n x < max (&n * w x + (H + &1)) (&0) + &1 / (&n + &1))
   ==> ?n. f n (vec 0) < &0 /\
           !t. rh_bose_integral t (\x. max (f n x) (&0)) <= eps`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "Hpos epos Zneg fcont vcont v0 wle wlt fv fw" THEN
  ABBREV_TAC `a = v (vec 0:real^2) / &2` THEN
  SUBGOAL_THEN `a < &0 /\ v (vec 0:real^2) < a` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_TRANSFER_WALL_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `A = {x:real^2 | a <= v x}` THEN
  SUBGOAL_THEN
   `rh_radial_integrable (\x:real^2. (H + &2) * (if x IN A then &1 else &0))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_TRANSFER_WALL_RADIAL_CMUL; RH_RADIAL_LT_TOP]; ALL_TAC] THEN
  ABBREV_TAC `b = \x:real^2. (H + &2) * (if x IN A then &1 else &0)` THEN
  SUBGOAL_THEN `!x:real^2. &0 <= inv(&2 * norm x pow 3)` ASSUME_TAC THENL
   [SIMP_TAC[REAL_LE_INV_EQ; REAL_LE_MUL; REAL_POS; NORM_POS_LE; REAL_POW_LE];
    ALL_TAC] THEN
  MP_TAC(SPEC `(H + &2) / --a` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN
  SUBGOAL_THEN `!n. N0 <= n ==> &n * a + (H + &1) <= -- &1` (LABEL_TAC "N0a")
  THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(H + &2) / --a <= &n` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `a < &0 ==> &0 < --a`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. &1 / (&n + &1) <= &1 /\ &0 < &1 / (&n + &1)`
  (LABEL_TAC "inv1") THENL
   [ASM_SMT_TAC[REAL_LE_LDIV_EQ; REAL_LT_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x. N0 <= n /\ ~((x:real^2) IN A) ==> (f:num->real^2->real) n x < &0`
  (LABEL_TAC "neg") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&n * v (x:real^2) <= &n * a` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN
      UNDISCH_TAC `~((x:real^2) IN A)` THEN EXPAND_TAC "A" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x. N0 <= n
          ==> max ((f:num->real^2->real) n x) (&0) <= (b:real^2->real) x`
  (LABEL_TAC "dom") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "b" THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN `&n * (w:real^2->real) x <= &0` ASSUME_TAC THENL
       [REWRITE_TAC[REAL_ARITH `a * b <= &0 <=> &0 <= a * --b`] THEN
        ASM_SMT_TAC[REAL_LE_MUL];
        ALL_TAC] THEN
      USE_THEN "fw" (MP_TAC o SPECL [`n:num`; `x:real^2`]) THEN
      USE_THEN "inv1" (MP_TAC o SPEC `n:num`) THEN ASM_REAL_ARITH_TAC;
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. ~((x:real^2) IN Z)
        ==> ((\k. lift (inv(&2 * norm x pow 3) *
                        max ((f:num->real^2->real) (N0 + k) x) (&0))) --> vec 0)
            sequentially`
  (LABEL_TAC "lim") THENL
   [X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC LIM_NULL_COMPARISON THEN
    EXISTS_TAC `\k. inv(&2 * norm (x:real^2) pow 3) * inv(&k + (&N0 + &1))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_SIMP_TAC[LIFT_CMUL; LIM_NULL_CMUL; SEQ_HARMONIC_OFFSET]] THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
    MP_TAC(SPEC `(H + &1) / --((w:real^2->real) x)` REAL_ARCH_SIMPLE) THEN
    DISCH_THEN(X_CHOOSE_TAC `K:num`) THEN EXISTS_TAC `K:num` THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[NORM_LIFT] THEN
    SUBGOAL_THEN `&(N0 + k) * (w:real^2->real) x + (H + &1) <= &0` ASSUME_TAC THENL
     [SUBGOAL_THEN `(H + &1) / --((w:real^2->real) x) <= &(N0 + k)` MP_TAC THENL
       [ASM_SMT_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `w < &0 ==> &0 < --w`] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "fw" (MP_TAC o SPECL [`N0 + (k:num)`; `x:real^2`]) THEN
    SUBGOAL_THEN `&1 / (&(N0 + k) + &1) = inv(&k + (&N0 + &1))` SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < inv(&k + (&N0 + &1))` ASSUME_TAC THENL
     [SIMP_TAC[REAL_LT_INV_EQ; REAL_ARITH `&0 < &k + (&N0 + &1)`]; ALL_TAC] THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 <= x ==> abs x = x`;
                 REAL_ARITH `abs (max a (&0)) = max a (&0)`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. N0 <= n
        ==> rh_radial_integrable (\x. max ((f:num->real^2->real) n x) (&0))`
  (LABEL_TAC "int") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_RADIAL_DOMINATED THEN
    EXISTS_TAC `b:real^2->real` THEN
    ASM_SIMP_TAC[REAL_ARITH `abs (max a (&0)) = max a (&0)`] THEN
    MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
    MATCH_MP_TAC CONTINUOUS_ON_MAX_1 THEN REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
    USE_THEN "fcont" (MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\k x. lift (inv(&2 * norm (x:real^2) pow 3) *
                 max ((f:num->real^2->real) (N0 + k) x) (&0))`;
    `\x:real^2. vec 0:real^1`;
    `\x:real^2. lift (inv(&2 * norm x pow 3) * b x)`;
    `(:real^2)`; `Z:real^2->bool`] DOMINATED_CONVERGENCE_AE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_DIFF; IN_UNIV] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; rh_radial_integrable];
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      ASM_REWRITE_TAC[GSYM rh_radial_integrable];
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      ASM_SIMP_TAC[NORM_LIFT; LIFT_DROP; REAL_ABS_MUL;
                   REAL_ARITH `&0 <= x ==> abs x = x`;
                   REAL_ARITH `abs (max a (&0)) = max a (&0)`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[LE_ADD]];
    ALL_TAC] THEN
  REWRITE_TAC[INTEGRAL_0; LIM_SEQUENTIALLY; DIST_0] THEN
  DISCH_THEN(MP_TAC o SPEC `eps:real` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:num` (MP_TAC o SPEC `N1:num`)) THEN
  REWRITE_TAC[LE_REFL] THEN DISCH_THEN(LABEL_TAC "small") THEN
  EXISTS_TAC `N0 + N1:num` THEN ASM_SMT_TAC[RH_BOSE_LE_RADIAL;
    rh_radial_integral; NORM_REAL; drop]);;

let RH_TRANSFER_WALL_EREAL_STEEP = prove
 (`!c H X. &0 <= c /\
           lib_ereal_le (lib_ereal_add (lib_ereal_cmul c X) (lib_ereal (H + &1)))
                        (lib_ereal H)
           ==> lib_ereal_lt X (lib_ereal (&0))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[LIB_EREAL_FORALL_THM; lib_ereal_cmul; lib_ereal_lt;
    lib_ereal_le; LIB_EREAL_DISTINCT_ALL] THEN
  CONJ_TAC THENL
   [REPEAT COND_CASES_TAC THEN
    REWRITE_TAC[lib_ereal_add; lib_ereal_le; LIB_EREAL_DISTINCT_ALL] THEN
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `x:real` THEN
    REWRITE_TAC[lib_ereal_add; lib_ereal_le] THEN
    MP_TAC(SPECL [`c:real`; `x:real`] REAL_LE_MUL) THEN REAL_ARITH_TAC]);;

let RH_TRANSFER_WALL_EREAL_RES = prove
 (`!X b. (lib_ereal_lt (lib_ereal_neg (lib_ereal_add X (lib_ereal (--b))))
                       (lib_ereal (&0))
          ==> lib_ereal_lt (lib_ereal b) X) /\
         (lib_ereal_lt (lib_ereal_add X (lib_ereal (--b))) (lib_ereal (&0))
          ==> lib_ereal_lt X (lib_ereal b))`,
  REWRITE_TAC[LIB_EREAL_FORALL_THM; lib_ereal_add; lib_ereal_neg; lib_ereal_le;
              lib_ereal_lt; LIB_EREAL_DISTINCT_ALL] THEN
  REAL_ARITH_TAC);;

let RH_TRANSFER_WALL_EREAL_LET = prove
 (`!X Y Z. lib_ereal_le X Y /\ lib_ereal_lt Y Z ==> lib_ereal_lt X Z`,
  MATCH_ACCEPT_TAC RH_TRANSFER_GAP_EREAL_LET_TRANS);;

let RH_TRANSFER_WALL_TARGET = prove
 (`!(v:pl) n H (s:(real^2#real)->bool).
        (rh_pl_cvx v ==> rh_pl_cvx (if s = {} then (rh_pl_add (rh_pl_smul (&n) v) (rh_pl_const (H + &1))) else rh_pl_sup (rh_pl_add (rh_pl_smul (&n) v) (rh_pl_const (H + &1))) rh_pl_zero)) /\
        (!x. rh_pl_fun (if s = {} then (rh_pl_add (rh_pl_smul (&n) v) (rh_pl_const (H + &1))) else rh_pl_sup (rh_pl_add (rh_pl_smul (&n) v) (rh_pl_const (H + &1))) rh_pl_zero) x =
             if s = {} then &n * rh_pl_fun v x + (H + &1)
             else max (&n * rh_pl_fun v x + (H + &1)) (&0)) /\
        (~(s = {}) ==> rh_pl_le (rh_pl_const (&0)) (if s = {} then (rh_pl_add (rh_pl_smul (&n) v) (rh_pl_const (H + &1))) else rh_pl_sup (rh_pl_add (rh_pl_smul (&n) v) (rh_pl_const (H + &1))) rh_pl_zero)) /\
        (!P. lib_ereal_le (rh_pl_eval (if s = {} then (rh_pl_add (rh_pl_smul (&n) v) (rh_pl_const (H + &1))) else rh_pl_sup (rh_pl_add (rh_pl_smul (&n) v) (rh_pl_const (H + &1))) rh_pl_zero) P) (lib_ereal H)
             ==> lib_ereal_lt (rh_pl_eval v P) (lib_ereal (&0)))`,
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_PL_CVX_SUP; RH_PL_CVX_ADD; RH_PL_CVX_SMUL; RH_PL_CVX_CONST; RH_PL_CVX_ZERO];
    ASM_SMT_TAC[RH_PL_SUP_APPLY; RH_PL_ADD_APPLY; RH_PL_SMUL_APPLY; RH_PL_CONST_APPLY;
      RH_PL_ZERO_APPLY];
    DISCH_TAC THEN ASM_REWRITE_TAC[rh_pl_le; RH_PL_SUP_APPLY; RH_PL_CONST_APPLY;
                                   RH_PL_ZERO_APPLY] THEN
    REAL_ARITH_TAC;
    X_GEN_TAC `P:momentum` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_TRANSFER_WALL_EREAL_STEEP THEN
    MAP_EVERY EXISTS_TAC [`&n`; `H:real`] THEN REWRITE_TAC[REAL_POS; GSYM RH_PL_EVAL_SMUL;
      GSYM RH_PL_EVAL_ADD_CONST] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
      LIB_EREAL_LE_TRANS)) THEN
    MATCH_MP_TAC RH_PL_EVAL_MONO THEN COND_CASES_TAC THEN
    REWRITE_TAC[rh_pl_le; RH_PL_SUP_APPLY] THEN REAL_ARITH_TAC]);;

let RH_TRANSFER_WALL_VIOLATION = prove
 (`!(C:(real^2#real)->bool) (s:(real^2#real)->bool).
     FINITE C /\ ~(C = {})
     ==> rh_pl_cvx (rh_pl_finset_sup C (\c:real^2#real. (if c IN s then rh_pl_neg (rh_pair_pl (rh_pair_mk (FST c) (--(SND c)))) else rh_pair_pl (rh_pair_mk (FST c) (--(SND c)))))) /\
         (!x. rh_pl_fun (rh_pl_finset_sup C (\c:real^2#real. (if c IN s then rh_pl_neg (rh_pair_pl (rh_pair_mk (FST c) (--(SND c)))) else rh_pair_pl (rh_pair_mk (FST c) (--(SND c)))))) x =
              sup (IMAGE (\c. if c IN s then SND c - FST c dot x
                              else FST c dot x - SND c) C)) /\
         (!P. lib_ereal_lt (rh_pl_eval (rh_pl_finset_sup C (\c:real^2#real. (if c IN s then rh_pl_neg (rh_pair_pl (rh_pair_mk (FST c) (--(SND c)))) else rh_pair_pl (rh_pair_mk (FST c) (--(SND c)))))) P) (lib_ereal (&0))
              ==> rh_transfer_fits C s P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `g = \c:real^2#real. if c IN s then rh_pl_neg (rh_pair_pl (rh_pair_mk (FST c) (--(SND c))))
                        else rh_pair_pl (rh_pair_mk (FST c) (--(SND c)))` THEN
  SUBGOAL_THEN
   `(!c x. rh_pl_fun (g c) x =
           if c IN s then SND c - FST c dot x else FST c dot x - SND c) /\ (!c. rh_pl_cvx (g c))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PL_NEG_APPLY; RH_PAIR_PL_APPLY; RH_PAIR_MK_APPLY; RH_PAIR_PL_NEG; RH_PAIR_CVX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PL_SUP_PRIME_APPLY; RH_PL_CVX_SUP_PRIME] THEN
  X_GEN_TAC `P:momentum` THEN DISCH_TAC THEN REWRITE_TAC[rh_transfer_fits] THEN
  X_GEN_TAC `c:real^2#real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `lib_ereal_lt (rh_pl_eval ((g:real^2#real->pl) c) P) (lib_ereal (&0))`
  MP_TAC THENL
   [MATCH_MP_TAC RH_TRANSFER_WALL_EREAL_LET THEN
    EXISTS_TAC `rh_pl_eval (rh_pl_finset_sup C (g:real^2#real->pl)) P` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RH_PL_EVAL_MONO THEN
    REWRITE_TAC[rh_pl_le] THEN X_GEN_TAC `x:real^2` THEN
    ASM_SIMP_TAC[RH_PL_SUP_PRIME_APPLY; REAL_LE_SUP_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY;
      EXISTS_IN_IMAGE] THEN EXISTS_TAC `c:real^2#real` THEN
    ASM_REWRITE_TAC[REAL_LE_REFL];
    ASM_SMT_TAC[RH_PL_EVAL_NEG; RH_PL_EVAL_PAIR; RH_PAIR_MK_PROJ; RH_TRANSFER_WALL_EREAL_RES]]);;

let RH_TRANSFER_WALL_SIGN = prove
 (`!(C:(real^2#real)->bool) (x:real^2).
     FINITE C /\ ~(C = {})
     ==> sup (IMAGE (\c. if c IN {c | c IN C /\ SND c < FST c dot x}
                         then SND c - FST c dot x else FST c dot x - SND c) C)
         <= &0 /\
         ((!c. c IN C ==> ~(FST c dot x = SND c))
          ==> sup (IMAGE (\c. if c IN {c | c IN C /\ SND c < FST c dot x}
                              then SND c - FST c dot x else FST c dot x - SND c) C)
              < &0)`,
  ASM_SIMP_TAC[REAL_SUP_LE_FINITE; REAL_SUP_LT_FINITE; FINITE_IMAGE;
               IMAGE_EQ_EMPTY; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let RH_TRANSFER_WALL_ZERO = prove
 (`!(C:(real^2#real)->bool).
     FINITE C /\ ~(C = {}) /\ (!c. c IN C ==> rh_transfer_cut c)
     ==> sup (IMAGE (\c. if c IN {} then SND c - FST c dot vec 0
                         else FST c dot vec 0 - SND c) C) < &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_SUP_LT_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE;
               NOT_IN_EMPTY; DOT_RZERO] THEN
  ASM_SMT_TAC[rh_transfer_cut]);;

let RH_TRANSFER_WALL_NEGLIGIBLE = prove
 (`!(C:(real^2#real)->bool).
     FINITE C /\ (!c. c IN C ==> rh_transfer_cut c)
     ==> negligible (UNIONS (IMAGE (\c. {x:real^2 | FST c dot x = SND c}) C)) /\
         (!x. ~(x IN UNIONS (IMAGE (\c. {x:real^2 | FST c dot x = SND c}) C))
              ==> !c. c IN C ==> ~(FST c dot x = SND c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC NEGLIGIBLE_UNIONS THEN ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[NEGLIGIBLE_HYPERPLANE; rh_transfer_cut];
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]]);;

let RH_TRANSFER_WALL_PL_CONTINUOUS = prove
 (`!f:pl. (lift o rh_pl_fun f) continuous_on (:real^2)`,
  ASM_SMT_TAC[CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN; CONTINUOUS_MAP_EQ_LIFT; RH_PL_CONTINUOUS]);;

let RH_TRANSFER_WALL_MASK_EXISTS_CHEAP = prove
 (`!(C:(real^2#real)->bool) (H:real) (eps:real).
        FINITE C /\ ~(C = {}) /\ (!c. c IN C ==> rh_transfer_cut c) /\
        &0 < H /\ &0 < eps
        ==> ?W. rh_transfer_wall_mask C H W /\
                !t. rh_bose_integral t
                      (\x. max (rh_pl_fun
                                  (rh_mask_profile (rh_transfer_wall_mask_m W))
                                  x) (&0)) <= eps`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `vv s =
    rh_pl_finset_sup C
     (\c:real^2#real.
        if c IN s then rh_pl_neg (rh_pair_pl (rh_pair_mk (FST c) (--(SND c))))
        else rh_pair_pl (rh_pair_mk (FST c) (--(SND c))))` THEN
  MP_TAC(SPEC `C:(real^2#real)->bool` RH_TRANSFER_WALL_VIOLATION) THEN
  ASM_REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  ABBREV_TAC
   `tg (n:num) (s:(real^2#real)->bool) =
    if s = {} then rh_pl_add (rh_pl_smul (&n) (vv s)) (rh_pl_const (H + &1))
    else rh_pl_sup (rh_pl_add (rh_pl_smul (&n) (vv s)) (rh_pl_const (H + &1)))
                   rh_pl_zero` THEN
  MP_TAC(GENL [`n:num`; `s:(real^2#real)->bool`] (ISPECL
   [`(vv:((real^2#real)->bool)->pl) s`; `n:num`; `H:real`;
    `s:(real^2#real)->bool`] RH_TRANSFER_WALL_TARGET)) THEN
  ASM_REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE {s:(real^2#real)->bool | s SUBSET C} /\
    ~({s:(real^2#real)->bool | s SUBSET C} = {})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_POWERSET; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    MESON_TAC[EMPTY_SUBSET];
    ALL_TAC] THEN
  MP_TAC(GEN `n:num` (ISPECL
   [`{s:(real^2#real)->bool | s SUBSET C}`;
    `\s:(real^2#real)->bool.
        rh_pl_add (tg n s) (rh_pl_const (&1 / (&n + &1)))`;
    `&1 / (&n + &1)`] RH_MASK_EXISTS_APPROX)) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_01; REAL_ARITH `&0 < &n + &1`] THEN
  REWRITE_TAC[SKOLEM_THM; IN_ELIM_THM; RH_PL_ADD_APPLY; RH_PL_CONST_APPLY;
              FORALL_AND_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:num->rh_mask`
    (X_CHOOSE_THEN `asg:num->idx->((real^2#real)->bool)`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "cl") (LABEL_TAC "pf")))))) THEN
  MP_TAC(ISPECL
   [`\n:num. rh_pl_fun (rh_mask_profile (M n))`;
    `rh_pl_fun ((vv:((real^2#real)->bool)->pl) {})`;
    `\x:real^2. rh_pl_fun (vv
                             {c | c IN C /\ SND c < FST c dot x}) x`;
    `UNIONS (IMAGE (\c:real^2#real. {x:real^2 | FST c dot x = SND c}) C)`;
    `H:real`; `eps:real`] RH_TRANSFER_WALL_CHEAP) THEN
  MP_TAC(SPEC_ALL RH_TRANSFER_WALL_NEGLIGIBLE) THEN
  ASM_REWRITE_TAC[RH_TRANSFER_WALL_PL_CONTINUOUS] THEN STRIP_TAC THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RH_TRANSFER_WALL_ZERO THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RH_TRANSFER_WALL_SIGN];
      ASM_SIMP_TAC[RH_TRANSFER_WALL_SIGN];
      REPEAT GEN_TAC THEN
      USE_THEN "pf" (MP_TAC o SPECL
       [`n:num`; `{}:(real^2#real)->bool`; `x:real^2`]);
      REPEAT GEN_TAC THEN
      USE_THEN "pf" (MP_TAC o SPECL
       [`n:num`; `{c:real^2#real | c IN C /\ SND c < FST c dot x}`;
        `x:real^2`])] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `((M:num->rh_mask) n,(asg:num->idx->((real^2#real)->bool)) n,
               (tg:num->((real^2#real)->bool)->pl) n)` THEN
  ASM_REWRITE_TAC[rh_transfer_wall_mask; rh_transfer_wall_mask_m;
                  rh_transfer_wall_mask_assign; rh_transfer_wall_mask_wall] THEN
  ASM_SMT_TAC[rh_pl_le]);;

(* ------------------------------------------------------------------------- *)
(* Applying the mask.                                                        *)
(* ------------------------------------------------------------------------- *)

let RH_TRANSFER_WALL_MASK_ASSIGN_HEAD = prove
 (`!(C:(real^2#real)->bool) (H:real) W.
        rh_transfer_wall_mask C H W
        ==> rh_transfer_wall_mask_assign W ixnone = {}`,
  ASM_SMT_TAC[rh_transfer_wall_mask; RH_MASK_IXOPTION_LEMMA; rh_pl_le; RH_PL_CONST_APPLY;
    RH_MASK_CLAUSE_NONE; RH_MASK_PROFILE_ZERO]);;

let RH_TRANSFER_WALL_SUM_GROUP = prove
 (`!(r:R ring) (f:A->B) (g:A->R) s t.
        FINITE s /\ FINITE t /\ IMAGE f s SUBSET t /\
        (!x. x IN s ==> g x IN ring_carrier r)
        ==> ring_sum r t (\y. ring_sum r {x | x IN s /\ f x = y} g) =
            ring_sum r s g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_SUM_RESTRICT_SET] THEN
  MP_TAC(ISPECL [`r:R ring`;
                 `\(x:A) (y:B). if f x = y then (g:A->R) x else ring_0 r`;
                 `s:A->bool`; `t:B->bool`] RING_SUM_SWAP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_0];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r t (\y. if y = (f:A->B) x then (g:A->R) x else ring_0 r)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ];
    SUBGOAL_THEN `(f:A->B) x IN t` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[RING_SUM_DELTA]]]);;

let RH_TRANSFER_WALL_VANISHES_SUM = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) (s:K->bool) z.
        FINITE s /\
        (!i. i IN s ==> z i IN ring_carrier (rh_signal_ring r Ls Xs) /\
                        !l. l IN Ls ==> z i l monomial_1 = ring_0 r)
        ==> !l. l IN Ls
                ==> ring_sum (rh_signal_ring r Ls Xs) s z l monomial_1 =
                    ring_0 r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; FORALL_IN_INSERT; RH_SIGNAL_RING; RESTRICTION; poly_0; poly_const;
    poly_add; RING_ADD_LZERO; RING_0]);;

let RH_TRANSFER_WALL_MASK_RESOLVE = prove
 (`!(r:R ring) (TT:(R)rh_bose) (C:(real^2#real)->bool) (H:real) W
    (j:idx->idx) (x:idx->(idx->num)->R).
        FINITE C /\ rh_bose r TT /\ rh_transfer_wall_mask C H W /\
        x IN ring_carrier (rh_bose_signals r TT) /\
        rh_mask_applied r (rh_transfer_wall_mask_m W) TT j x /\
        rh_bose_taps r TT x (vec 0)
        ==> ?u. rh_transfer_resolution r TT H C x u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_TRANSFER_WALL_MASK_ASSIGN_HEAD) THEN
  UNDISCH_TAC `rh_transfer_wall_mask C H W` THEN
  REWRITE_TAC[rh_transfer_wall_mask] THEN
  ABBREV_TAC `M = rh_transfer_wall_mask_m W` THEN
  ABBREV_TAC `asg = rh_transfer_wall_mask_assign W` THEN
  ABBREV_TAC `wl = rh_transfer_wall_mask_wall W` THEN
  STRIP_TAC THEN
  ABBREV_TAC `sh = rh_mask_share (r:R ring) (rh_bose_l (TT:(R)rh_bose))
                     (rh_bose_x TT) M j (x:idx->(idx->num)->R)` THEN
  ABBREV_TAC `Yo = ixoption (rh_mask_y M)` THEN
  SUBGOAL_THEN `FINITE (Yo:idx->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXOPTION; rh_mask_valid];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN rh_mask_y M ==> (j:idx->idx) y IN rh_bose_x (TT:(R)rh_bose)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_mask_applied]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN Yo ==> (sh:idx->idx->(idx->num)->R) c IN
                    ring_carrier (rh_bose_signals r TT)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Yo" THEN REWRITE_TAC[RH_MASK_IXOPTION_LEMMA] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "sh" THENL
     [ASM_SIMP_TAC[RH_MASK_SHARE_NONE; GSYM rh_bose_signals; RING_SUB; RING_SUM];
      ASM_SIMP_TAC[RH_MASK_SHARE_SOME; rh_bose_signals; RH_SIGNAL_VAR]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN Yo ==> rh_bose_tapped (r:R ring) TT
                      ((sh:idx->idx->(idx->num)->R) c) (rh_mask_clause M c)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_MASK_APPLIED_TAPPED_SHARE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum (rh_bose_signals r TT) Yo (sh:idx->idx->(idx->num)->R) = x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose_signals; RH_MASK_SUM_SHARE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?u:((real^2#real)->bool)->idx->(idx->num)->R.
      !s. u s = ring_sum (rh_bose_signals r TT) {c | c IN Yo /\ asg c = s}
                  (sh:idx->idx->(idx->num)->R)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `\s:(real^2#real)->bool.
      ring_sum (rh_bose_signals r TT) {c | c IN Yo /\ asg c = s}
                  (sh:idx->idx->(idx->num)->R)` THEN REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `u:((real^2#real)->bool)->idx->(idx->num)->R` THEN
  SUBGOAL_THEN
   `!s. (u:((real^2#real)->bool)->idx->(idx->num)->R) s IN
        ring_carrier (rh_bose_signals r TT)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum (rh_bose_signals r TT) {s:(real^2#real)->bool | s SUBSET C}
      (u:((real^2#real)->bool)->idx->(idx->num)->R) = x`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(u:((real^2#real)->bool)->idx->(idx->num)->R) =
      (\s. ring_sum (rh_bose_signals r TT) {c | c IN Yo /\ asg c = s}
             (sh:idx->idx->(idx->num)->R))`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RH_TRANSFER_WALL_SUM_GROUP o
      lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_POWERSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s SUBSET C
        ==> rh_bose_tapped (r:R ring) TT
              ((u:((real^2#real)->bool)->idx->(idx->num)->R) s) (wl s)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RH_BOSE_TAPPED_SUM THEN ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    ASM_SMT_TAC[RH_BOSE_TAPPED_MONO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s SUBSET C /\ ~(s = {})
        ==> rh_bose_taps (r:R ring) TT
              ((u:((real^2#real)->bool)->idx->(idx->num)->R) s) (vec 0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose_tapped; RH_PAIR_PL_ZERO; RH_PL_CONST_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s SUBSET C
        ==> rh_bose_taps (r:R ring) TT
              ((u:((real^2#real)->bool)->idx->(idx->num)->R) s) (vec 0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:(real^2#real)->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `s:(real^2#real)->bool = {}` THENL
     [ALL_TAC; ASM_SIMP_TAC[]] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN
     `(u:((real^2#real)->bool)->idx->(idx->num)->R) {} =
      ring_sub (rh_bose_signals r TT) x
        (ring_sum (rh_bose_signals (r:R ring) TT)
           ({s | s SUBSET C} DELETE {}) u)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_DELETE; FINITE_POWERSET; IN_ELIM_THM] THEN
      MATCH_MP_TAC(RING_RULE
       `!(r:A ring) x y. x IN ring_carrier r /\ y IN ring_carrier r
                         ==> y = ring_sub r x (ring_sub r x y)`) THEN
      ASM_REWRITE_TAC[RING_SUM];
      ALL_TAC] THEN
    ASM_SMT_TAC[RH_BOSE_TAPS_SUB; RH_BOSE_TAPS_SUM; FINITE_DELETE; FINITE_POWERSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. ~(s = {})
        ==> !l. l IN rh_bose_l (TT:(R)rh_bose)
                ==> (u:((real^2#real)->bool)->idx->(idx->num)->R) s l monomial_1 =
                    ring_0 r`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:(real^2#real)->bool` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[rh_bose_signals] THEN
    MATCH_MP_TAC RH_TRANSFER_WALL_VANISHES_SUM THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_RESTRICT]; ALL_TAC] THEN
    X_GEN_TAC `c:idx` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[GSYM rh_bose_signals]; ALL_TAC] THEN
    UNDISCH_TAC `(c:idx) IN Yo` THEN EXPAND_TAC "Yo" THEN
    REWRITE_TAC[RH_MASK_IXOPTION_LEMMA] THEN STRIP_TAC THENL
     [ASM_SMT_TAC[];
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "sh" THEN
      SIMP_TAC[RH_MASK_SHARE_SOME; RH_SIGNAL_VAR_APPLY; poly_var;
               MONOMIAL_VAR_1]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) && is_eq(snd(dest_forall(concl th))) &&
    can (find_term ((=) `Yo:idx->bool`)) (concl th))) THEN
  ASM_REWRITE_TAC[rh_transfer_resolution] THEN
  X_GEN_TAC `s:(real^2#real)->bool` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[rh_transfer_localized] THEN
  EXISTS_TAC `rh_pl_sup (wl (s:(real^2#real)->bool)) rh_pl_zero` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_TAPPED_SUP; RH_PAIR_PL_ZERO; RH_BOSE_TAPS_TAPPED];
    REWRITE_TAC[rh_pl_le; RH_PL_SUP_APPLY; RH_PL_CONST_APPLY;
                GSYM RH_PL_CONST_ZERO] THEN REAL_ARITH_TAC;
    X_GEN_TAC `P:momentum` THEN DISCH_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC LIB_EREAL_LE_TRANS `rh_pl_eval (rh_pl_sup (wl (s:(real^2#real)->bool)) rh_pl_zero) P`
      THEN
    ASM_SMT_TAC[RH_PL_EVAL_MONO; rh_pl_le; RH_PL_SUP_APPLY]]);;
