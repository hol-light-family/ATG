(* ========================================================================= *)
(* The walls of the binary splits (pointed triangles with a long axial and   *)
(* a shorter transverse direction, placed outside the half plane with inner  *)
(* normal v), their large support off the half plane (RH_FAN_WALL_SUPPORT),  *)
(* the specific tips of the gap split (RH_FAN_GAP_TIPS), the width defect    *)
(* of the two children at a cut (RH_FAN_WALL_DEFECT) and the width cost of   *)
(* one wall (RH_FAN_WALL_WIDTH).                                             *)
(*                                                                           *)
(*   rh_fan_wall Q v         the wall: the triangle of the axial and the     *)
(*                           transverse vector                               *)
(*   rh_fan_triangle a b     the sup of the segments to a + b and to a - b   *)
(*   rh_fan_perp v           the vector with the coordinates v$2, --(v$1)    *)
(*   rh_fan_axial Q v        Q^210 times the negative of the normalized v    *)
(*   rh_fan_transverse Q v   3 Q^10 times rh_fan_perp of the normalized v    *)
(*                                                                           *)
(* Encoding (RH/rh_price_geometry_cell.ml): a cell is a set of real^2 with   *)
(* rh_cell; the order of cells is SUBSET; the sup of two cells, the segment  *)
(* to x, the support and the width of a cell are rh_cell_sup, rh_cell_seg,   *)
(* rh_cell_support (evaluated by rh_pl_fun), rh_cell_width. The normalized   *)
(* v is inv(norm v) % v (0 at v = 0); the inner product is dot.              *)
(* RH_FAN_WALL_CELL says that a wall is a cell.                              *)
(* The lemmas RH_FAN_WALL_NORMALIZE, _PERP_NEG, _PERP_NORM, _NEG,            *)
(* _AXIAL_NORM, _TRANSVERSE_NORM, _TRIANGLE_CELL, _TRIANGLE_SUPPORT,         *)
(* _NORM_LE, _OVERLAP, _SECOND_DIFF are internal to the proofs.              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_price_geometry_cell.ml";;
needs "RH/rh_price_geometry_width.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Walls.                                                                    *)
(* ------------------------------------------------------------------------- *)

let rh_fan_triangle = new_definition
 `rh_fan_triangle (a:real^2) (b:real^2) =
    rh_cell_sup (rh_cell_seg (a + b)) (rh_cell_seg (a - b))`;;

let rh_fan_perp = new_definition
 `rh_fan_perp (v:real^2) = vector[v$2; --(v$1)]:real^2`;;

let rh_fan_axial = new_definition
 `rh_fan_axial (Q:real) (v:real^2) = Q pow 210 % --(inv(norm v) % v)`;;

let rh_fan_transverse = new_definition
 `rh_fan_transverse (Q:real) (v:real^2) =
    (&3 * Q pow 10) % rh_fan_perp (inv(norm v) % v)`;;

let rh_fan_wall = new_definition
 `rh_fan_wall (Q:real) (v:real^2) =
    rh_fan_triangle (rh_fan_axial Q v) (rh_fan_transverse Q v)`;;

let RH_FAN_WALL_NORMALIZE = prove
 (`!v:real^2. ~(v = vec 0) ==> norm (inv(norm v) % v) = &1`,
  SIMP_TAC[NORM_MUL; REAL_ABS_INV; REAL_ABS_NORM; REAL_MUL_LINV; NORM_EQ_0]);;

let RH_FAN_WALL_PERP_NEG = prove
 (`!v:real^2. rh_fan_perp (--v) = --(rh_fan_perp v)`,
  SIMP_TAC[rh_fan_perp; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
           VECTOR_NEG_COMPONENT] THEN REAL_ARITH_TAC);;

let RH_FAN_WALL_PERP_NORM = prove
 (`!v:real^2. norm (rh_fan_perp v) = norm v`,
  ASM_SMT_TAC[vector_norm; DOT_2; rh_fan_perp; VECTOR_2]);;

let RH_FAN_WALL_NEG = prove
 (`!(Q:real) (v:real^2).
     rh_fan_wall Q (--v) =
     rh_fan_triangle (--(rh_fan_axial Q v)) (--(rh_fan_transverse Q v))`,
  REWRITE_TAC[rh_fan_wall; rh_fan_axial; rh_fan_transverse; NORM_NEG;
              VECTOR_MUL_RNEG; RH_FAN_WALL_PERP_NEG]);;

let RH_FAN_WALL_AXIAL_NORM = prove
 (`!(Q:real) (v:real^2).
     &0 <= Q /\ ~(v = vec 0) ==> norm (rh_fan_axial Q v) = Q pow 210`,
  ASM_SIMP_TAC[rh_fan_axial; NORM_MUL; NORM_NEG; RH_FAN_WALL_NORMALIZE; REAL_MUL_RID;
    REAL_ABS_POW; real_abs]);;

let RH_FAN_WALL_TRANSVERSE_NORM = prove
 (`!(Q:real) (v:real^2).
     &0 <= Q /\ ~(v = vec 0) ==> norm (rh_fan_transverse Q v) = &3 * Q pow 10`,
  ASM_SIMP_TAC[rh_fan_transverse; NORM_MUL; RH_FAN_WALL_PERP_NORM; RH_FAN_WALL_NORMALIZE;
    REAL_MUL_RID; REAL_ABS_MUL; REAL_ABS_POW; REAL_ABS_NUM; real_abs]);;

let RH_FAN_WALL_TRIANGLE_CELL = prove
 (`!a b:real^2. rh_cell (rh_fan_triangle a b)`,
  SIMP_TAC[rh_fan_triangle; RH_CELL_SUP; RH_CELL_SEG]);;

let RH_FAN_WALL_TRIANGLE_SUPPORT = prove
 (`!(a:real^2) b P.
     rh_pl_fun (rh_cell_support (rh_fan_triangle a b)) P =
     max (max ((a + b) dot P) (&0)) (max ((a - b) dot P) (&0))`,
  SIMP_TAC[rh_fan_triangle; RH_CELL_SUPPORT_SUP; RH_CELL_SEG; RH_PL_SUP_APPLY;
           RH_CELL_SUPPORT_SEG]);;

let RH_FAN_WALL_NORM_LE = prove
 (`!(n:real^2) P.
     norm n = &1 ==> norm P <= abs (n dot P) + abs (rh_fan_perp n dot P)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[vector_norm] THEN
  MATCH_MP_TAC REAL_LE_LSQRT THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(n:real^2)$1 pow 2 + n$2 pow 2 = &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[vector_norm; DOT_2; SQRT_POW_2; REAL_LE_SQUARE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(P:real^2) dot P = ((n:real^2) dot P) pow 2 +
                                   (rh_fan_perp n dot P) pow 2`
  SUBST1_TAC THENL
   [REWRITE_TAC[DOT_2; rh_fan_perp; VECTOR_2] THEN
    UNDISCH_TAC `(n:real^2)$1 pow 2 + n$2 pow 2 = &1` THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
  MP_TAC(SPECL [`abs((n:real^2) dot P)`; `abs(rh_fan_perp n dot (P:real^2))`]
    REAL_LE_MUL) THEN
  REWRITE_TAC[REAL_ABS_POS] THEN REAL_ARITH_TAC);;

let RH_FAN_WALL_CELL = prove
 (`!(Q:real) (v:real^2). rh_cell (rh_fan_wall Q v)`,
  REWRITE_TAC[rh_fan_wall; RH_FAN_WALL_TRIANGLE_CELL]);;

(* ------------------------------------------------------------------------- *)
(* The gap tips.                                                             *)
(* ------------------------------------------------------------------------- *)

let RH_FAN_GAP_TIPS = prove
 (`!Q:real.
        ?v:real^2.
            ~(v = vec 0) /\
            rh_cell_seg (vector[&3 * Q pow 10; --(Q pow 210)]) SUBSET
            rh_fan_wall Q v /\
            rh_cell_seg (vector[&3 * Q pow 10; Q pow 210]) SUBSET
            rh_fan_wall Q (--v)`,
  GEN_TAC THEN EXISTS_TAC `vector[&0; &1]:real^2` THEN
  SUBGOAL_THEN `norm(vector[&0; &1]:real^2) = &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[vector_norm; DOT_2; VECTOR_2; SQRT_1];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VEC_COMPONENT] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[rh_fan_wall; rh_fan_triangle] THEN
    SUBGOAL_THEN
     `rh_fan_axial Q (vector[&0;&1]) + rh_fan_transverse Q (vector[&0;&1]) =
      vector[&3 * Q pow 10; --(Q pow 210)]`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[rh_fan_axial; rh_fan_transverse; rh_fan_perp; REAL_INV_1;
                      VECTOR_MUL_LID] THEN
      SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
               VECTOR_MUL_COMPONENT; VECTOR_NEG_COMPONENT] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[RH_CELL_LE_SUP]];
    REWRITE_TAC[RH_FAN_WALL_NEG; rh_fan_triangle] THEN
    SUBGOAL_THEN
     `--rh_fan_axial Q (vector[&0;&1]) - --rh_fan_transverse Q (vector[&0;&1]) =
      vector[&3 * Q pow 10; Q pow 210]`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[rh_fan_axial; rh_fan_transverse; rh_fan_perp; REAL_INV_1;
                      VECTOR_MUL_LID] THEN
      SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_SUB_COMPONENT;
               VECTOR_MUL_COMPONENT; VECTOR_NEG_COMPONENT] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[RH_CELL_LE_SUP]]]);;

(* ------------------------------------------------------------------------- *)
(* Support.                                                                  *)
(* ------------------------------------------------------------------------- *)

let RH_FAN_WALL_SUPPORT = prove
 (`!(Q:real) (v:real^2) (P:real^2).
        &1 <= Q /\ ~(v = vec 0) /\ v dot P <= &0
        ==> Q * norm P <= rh_pl_fun (rh_cell_support (rh_fan_wall Q v)) P`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_fan_wall; RH_FAN_WALL_TRIANGLE_SUPPORT] THEN
  ABBREV_TAC `n:real^2 = inv(norm v) % v` THEN
  SUBGOAL_THEN `(n:real^2) dot P <= &0` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN REWRITE_TAC[DOT_LMUL] THEN
    ASM_SMT_TAC[REAL_MUL_RNEG; REAL_LE_MUL; REAL_LE_INV_EQ; NORM_POS_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_fan_axial; rh_fan_transverse; DOT_LADD; DOT_LSUB; DOT_LMUL;
    DOT_LNEG] THEN
  SUBGOAL_THEN `Q <= Q pow 210 /\ Q <= Q pow 10` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_MONO];
    ALL_TAC] THEN
  ABBREV_TAC `x = (n:real^2) dot P` THEN
  ABBREV_TAC `y = rh_fan_perp (n:real^2) dot P` THEN
  SUBGOAL_THEN `&0 <= (Q pow 210 - Q) * abs(x:real) /\
                &0 <= (&3 * Q pow 10 - Q) * abs(y:real) /\
                Q * norm(P:real^2) <= Q * (abs x + abs y)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_LMUL; RH_FAN_WALL_NORM_LE; RH_FAN_WALL_NORMALIZE];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(x:real) = --x` SUBST_ALL_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `&0 <= y:real` THENL
   [SUBGOAL_THEN `abs(y:real) = y` SUBST_ALL_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC];
    SUBGOAL_THEN `abs(y:real) = --y` SUBST_ALL_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC]] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Width defect and width cost.                                              *)
(* ------------------------------------------------------------------------- *)

let RH_FAN_WALL_OVERLAP = prove
 (`!u x y a.
     &0 <= u /\ x + y = a + a
     ==> max u (max (max x (&0)) (max y (&0))) +
         max u (max (max (--x) (&0)) (max (--y) (&0))) +
         (max a (&0) + max a (&0)) <=
         u + max (max u (max (max x (&0)) (max y (&0))))
                 (max u (max (max (--x) (&0)) (max (--y) (&0)))) +
         (max x (&0) + max y (&0))`,
  ASM_SMT_TAC[]);;

let RH_FAN_WALL_SECOND_DIFF = prove
 (`!a b:real^2.
     (norm(a + b) + norm(a - b) - (norm a + norm a)) * norm a <= norm b pow 2`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `norm(a + b:real^2) - norm(a:real^2)` REAL_LE_SQUARE) THEN
  MP_TAC(SPEC `norm(a - b:real^2) - norm(a:real^2)` REAL_LE_SQUARE) THEN
  ASM_SMT_TAC[NORM_POW_2; DOT_RADD; DOT_RSUB; DOT_SYM]);;

let RH_FAN_WALL_DEFECT = prove
 (`!(Q:real) (v:real^2) (U:real^2->bool).
        &0 < Q /\ ~(v = vec 0) /\ rh_cell U
        ==> rh_cell_width (rh_cell_sup U (rh_fan_wall Q v)) +
            rh_cell_width (rh_cell_sup U (rh_fan_wall Q (--v))) -
            rh_cell_width U -
            rh_cell_width (rh_cell_sup (rh_cell_sup U (rh_fan_wall Q v))
                                       (rh_cell_sup U (rh_fan_wall Q (--v))))
            <= &9 / Q pow 190`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RH_FAN_WALL_NEG; rh_fan_wall] THEN
  ABBREV_TAC `a = rh_fan_axial Q (v:real^2)` THEN
  ABBREV_TAC `b = rh_fan_transverse Q (v:real^2)` THEN
  SUBGOAL_THEN `norm(a:real^2) = Q pow 210 /\ norm(b:real^2) = &3 * Q pow 10`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_FAN_WALL_AXIAL_NORM; RH_FAN_WALL_TRANSVERSE_NORM];
    ALL_TAC] THEN
  ABBREV_TAC `A = rh_cell_sup U (rh_fan_triangle a b)` THEN
  ABBREV_TAC `B = rh_cell_sup U (rh_fan_triangle (--a) (--b))` THEN
  SUBGOAL_THEN `rh_cell (A:real^2->bool) /\ rh_cell (B:real^2->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "B"] THEN
    ASM_SIMP_TAC[RH_CELL_SUP; RH_FAN_WALL_TRIANGLE_CELL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rh_cell_add (rh_cell_add A B) (rh_cell_add (rh_cell_seg a) (rh_cell_seg a))`;
    `rh_cell_add (rh_cell_add U (rh_cell_sup A B))
                 (rh_cell_add (rh_cell_seg (a + b)) (rh_cell_seg (a - b)))`]
   RH_CELL_WIDTH_MONO) THEN
  ASM_SIMP_TAC[RH_CELL_ADD; RH_CELL_SUP; RH_CELL_SEG; RH_CELL_WIDTH_ADD;
               RH_CELL_WIDTH_SEG] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`rh_cell_add (rh_cell_add A B) (rh_cell_add (rh_cell_seg a) (rh_cell_seg a))`;
      `rh_cell_add (rh_cell_add U (rh_cell_sup A B))
                   (rh_cell_add (rh_cell_seg (a + b)) (rh_cell_seg (a - b)))`]
     RH_CELL_SUPPORT_LE_SUPPORT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RH_CELL_ADD; RH_CELL_SUP; RH_CELL_SEG];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[RH_CELL_SUPPORT_ADD; RH_CELL_SUPPORT_SUP; RH_CELL_ADD; RH_CELL_SUP;
      RH_CELL_SEG; rh_pl_le; RH_PL_ADD_APPLY; RH_PL_SUP_APPLY; RH_CELL_SUPPORT_SEG] THEN
    X_GEN_TAC `P:real^2` THEN
    MAP_EVERY EXPAND_TAC ["A"; "B"] THEN
    ASM_SIMP_TAC[RH_CELL_SUPPORT_SUP; RH_FAN_WALL_TRIANGLE_CELL; RH_PL_SUP_APPLY;
                 RH_FAN_WALL_TRIANGLE_SUPPORT] THEN
    MP_TAC(SPECL [`rh_pl_fun (rh_cell_support U) (P:real^2)`;
                  `(a + b:real^2) dot P`; `(a - b:real^2) dot P`;
                  `(a:real^2) dot P`] RH_FAN_WALL_OVERLAP) THEN
    ASM_SIMP_TAC[RH_CELL_SUPPORT_NONNEG_APPLY; DOT_LADD; DOT_LSUB; DOT_LNEG] THEN
    ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < Q pow 20 /\ &0 < Q pow 190` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `Q pow 210 = Q pow 20 * Q pow 190 /\
                (&3 * Q pow 10) pow 2 = &9 * Q pow 20`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(a + b:real^2) + norm(a - b) - (Q pow 210 + Q pow 210) <= &9 / Q pow 190`
  MP_TAC THENL
   [SUBGOAL_THEN `&9 / Q pow 190 = (&3 * Q pow 10) pow 2 / Q pow 210`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[] THEN
      MAP_EVERY (fun t -> ABBREV_TAC t) [`q20 = Q pow 20`; `q190 = Q pow 190`] THEN
      UNDISCH_TAC `&0 < q20` THEN UNDISCH_TAC `&0 < q190` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_POW_LT; REAL_LE_RDIV_EQ; RH_FAN_WALL_SECOND_DIFF];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let RH_FAN_WALL_WIDTH = prove
 (`!(Q:real) (v:real^2) (U:real^2->bool).
        &1 <= Q /\ ~(v = vec 0) /\ rh_cell U
        ==> rh_cell_width (rh_cell_sup U (rh_fan_wall Q v)) - rh_cell_width U
            <= &8 * Q pow 210`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`U:real^2->bool`; `rh_fan_wall Q (v:real^2)`] RH_CELL_WIDTH_SUP_LE) THEN
  ASM_REWRITE_TAC[RH_FAN_WALL_CELL; rh_fan_wall; rh_fan_triangle] THEN
  MP_TAC(ISPECL [`rh_cell_seg (rh_fan_axial Q v + rh_fan_transverse Q (v:real^2))`;
                 `rh_cell_seg (rh_fan_axial Q v - rh_fan_transverse Q (v:real^2))`]
    RH_CELL_WIDTH_SUP_LE) THEN
  REWRITE_TAC[RH_CELL_SEG; RH_CELL_WIDTH_SEG] THEN
  MP_TAC(ISPECL [`rh_fan_axial Q (v:real^2)`; `rh_fan_transverse Q (v:real^2)`]
    NORM_TRIANGLE) THEN
  MP_TAC(ISPECL [`rh_fan_axial Q (v:real^2)`; `--rh_fan_transverse Q (v:real^2)`]
    NORM_TRIANGLE) THEN
  REWRITE_TAC[NORM_NEG; GSYM VECTOR_SUB] THEN
  SUBGOAL_THEN `&0 <= Q` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_FAN_WALL_AXIAL_NORM; RH_FAN_WALL_TRANSVERSE_NORM] THEN
  SUBGOAL_THEN `Q pow 10 <= Q pow 210` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  REAL_ARITH_TAC);;
