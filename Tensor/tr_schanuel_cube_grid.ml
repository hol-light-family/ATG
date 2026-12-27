(* ========================================================================= *)
(* Integer grids and boxes over a finite set of axes, unit steps, averaged   *)
(* derivative bounds by telescoping, positions of grid points in the plane,  *)
(* cells of a coarser grid, the dyadic parameters of the two meshes, and the *)
(* sites of the scaffold (anchors, remote test points, hidden points).       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - The axes are a set iota:I->bool, FINITE where needed. Grid points are  *)
(*    functions x:I->num that vanish off iota:                               *)
(*      tr_schanuel_cube_grid iota n = the x with x i < n on iota and x i =  *)
(*                                     0 off iota (half-open grid)           *)
(*      tr_schanuel_cube_box iota n  = tr_schanuel_cube_grid iota (n + 1)    *)
(*    The sum of grid points is (\j. x j + y j); the step k along the axis   *)
(*    i is tr_schanuel_cube_step i k (the axis i needs i IN iota to stay on  *)
(*    the grid, as in the hypotheses).                                       *)
(*  - Averages over a finite set s are written out as sum s f / &(CARD s).   *)
(*  - The plane is real^2, the vertices are v:I->real^2; the position of a   *)
(*    grid point and the extent sum over iota:                               *)
(*    tr_schanuel_cube_pos iota v n x, tr_schanuel_cube_extent iota v.       *)
(*    The first unit vector is basis 1.                                      *)
(*  - A batch is a number n with the predicate tr_schanuel_cube_batch n (a   *)
(*    power of 2, at least 2); tr_schanuel_cube_batch_h,                     *)
(*    tr_schanuel_cube_batch_side, tr_schanuel_cube_n, tr_schanuel_cube_l,   *)
(*    tr_schanuel_cube_core and tr_schanuel_cube_batch_of are functions of   *)
(*    numbers (tr_schanuel_cube_batch_h r = inv(&r), ...). That              *)
(*    tr_schanuel_cube_batch_of k is a batch is TR_SCHANUEL_CUBE_BATCH_OF.   *)
(*    The lemmas on batches assume tr_schanuel_cube_batch for each batch     *)
(*    argument. The limit of TR_SCHANUEL_CUBE_BATCH_TENDSTO_H is             *)
(*    ---> &0 sequentially.                                                  *)
(*  - The box points are the sets tr_schanuel_cube_box iota n; the corners,  *)
(*    the boundary and the hidden points are the sets                        *)
(*    tr_schanuel_cube_corner iota, tr_schanuel_cube_boundary iota r and     *)
(*    tr_schanuel_cube_hidden iota r b. An element of the boundary is an     *)
(*    element of the sum type (I->num)+(I option): INL x, INR (SOME i),      *)
(*    INR NONE. tr_schanuel_cube_box_zero is the zero function, in every     *)
(*    box (TR_SCHANUEL_CUBE_BOX_ZERO); tr_schanuel_cube_anchor iota r x is   *)
(*    in the boundary (TR_SCHANUEL_CUBE_ANCHOR).                             *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 70 of the 72 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/realanalysis.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Grids, boxes and steps.                                                   *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_grid = new_definition
 `tr_schanuel_cube_grid (iota:I->bool) (n:num) =
        {x:I->num | (!i. i IN iota ==> x i < n) /\
                    (!i. ~(i IN iota) ==> x i = 0)}`;;

let tr_schanuel_cube_box = new_definition
 `tr_schanuel_cube_box (iota:I->bool) (n:num) =
        tr_schanuel_cube_grid iota (n + 1)`;;

let tr_schanuel_cube_step = new_definition
 `tr_schanuel_cube_step (i:I) (k:num) = \j. if j = i then k else 0`;;

let TR_SCHANUEL_CUBE_STEP_SELF = prove
 (`!(i:I) k. tr_schanuel_cube_step i k i = k`,
  REWRITE_TAC[tr_schanuel_cube_step]);;

let TR_SCHANUEL_CUBE_STEP_OF_NE = prove
 (`!(i:I) j k. ~(j = i) ==> tr_schanuel_cube_step i k j = 0`,
  SIMP_TAC[tr_schanuel_cube_step]);;

let TR_SCHANUEL_CUBE_STEP_ADD = prove
 (`!(i:I) k l.
        tr_schanuel_cube_step i (k + l) =
        \j. tr_schanuel_cube_step i k j + tr_schanuel_cube_step i l j`,
  REWRITE_TAC[tr_schanuel_cube_step; FUN_EQ_THM] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[ADD_CLAUSES]);;

let TR_SCHANUEL_CUBE_MEM_GRID = prove
 (`!(iota:I->bool) n x.
        x IN tr_schanuel_cube_grid iota n <=>
        (!i. i IN iota ==> x i < n) /\ (!i. ~(i IN iota) ==> x i = 0)`,
  REWRITE_TAC[tr_schanuel_cube_grid; IN_ELIM_THM]);;

let TR_SCHANUEL_CUBE_MEM_BOX = prove
 (`!(iota:I->bool) n x.
        x IN tr_schanuel_cube_box iota n <=>
        (!i. i IN iota ==> x i <= n) /\ (!i. ~(i IN iota) ==> x i = 0)`,
  REWRITE_TAC[tr_schanuel_cube_box; tr_schanuel_cube_grid; IN_ELIM_THM;
    ARITH_RULE `x < n + 1 <=> x <= n`]);;

let TR_SCHANUEL_CUBE_GRID_NONEMPTY = prove
 (`!(iota:I->bool) n. 0 < n ==> ~(tr_schanuel_cube_grid iota n = {})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  EXISTS_TAC `(\i. 0):I->num` THEN
  ASM_REWRITE_TAC[TR_SCHANUEL_CUBE_MEM_GRID]);;

let TR_SCHANUEL_CUBE_CARD_GRID = prove
 (`!(iota:I->bool) n.
        FINITE iota
        ==> FINITE(tr_schanuel_cube_grid iota n) /\
            CARD(tr_schanuel_cube_grid iota n) = n EXP CARD iota`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM HAS_SIZE] THEN
  SUBGOAL_THEN
   `tr_schanuel_cube_grid (iota:I->bool) n =
    {f | (!x. x IN iota ==> f x IN {j | j < n}) /\
         (!x. ~(x IN iota) ==> f x = 0)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[tr_schanuel_cube_grid; IN_ELIM_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[HAS_SIZE_FUNSPACE; HAS_SIZE; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]);;

let TR_SCHANUEL_CUBE_GRID_BOX = prove
 (`!(iota:I->bool) n x.
        x IN tr_schanuel_cube_grid iota n ==> x IN tr_schanuel_cube_box iota n`,
  SIMP_TAC[TR_SCHANUEL_CUBE_MEM_GRID; TR_SCHANUEL_CUBE_MEM_BOX; LT_IMP_LE]);;

let TR_SCHANUEL_CUBE_BOX_ADD = prove
 (`!(iota:I->bool) m n x y.
        x IN tr_schanuel_cube_box iota m /\ y IN tr_schanuel_cube_box iota n
        ==> (\j. x j + y j) IN tr_schanuel_cube_box iota (m + n)`,
  SIMP_TAC[TR_SCHANUEL_CUBE_MEM_BOX; ADD_CLAUSES; LE_ADD2]);;

(* ------------------------------------------------------------------------- *)
(* Telescoping: averaged unit differences.                                   *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_CUBE_SUM_SYMDIFF = prove
 (`!(f:A->real) s t.
        FINITE s /\ FINITE t
        ==> sum s f - sum t f = sum (s DIFF t) f - sum (t DIFF s) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(s:A->bool) DIFF t = s DIFF (s INTER t) /\
                t DIFF s = t DIFF (s INTER t)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL [SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[SUM_DIFF]);;

let TR_SCHANUEL_CUBE_GRID_SHIFT_LEFT = prove
 (`!(iota:I->bool) m i.
        0 < m /\ i IN iota
        ==> tr_schanuel_cube_grid iota m DIFF
            IMAGE (\x j. x j + tr_schanuel_cube_step i 1 j)
                  (tr_schanuel_cube_grid iota m) =
            tr_schanuel_cube_grid (iota DELETE i) m`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_DIFF; IN_IMAGE; TR_SCHANUEL_CUBE_MEM_GRID;
              IN_DELETE] THEN
  X_GEN_TAC `x:I->num` THEN EQ_TAC THENL
   [STRIP_TAC THEN
    ASM_CASES_TAC `(x:I->num) i = 0` THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check
     (fun th -> is_neg(concl th) && is_exists(rand(concl th)))) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    EXISTS_TAC `\j:I. if j = i then x j - 1 else x j` THEN
    REWRITE_TAC[FUN_EQ_THM; tr_schanuel_cube_step] THEN
    ASM_SMT_TAC[];
    STRIP_TAC THEN
    SUBGOAL_THEN `(x:I->num) i = 0` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:I` THEN ASM_CASES_TAC `j:I = i` THEN ASM_SIMP_TAC[];
      ASM_SMT_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `y:I->num` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:I` o
        GEN_REWRITE_RULE I [FUN_EQ_THM]) THEN
      ASM_REWRITE_TAC[tr_schanuel_cube_step] THEN ARITH_TAC]]);;

let TR_SCHANUEL_CUBE_GRID_SHIFT_RIGHT = prove
 (`!(iota:I->bool) m i.
        0 < m /\ i IN iota
        ==> IMAGE (\x j. x j + tr_schanuel_cube_step i 1 j)
                  (tr_schanuel_cube_grid iota m) DIFF
            tr_schanuel_cube_grid iota m =
            IMAGE (\x j. x j + tr_schanuel_cube_step i m j)
                  (tr_schanuel_cube_grid (iota DELETE i) m)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_DIFF; IN_IMAGE; TR_SCHANUEL_CUBE_MEM_GRID;
              IN_DELETE] THEN
  X_GEN_TAC `y:I->num` THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `x:I->num` STRIP_ASSUME_TAC) MP_TAC) THEN
    ASM_REWRITE_TAC[tr_schanuel_cube_step] THEN DISCH_TAC THEN
    EXISTS_TAC `\j:I. if j = i then 0 else x j` THEN
    ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `x:I->num` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `\j:I. x j + tr_schanuel_cube_step i (m - 1) j` THEN
      REWRITE_TAC[FUN_EQ_THM; tr_schanuel_cube_step] THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[tr_schanuel_cube_step]]]);;

let TR_SCHANUEL_CUBE_EXPECT_DERIVATIVE_BOUND = prove
 (`!(iota:I->bool) m n i (f:(I->num)->real) C.
        FINITE iota /\ 0 < m /\ n <= 2 * m /\ i IN iota /\
        (!x. x IN tr_schanuel_cube_box iota m ==> abs(f x) <= C)
        ==> abs(sum (tr_schanuel_cube_grid iota m)
                    (\x. &n * (f x -
                              f (\j. x j + tr_schanuel_cube_step i 1 j))) /
                &(CARD(tr_schanuel_cube_grid iota m))) <= &4 * C`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `G = tr_schanuel_cube_grid (iota:I->bool) m` THEN
  ABBREV_TAC `G0 = tr_schanuel_cube_grid ((iota:I->bool) DELETE i) m` THEN
  SUBGOAL_THEN `FINITE(G:(I->num)->bool) /\ FINITE(G0:(I->num)->bool) /\
                CARD G = m * CARD G0 /\ 0 < CARD G0`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CUBE_CARD_GRID; FINITE_DELETE; CARD_DELETE; EXP;
     CARD_EQ_0; EXP_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum G (\x. &n * (f x - f (\j. x j + tr_schanuel_cube_step i 1 j))) =
    &n * (sum G0 f -
          sum (IMAGE (\x j. x j + tr_schanuel_cube_step i m j) G0)
              (f:(I->num)->real))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[SUM_LMUL; SUM_SUB] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`\x j. (x:I->num) j + tr_schanuel_cube_step i 1 j`;
                   `f:(I->num)->real`; `G:(I->num)->bool`] SUM_IMAGE) THEN
    ASM_SMT_TAC[FUN_EQ_THM; o_DEF; TR_SCHANUEL_CUBE_SUM_SYMDIFF;
      FINITE_IMAGE; TR_SCHANUEL_CUBE_GRID_SHIFT_LEFT;
      TR_SCHANUEL_CUBE_GRID_SHIFT_RIGHT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(sum G0 f -
        sum (IMAGE (\x j. x j + tr_schanuel_cube_step i m j) G0)
            (f:(I->num)->real)) <= &2 * C * &(CARD(G0:(I->num)->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `abs a <= c /\ abs b <= c ==> abs(a - b) <= &2 * c`) THEN
    CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `sum G0 (\x. abs((f:(I->num)->real) x))` THEN
      ASM_SIMP_TAC[SUM_ABS] THEN
      MP_TAC(ISPECL [`G0:(I->num)->bool`; `\x. abs((f:(I->num)->real) x)`;
                     `C:real`] SUM_BOUND) THEN
      ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [REAL_MUL_SYM] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `x:I->num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[TR_SCHANUEL_CUBE_MEM_GRID; TR_SCHANUEL_CUBE_MEM_BOX];
      TRANS_TAC REAL_LE_TRANS `sum (IMAGE (\x j. x j + tr_schanuel_cube_step i m j)
        G0) (\x. abs((f:(I->num)->real) x))` THEN
      ASM_SIMP_TAC[SUM_ABS; FINITE_IMAGE] THEN
      MP_TAC(ISPECL [`IMAGE (\x j. x j + tr_schanuel_cube_step i m j)
                            (G0:(I->num)->bool)`;
                     `\x. abs((f:(I->num)->real) x)`; `C:real`] SUM_BOUND) THEN
      ASM_SIMP_TAC[FINITE_IMAGE] THEN
      SUBGOAL_THEN `CARD(IMAGE (\x j. x j + tr_schanuel_cube_step i m j)
                              (G0:(I->num)->bool)) = CARD G0`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[CARD_IMAGE_INJ; FUN_EQ_THM];
        ALL_TAC] THEN
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [REAL_MUL_SYM] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[FORALL_IN_IMAGE] THEN
      X_GEN_TAC `x:I->num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `(x:I->num) IN G0` THEN EXPAND_TAC "G0" THEN
      REWRITE_TAC[TR_SCHANUEL_CUBE_MEM_GRID; TR_SCHANUEL_CUBE_MEM_BOX;
                  IN_DELETE; tr_schanuel_cube_step] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_MUL; REAL_ABS_DIV; REAL_LE_LDIV_EQ; REAL_LT_MUL;
    REAL_OF_NUM_LT; REAL_ABS_MUL; REAL_ABS_NUM] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&n * &2 * C * &(CARD(G0:(I->num)->bool))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `abs((f:(I->num)->real) (\i. 0))` THEN
    ASM_SIMP_TAC[REAL_ABS_POS; TR_SCHANUEL_CUBE_MEM_BOX; LE_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `&n <= &2 * &m` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_LE_RMUL o C CONJ
    (SPEC `CARD(G0:(I->num)->bool)` REAL_POS)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_LE_RMUL o C CONJ
    (ASSUME `&0 <= C`)) THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Positions in the plane.                                                   *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_pos = new_definition
 `tr_schanuel_cube_pos (iota:I->bool) (v:I->real^2) (n:num) (x:I->num) =
        vsum iota (\i. (&(x i) / &n) % v i)`;;

let tr_schanuel_cube_extent = new_definition
 `tr_schanuel_cube_extent (iota:I->bool) (v:I->real^2) =
        sum iota (\i. norm(v i))`;;

let TR_SCHANUEL_CUBE_EXTENT_NONNEG = prove
 (`!(iota:I->bool) v. &0 <= tr_schanuel_cube_extent iota v`,
  SIMP_TAC[tr_schanuel_cube_extent; SUM_POS_LE; NORM_POS_LE]);;

let TR_SCHANUEL_CUBE_POS_ADD = prove
 (`!(iota:I->bool) v n x y.
        FINITE iota
        ==> tr_schanuel_cube_pos iota v n (\j. x j + y j) =
            tr_schanuel_cube_pos iota v n x + tr_schanuel_cube_pos iota v n y`,
  ASM_SMT_TAC[tr_schanuel_cube_pos; VSUM_ADD; VSUM_EQ; VECTOR_ADD_RDISTRIB]);;

let TR_SCHANUEL_CUBE_POS_STEP = prove
 (`!(iota:I->bool) v n i k.
        FINITE iota /\ i IN iota
        ==> tr_schanuel_cube_pos iota v n (tr_schanuel_cube_step i k) =
            (&k / &n) % v i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_cube_pos; tr_schanuel_cube_step] THEN
  ASM_SMT_TAC[VSUM_EQ; VECTOR_MUL_LZERO; VSUM_DELTA]);;

let TR_SCHANUEL_CUBE_DIST_POS_STEP = prove
 (`!(iota:I->bool) v n x i k.
        FINITE iota /\ i IN iota
        ==> dist(tr_schanuel_cube_pos iota v n x,
                 tr_schanuel_cube_pos iota v n
                   (\j. x j + tr_schanuel_cube_step i k j)) =
            (&k / &n) * norm(v i)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_SCHANUEL_CUBE_POS_ADD; ETA_AX;
    TR_SCHANUEL_CUBE_POS_STEP; NORM_ARITH `dist(a:real^N,a + b) = norm b`; NORM_MUL;
    REAL_ABS_DIV; REAL_ABS_NUM]);;

let TR_SCHANUEL_CUBE_NORM_POS_LE = prove
 (`!(iota:I->bool) v m n x.
        FINITE iota /\ x IN tr_schanuel_cube_box iota m
        ==> norm(tr_schanuel_cube_pos iota v n x) <=
            (&m / &n) * tr_schanuel_cube_extent iota v`,
  ASM_SMT_TAC[tr_schanuel_cube_pos; tr_schanuel_cube_extent; SUM_LMUL; VSUM_NORM_LE;
    NORM_MUL; REAL_ABS_DIV; REAL_LE_RMUL; NORM_POS_LE; real_div; REAL_LE_INV_EQ;
    TR_SCHANUEL_CUBE_MEM_BOX]);;

let TR_SCHANUEL_CUBE_NORM_POS_SELF = prove
 (`!(iota:I->bool) v n x.
        FINITE iota /\ 0 < n /\ x IN tr_schanuel_cube_box iota n
        ==> norm(tr_schanuel_cube_pos iota v n x) <=
            tr_schanuel_cube_extent iota v`,
  ASM_SMT_TAC[TR_SCHANUEL_CUBE_NORM_POS_LE; REAL_DIV_REFL; REAL_MUL_LID]);;

let TR_SCHANUEL_CUBE_DIST_POS_ADD = prove
 (`!(iota:I->bool) v m n x y.
        FINITE iota /\ y IN tr_schanuel_cube_box iota m
        ==> dist(tr_schanuel_cube_pos iota v n x,
                 tr_schanuel_cube_pos iota v n (\j. x j + y j)) <=
            (&m / &n) * tr_schanuel_cube_extent iota v`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_SCHANUEL_CUBE_POS_ADD;
    NORM_ARITH `dist(a:real^N,a + b) = norm b`; TR_SCHANUEL_CUBE_NORM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* Cells of bin length b.                                                    *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_cell = new_definition
 `tr_schanuel_cube_cell (b:num) (x:I->num) = \i. x i DIV b`;;

let TR_SCHANUEL_CUBE_CELL_BOX = prove
 (`!(iota:I->bool) n b x.
        0 < b /\ x IN tr_schanuel_cube_box iota (n * b)
        ==> tr_schanuel_cube_cell b x IN tr_schanuel_cube_box iota n`,
  ASM_SMT_TAC[TR_SCHANUEL_CUBE_MEM_BOX; tr_schanuel_cube_cell; DIV_0; DIV_MONO;
    DIV_MULT]);;

let TR_SCHANUEL_CUBE_CELL_STEP = prove
 (`!b (x:I->num) i l.
        0 < b
        ==> tr_schanuel_cube_cell b
              (\j. x j + tr_schanuel_cube_step i (l * b) j) =
            \j. tr_schanuel_cube_cell b x j + tr_schanuel_cube_step i l j`,
  REWRITE_TAC[tr_schanuel_cube_cell; tr_schanuel_cube_step; FUN_EQ_THM] THEN
  ASM_SMT_TAC[DIV_MULT_ADD]);;

let TR_SCHANUEL_CUBE_CELL_ADD = prove
 (`!(iota:I->bool) b x y.
        0 < b /\ y IN tr_schanuel_cube_box iota b
        ==> ?z. z IN tr_schanuel_cube_box iota 1 /\
                tr_schanuel_cube_cell b (\j. x j + y j) =
                (\j. tr_schanuel_cube_cell b x j + z j)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\j:I. tr_schanuel_cube_cell b (\j. x j + y j) j -
                    tr_schanuel_cube_cell b x j` THEN
  REWRITE_TAC[tr_schanuel_cube_cell] THEN
  SUBGOAL_THEN `!j:I. x j DIV b <= (x j + y j) DIV b /\
                      (x j + y j) DIV b <= x j DIV b + 1`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[DIV_MONO; TR_SCHANUEL_CUBE_MEM_BOX; DIV_MULT_ADD];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_CUBE_MEM_BOX]);;

let TR_SCHANUEL_CUBE_POS_EQ = prove
 (`!(iota:I->bool) v n x x'.
        (!i. i IN iota ==> x i = x' i)
        ==> tr_schanuel_cube_pos iota v n x = tr_schanuel_cube_pos iota v n x'`,
  ASM_SMT_TAC[tr_schanuel_cube_pos; VSUM_EQ]);;

let TR_SCHANUEL_CUBE_CELL_DIST = prove
 (`!(iota:I->bool) b v n x.
        FINITE iota /\ 0 < b
        ==> dist(tr_schanuel_cube_pos iota v n (tr_schanuel_cube_cell b x),
                 tr_schanuel_cube_pos iota v (n * b) x) <=
            inv(&n) * tr_schanuel_cube_extent iota v`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `y = \i:I. if i IN iota then (x i DIV b) * b else 0` THEN
  ABBREV_TAC `z = \i:I. if i IN iota then x i MOD b else 0` THEN
  SUBGOAL_THEN
   `tr_schanuel_cube_pos iota v n (tr_schanuel_cube_cell b x) =
    tr_schanuel_cube_pos (iota:I->bool) v (n * b) y`
  SUBST1_TAC THENL
   [REWRITE_TAC[tr_schanuel_cube_pos; tr_schanuel_cube_cell] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    EXPAND_TAC "y" THEN ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; real_div; REAL_INV_MUL] THEN
    SUBGOAL_THEN `~(&b = &0)` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_schanuel_cube_pos iota v (n * b) x =
    tr_schanuel_cube_pos (iota:I->bool) v (n * b) (\j. y j + z j)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CUBE_POS_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`iota:I->bool`; `v:I->real^2`; `b:num`; `n * b:num`;
                 `y:I->num`; `z:I->num`] TR_SCHANUEL_CUBE_DIST_POS_ADD) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CUBE_MEM_BOX];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; real_div; REAL_INV_MUL] THEN
  SUBGOAL_THEN `~(&b = &0)` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Parameters for the two meshes.                                            *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_batch = new_definition
 `tr_schanuel_cube_batch (n:num) <=> (?k. n = 2 EXP k) /\ 2 <= n`;;

let tr_schanuel_cube_batch_h = new_definition
 `tr_schanuel_cube_batch_h (r:num) = inv(&r)`;;

let tr_schanuel_cube_batch_side = new_definition
 `tr_schanuel_cube_batch_side (r:num) = r * r`;;

let tr_schanuel_cube_n = new_definition
 `tr_schanuel_cube_n (r:num) (b:num) = tr_schanuel_cube_batch_side r * b`;;

let tr_schanuel_cube_l = new_definition
 `tr_schanuel_cube_l (r:num) (b:num) = r * b`;;

let tr_schanuel_cube_core = new_definition
 `tr_schanuel_cube_core (r:num) (b:num) =
        tr_schanuel_cube_n r b - tr_schanuel_cube_l r b`;;

let TR_SCHANUEL_CUBE_BATCH_TWO_LE = prove
 (`!r. tr_schanuel_cube_batch r ==> 2 <= r`,
  SIMP_TAC[tr_schanuel_cube_batch]);;

let TR_SCHANUEL_CUBE_BATCH_POS_REAL = prove
 (`!r. tr_schanuel_cube_batch r ==> &0 < &r`,
  REWRITE_TAC[tr_schanuel_cube_batch; REAL_OF_NUM_LT] THEN ARITH_TAC);;

let TR_SCHANUEL_CUBE_BATCH_SIDE_POS = prove
 (`!r. tr_schanuel_cube_batch r ==> 0 < tr_schanuel_cube_batch_side r`,
  ASM_SMT_TAC[tr_schanuel_cube_batch; tr_schanuel_cube_batch_side; MULT_EQ_0]);;

let TR_SCHANUEL_CUBE_BATCH_INV_SIDE = prove
 (`!r. tr_schanuel_cube_batch r
       ==> inv(&(tr_schanuel_cube_batch_side r)) =
           tr_schanuel_cube_batch_h r pow 2`,
  REWRITE_TAC[tr_schanuel_cube_batch_side; tr_schanuel_cube_batch_h;
    GSYM REAL_OF_NUM_MUL; REAL_INV_MUL; REAL_POW_2]);;

let TR_SCHANUEL_CUBE_BATCH_N_MUL_H = prove
 (`!r. tr_schanuel_cube_batch r ==> &r * tr_schanuel_cube_batch_h r = &1`,
  ASM_SMT_TAC[tr_schanuel_cube_batch_h; REAL_MUL_RINV;
    TR_SCHANUEL_CUBE_BATCH_POS_REAL]);;

let TR_SCHANUEL_CUBE_N_LE_N = prove
 (`!r b. tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b
         ==> b <= tr_schanuel_cube_n r b`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_cube_n; tr_schanuel_cube_batch_side] THEN
  MATCH_MP_TAC(ARITH_RULE `1 * b <= x ==> b <= x`) THEN
  ASM_SMT_TAC[LE_MULT2; MULT_EQ_0; TR_SCHANUEL_CUBE_BATCH_TWO_LE]);;

let TR_SCHANUEL_CUBE_L_LE = prove
 (`!r b. tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b
         ==> 2 * tr_schanuel_cube_l r b <= tr_schanuel_cube_n r b`,
  ASM_SMT_TAC[tr_schanuel_cube_n; tr_schanuel_cube_batch_side; tr_schanuel_cube_l;
    TR_SCHANUEL_CUBE_BATCH_TWO_LE; MULT_ASSOC; LE_MULT2]);;

let TR_SCHANUEL_CUBE_CORE_LE = prove
 (`!r b. tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b
         ==> tr_schanuel_cube_core r b <= tr_schanuel_cube_n r b`,
  REWRITE_TAC[tr_schanuel_cube_core] THEN ARITH_TAC);;

let TR_SCHANUEL_CUBE_CORE_TWICE = prove
 (`!r b. tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b
         ==> tr_schanuel_cube_n r b <= 2 * tr_schanuel_cube_core r b`,
  ASM_SMT_TAC[tr_schanuel_cube_core; TR_SCHANUEL_CUBE_L_LE]);;

let TR_SCHANUEL_CUBE_CORE_L = prove
 (`!r b. tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b
         ==> tr_schanuel_cube_core r b + tr_schanuel_cube_l r b =
             tr_schanuel_cube_n r b`,
  ASM_SMT_TAC[tr_schanuel_cube_core; TR_SCHANUEL_CUBE_L_LE]);;

let TR_SCHANUEL_CUBE_L_DIV_N = prove
 (`!r b. tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b
         ==> &(tr_schanuel_cube_l r b) / &(tr_schanuel_cube_n r b) =
             tr_schanuel_cube_batch_h r`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_cube_l; tr_schanuel_cube_n;
              tr_schanuel_cube_batch_side; tr_schanuel_cube_batch_h] THEN
  MP_TAC(SPEC `r:num` TR_SCHANUEL_CUBE_BATCH_POS_REAL) THEN
  MP_TAC(SPEC `b:num` TR_SCHANUEL_CUBE_BATCH_POS_REAL) THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN CONV_TAC REAL_FIELD);;

let TR_SCHANUEL_CUBE_CELL_DIV_N = prove
 (`!r b. tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b
         ==> &b / &(tr_schanuel_cube_n r b) =
             tr_schanuel_cube_batch_h r pow 2`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_cube_n; tr_schanuel_cube_batch_side;
              tr_schanuel_cube_batch_h] THEN
  MP_TAC(SPEC `r:num` TR_SCHANUEL_CUBE_BATCH_POS_REAL) THEN
  MP_TAC(SPEC `b:num` TR_SCHANUEL_CUBE_BATCH_POS_REAL) THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN CONV_TAC REAL_FIELD);;

let TR_SCHANUEL_CUBE_CORE_DIV_N = prove
 (`!r b. tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b
         ==> &(tr_schanuel_cube_core r b) / &(tr_schanuel_cube_n r b) =
             &1 - tr_schanuel_cube_batch_h r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_CORE_L) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th) THEN
  ASM_SIMP_TAC[GSYM TR_SCHANUEL_CUBE_L_DIV_N; GSYM REAL_OF_NUM_ADD] THEN
  SUBGOAL_THEN `~(&(tr_schanuel_cube_n r b) = &0)` MP_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CUBE_N_LE_N;
     TR_SCHANUEL_CUBE_BATCH_TWO_LE];
    UNDISCH_TAC `tr_schanuel_cube_n r b =
                 tr_schanuel_cube_core r b + tr_schanuel_cube_l r b` THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    CONV_TAC REAL_FIELD]);;

let tr_schanuel_cube_batch_of = new_definition
 `tr_schanuel_cube_batch_of (k:num) = 2 EXP (k + 1)`;;

let TR_SCHANUEL_CUBE_BATCH_OF = prove
 (`!k. tr_schanuel_cube_batch (tr_schanuel_cube_batch_of k)`,
  ASM_SMT_TAC[tr_schanuel_cube_batch; tr_schanuel_cube_batch_of; EXP_ADD;
    EXP_EQ_0]);;

let TR_SCHANUEL_CUBE_BATCH_EXISTS_GE = prove
 (`!k. ?b. tr_schanuel_cube_batch b /\ k <= b`,
  ASM_SMT_TAC[TR_SCHANUEL_CUBE_BATCH_OF; tr_schanuel_cube_batch_of; LT_POW2_REFL]);;

let TR_SCHANUEL_CUBE_BATCH_TENDSTO_H = prove
 (`((\k. tr_schanuel_cube_batch_h (tr_schanuel_cube_batch_of k)) ---> &0)
   sequentially`,
  REWRITE_TAC[tr_schanuel_cube_batch_h; tr_schanuel_cube_batch_of;
    GSYM REAL_OF_NUM_POW; GSYM REAL_POW_INV] THEN
  REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN
  ASM_SMT_TAC[REALLIM_NULL_RMUL; REALLIM_POWN]);;

(* ------------------------------------------------------------------------- *)
(* Sites: box points, the boundary (anchors and remote test points), the     *)
(* hidden points.                                                            *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_box_zero = new_definition
 `tr_schanuel_cube_box_zero = \i:I. 0`;;

let TR_SCHANUEL_CUBE_BOX_ZERO = prove
 (`!(iota:I->bool) n.
        tr_schanuel_cube_box_zero IN tr_schanuel_cube_box iota n`,
  REWRITE_TAC[TR_SCHANUEL_CUBE_MEM_BOX; tr_schanuel_cube_box_zero; LE_0]);;

let tr_schanuel_cube_clip = new_definition
 `tr_schanuel_cube_clip (iota:I->bool) (n:num) (x:I->num) =
        if x IN tr_schanuel_cube_box iota n then x
        else tr_schanuel_cube_box_zero`;;

let TR_SCHANUEL_CUBE_CLIP_VAL = prove
 (`!(iota:I->bool) n x.
        x IN tr_schanuel_cube_box iota n
        ==> tr_schanuel_cube_clip iota n x = x`,
  SIMP_TAC[tr_schanuel_cube_clip]);;

let tr_schanuel_cube_corner = new_definition
 `tr_schanuel_cube_corner (iota:I->bool) = tr_schanuel_cube_box iota 1`;;

let tr_schanuel_cube_boundary = new_definition
 `tr_schanuel_cube_boundary (iota:I->bool) (r:num) =
        IMAGE INL
          (tr_schanuel_cube_box iota (tr_schanuel_cube_batch_side r + 1))
        UNION
        IMAGE INR (NONE INSERT IMAGE SOME iota)
        :(I->num)+(I option)->bool`;;

let tr_schanuel_cube_hidden = new_definition
 `tr_schanuel_cube_hidden (iota:I->bool) (r:num) (b:num) =
        tr_schanuel_cube_box iota (tr_schanuel_cube_n r b)`;;

let tr_schanuel_cube_anchor = new_definition
 `tr_schanuel_cube_anchor (iota:I->bool) (r:num) (x:I->num) =
        (INL (tr_schanuel_cube_clip iota (tr_schanuel_cube_batch_side r + 1) x)
         :(I->num)+(I option))`;;

let TR_SCHANUEL_CUBE_CLIP = prove
 (`!(iota:I->bool) n x.
        tr_schanuel_cube_clip iota n x IN tr_schanuel_cube_box iota n`,
  ASM_SMT_TAC[tr_schanuel_cube_clip; TR_SCHANUEL_CUBE_BOX_ZERO]);;

let TR_SCHANUEL_CUBE_ANCHOR = prove
 (`!(iota:I->bool) r x.
        tr_schanuel_cube_anchor iota r x IN tr_schanuel_cube_boundary iota r`,
  ASM_SMT_TAC[tr_schanuel_cube_anchor; tr_schanuel_cube_boundary; FUN_IN_IMAGE;
    TR_SCHANUEL_CUBE_CLIP]);;

let tr_schanuel_cube_ref_pos = define
 `(tr_schanuel_cube_ref_pos (iota:I->bool) (r:num) (v:I->real^2) (INL x) =
        tr_schanuel_cube_pos iota v (tr_schanuel_cube_batch_side r) x) /\
  (tr_schanuel_cube_ref_pos iota r v (INR (SOME i)) = &r % v i) /\
  (tr_schanuel_cube_ref_pos iota r v (INR NONE) = basis 1)`;;

let TR_SCHANUEL_CUBE_REF_ANCHOR = prove
 (`!(iota:I->bool) r v x.
        x IN tr_schanuel_cube_box iota (tr_schanuel_cube_batch_side r + 1)
        ==> tr_schanuel_cube_ref_pos iota r v
              (tr_schanuel_cube_anchor iota r x) =
            tr_schanuel_cube_pos iota v (tr_schanuel_cube_batch_side r) x`,
  SIMP_TAC[tr_schanuel_cube_anchor; tr_schanuel_cube_ref_pos;
           TR_SCHANUEL_CUBE_CLIP_VAL]);;

let TR_SCHANUEL_CUBE_REF_UNIT = prove
 (`!(iota:I->bool) r v.
        dist(tr_schanuel_cube_ref_pos iota r v
               (tr_schanuel_cube_anchor iota r tr_schanuel_cube_box_zero),
             tr_schanuel_cube_ref_pos iota r v (INR NONE)) = &1`,
  SIMP_TAC[TR_SCHANUEL_CUBE_REF_ANCHOR; TR_SCHANUEL_CUBE_BOX_ZERO;
    tr_schanuel_cube_ref_pos; tr_schanuel_cube_pos; tr_schanuel_cube_box_zero;
    real_div; REAL_MUL_LZERO; VECTOR_MUL_LZERO; VSUM_0; DIST_0; NORM_BASIS;
    DIMINDEX_2; ARITH]);;

let tr_schanuel_cube_pins = new_definition
 `tr_schanuel_cube_pins (iota:I->bool) (r:num) (c:I->num) (z:I->num) =
        tr_schanuel_cube_anchor iota r (\i. c i + z i)`;;

let TR_SCHANUEL_CUBE_PINS_ZERO = prove
 (`!(iota:I->bool) r c.
        tr_schanuel_cube_pins iota r c tr_schanuel_cube_box_zero =
        tr_schanuel_cube_anchor iota r c`,
  REWRITE_TAC[tr_schanuel_cube_pins; tr_schanuel_cube_box_zero; ADD_CLAUSES;
              ETA_AX]);;

let TR_SCHANUEL_CUBE_REF_PINS = prove
 (`!(iota:I->bool) r v c z.
        FINITE iota /\ tr_schanuel_cube_batch r /\
        c IN tr_schanuel_cube_box iota (tr_schanuel_cube_batch_side r) /\
        z IN tr_schanuel_cube_corner iota
        ==> dist(tr_schanuel_cube_ref_pos iota r v
                   (tr_schanuel_cube_anchor iota r c),
                 tr_schanuel_cube_ref_pos iota r v
                   (tr_schanuel_cube_pins iota r c z)) <=
            tr_schanuel_cube_batch_h r pow 2 * tr_schanuel_cube_extent iota v`,
  ASM_SMT_TAC[tr_schanuel_cube_corner; tr_schanuel_cube_pins;
    TR_SCHANUEL_CUBE_MEM_BOX; TR_SCHANUEL_CUBE_REF_ANCHOR;
    TR_SCHANUEL_CUBE_BATCH_INV_SIDE; TR_SCHANUEL_CUBE_DIST_POS_ADD; real_div]);;
