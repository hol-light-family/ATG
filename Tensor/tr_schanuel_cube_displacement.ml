(* ========================================================================= *)
(* Frames for the cube scaffold in a CAT(0) space: a map g of a grid with    *)
(* nearly the axis Lipschitz bounds of the reference positions, anchors FF   *)
(* at nearly the right distances. Averaged over the grid, the replacement    *)
(* losses (distances to the chords towards the anchors) and the defects of   *)
(* the pairwise distances of the replacement sites are bounded by a budget   *)
(* tr_schanuel_cube_frame_bill_bound iota v t that vanishes with t           *)
(* (TR_SCHANUEL_CUBE_FRAME_BILL_AVG). Discrete regularization (dyadic        *)
(* midpoint smoothing, TR_SCHANUEL_CUBE_SMOOTH) turns Lipschitz bounds for   *)
(* long steps into bounds for unit steps; nets of anchors give frames for    *)
(* the lower and the upper price estimates (TR_SCHANUEL_CUBE_NET_LOWER,      *)
(* TR_SCHANUEL_CUBE_NET_UPPER).                                              *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_cube_grid.ml,                                *)
(* Tensor/tr_schanuel_cat_basic.ml).                                         *)
(*  - The axes are a set iota:I->bool (FINITE in the frame predicate and     *)
(*    where needed); grid points are functions I->num vanishing off iota;    *)
(*    a step from x is (\j. x j + tr_schanuel_cube_step i k j).              *)
(*  - The metric space is a metric mm:X metric (points of mspace mm,         *)
(*    distances mdist mm); that it is CAT(0) is the hypothesis               *)
(*    tr_schanuel_cat_space mm. The chord, the half time (the real 1 / 2)    *)
(*    and the polarization are those of Tensor/tr_schanuel_cat_basic.ml      *)
(*    (tr_schanuel_cat_chord, tr_schanuel_cat_cross). The vectors are        *)
(*    v:I->real^2; norms, dist and dot are those of real^2.                  *)
(*  - The batches r, b are numbers with tr_schanuel_cube_batch, with         *)
(*    tr_schanuel_cube_batch_h r and tr_schanuel_cube_n,                     *)
(*    tr_schanuel_cube_l, tr_schanuel_cube_core of r and b.                  *)
(*  - A frame is the data m, g, FF (F is a HOL constant) with the predicate  *)
(*    tr_schanuel_cube_frame iota v r b t mm m g FF: first the typing        *)
(*    (FINITE iota, the two batches, g with values in mspace mm everywhere,  *)
(*    FF i in mspace mm on iota), then six conditions: the two bounds        *)
(*    between m and tr_schanuel_cube_n r b, the bound of                     *)
(*    tr_schanuel_cube_batch_h r by t, the axis Lipschitz bounds of g, the   *)
(*    distances from g to the anchors and the distances between the anchors  *)
(*    (quantifiers over axes restricted to iota).                            *)
(*  - The functions of a frame (tr_schanuel_cube_frame_pot, _progress, _y,   *)
(*    _loss, _pair, _skew, _bill) take the data they use as arguments;       *)
(*    tr_schanuel_cube_frame_reach, _err, _trend, _loss_bound, _pair_bound,  *)
(*    _bill_bound, _time take v (with iota), r, b, t. The time of the        *)
(*    chords is the real tr_schanuel_cube_frame_time r b, with               *)
(*    TR_SCHANUEL_CUBE_FRAME_TIME (it lies in [0,1]).                        *)
(*  - Averages over tr_schanuel_cube_grid iota m are sums divided by CARD.   *)
(*  - tr_schanuel_cube_frame_loss_bound is a sqrt; its argument is           *)
(*    nonnegative whenever t >= 0, the only case used.                       *)
(*  - That the budget is continuous in t is real_continuous_on (:real)       *)
(*    (TR_SCHANUEL_CUBE_FRAME_CONTINUOUS_BILL_BOUND).                        *)
(*  - Regularization: a mesh is a function (I->num)->X; the midpoint of two  *)
(*    meshes, the axis Lipschitz bounds and smoothing are                    *)
(*    tr_schanuel_cube_mid mm, tr_schanuel_cube_axis iota mm m n p h and     *)
(*    tr_schanuel_cube_smooth iota mm l (the axis bounds quantify over grid  *)
(*    points vanishing off iota and axes in iota; smoothing over all         *)
(*    predicates of meshes). TR_SCHANUEL_CUBE_SMOOTH assumes that the input  *)
(*    mesh takes values in mspace mm and yields a mesh with values in        *)
(*    mspace mm.                                                             *)
(*  - Frames from anchor data: the tolerance, nets and marks are             *)
(*    tr_schanuel_cube_tol, tr_schanuel_cube_net, tr_schanuel_cube_mark;     *)
(*    anchors A are functions on the sum type of the boundary                *)
(*    (Tensor/tr_schanuel_cube_grid.ml), assumed to take values in mspace mm *)
(*    on the boundary in the theorems; the anchors of the frame are the      *)
(*    values of A at the boundary points INR (SOME i) of the axes:           *)
(*    FF i = A (INR (SOME i)) for i in iota.                                 *)
(*  - TR_SCHANUEL_CUBE_DISP_HALVE and TR_SCHANUEL_CUBE_DISP_DESCENT are      *)
(*    lemmas for TR_SCHANUEL_CUBE_SMOOTH, TR_SCHANUEL_CUBE_DISP_FRAME_AUX    *)
(*    for TR_SCHANUEL_CUBE_NET_LOWER and TR_SCHANUEL_CUBE_NET_UPPER.         *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_cube_grid.ml";;
needs "Tensor/tr_schanuel_cat_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Frames.                                                                   *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_frame = new_definition
 `tr_schanuel_cube_frame (iota:I->bool) (v:I->real^2) (r:num) (b:num)
                         (t:real) (mm:X metric) (m:num) (g:(I->num)->X)
                         (FF:I->X) <=>
    FINITE iota /\ tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b /\
    (!x. g x IN mspace mm) /\ (!i. i IN iota ==> FF i IN mspace mm) /\
    m <= tr_schanuel_cube_n r b /\
    tr_schanuel_cube_n r b <= 2 * m /\
    tr_schanuel_cube_batch_h r <= t /\
    (!x i. x IN tr_schanuel_cube_grid iota m /\ i IN iota
           ==> &(tr_schanuel_cube_n r b) *
               mdist mm (g x,g (\j. x j + tr_schanuel_cube_step i 1 j)) <=
               norm(v i) + t) /\
    (!x i. x IN tr_schanuel_cube_box iota m /\ i IN iota
           ==> abs(mdist mm (g x,FF i) -
                   dist(tr_schanuel_cube_pos iota v (tr_schanuel_cube_n r b) x,
                        &r % v i)) <= t) /\
    (!i j. i IN iota /\ j IN iota
           ==> tr_schanuel_cube_batch_h r * mdist mm (FF i,FF j) <=
               dist(v i,v j) + t)`;;

let TR_SCHANUEL_CUBE_DISP_H = prove
 (`!r. tr_schanuel_cube_batch r
       ==> &0 < tr_schanuel_cube_batch_h r /\ tr_schanuel_cube_batch_h r <= &1`,
  ASM_SMT_TAC[TR_SCHANUEL_CUBE_BATCH_TWO_LE; tr_schanuel_cube_batch_h; REAL_LT_INV;
    REAL_INV_LE_1]);;

let TR_SCHANUEL_CUBE_DISP_N_POS = prove
 (`!r b. tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b
         ==> 0 < tr_schanuel_cube_n r b`,
  ASM_SMT_TAC[TR_SCHANUEL_CUBE_N_LE_N; TR_SCHANUEL_CUBE_BATCH_TWO_LE]);;

let TR_SCHANUEL_CUBE_FRAME_TOL_POS = prove
 (`!(iota:I->bool) v r b t (mm:X metric) m g FF.
        tr_schanuel_cube_frame iota v r b t mm m g FF ==> &0 < t`,
  ASM_SMT_TAC[tr_schanuel_cube_frame; TR_SCHANUEL_CUBE_DISP_H]);;

let TR_SCHANUEL_CUBE_FRAME_M_POS = prove
 (`!(iota:I->bool) v r b t (mm:X metric) m g FF.
        tr_schanuel_cube_frame iota v r b t mm m g FF ==> 0 < m`,
  ASM_SMT_TAC[tr_schanuel_cube_frame; TR_SCHANUEL_CUBE_DISP_N_POS]);;

(* ------------------------------------------------------------------------- *)
(* Reach, error, potential, trend.                                           *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_frame_reach = new_definition
 `tr_schanuel_cube_frame_reach (iota:I->bool) (v:I->real^2) (i:I) (t:real) =
    norm(v i) + t * tr_schanuel_cube_extent iota v + t * t`;;

let tr_schanuel_cube_frame_err = new_definition
 `tr_schanuel_cube_frame_err (iota:I->bool) (v:I->real^2) (i:I) (t:real) =
    t * (tr_schanuel_cube_frame_reach iota v i t +
         tr_schanuel_cube_frame_reach iota v i t) +
    t * tr_schanuel_cube_extent iota v pow 2`;;

let tr_schanuel_cube_frame_pot = new_definition
 `tr_schanuel_cube_frame_pot (r:num) (mm:X metric) (g:(I->num)->X) (FF:I->X)
                             (i:I) (x:I->num) =
    tr_schanuel_cube_batch_h r * mdist mm (g x,FF i) pow 2`;;

let tr_schanuel_cube_frame_trend = new_definition
 `tr_schanuel_cube_frame_trend (iota:I->bool) (v:I->real^2) (r:num) (b:num)
                               (i:I) (x:I->num) =
    tr_schanuel_cube_batch_h r * norm(&r % v i) pow 2 -
    &2 * (tr_schanuel_cube_pos iota v (tr_schanuel_cube_n r b) x dot v i)`;;

let TR_SCHANUEL_CUBE_DISP_BOX_MONO = prove
 (`!(iota:I->bool) m n x.
        x IN tr_schanuel_cube_box iota m /\ m <= n
        ==> x IN tr_schanuel_cube_box iota n`,
  REWRITE_TAC[TR_SCHANUEL_CUBE_MEM_BOX] THEN MESON_TAC[LE_TRANS]);;

let TR_SCHANUEL_CUBE_FRAME_REACH_AND_POT = prove
 (`!(iota:I->bool) v r b t (mm:X metric) m g FF x i.
        tr_schanuel_cube_frame iota v r b t mm m g FF /\
        x IN tr_schanuel_cube_box iota m /\ i IN iota
        ==> tr_schanuel_cube_batch_h r * mdist mm (g x,FF i) <=
            tr_schanuel_cube_frame_reach iota v i t /\
            abs(tr_schanuel_cube_frame_pot r mm g FF i x -
                tr_schanuel_cube_frame_trend iota v r b i x) <=
            tr_schanuel_cube_frame_err iota v i t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_CUBE_FRAME_TOL_POS) THEN
  UNDISCH_TAC `tr_schanuel_cube_frame (iota:I->bool) v r b t (mm:X metric) m
                 (g:(I->num)->X) (FF:I->X)` THEN
  REWRITE_TAC[tr_schanuel_cube_frame] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_cube_frame_reach; tr_schanuel_cube_frame_err;
              tr_schanuel_cube_frame_pot; tr_schanuel_cube_frame_trend] THEN
  ABBREV_TAC `u = tr_schanuel_cube_pos (iota:I->bool) v (tr_schanuel_cube_n r b) x` THEN
  ABBREV_TAC `a = dist(u:real^2,&r % (v:I->real^2) i)` THEN
  ABBREV_TAC `d = mdist (mm:X metric) ((g:(I->num)->X) x,(FF:I->X) i)` THEN
  ABBREV_TAC `h = tr_schanuel_cube_batch_h r` THEN
  ABBREV_TAC `w = tr_schanuel_cube_extent (iota:I->bool) v` THEN
  SUBGOAL_THEN `&0 < h /\ h <= &1 /\ &r * h = &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN ASM_SIMP_TAC[TR_SCHANUEL_CUBE_DISP_H;
                                     TR_SCHANUEL_CUBE_BATCH_N_MUL_H];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= a /\ &0 <= d /\ &0 <= w` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "d"; "w"] THEN
    ASM_SIMP_TAC[DIST_POS_LE; MDIST_POS_LE; TR_SCHANUEL_CUBE_EXTENT_NONNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(u:real^2) <= w` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CUBE_NORM_POS_SELF; TR_SCHANUEL_CUBE_DISP_N_POS;
     TR_SCHANUEL_CUBE_DISP_BOX_MONO];
    ALL_TAC] THEN
  SUBGOAL_THEN `a <= norm(u:real^2) + &r * norm((v:I->real^2) i)` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN REWRITE_TAC[dist] THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(y:real^2) = c ==> norm(x - y) <= norm x + c`) THEN
    REWRITE_TAC[NORM_MUL; REAL_ABS_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `h * norm(u:real^2) <= t * w` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL2; NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `h * a <= norm((v:I->real^2) i) + t * w` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `h * (norm(u:real^2) + &r * norm((v:I->real^2) i))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ADD_LDISTRIB] THEN
      SUBGOAL_THEN `h * &r * norm((v:I->real^2) i) = norm(v i)` SUBST1_TAC THENL
       [ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_MUL_SYM; REAL_MUL_LID];
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `h * (d - a) <= t * t` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `h * abs(d - a)` THEN ASM_SMT_TAC[REAL_LE_LMUL;
     REAL_LE_MUL2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(h * d pow 2 - h * a pow 2) <=
    t * ((norm((v:I->real^2) i) + t * w + t * t) +
         (norm(v i) + t * w + t * t))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `h * d pow 2 - h * a pow 2 = (d - a) * (h * d + h * a)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[REAL_ABS_MUL; REAL_LE_MUL2; REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `h * a pow 2 -
    (h * norm(&r % (v:I->real^2) i) pow 2 - &2 * (u dot v i)) =
    h * norm(u:real^2) pow 2`
  ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN REWRITE_TAC[dist; NORM_POW_2; DOT_RSUB; DOT_RMUL; DOT_SYM] THEN
    UNDISCH_TAC `&r * h = &1` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `h * norm(u:real^2) pow 2 <= t * w pow 2` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL2; REAL_LE_POW_2; REAL_POW_LE2; NORM_POS_LE];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_POW_2]);;

(* ------------------------------------------------------------------------- *)
(* Progress and its mean.                                                    *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_frame_progress = new_definition
 `tr_schanuel_cube_frame_progress (r:num) (b:num) (mm:X metric)
                                  (g:(I->num)->X) (FF:I->X) (i:I) (j:I)
                                  (x:I->num) =
    &(tr_schanuel_cube_n r b) *
    (tr_schanuel_cube_frame_pot r mm g FF j x -
     tr_schanuel_cube_frame_pot r mm g FF j
       (\k. x k + tr_schanuel_cube_step i 1 k))`;;

let TR_SCHANUEL_CUBE_FRAME_MEAN_PROGRESS = prove
 (`!(iota:I->bool) v r b t (mm:X metric) m g FF i j.
        tr_schanuel_cube_frame iota v r b t mm m g FF /\
        i IN iota /\ j IN iota
        ==> abs(sum (tr_schanuel_cube_grid iota m)
                    (\x. tr_schanuel_cube_frame_progress r b mm g FF i j x) /
                &(CARD(tr_schanuel_cube_grid iota m)) -
                &2 * (v i dot v j)) <=
            &4 * tr_schanuel_cube_frame_err iota v j t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_CUBE_FRAME_M_POS) THEN
  SUBGOAL_THEN `FINITE (iota:I->bool) /\ tr_schanuel_cube_batch r /\
                tr_schanuel_cube_batch b /\ tr_schanuel_cube_n r b <= 2 * m`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_cube_frame]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`iota:I->bool`; `m:num`; `tr_schanuel_cube_n r b`; `i:I`;
    `\x. tr_schanuel_cube_frame_pot r (mm:X metric) (g:(I->num)->X) (FF:I->X) j x -
         tr_schanuel_cube_frame_trend (iota:I->bool) v r b j x`;
    `tr_schanuel_cube_frame_err (iota:I->bool) v j t`]
    TR_SCHANUEL_CUBE_EXPECT_DERIVATIVE_BOUND) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CUBE_FRAME_REACH_AND_POT];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x = y ==> abs x <= e ==> abs y <= e`) THEN
  SUBGOAL_THEN `~(tr_schanuel_cube_grid (iota:I->bool) m = {}) /\
                FINITE (tr_schanuel_cube_grid iota m)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_CUBE_GRID_NONEMPTY; TR_SCHANUEL_CUBE_CARD_GRID];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &(CARD(tr_schanuel_cube_grid (iota:I->bool) m))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; ARITH_RULE `0 < n <=> ~(n = 0)`; CARD_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &(tr_schanuel_cube_n r b)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; TR_SCHANUEL_CUBE_DISP_N_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. &(tr_schanuel_cube_n r b) *
        ((tr_schanuel_cube_frame_pot r (mm:X metric) (g:(I->num)->X) (FF:I->X) j x -
          tr_schanuel_cube_frame_trend (iota:I->bool) v r b j x) -
         (tr_schanuel_cube_frame_pot r mm g FF j
            (\k. x k + tr_schanuel_cube_step i 1 k) -
          tr_schanuel_cube_frame_trend iota v r b j
            (\k. x k + tr_schanuel_cube_step i 1 k))) =
        tr_schanuel_cube_frame_progress r b mm g FF i j x -
        &2 * ((v:I->real^2) i dot v j)`
  (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `x:I->num` THEN
    ASM_SIMP_TAC[tr_schanuel_cube_frame_progress; tr_schanuel_cube_frame_trend;
      TR_SCHANUEL_CUBE_POS_ADD; ETA_AX; TR_SCHANUEL_CUBE_POS_STEP; DOT_LADD;
      DOT_LMUL] THEN
    UNDISCH_TAC `&0 < &(tr_schanuel_cube_n r b)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_SUB; SUM_CONST] THEN
  UNDISCH_TAC `&0 < &(CARD(tr_schanuel_cube_grid (iota:I->bool) m))` THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The time of the chords.                                                   *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_frame_time = new_definition
 `tr_schanuel_cube_frame_time (r:num) (b:num) =
    tr_schanuel_cube_batch_h r / &(tr_schanuel_cube_n r b)`;;

let TR_SCHANUEL_CUBE_FRAME_TIME = prove
 (`!r b. tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b
         ==> &0 <= tr_schanuel_cube_frame_time r b /\
             tr_schanuel_cube_frame_time r b <= &1`,
  ASM_SMT_TAC[tr_schanuel_cube_frame_time; TR_SCHANUEL_CUBE_DISP_H;
    TR_SCHANUEL_CUBE_DISP_N_POS; REAL_LE_DIV; REAL_LE_LDIV_EQ]);;

let TR_SCHANUEL_CUBE_FRAME_N_MUL_TIME = prove
 (`!r b. tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b
         ==> &(tr_schanuel_cube_n r b) * tr_schanuel_cube_frame_time r b =
             tr_schanuel_cube_batch_h r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_cube_frame_time] THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_DISP_N_POS) THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Replacement sites, losses and pairwise distances.                         *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_frame_y = new_definition
 `tr_schanuel_cube_frame_y (r:num) (b:num) (mm:X metric) (g:(I->num)->X)
                           (FF:I->X) (x:I->num) (i:I) =
    tr_schanuel_cat_chord mm (g x) (FF i) (tr_schanuel_cube_frame_time r b)`;;

let tr_schanuel_cube_frame_loss = new_definition
 `tr_schanuel_cube_frame_loss (r:num) (b:num) (mm:X metric) (g:(I->num)->X)
                              (FF:I->X) (x:I->num) (i:I) =
    &(tr_schanuel_cube_n r b) *
    mdist mm (g (\j. x j + tr_schanuel_cube_step i 1 j),
              tr_schanuel_cube_frame_y r b mm g FF x i)`;;

let tr_schanuel_cube_frame_pair = new_definition
 `tr_schanuel_cube_frame_pair (r:num) (b:num) (mm:X metric) (g:(I->num)->X)
                              (FF:I->X) (x:I->num) (i:I) (j:I) =
    &(tr_schanuel_cube_n r b) *
    mdist mm (tr_schanuel_cube_frame_y r b mm g FF x i,
              tr_schanuel_cube_frame_y r b mm g FF x j)`;;

let TR_SCHANUEL_CUBE_FRAME_LOSS_NONNEG = prove
 (`!(iota:I->bool) v r b t (mm:X metric) m g FF x i.
        tr_schanuel_cat_space mm /\
        tr_schanuel_cube_frame iota v r b t mm m g FF /\ i IN iota
        ==> &0 <= tr_schanuel_cube_frame_loss r b mm g FF x i`,
  ASM_SMT_TAC[tr_schanuel_cube_frame; tr_schanuel_cube_frame_loss;
    tr_schanuel_cube_frame_y; REAL_LE_MUL; MDIST_POS_LE;
    TR_SCHANUEL_CAT_CHORD_IN_MSPACE; TR_SCHANUEL_CUBE_FRAME_TIME]);;

let TR_SCHANUEL_CUBE_FRAME_Y_IN = prove
 (`!(iota:I->bool) v r b t (mm:X metric) m g FF x i.
        tr_schanuel_cat_space mm /\
        tr_schanuel_cube_frame iota v r b t mm m g FF /\ i IN iota
        ==> tr_schanuel_cube_frame_y r b mm g FF x i IN mspace mm`,
  ASM_SMT_TAC[tr_schanuel_cube_frame; tr_schanuel_cube_frame_y;
    TR_SCHANUEL_CAT_CHORD_IN_MSPACE; TR_SCHANUEL_CUBE_FRAME_TIME]);;

let TR_SCHANUEL_CUBE_FRAME_PAIR_NONNEG = prove
 (`!(iota:I->bool) v r b t (mm:X metric) m g FF x i j.
        tr_schanuel_cat_space mm /\
        tr_schanuel_cube_frame iota v r b t mm m g FF /\
        i IN iota /\ j IN iota
        ==> &0 <= tr_schanuel_cube_frame_pair r b mm g FF x i j`,
  ASM_SMT_TAC[tr_schanuel_cube_frame_pair; REAL_LE_MUL; MDIST_POS_LE;
    TR_SCHANUEL_CUBE_FRAME_Y_IN]);;

let TR_SCHANUEL_CUBE_FRAME_PAIR_LE = prove
 (`!(iota:I->bool) v r b t (mm:X metric) m g FF x i j.
        tr_schanuel_cat_space mm /\
        tr_schanuel_cube_frame iota v r b t mm m g FF /\
        i IN iota /\ j IN iota
        ==> tr_schanuel_cube_frame_pair r b mm g FF x i j <=
            dist(v i,v j) + t`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_schanuel_cube_frame; tr_schanuel_cube_frame_pair;
              tr_schanuel_cube_frame_y] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_FRAME_TIME) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_FRAME_N_MUL_TIME) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `tr_schanuel_cube_batch_h r * mdist (mm:X metric) ((FF:I->X) i,FF j)` THEN
  ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_LMUL; TR_SCHANUEL_CAT_DIST_CHORD_TIP]);;

let TR_SCHANUEL_CUBE_FRAME_LOSS_STEP = prove
 (`!(iota:I->bool) v r b t (mm:X metric) m g FF x i.
        tr_schanuel_cat_space mm /\
        tr_schanuel_cube_frame iota v r b t mm m g FF /\
        x IN tr_schanuel_cube_grid iota m /\ i IN iota
        ==> tr_schanuel_cube_frame_loss r b mm g FF x i pow 2 +
            tr_schanuel_cube_frame_progress r b mm g FF i i x <=
            (norm(v i) + t) pow 2 +
            tr_schanuel_cube_frame_reach iota v i t pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_FRAME_REACH_AND_POT) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_CUBE_GRID_BOX] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  UNDISCH_TAC `tr_schanuel_cube_frame (iota:I->bool) v r b t (mm:X metric) m
                 (g:(I->num)->X) (FF:I->X)` THEN
  REWRITE_TAC[tr_schanuel_cube_frame] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_FRAME_TIME) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_FRAME_N_MUL_TIME) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_cube_frame_loss; tr_schanuel_cube_frame_y;
              tr_schanuel_cube_frame_progress; tr_schanuel_cube_frame_pot] THEN
  ABBREV_TAC `z = (g:(I->num)->X) (\j. x j + tr_schanuel_cube_step i 1 j)` THEN
  ABBREV_TAC `a = (g:(I->num)->X) x` THEN
  ABBREV_TAC `tm = tr_schanuel_cube_frame_time r b` THEN
  ABBREV_TAC `h = tr_schanuel_cube_batch_h r` THEN
  ABBREV_TAC `N = &(tr_schanuel_cube_n r b)` THEN
  SUBGOAL_THEN `&0 <= N` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(N * mdist (mm:X metric) (z,tr_schanuel_cat_chord mm a ((FF:I->X) i) tm)) pow 2
    <= N pow 2 * ((&1 - tm) * mdist mm (z,a) pow 2 +
                  tm * mdist mm (z,FF i) pow 2 -
                  (&1 - tm) * tm * mdist mm (a,FF i) pow 2)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_MUL; REAL_LE_LMUL; REAL_POW_LE; TR_SCHANUEL_CAT_CN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `N pow 2 * ((&1 - tm) * mdist (mm:X metric) (z,a) pow 2 +
               tm * mdist mm (z,(FF:I->X) i) pow 2 -
               (&1 - tm) * tm * mdist mm (a,FF i) pow 2) =
    (N * mdist mm (a,z)) pow 2 - N * tm * (N * mdist mm (a,z) pow 2) +
    N * h * mdist mm (z,FF i) pow 2 - N * h * mdist mm (a,FF i) pow 2 +
    (h * mdist mm (a,FF i)) pow 2`
  SUBST_ALL_TAC THENL
   [SUBGOAL_THEN `mdist (mm:X metric) (z,a) = mdist mm (a,z)` SUBST1_TAC THENL
     [ASM_SMT_TAC[MDIST_SYM]; ALL_TAC] THEN
    UNDISCH_TAC `N * tm = h` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= N * tm * (N * mdist (mm:X metric) (a,z) pow 2)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(N * mdist (mm:X metric) (a,z)) pow 2 <= (norm((v:I->real^2) i) + t) pow 2 /\
    (h * mdist mm (a,(FF:I->X) i)) pow 2 <=
    tr_schanuel_cube_frame_reach iota v i t pow 2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LE2; REAL_LE_MUL; MDIST_POS_LE];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let tr_schanuel_cube_frame_loss_bound = new_definition
 `tr_schanuel_cube_frame_loss_bound (iota:I->bool) (v:I->real^2) (i:I)
                                    (t:real) =
    sqrt((norm(v i) + t) pow 2 + tr_schanuel_cube_frame_reach iota v i t pow 2 -
         &2 * norm(v i) pow 2 + &4 * tr_schanuel_cube_frame_err iota v i t)`;;

let TR_SCHANUEL_CUBE_DISP_AVG_CS = prove
 (`!(f:A->real) s.
        FINITE s /\ ~(s = {})
        ==> (sum s f / &(CARD s)) pow 2 <= sum s (\x. f x pow 2) / &(CARD s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &(CARD(s:A->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; ARITH_RULE `0 < n <=> ~(n = 0)`; CARD_EQ_0];
    ALL_TAC] THEN
  ABBREV_TAC `mu = sum s (f:A->real) / &(CARD(s:A->bool))` THEN
  SUBGOAL_THEN `&0 <= sum s (\x. ((f:A->real) x - mu) pow 2)` MP_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `(x - m) pow 2 = x pow 2 - &2 * m * x + m pow 2`; SUM_SUB;
    SUM_ADD; SUM_LMUL; SUM_CONST] THEN
  SUBGOAL_THEN `sum s (f:A->real) = &(CARD(s:A->bool)) * mu` SUBST1_TAC THENL
   [EXPAND_TAC "mu" THEN UNDISCH_TAC `&0 < &(CARD(s:A->bool))` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC);;

let TR_SCHANUEL_CUBE_DISP_GRID_FACTS = prove
 (`!(iota:I->bool) v r b t (mm:X metric) m g FF.
        tr_schanuel_cube_frame iota v r b t mm m g FF
        ==> FINITE (tr_schanuel_cube_grid iota m) /\
            ~(tr_schanuel_cube_grid iota m = {}) /\
            &0 < &(CARD(tr_schanuel_cube_grid iota m))`,
  ASM_SMT_TAC[TR_SCHANUEL_CUBE_FRAME_M_POS; tr_schanuel_cube_frame;
    TR_SCHANUEL_CUBE_GRID_NONEMPTY; TR_SCHANUEL_CUBE_CARD_GRID; EXP_EQ_0]);;

let TR_SCHANUEL_CUBE_FRAME_LOSS_AVG = prove
 (`!(iota:I->bool) v r b t (mm:X metric) m g FF i.
        tr_schanuel_cat_space mm /\
        tr_schanuel_cube_frame iota v r b t mm m g FF /\ i IN iota
        ==> sum (tr_schanuel_cube_grid iota m)
                (\x. tr_schanuel_cube_frame_loss r b mm g FF x i) /
            &(CARD(tr_schanuel_cube_grid iota m)) <=
            tr_schanuel_cube_frame_loss_bound iota v i t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_CUBE_DISP_GRID_FACTS) THEN
  REWRITE_TAC[tr_schanuel_cube_frame_loss_bound] THEN
  MATCH_MP_TAC REAL_LE_RSQRT THEN
  ABBREV_TAC `G = tr_schanuel_cube_grid (iota:I->bool) m` THEN
  ABBREV_TAC `n = &(CARD(G:(I->num)->bool))` THEN
  TRANS_TAC REAL_LE_TRANS
   `sum G (\x. tr_schanuel_cube_frame_loss r b (mm:X metric) (g:(I->num)->X)
                 (FF:I->X) x (i:I) pow 2) / n` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CUBE_DISP_AVG_CS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`iota:I->bool`; `v:I->real^2`; `r:num`; `b:num`; `t:real`;
                 `mm:X metric`; `m:num`; `g:(I->num)->X`; `FF:I->X`; `i:I`; `i:I`]
    TR_SCHANUEL_CUBE_FRAME_MEAN_PROGRESS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `sum G (\x. tr_schanuel_cube_frame_loss r b (mm:X metric) (g:(I->num)->X)
                 (FF:I->X) x (i:I) pow 2 +
               tr_schanuel_cube_frame_progress r b mm g FF i i x) <=
    sum G (\x:I->num. (norm((v:I->real^2) i) + t) pow 2 +
                      tr_schanuel_cube_frame_reach iota v i t pow 2)`
  MP_TAC THENL
   [ASM_SMT_TAC[SUM_LE; TR_SCHANUEL_CUBE_FRAME_LOSS_STEP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_ADD; SUM_CONST; DOT_SQUARE_NORM] THEN
  SPEC_TAC(`sum G (\x. tr_schanuel_cube_frame_progress r b (mm:X metric)
                    (g:(I->num)->X) (FF:I->X) (i:I) i x)`,`P:real`) THEN
  SPEC_TAC(`sum G (\x. tr_schanuel_cube_frame_loss r b (mm:X metric)
                    (g:(I->num)->X) (FF:I->X) x (i:I) pow 2)`,`L:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `L / n + P / n <= (norm((v:I->real^2) i) + t) pow 2 +
                     tr_schanuel_cube_frame_reach iota v i t pow 2`
  MP_TAC THENL
   [ASM_SIMP_TAC[REAL_ARITH `L / n + P / n = (L + P) / n`; REAL_LE_LDIV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Skew.                                                                     *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_frame_skew = new_definition
 `tr_schanuel_cube_frame_skew (r:num) (b:num) (mm:X metric) (g:(I->num)->X)
                              (FF:I->X) (i:I) (j:I) (x:I->num) =
    tr_schanuel_cube_frame_progress r b mm g FF i i x +
    tr_schanuel_cube_frame_progress r b mm g FF j j x -
    tr_schanuel_cube_frame_progress r b mm g FF i j x -
    tr_schanuel_cube_frame_progress r b mm g FF j i x`;;

let TR_SCHANUEL_CUBE_FRAME_SKEW_AVG = prove
 (`!(iota:I->bool) v r b t (mm:X metric) m g FF i j.
        tr_schanuel_cube_frame iota v r b t mm m g FF /\
        i IN iota /\ j IN iota
        ==> &2 * dist(v i,v j) pow 2 -
            &8 * (tr_schanuel_cube_frame_err iota v i t +
                  tr_schanuel_cube_frame_err iota v j t) <=
            sum (tr_schanuel_cube_grid iota m)
                (\x. tr_schanuel_cube_frame_skew r b mm g FF i j x) /
            &(CARD(tr_schanuel_cube_grid iota m))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_CUBE_DISP_GRID_FACTS) THEN
  MAP_EVERY (fun (p,q) ->
    MP_TAC(ISPECL [`iota:I->bool`; `v:I->real^2`; `r:num`; `b:num`; `t:real`;
                   `mm:X metric`; `m:num`; `g:(I->num)->X`; `FF:I->X`; p; q]
      TR_SCHANUEL_CUBE_FRAME_MEAN_PROGRESS))
   [`i:I`,`i:I`; `j:I`,`j:I`; `i:I`,`j:I`; `j:I`,`i:I`] THEN
  ASM_SIMP_TAC[tr_schanuel_cube_frame_skew; SUM_ADD; SUM_SUB] THEN
  ASM_SMT_TAC[dist; NORM_POW_2; DOT_RSUB; DOT_SYM]);;

let TR_SCHANUEL_CUBE_FRAME_SKEW_LE = prove
 (`!(iota:I->bool) v r b t (mm:X metric) m g FF x i j.
        tr_schanuel_cat_space mm /\
        tr_schanuel_cube_frame iota v r b t mm m g FF /\
        i IN iota /\ j IN iota
        ==> tr_schanuel_cube_frame_skew r b mm g FF i j x / &2 <=
            (tr_schanuel_cube_frame_loss r b mm g FF x i +
             tr_schanuel_cube_frame_pair r b mm g FF x i j +
             tr_schanuel_cube_frame_loss r b mm g FF x j) *
            (dist(v i,v j) + t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_FRAME_Y_IN) THEN
  MP_TAC(ISPECL [`iota:I->bool`; `v:I->real^2`; `r:num`; `b:num`; `t:real`;
                 `mm:X metric`; `m:num`; `g:(I->num)->X`; `FF:I->X`; `x:I->num`;
                 `j:I`] TR_SCHANUEL_CUBE_FRAME_Y_IN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  UNDISCH_TAC `tr_schanuel_cube_frame (iota:I->bool) v r b t (mm:X metric) m
                 (g:(I->num)->X) (FF:I->X)` THEN
  REWRITE_TAC[tr_schanuel_cube_frame] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_cube_frame_skew; tr_schanuel_cube_frame_progress;
              tr_schanuel_cube_frame_pot; tr_schanuel_cube_frame_loss;
              tr_schanuel_cube_frame_pair] THEN
  SUBGOAL_THEN `mdist (mm:X metric) ((FF:I->X) i,FF j) * tr_schanuel_cube_batch_h r
                <= dist((v:I->real^2) i,v j) + t`
  MP_TAC THENL
   [ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `a = (g:(I->num)->X) (\k. x k + tr_schanuel_cube_step i 1 k)` THEN
  ABBREV_TAC `c = (g:(I->num)->X) (\k. x k + tr_schanuel_cube_step j 1 k)` THEN
  ABBREV_TAC `yi = tr_schanuel_cube_frame_y r b (mm:X metric) (g:(I->num)->X)
                     (FF:I->X) x i` THEN
  ABBREV_TAC `yj = tr_schanuel_cube_frame_y r b (mm:X metric) (g:(I->num)->X)
                     (FF:I->X) x j` THEN
  ABBREV_TAC `h = tr_schanuel_cube_batch_h r` THEN
  ABBREV_TAC `N = &(tr_schanuel_cube_n r b)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `mdist (mm:X metric) (a,c) <= mdist mm (a,yi) + mdist mm (yi,yj) + mdist mm (c,yj)`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `mdist (mm:X metric) (a,yi) + mdist mm (yi,c)` THEN
    ASM_SMT_TAC[MDIST_TRIANGLE; MDIST_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(N * mdist (mm:X metric) (a,c)) * (mdist mm ((FF:I->X) i,FF j) * h) <=
    (N * mdist mm (a,yi) + N * mdist mm (yi,yj) + N * mdist mm (c,yj)) *
    (dist((v:I->real^2) i,v j) + t)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL2; REAL_LE_MUL; MDIST_POS_LE; REAL_ADD_LDISTRIB;
      TR_SCHANUEL_CUBE_DISP_H];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `N * h * ((mdist (mm:X metric) (a,(FF:I->X) j) pow 2 +
              mdist mm (c,FF i) pow 2 - mdist mm (a,FF i) pow 2 -
              mdist mm (c,FF j) pow 2) / &2) <=
    N * h * (mdist mm (a,c) * mdist mm (FF i,FF j))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; TR_SCHANUEL_CUBE_DISP_H; TR_SCHANUEL_CAT_CROSS_LE;
      tr_schanuel_cat_cross];
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Pair bounds, bills and the budget.                                        *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_frame_pair_bound = new_definition
 `tr_schanuel_cube_frame_pair_bound (iota:I->bool) (v:I->real^2) (i:I) (j:I)
                                    (t:real) =
    (dist(v i,v j) + t) pow 2 - dist(v i,v j) pow 2 +
    &2 * t * (dist(v i,v j) + t) +
    &2 * (dist(v i,v j) + t) *
      (tr_schanuel_cube_frame_loss_bound iota v i t +
       tr_schanuel_cube_frame_loss_bound iota v j t) +
    &8 * (tr_schanuel_cube_frame_err iota v i t +
          tr_schanuel_cube_frame_err iota v j t)`;;

let TR_SCHANUEL_CUBE_FRAME_PAIR_AVG = prove
 (`!(iota:I->bool) v r b t (mm:X metric) m g FF i j.
        tr_schanuel_cat_space mm /\
        tr_schanuel_cube_frame iota v r b t mm m g FF /\
        i IN iota /\ j IN iota
        ==> sum (tr_schanuel_cube_grid iota m)
                (\x. (tr_schanuel_cube_frame_pair r b mm g FF x i j -
                      dist(v i,v j)) pow 2) /
            &(CARD(tr_schanuel_cube_grid iota m)) <=
            tr_schanuel_cube_frame_pair_bound iota v i j t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_CUBE_DISP_GRID_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_CUBE_FRAME_TOL_POS) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_FRAME_SKEW_AVG) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_FRAME_LOSS_AVG) THEN
  MP_TAC(ISPECL [`iota:I->bool`; `v:I->real^2`; `r:num`; `b:num`; `t:real`;
                 `mm:X metric`; `m:num`; `g:(I->num)->X`; `FF:I->X`; `j:I`]
    TR_SCHANUEL_CUBE_FRAME_LOSS_AVG) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = tr_schanuel_cube_grid (iota:I->bool) m` THEN
  ABBREV_TAC `n = &(CARD(G:(I->num)->bool))` THEN
  SUBGOAL_THEN
   `sum G (\x. (tr_schanuel_cube_frame_pair r b (mm:X metric) (g:(I->num)->X)
                  (FF:I->X) x i j - dist((v:I->real^2) i,v j)) pow 2 +
               tr_schanuel_cube_frame_skew r b mm g FF i j x) <=
    sum G (\x. ((dist(v i,v j) + t) pow 2 + dist(v i,v j) pow 2 +
                &2 * t * (dist(v i,v j) + t)) +
               &2 * (dist(v i,v j) + t) *
               (tr_schanuel_cube_frame_loss r b mm g FF x i +
                tr_schanuel_cube_frame_loss r b mm g FF x j))`
  MP_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:I->num` THEN
    DISCH_TAC THEN
    MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_FRAME_SKEW_LE) THEN
    MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_FRAME_PAIR_LE) THEN
    MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_FRAME_PAIR_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `P = tr_schanuel_cube_frame_pair r b (mm:X metric)
                      (g:(I->num)->X) (FF:I->X) x i j` THEN
    ABBREV_TAC `d = dist((v:I->real^2) i,v j)` THEN
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `P pow 2 <= (d + t) pow 2 /\ t * P <= t * (d + t)` MP_TAC THENL
     [ASM_SMT_TAC[REAL_POW_LE2; REAL_LE_LMUL];
      ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_ADD; SUM_LMUL; SUM_CONST] THEN
  ABBREV_TAC `Li = sum G (\x. tr_schanuel_cube_frame_loss r b (mm:X metric)
                     (g:(I->num)->X) (FF:I->X) x i)` THEN
  ABBREV_TAC `Lj = sum G (\x. tr_schanuel_cube_frame_loss r b (mm:X metric)
                     (g:(I->num)->X) (FF:I->X) x j)` THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ; tr_schanuel_cube_frame_pair_bound] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= dist((v:I->real^2) i,v j) + t` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(v:I->real^2) i`; `(v:I->real^2) j`] DIST_POS_LE) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL]);;

let tr_schanuel_cube_frame_bill = new_definition
 `tr_schanuel_cube_frame_bill (iota:I->bool) (v:I->real^2) (r:num) (b:num)
                              (mm:X metric) (g:(I->num)->X) (FF:I->X)
                              (x:I->num) =
    sum iota (\i. tr_schanuel_cube_frame_loss r b mm g FF x i) +
    sum iota (\i. sum iota (\j. (tr_schanuel_cube_frame_pair r b mm g FF x i j -
                                 dist(v i,v j)) pow 2))`;;

let TR_SCHANUEL_CUBE_FRAME_LOSS_LE_BILL = prove
 (`!(iota:I->bool) v r b t (mm:X metric) m g FF x.
        tr_schanuel_cube_frame iota v r b t mm m g FF
        ==> sum iota (\i. tr_schanuel_cube_frame_loss r b mm g FF x i) <=
            tr_schanuel_cube_frame_bill iota v r b mm g FF x`,
  ASM_SMT_TAC[tr_schanuel_cube_frame_bill; SUM_POS_LE; REAL_LE_POW_2]);;

let TR_SCHANUEL_CUBE_FRAME_BILL_NONNEG = prove
 (`!(iota:I->bool) v r b t (mm:X metric) m g FF x.
        tr_schanuel_cat_space mm /\
        tr_schanuel_cube_frame iota v r b t mm m g FF
        ==> &0 <= tr_schanuel_cube_frame_bill iota v r b mm g FF x`,
  ASM_SMT_TAC[TR_SCHANUEL_CUBE_FRAME_LOSS_LE_BILL; SUM_POS_LE;
    TR_SCHANUEL_CUBE_FRAME_LOSS_NONNEG]);;

let TR_SCHANUEL_CUBE_DISP_TERM_LE_SUM = prove
 (`!(f:I->real) s j. FINITE s /\ (!x. x IN s ==> &0 <= f x) /\ j IN s
                     ==> f j <= sum s f`,
  ASM_SMT_TAC[SUM_POS_BOUND]);;

let TR_SCHANUEL_CUBE_FRAME_PAIR_LE_BILL = prove
 (`!(iota:I->bool) v r b t (mm:X metric) m g FF x i j.
        tr_schanuel_cat_space mm /\
        tr_schanuel_cube_frame iota v r b t mm m g FF /\
        i IN iota /\ j IN iota
        ==> (tr_schanuel_cube_frame_pair r b mm g FF x i j - dist(v i,v j))
            pow 2 <= tr_schanuel_cube_frame_bill iota v r b mm g FF x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[tr_schanuel_cube_frame]) THEN
  REWRITE_TAC[tr_schanuel_cube_frame_bill] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ y <= z ==> y <= x + z`) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_POS_LE; TR_SCHANUEL_CUBE_FRAME_LOSS_NONNEG];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum iota (\k. (tr_schanuel_cube_frame_pair r b (mm:X metric)
                     (g:(I->num)->X) (FF:I->X) x i k -
                   dist((v:I->real^2) i,v k)) pow 2)` THEN
  ASM_SMT_TAC[TR_SCHANUEL_CUBE_DISP_TERM_LE_SUM; REAL_LE_POW_2; SUM_POS_LE]);;

let tr_schanuel_cube_frame_bill_bound = new_definition
 `tr_schanuel_cube_frame_bill_bound (iota:I->bool) (v:I->real^2) (t:real) =
    sum iota (\i. tr_schanuel_cube_frame_loss_bound iota v i t) +
    sum iota
      (\i. sum iota (\j. tr_schanuel_cube_frame_pair_bound iota v i j t))`;;

let TR_SCHANUEL_CUBE_FRAME_BILL_AVG = prove
 (`!(iota:I->bool) v r b t (mm:X metric) m g FF.
        tr_schanuel_cat_space mm /\
        tr_schanuel_cube_frame iota v r b t mm m g FF
        ==> sum (tr_schanuel_cube_grid iota m)
                (\x. tr_schanuel_cube_frame_bill iota v r b mm g FF x) /
            &(CARD(tr_schanuel_cube_grid iota m)) <=
            tr_schanuel_cube_frame_bill_bound iota v t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_CUBE_DISP_GRID_FACTS) THEN
  SUBGOAL_THEN `FINITE (iota:I->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_cube_frame]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN iota
        ==> sum (tr_schanuel_cube_grid iota m)
              (\x. tr_schanuel_cube_frame_loss r b (mm:X metric)
                     (g:(I->num)->X) (FF:I->X) x i) <=
            tr_schanuel_cube_frame_loss_bound iota (v:I->real^2) i t *
            &(CARD(tr_schanuel_cube_grid (iota:I->bool) m))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC TR_SCHANUEL_CUBE_FRAME_LOSS_AVG THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i IN iota /\ j IN iota
          ==> sum (tr_schanuel_cube_grid iota m)
                (\x. (tr_schanuel_cube_frame_pair r b (mm:X metric)
                        (g:(I->num)->X) (FF:I->X) x i j -
                      dist((v:I->real^2) i,v j)) pow 2) <=
              tr_schanuel_cube_frame_pair_bound iota v i j t *
              &(CARD(tr_schanuel_cube_grid (iota:I->bool) m))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC TR_SCHANUEL_CUBE_FRAME_PAIR_AVG THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; tr_schanuel_cube_frame_bill;
    tr_schanuel_cube_frame_bill_bound; SUM_ADD; REAL_ADD_RDISTRIB] THEN
  MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM SUM_RMUL] THEN MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  ASM_SMT_TAC[SUM_LE]);;

let TR_SCHANUEL_CUBE_DISP_CONTINUOUS_ON_SQRT = prove
 (`!f s. f real_continuous_on s ==> (\t. sqrt(f t)) real_continuous_on s`,
  ASM_SMT_TAC[REAL_CONTINUOUS_ON_COMPOSE; REAL_CONTINUOUS_ON_SQRT; o_DEF]);;

let TR_SCHANUEL_CUBE_FRAME_CONTINUOUS_BILL_BOUND = prove
 (`!(iota:I->bool) v.
        FINITE iota
        ==> (\t. tr_schanuel_cube_frame_bill_bound iota v t) real_continuous_on
            (:real)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_cube_frame_bill_bound; tr_schanuel_cube_frame_pair_bound;
              tr_schanuel_cube_frame_loss_bound; tr_schanuel_cube_frame_err;
              tr_schanuel_cube_frame_reach] THEN
  REPEAT((MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_POW ORELSE
          MATCH_MP_TAC TR_SCHANUEL_CUBE_DISP_CONTINUOUS_ON_SQRT ORELSE
          (MATCH_MP_TAC REAL_CONTINUOUS_ON_SUM THEN ASM_REWRITE_TAC[] THEN
           GEN_TAC THEN DISCH_TAC)) THEN
         TRY CONJ_TAC) THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON_CONST; REAL_CONTINUOUS_ON_ID]);;

let TR_SCHANUEL_CUBE_FRAME_BILL_BOUND_ZERO = prove
 (`!(iota:I->bool) v. tr_schanuel_cube_frame_bill_bound iota v (&0) = &0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_schanuel_cube_frame_bill_bound; tr_schanuel_cube_frame_pair_bound;
    tr_schanuel_cube_frame_loss_bound; tr_schanuel_cube_frame_err;
    tr_schanuel_cube_frame_reach; REAL_MUL_LZERO; REAL_ADD_RID; REAL_MUL_RZERO;
    REAL_ARITH `x pow 2 + x pow 2 - &2 * x pow 2 = &0`; SQRT_0; REAL_SUB_REFL; SUM_0]);;

(* ------------------------------------------------------------------------- *)
(* Discrete regularization.                                                  *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_mid = new_definition
 `tr_schanuel_cube_mid (mm:X metric) (f:(I->num)->X) (g:(I->num)->X) =
    \x. tr_schanuel_cat_chord mm (f x) (g x) (&1 / &2)`;;

let tr_schanuel_cube_axis = new_definition
 `tr_schanuel_cube_axis (iota:I->bool) (mm:X metric) (m:num) (n:num)
                        (p:I->real) (h:I->num) (g:(I->num)->X) <=>
    !i x. i IN iota /\ (!j. ~(j IN iota) ==> x j = 0) /\
          (!j. j IN iota ==> x j + tr_schanuel_cube_step i (h i) j <= m + h j)
          ==> &n * mdist mm (g x,g (\j. x j + tr_schanuel_cube_step i (h i) j))
              <= &(h i) * p i`;;

let tr_schanuel_cube_smooth = new_definition
 `tr_schanuel_cube_smooth (iota:I->bool) (mm:X metric) (l:num)
                          (f:(I->num)->X) (g:(I->num)->X) <=>
    !P. (!y. y IN tr_schanuel_cube_box iota l ==> P (\x. f (\j. x j + y j))) /\
        (!u v. P u /\ P v ==> P (tr_schanuel_cube_mid mm u v))
        ==> P g`;;

let TR_SCHANUEL_CUBE_DISP_AXIS_CONG = prove
 (`!(iota:I->bool) (mm:X metric) m n p h h' g.
        (!i. i IN iota ==> h' i = h i) /\
        tr_schanuel_cube_axis iota mm m n p h g
        ==> tr_schanuel_cube_axis iota mm m n p h' g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_cube_axis] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN ASM_SMT_TAC[]);;

let TR_SCHANUEL_CUBE_DISP_HALVE = prove
 (`!(iota:I->bool) (mm:X metric) m n p h k g.
        tr_schanuel_cat_space mm /\ k IN iota /\ (!x. g x IN mspace mm) /\
        tr_schanuel_cube_axis iota mm m n p
          (\j. h j + tr_schanuel_cube_step k (h k) j) g
        ==> tr_schanuel_cube_axis iota mm m n p h
              (tr_schanuel_cube_mid mm g
                 (\x. g (\j. x j + tr_schanuel_cube_step k (h k) j)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_schanuel_cube_axis; tr_schanuel_cube_mid] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `i:I = k` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:I`; `x:I->num`]) THEN
    ASM_SIMP_TAC[TR_SCHANUEL_CUBE_STEP_SELF; TR_SCHANUEL_CUBE_STEP_ADD;
      ADD_ASSOC] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `a = (g:(I->num)->X) x` THEN
    ABBREV_TAC `b = (g:(I->num)->X)
                      (\j. x j + tr_schanuel_cube_step k ((h:I->num) k) j)` THEN
    ABBREV_TAC `c = (g:(I->num)->X)
                      (\j. (x j + tr_schanuel_cube_step k ((h:I->num) k) j) +
                           tr_schanuel_cube_step k (h k) j)` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(a:X) IN mspace mm /\ (b:X) IN mspace mm /\ (c:X) IN mspace mm`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["a"; "b"; "c"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`mm:X metric`; `a:X`; `b:X`]
      TR_SCHANUEL_CAT_CHORD_HALF_TIME_SYMM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC REAL_LE_TRANS `&n * (&1 / &2 * mdist (mm:X metric) (a,c))` THEN
    ASM_SMT_TAC[REAL_LE_LMUL; TR_SCHANUEL_CAT_DIST_CHORD_TIP];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`i:I`; `\j. (x:I->num) j + tr_schanuel_cube_step (k:I) ((h:I->num) k) j`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:I`; `x:I->num`]) THEN
  ASM_SIMP_TAC[ADD_CLAUSES; TR_SCHANUEL_CUBE_STEP_OF_NE] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_TAC] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CUBE_STEP_OF_NE];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `(\j. ((x:I->num) j + tr_schanuel_cube_step i ((h:I->num) i) j) +
         tr_schanuel_cube_step (k:I) (h k) j) =
    (\j. (x j + tr_schanuel_cube_step k (h k) j) + tr_schanuel_cube_step i (h i) j)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `a = (g:(I->num)->X) x` THEN
  ABBREV_TAC `b = (g:(I->num)->X)
                    (\j. x j + tr_schanuel_cube_step k ((h:I->num) k) j)` THEN
  ABBREV_TAC `c = (g:(I->num)->X)
                    (\j. x j + tr_schanuel_cube_step i ((h:I->num) i) j)` THEN
  ABBREV_TAC `d = (g:(I->num)->X)
                    (\j. (x j + tr_schanuel_cube_step k ((h:I->num) k) j) +
                         tr_schanuel_cube_step i (h i) j)` THEN
  TRANS_TAC REAL_LE_TRANS
   `&n * ((&1 - &1 / &2) * mdist (mm:X metric) (a,c) +
          &1 / &2 * mdist mm (b,d))` THEN
  ASM_SMT_TAC[REAL_LE_LMUL; TR_SCHANUEL_CAT_DIST_CHORD_LE]);;

let TR_SCHANUEL_CUBE_DISP_DESCENT = prove
 (`!(iota:I->bool) l (P:(I->num)->bool).
        FINITE iota /\ (?k. l = 2 EXP k) /\
        (!h h'. (!i. i IN iota ==> h i = h' i) /\ P h ==> P h') /\
        P (\i. l) /\
        (!h a. a IN iota /\ P (\j. h j + tr_schanuel_cube_step a (h a) j)
               ==> P h)
        ==> P (\i. 1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `k:num`) STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `!e. (P:(I->num)->bool) (\i. 2 EXP SUC e) ==> P (\i. 2 EXP e)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!S. FINITE S
          ==> S SUBSET iota
              ==> (P:(I->num)->bool)
                    (\i. if i IN S then 2 EXP e else 2 EXP SUC e)`
    MP_TAC THENL
     [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`a:I`; `S:I->bool`] THEN
      REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL
       [`\i:I. if i IN a INSERT S then 2 EXP e else 2 EXP SUC e`; `a:I`]) THEN
      ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
      ASM_REWRITE_TAC[IN_INSERT] THEN
      SUBGOAL_THEN
       `(\j:I. (if j = a \/ j IN S then 2 EXP e else 2 EXP SUC e) +
               tr_schanuel_cube_step a (2 EXP e) j) =
        (\i. if i IN S then 2 EXP e else 2 EXP SUC e)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; tr_schanuel_cube_step] THEN ASM_SMT_TAC[EXP];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d. d <= k ==> (P:(I->num)->bool) (\i. 2 EXP (k - d))`
  MP_TAC THENL
   [INDUCT_TAC THENL [ASM_REWRITE_TAC[SUB_0]; ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `k:num`) THEN
  REWRITE_TAC[LE_REFL; SUB_REFL; EXP]);;

let TR_SCHANUEL_CUBE_SMOOTH = prove
 (`!(iota:I->bool) (mm:X metric) m n l p f.
        tr_schanuel_cat_space mm /\ FINITE iota /\ (?k. l = 2 EXP k) /\
        (!x. f x IN mspace mm) /\
        tr_schanuel_cube_axis iota mm m n p (\i. l) f
        ==> ?g. (!x. g x IN mspace mm) /\
                tr_schanuel_cube_axis iota mm m n p (\i. 1) g /\
                tr_schanuel_cube_smooth iota mm l f g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`iota:I->bool`; `l:num`;
    `\h:I->num. ?g:(I->num)->X. (!x. g x IN mspace mm) /\
          tr_schanuel_cube_axis iota mm m n p h g /\
          (!y. (!j. j IN iota ==> y j <= h j) /\
               (!j. ~(j IN iota) ==> y j = 0)
               ==> tr_schanuel_cube_smooth iota mm l f (\x. g (\j. x j + y j)))`]
    TR_SCHANUEL_CUBE_DISP_DESCENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `g:(I->num)->X` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `g:(I->num)->X` THEN ASM_SMT_TAC[TR_SCHANUEL_CUBE_DISP_AXIS_CONG];
      EXISTS_TAC `f:(I->num)->X` THEN ASM_SMT_TAC[tr_schanuel_cube_smooth;
        TR_SCHANUEL_CUBE_MEM_BOX];
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `g:(I->num)->X`
          (CONJUNCTS_THEN2 ASSUME_TAC
            (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "H"))))) THEN
      EXISTS_TAC
       `tr_schanuel_cube_mid (mm:X metric) (g:(I->num)->X)
          (\x. g (\j. x j + tr_schanuel_cube_step (a:I) ((h:I->num) a) j))` THEN
      REPEAT CONJ_TAC THENL
       [X_GEN_TAC `x:I->num` THEN REWRITE_TAC[tr_schanuel_cube_mid] THEN
        ASM_SMT_TAC[TR_SCHANUEL_CAT_CHORD_IN_MSPACE];
        MATCH_MP_TAC TR_SCHANUEL_CUBE_DISP_HALVE THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `y:I->num` THEN STRIP_TAC THEN
      REWRITE_TAC[tr_schanuel_cube_smooth] THEN
      X_GEN_TAC `Q:((I->num)->X)->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(\x. tr_schanuel_cube_mid (mm:X metric) (g:(I->num)->X)
               (\x. g (\j. x j + tr_schanuel_cube_step (a:I) ((h:I->num) a) j))
               (\j. x j + (y:I->num) j)) =
        tr_schanuel_cube_mid mm (\x. g (\j. x j + y j))
          (\x. g (\j. x j + (y j + tr_schanuel_cube_step a (h a) j)))`
      SUBST1_TAC THENL
       [REWRITE_TAC[tr_schanuel_cube_mid; ADD_ASSOC]; ALL_TAC] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[tr_schanuel_cube_smooth];
        USE_THEN "H" (MP_TAC o SPEC
         `\j. (y:I->num) j + tr_schanuel_cube_step (a:I) ((h:I->num) a) j`) THEN
        ASM_SMT_TAC[TR_SCHANUEL_CUBE_STEP_OF_NE; tr_schanuel_cube_smooth]]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(I->num)->X` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `g:(I->num)->X` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(\j. 0):I->num`) THEN
  REWRITE_TAC[ADD_CLAUSES; ETA_AX; LE_0]);;

let TR_SCHANUEL_CUBE_AXIS_FINE = prove
 (`!(iota:I->bool) (mm:X metric) m n p g x i.
        tr_schanuel_cube_axis iota mm m n p (\i. 1) g /\
        x IN tr_schanuel_cube_grid iota m /\ i IN iota
        ==> &n * mdist mm (g x,g (\j. x j + tr_schanuel_cube_step i 1 j))
            <= p i`,
  REWRITE_TAC[tr_schanuel_cube_axis; TR_SCHANUEL_CUBE_MEM_GRID] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:I`; `x:I->num`]) THEN
  REWRITE_TAC[REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:I` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_schanuel_cube_step] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Constructing frames from anchor data.                                     *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_tol = new_definition
 `tr_schanuel_cube_tol (iota:I->bool) (v:I->real^2) (C:real) (h:real) =
    h * (&2 * C + &2 + &4 * tr_schanuel_cube_extent iota v)`;;

let tr_schanuel_cube_net = new_definition
 `tr_schanuel_cube_net (iota:I->bool) (r:num) (v:I->real^2) (mm:X metric)
                       (A:(I->num)+(I option)->X) <=>
    !a b. a IN tr_schanuel_cube_boundary iota r /\
          b IN tr_schanuel_cube_boundary iota r
          ==> abs(mdist mm (A a,A b) -
                  dist(tr_schanuel_cube_ref_pos iota r v a,
                       tr_schanuel_cube_ref_pos iota r v b)) <=
              tr_schanuel_cube_batch_h r pow 3`;;

let tr_schanuel_cube_mark = new_definition
 `tr_schanuel_cube_mark (iota:I->bool) (r:num) (b:num) (x:I->num) =
    tr_schanuel_cube_anchor iota r (tr_schanuel_cube_cell b x)`;;

let TR_SCHANUEL_CUBE_BATCH_SQ_LE = prove
 (`!r. tr_schanuel_cube_batch r
       ==> tr_schanuel_cube_batch_h r pow 2 <= tr_schanuel_cube_batch_h r`,
  ASM_SMT_TAC[TR_SCHANUEL_CUBE_DISP_H; REAL_LE_LMUL]);;

let TR_SCHANUEL_CUBE_BATCH_CUBE_LE = prove
 (`!r. tr_schanuel_cube_batch r
       ==> tr_schanuel_cube_batch_h r pow 3 <= tr_schanuel_cube_batch_h r`,
  ASM_SMT_TAC[TR_SCHANUEL_CUBE_DISP_H; TR_SCHANUEL_CUBE_BATCH_SQ_LE; REAL_LE_LMUL]);;

let TR_SCHANUEL_CUBE_NET_BOUND = prove
 (`!(iota:I->bool) r v (mm:X metric) A a b.
        tr_schanuel_cube_net iota r v mm A /\
        a IN tr_schanuel_cube_boundary iota r /\
        b IN tr_schanuel_cube_boundary iota r
        ==> mdist mm (A a,A b) <=
            dist(tr_schanuel_cube_ref_pos iota r v a,
                 tr_schanuel_cube_ref_pos iota r v b) +
            tr_schanuel_cube_batch_h r pow 3`,
  ASM_SMT_TAC[tr_schanuel_cube_net]);;

let TR_SCHANUEL_CUBE_LE_TOL = prove
 (`!(iota:I->bool) v C r.
        &0 <= C /\ tr_schanuel_cube_batch r
        ==> tr_schanuel_cube_batch_h r <=
            tr_schanuel_cube_tol iota v C (tr_schanuel_cube_batch_h r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_cube_tol] THEN
  MP_TAC(SPEC `r:num` TR_SCHANUEL_CUBE_DISP_H) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_EXTENT_NONNEG) THEN
  SPEC_TAC(`tr_schanuel_cube_extent (iota:I->bool) v`,`w:real`) THEN
  SPEC_TAC(`tr_schanuel_cube_batch_h r`,`h:real`) THEN REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC);;

let TR_SCHANUEL_CUBE_DISP_MARK_IN = prove
 (`!(iota:I->bool) r b x.
        tr_schanuel_cube_mark iota r b x IN tr_schanuel_cube_boundary iota r`,
  REWRITE_TAC[tr_schanuel_cube_mark; TR_SCHANUEL_CUBE_ANCHOR]);;

let TR_SCHANUEL_CUBE_DISP_FAR_IN = prove
 (`!(iota:I->bool) r i.
        i IN iota
        ==> (INR (SOME i):(I->num)+(I option)) IN
            tr_schanuel_cube_boundary iota r`,
  REWRITE_TAC[tr_schanuel_cube_boundary; IN_UNION; IN_IMAGE; IN_INSERT] THEN
  MESON_TAC[]);;

let TR_SCHANUEL_CUBE_DISP_ER = prove
 (`!(iota:I->bool) r b v z k.
        tr_schanuel_cube_batch b /\
        z IN tr_schanuel_cube_box iota k /\ k <= tr_schanuel_cube_n r b + b
        ==> tr_schanuel_cube_ref_pos iota r v
              (tr_schanuel_cube_mark iota r b z) =
            tr_schanuel_cube_pos iota v (tr_schanuel_cube_batch_side r)
              (tr_schanuel_cube_cell b z)`,
  ASM_SMT_TAC[tr_schanuel_cube_mark; TR_SCHANUEL_CUBE_REF_ANCHOR;
    TR_SCHANUEL_CUBE_CELL_BOX; TR_SCHANUEL_CUBE_BATCH_TWO_LE;
    TR_SCHANUEL_CUBE_DISP_BOX_MONO; tr_schanuel_cube_n]);;

let TR_SCHANUEL_CUBE_DISP_HA = prove
 (`!(iota:I->bool) r b v z k.
        FINITE iota /\ tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b /\
        z IN tr_schanuel_cube_box iota k /\ k <= tr_schanuel_cube_n r b + b
        ==> dist(tr_schanuel_cube_ref_pos iota r v
                   (tr_schanuel_cube_mark iota r b z),
                 tr_schanuel_cube_pos iota v (tr_schanuel_cube_n r b) z) <=
            tr_schanuel_cube_batch_h r * tr_schanuel_cube_extent iota v`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_SCHANUEL_CUBE_DISP_ER; tr_schanuel_cube_n] THEN
  MP_TAC(ISPECL [`iota:I->bool`; `b:num`; `v:I->real^2`;
                 `tr_schanuel_cube_batch_side r`; `z:I->num`]
    TR_SCHANUEL_CUBE_CELL_DIST) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CUBE_BATCH_TWO_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_CUBE_BATCH_INV_SIDE] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[TR_SCHANUEL_CUBE_BATCH_SQ_LE; TR_SCHANUEL_CUBE_EXTENT_NONNEG]);;

let TR_SCHANUEL_CUBE_DISP_AUX_AXIS = prove
 (`!(iota:I->bool) r b v (mm:X metric) A C f m l.
        FINITE iota /\ tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b /\
        (!a. a IN tr_schanuel_cube_boundary iota r ==> A a IN mspace mm) /\
        tr_schanuel_cube_net iota r v mm A /\ &0 <= C /\
        (!x. f x IN mspace mm) /\
        (?d. l = d * b) /\ m + l <= tr_schanuel_cube_n r b + b /\
        tr_schanuel_cube_batch_h r pow 2 <= &l / &(tr_schanuel_cube_n r b) /\
        (!x. x IN tr_schanuel_cube_box iota (m + l)
             ==> mdist mm (f x,A (tr_schanuel_cube_mark iota r b x)) <=
                 &l / &(tr_schanuel_cube_n r b) *
                 (C * tr_schanuel_cube_batch_h r))
        ==> tr_schanuel_cube_axis iota mm m (tr_schanuel_cube_n r b)
              (\i. norm(v i) +
                   tr_schanuel_cube_tol iota v C (tr_schanuel_cube_batch_h r))
              (\i. l) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[tr_schanuel_cube_axis] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `r:num` TR_SCHANUEL_CUBE_DISP_H) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `0 < b /\ 0 < tr_schanuel_cube_batch_side r /\
                0 < tr_schanuel_cube_n r b`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CUBE_DISP_N_POS; TR_SCHANUEL_CUBE_BATCH_SIDE_POS;
     TR_SCHANUEL_CUBE_BATCH_TWO_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\j. (x:I->num) j + tr_schanuel_cube_step i (d * b) j) IN
    tr_schanuel_cube_box iota (m + d * b) /\
    x IN tr_schanuel_cube_box iota (m + d * b)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CUBE_MEM_BOX; TR_SCHANUEL_CUBE_STEP_OF_NE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`iota:I->bool`; `r:num`; `v:I->real^2`; `mm:X metric`;
                 `A:(I->num)+(I option)->X`;
                 `tr_schanuel_cube_mark (iota:I->bool) r b x`;
                 `tr_schanuel_cube_mark (iota:I->bool) r b
                    (\j. x j + tr_schanuel_cube_step i (d * b) j)`]
    TR_SCHANUEL_CUBE_NET_BOUND) THEN
  ASM_REWRITE_TAC[TR_SCHANUEL_CUBE_DISP_MARK_IN] THEN
  MP_TAC(ISPECL [`iota:I->bool`; `r:num`; `b:num`; `v:I->real^2`; `x:I->num`;
                 `m + d * b:num`] TR_SCHANUEL_CUBE_DISP_ER) THEN
  MP_TAC(ISPECL [`iota:I->bool`; `r:num`; `b:num`; `v:I->real^2`;
                 `\j. (x:I->num) j + tr_schanuel_cube_step i (d * b) j`;
                 `m + d * b:num`] TR_SCHANUEL_CUBE_DISP_ER) THEN
  ASM_SIMP_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_CUBE_CELL_STEP; TR_SCHANUEL_CUBE_DIST_POS_STEP] THEN
  SUBGOAL_THEN
   `&d / &(tr_schanuel_cube_batch_side r) =
    &(d * b) / &(tr_schanuel_cube_n r b)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `&0 < &b /\ &0 < &(tr_schanuel_cube_batch_side r)` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
    REWRITE_TAC[tr_schanuel_cube_n; GSYM REAL_OF_NUM_MUL] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[tr_schanuel_cube_tol] THEN
  ABBREV_TAC `q = &(d * b) / &(tr_schanuel_cube_n r b)` THEN
  ABBREV_TAC `h = tr_schanuel_cube_batch_h r` THEN
  ABBREV_TAC `w = tr_schanuel_cube_extent (iota:I->bool) v` THEN
  ABBREV_TAC `fx = (f:(I->num)->X) x` THEN
  ABBREV_TAC `fy = (f:(I->num)->X) (\j. x j + tr_schanuel_cube_step i (d * b) j)` THEN
  ABBREV_TAC `ax = (A:(I->num)+(I option)->X)
                     (tr_schanuel_cube_mark (iota:I->bool) r b x)` THEN
  ABBREV_TAC `ay = (A:(I->num)+(I option)->X)
                     (tr_schanuel_cube_mark (iota:I->bool) r b
                        (\j. x j + tr_schanuel_cube_step i (d * b) j))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `mdist (mm:X metric) (fx,fy) <=
    mdist mm (fx,ax) + mdist mm (ax,ay) + mdist mm (fy,ay)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MDIST_TRIANGLE; MDIST_SYM; TR_SCHANUEL_CUBE_DISP_MARK_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(tr_schanuel_cube_n r b) * q = &(d * b)` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN
    SUBGOAL_THEN `&0 < &(tr_schanuel_cube_n r b)` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_OF_NUM_LT];
        CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `h * h pow 2 <= h * q /\ &0 <= q * h /\ &0 <= q * h * w`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL; TR_SCHANUEL_CUBE_EXTENT_NONNEG;
      REAL_LE_POW_2];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_MUL_ASSOC]);;

let TR_SCHANUEL_CUBE_DISP_AUX_G0 = prove
 (`!(iota:I->bool) r b v (mm:X metric) A C f g m l x.
        tr_schanuel_cat_space mm /\ FINITE iota /\
        tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b /\
        (!a. a IN tr_schanuel_cube_boundary iota r ==> A a IN mspace mm) /\
        tr_schanuel_cube_net iota r v mm A /\ &0 <= C /\
        (!x. f x IN mspace mm) /\ m + l <= tr_schanuel_cube_n r b + b /\
        tr_schanuel_cube_batch_h r pow 2 <= &l / &(tr_schanuel_cube_n r b) /\
        &l / &(tr_schanuel_cube_n r b) <= tr_schanuel_cube_batch_h r /\
        (!x. x IN tr_schanuel_cube_box iota (m + l)
             ==> mdist mm (f x,A (tr_schanuel_cube_mark iota r b x)) <=
                 &l / &(tr_schanuel_cube_n r b) *
                 (C * tr_schanuel_cube_batch_h r)) /\
        tr_schanuel_cube_smooth iota mm l f g /\
        x IN tr_schanuel_cube_box iota m
        ==> mdist mm (g x,A (tr_schanuel_cube_mark iota r b x)) <=
            tr_schanuel_cube_batch_h r *
            (C + &1 + &3 * tr_schanuel_cube_extent iota v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `r:num` TR_SCHANUEL_CUBE_DISP_H) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `x IN tr_schanuel_cube_box (iota:I->bool) (m + l)` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CUBE_DISP_BOX_MONO];
    ALL_TAC] THEN
  ABBREV_TAC `R = tr_schanuel_cube_batch_h r *
                  (C + &1 + &3 * tr_schanuel_cube_extent (iota:I->bool) v)` THEN
  SUBGOAL_THEN
   `(g:(I->num)->X) x IN
    mcball mm ((A:(I->num)+(I option)->X) (tr_schanuel_cube_mark iota r b x),R)`
  MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[IN_MCBALL] THEN MESON_TAC[MDIST_SYM]] THEN
  UNDISCH_TAC `tr_schanuel_cube_smooth (iota:I->bool) (mm:X metric) l f g` THEN
  REWRITE_TAC[tr_schanuel_cube_smooth] THEN
  DISCH_THEN(MP_TAC o SPEC
   `\g':(I->num)->X. g' x IN
       mcball mm ((A:(I->num)+(I option)->X)
                    (tr_schanuel_cube_mark (iota:I->bool) r b x),R)`) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`u:(I->num)->X`; `w:(I->num)->X`] THEN
    REWRITE_TAC[tr_schanuel_cube_mid] THEN
    ASM_SMT_TAC[TR_SCHANUEL_CAT_GEOCONVEX_CLOSED_BALL; tr_schanuel_cat_geoconvex]] THEN
  X_GEN_TAC `y:I->num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[IN_MCBALL; TR_SCHANUEL_CUBE_DISP_MARK_IN] THEN
  SUBGOAL_THEN
   `&0 <= tr_schanuel_cube_extent (iota:I->bool) v /\
    tr_schanuel_cube_batch_h r pow 3 <= tr_schanuel_cube_batch_h r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_CUBE_EXTENT_NONNEG; TR_SCHANUEL_CUBE_BATCH_CUBE_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`iota:I->bool`; `r:num`; `v:I->real^2`; `mm:X metric`;
                 `A:(I->num)+(I option)->X`;
                 `tr_schanuel_cube_mark (iota:I->bool) r b x`;
                 `tr_schanuel_cube_mark (iota:I->bool) r b (\j. x j + y j)`]
    TR_SCHANUEL_CUBE_NET_BOUND) THEN
  MP_TAC(ISPECL [`iota:I->bool`; `r:num`; `b:num`; `v:I->real^2`; `x:I->num`;
                 `m + l:num`] TR_SCHANUEL_CUBE_DISP_HA) THEN
  MP_TAC(ISPECL [`iota:I->bool`; `r:num`; `b:num`; `v:I->real^2`;
                 `\j. (x:I->num) j + y j`; `m + l:num`]
    TR_SCHANUEL_CUBE_DISP_HA) THEN
  MP_TAC(ISPECL [`iota:I->bool`; `v:I->real^2`; `l:num`;
                 `tr_schanuel_cube_n r b`; `x:I->num`; `y:I->num`]
    TR_SCHANUEL_CUBE_DIST_POS_ADD) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\j. (x:I->num) j + y j`) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_CUBE_DISP_MARK_IN; TR_SCHANUEL_CUBE_BOX_ADD] THEN
  ABBREV_TAC `q = &l / &(tr_schanuel_cube_n r b)` THEN
  ABBREV_TAC `h = tr_schanuel_cube_batch_h r` THEN
  ABBREV_TAC `w = tr_schanuel_cube_extent (iota:I->bool) v` THEN
  ABBREV_TAC `ax = (A:(I->num)+(I option)->X)
                     (tr_schanuel_cube_mark (iota:I->bool) r b x)` THEN
  ABBREV_TAC `az = (A:(I->num)+(I option)->X)
                     (tr_schanuel_cube_mark (iota:I->bool) r b (\j. x j + y j))` THEN
  ABBREV_TAC `fz = (f:(I->num)->X) (\j. x j + y j)` THEN
  ABBREV_TAC `px = tr_schanuel_cube_ref_pos (iota:I->bool) r v
                     (tr_schanuel_cube_mark iota r b x)` THEN
  ABBREV_TAC `pz = tr_schanuel_cube_ref_pos (iota:I->bool) r v
                     (tr_schanuel_cube_mark iota r b (\j. x j + y j))` THEN
  ABBREV_TAC `X0 = tr_schanuel_cube_pos (iota:I->bool) v
                     (tr_schanuel_cube_n r b) x` THEN
  ABBREV_TAC `Z0 = tr_schanuel_cube_pos (iota:I->bool) v
                     (tr_schanuel_cube_n r b) (\j. x j + y j)` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `mdist (mm:X metric) (ax,fz) <= mdist mm (ax,az) + mdist mm (fz,az)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MDIST_TRIANGLE; MDIST_SYM; TR_SCHANUEL_CUBE_DISP_MARK_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN `dist(px:real^2,pz) <= dist(px,X0) + dist(X0,Z0) + dist(pz,Z0)`
  ASSUME_TAC THENL [CONV_TAC NORM_ARITH; ALL_TAC] THEN
  SUBGOAL_THEN `q * (C * h) <= &1 * (C * h) /\ q * w <= h * w`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_MUL];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let TR_SCHANUEL_CUBE_DISP_FRAME_AUX = prove
 (`!(iota:I->bool) r b v (mm:X metric) A C f m l.
        tr_schanuel_cat_space mm /\ FINITE iota /\
        tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b /\
        (!a. a IN tr_schanuel_cube_boundary iota r ==> A a IN mspace mm) /\
        tr_schanuel_cube_net iota r v mm A /\ &0 <= C /\
        (!x. f x IN mspace mm) /\
        m <= tr_schanuel_cube_n r b /\ tr_schanuel_cube_n r b <= 2 * m /\
        (?k. l = 2 EXP k) /\ (?d. l = d * b) /\
        m + l <= tr_schanuel_cube_n r b + b /\
        tr_schanuel_cube_batch_h r pow 2 <= &l / &(tr_schanuel_cube_n r b) /\
        &l / &(tr_schanuel_cube_n r b) <= tr_schanuel_cube_batch_h r /\
        (!x. x IN tr_schanuel_cube_box iota (m + l)
             ==> mdist mm (f x,A (tr_schanuel_cube_mark iota r b x)) <=
                 &l / &(tr_schanuel_cube_n r b) *
                 (C * tr_schanuel_cube_batch_h r))
        ==> ?g FF.
              tr_schanuel_cube_frame iota v r b
                (tr_schanuel_cube_tol iota v C (tr_schanuel_cube_batch_h r))
                mm m g FF /\
              (!i. i IN iota ==> FF i = A (INR (SOME i))) /\
              tr_schanuel_cube_smooth iota mm l f g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`iota:I->bool`; `mm:X metric`; `m:num`; `tr_schanuel_cube_n r b`; `l:num`;
    `\i. norm((v:I->real^2) i) +
         tr_schanuel_cube_tol iota v C (tr_schanuel_cube_batch_h r)`;
    `f:(I->num)->X`] TR_SCHANUEL_CUBE_SMOOTH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TR_SCHANUEL_CUBE_DISP_AUX_AXIS THEN
    EXISTS_TAC `A:(I->num)+(I option)->X` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(I->num)->X` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`g:(I->num)->X`; `\i:I. (A:(I->num)+(I option)->X) (INR (SOME i))`] THEN
  ASM_REWRITE_TAC[tr_schanuel_cube_frame] THEN
  MP_TAC(SPEC `r:num` TR_SCHANUEL_CUBE_DISP_H) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_CUBE_DISP_FAR_IN];
    ASM_SIMP_TAC[TR_SCHANUEL_CUBE_LE_TOL];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`iota:I->bool`; `mm:X metric`; `m:num`;
                   `tr_schanuel_cube_n r b`;
                   `\i. norm((v:I->real^2) i) +
                        tr_schanuel_cube_tol iota v C (tr_schanuel_cube_batch_h r)`;
                   `g:(I->num)->X`; `x:I->num`; `i:I`]
      TR_SCHANUEL_CUBE_AXIS_FINE) THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_DISP_AUX_G0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `x IN tr_schanuel_cube_box (iota:I->bool) (m + l)` ASSUME_TAC THENL
     [ASM_SMT_TAC[TR_SCHANUEL_CUBE_DISP_BOX_MONO];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`iota:I->bool`; `r:num`; `b:num`; `v:I->real^2`; `x:I->num`;
                   `m + l:num`] TR_SCHANUEL_CUBE_DISP_HA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `tr_schanuel_cube_net (iota:I->bool) r v (mm:X metric) A` THEN
    REWRITE_TAC[tr_schanuel_cube_net] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`tr_schanuel_cube_mark (iota:I->bool) r b x`;
      `INR (SOME (i:I)):(I->num)+(I option)`]) THEN
    ASM_SIMP_TAC[TR_SCHANUEL_CUBE_DISP_MARK_IN; TR_SCHANUEL_CUBE_DISP_FAR_IN;
                 tr_schanuel_cube_ref_pos] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`mm:X metric`; `(g:(I->num)->X) x`;
                   `(A:(I->num)+(I option)->X) (INR (SOME (i:I)))`;
                   `(A:(I->num)+(I option)->X)
                      (tr_schanuel_cube_mark (iota:I->bool) r b x)`]
      MDIST_REVERSE_TRIANGLE) THEN
    MP_TAC(ISPECL [`mm:X metric`;
                   `(A:(I->num)+(I option)->X) (INR (SOME (i:I)))`;
                   `(A:(I->num)+(I option)->X)
                      (tr_schanuel_cube_mark (iota:I->bool) r b x)`]
      MDIST_SYM) THEN
    ASM_SIMP_TAC[TR_SCHANUEL_CUBE_DISP_MARK_IN; TR_SCHANUEL_CUBE_DISP_FAR_IN] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `&0 <= tr_schanuel_cube_batch_h r * C /\
      tr_schanuel_cube_batch_h r pow 3 <= tr_schanuel_cube_batch_h r`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[TR_SCHANUEL_CUBE_BATCH_CUBE_LE; REAL_LE_MUL; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    REWRITE_TAC[tr_schanuel_cube_tol] THEN
    ABBREV_TAC `px = tr_schanuel_cube_ref_pos (iota:I->bool) r v
                       (tr_schanuel_cube_mark iota r b x)` THEN
    ABBREV_TAC `X0 = tr_schanuel_cube_pos (iota:I->bool) v
                       (tr_schanuel_cube_n r b) x` THEN
    ABBREV_TAC `pc = &r % (v:I->real^2) i` THEN
    SUBGOAL_THEN `abs(dist(px:real^2,pc) - dist(X0,pc)) <= dist(px,X0)`
    ASSUME_TAC THENL [CONV_TAC NORM_ARITH; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`iota:I->bool`; `r:num`; `v:I->real^2`; `mm:X metric`;
                   `A:(I->num)+(I option)->X`;
                   `INR (SOME (i:I)):(I->num)+(I option)`;
                   `INR (SOME (j:I)):(I->num)+(I option)`]
      TR_SCHANUEL_CUBE_NET_BOUND) THEN
    ASM_SIMP_TAC[TR_SCHANUEL_CUBE_DISP_FAR_IN; tr_schanuel_cube_ref_pos;
                 DIST_MUL; REAL_ABS_NUM] THEN
    DISCH_TAC THEN
    MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_LE_TOL) THEN
    MP_TAC(SPEC `r:num` TR_SCHANUEL_CUBE_BATCH_N_MUL_H) THEN
    MP_TAC(SPEC `r:num` TR_SCHANUEL_CUBE_BATCH_CUBE_LE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ABBREV_TAC `h = tr_schanuel_cube_batch_h r` THEN
    ABBREV_TAC `D = dist((v:I->real^2) i,v j)` THEN
    TRANS_TAC REAL_LE_TRANS `h * (&r * D + h pow 3)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `h * (&r * D + h pow 3) = D + h * h pow 3` SUBST1_TAC THENL
     [UNDISCH_TAC `&r * h = &1` THEN CONV_TAC REAL_RING; ALL_TAC] THEN
    SUBGOAL_THEN `h * h pow 3 <= h * &1` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC]);;

let TR_SCHANUEL_CUBE_NET_LOWER = prove
 (`!(iota:I->bool) r b v (mm:X metric) A C f.
        tr_schanuel_cat_space mm /\ FINITE iota /\
        tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b /\
        (!a. a IN tr_schanuel_cube_boundary iota r ==> A a IN mspace mm) /\
        tr_schanuel_cube_net iota r v mm A /\ &0 <= C /\
        (!x. f x IN mspace mm) /\
        (!x. x IN tr_schanuel_cube_box iota (tr_schanuel_cube_n r b)
             ==> mdist mm (f x,A (tr_schanuel_cube_mark iota r b x)) <=
                 tr_schanuel_cube_batch_h r pow 2 * C)
        ==> ?g FF.
              tr_schanuel_cube_frame iota v r b
                (tr_schanuel_cube_tol iota v C (tr_schanuel_cube_batch_h r))
                mm (tr_schanuel_cube_core r b) g FF /\
              (!i. i IN iota ==> FF i = A (INR (SOME i))) /\
              tr_schanuel_cube_smooth iota mm (tr_schanuel_cube_l r b) f g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_CORE_L) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_L_DIV_N) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_CORE_LE) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_CORE_TWICE) THEN
  MP_TAC(SPEC `r:num` TR_SCHANUEL_CUBE_BATCH_SQ_LE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_CUBE_DISP_FRAME_AUX THEN
  ASM_REWRITE_TAC[LE_ADD; REAL_LE_REFL] THEN
  ASM_SMT_TAC[tr_schanuel_cube_l; tr_schanuel_cube_batch; EXP_ADD]);;

let TR_SCHANUEL_CUBE_NET_UPPER = prove
 (`!(iota:I->bool) r b v (mm:X metric) A C.
        tr_schanuel_cat_space mm /\ FINITE iota /\
        tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b /\
        (!a. a IN tr_schanuel_cube_boundary iota r ==> A a IN mspace mm) /\
        tr_schanuel_cube_net iota r v mm A /\ &0 <= C
        ==> ?g FF.
              tr_schanuel_cube_frame iota v r b
                (tr_schanuel_cube_tol iota v C (tr_schanuel_cube_batch_h r))
                mm (tr_schanuel_cube_n r b) g FF /\
              (!i. i IN iota ==> FF i = A (INR (SOME i))) /\
              tr_schanuel_cube_smooth iota mm b
                (\x. A (tr_schanuel_cube_mark iota r b x)) g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_CELL_DIV_N) THEN
  MP_TAC(SPEC `r:num` TR_SCHANUEL_CUBE_BATCH_SQ_LE) THEN
  MP_TAC(SPEC `r:num` TR_SCHANUEL_CUBE_DISP_H) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_CUBE_DISP_FRAME_AUX THEN
  ASM_SIMP_TAC[LE_REFL; REAL_LE_REFL; TR_SCHANUEL_CUBE_DISP_MARK_IN;
               MDIST_REFL] THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    ASM_MESON_TAC[tr_schanuel_cube_batch];
    EXISTS_TAC `1` THEN REWRITE_TAC[MULT_CLAUSES];
    ASM_SMT_TAC[REAL_LE_MUL]]);;
