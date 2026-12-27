(* ========================================================================= *)
(* Mesh gains can approach the logarithmic length of a band times the        *)
(* target height. For a small step d a finite d-net of [lo / 2, hi / 2]      *)
(* (lo = beal_band_lo D, hi = beal_band_hi D) gives a mesh of parabola       *)
(* tangents (heights 2 C j, scores C j^2 at the net points j) whose          *)
(* discount at a point is t (j - 3 d) when j is 3 d inside the interval      *)
(* (paid) and 0 otherwise; this mesh fits the angle, the band and the        *)
(* height t, and its gain is at least                                        *)
(* log((hi / 2 - 4 d) / (lo / 2 + 4 d)) * (t (1 - 8 d / lo)), which tends    *)
(* to beal_band_len D * t as d tends to 0.                                   *)
(*                                                                           *)
(*   beal_segre_mesh_small g D d            d is a small step                *)
(*   beal_segre_mesh_grid g D d t C net     C and net are a grid             *)
(*   beal_segre_mesh_grid_paid D d j        the net point j is paid          *)
(*   beal_segre_mesh_grid_bonus D d t j     the discount at j                *)
(*   beal_segre_mesh_grid_mesh D d t C net  the mesh of a grid               *)
(* Theorems: BEAL_SEGRE_MESH_MARGIN_LO, _MARGIN_HI, _EVENTUALLY_SMALL (all   *)
(* sufficiently small d > 0 are small steps), _ANGLE_OK, _EXISTS_GRID (a     *)
(* small step has a grid), _EXISTS_GAIN_GT (the result: a fitting mesh with  *)
(* gain above b, for every b < beal_band_len D * t);                         *)
(* BEAL_SEGRE_MESH_GRID_POSITIVE, _BONUS_LE, _CHALLENGE, _CLOSER, _CLOSE,    *)
(* _FITS (the mesh of a grid fits), _ACTIVE, _GAIN (the lower bound of its   *)
(* gain).                                                                    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - beal_segre_mesh_small g D d is a conjunction of five conditions on d.   *)
(* - A grid for g D d t is given by its data as separate arguments, C:real   *)
(*   and net:real->bool (a set, with the conjunct FINITE net), and the       *)
(*   predicate beal_segre_mesh_grid g D d t C net.                           *)
(* - A net point is a real j with j IN net. beal_segre_mesh_grid_paid and    *)
(*   beal_segre_mesh_grid_bonus take only what their definitions use: D, d   *)
(*   (and t) and the real j.                                                 *)
(* - The lines of the mesh of a grid are the net points. The index set of a  *)
(*   mesh is a set of idx (Beal/beal_segre_mesh.ml), so the net points are   *)
(*   coded by ixreal (Tensor/tr_basic.ml; injective, TR_BASIC_IXNUM_INJ):    *)
(*   the index set is IMAGE ixreal net and the line of the net point j is    *)
(*   ixreal j. The three functions of the mesh decode their argument by a    *)
(*   choice (@r. j = ixreal r); BEAL_SEGRE_MESH_GRID_MESH gives the index    *)
(*   set and the values at the lines ixreal j, j IN net, and is all that     *)
(*   the later statements use of the definition (its proof holds the         *)
(*   conditions of BEAL_SEGRE_MESH_MK: the index set is not empty, the       *)
(*   heights are injective, heights and scores are positive, and             *)
(*   &0 <= e j <= s j).                                                      *)
(* - The net of BEAL_SEGRE_MESH_EVENTUALLY_SMALL is                          *)
(*   atreal (&0) within {d | &0 < d} (as Beal/beal_profile_radial.ml;        *)
(*   BEAL_PROF_EVENTUALLY_NHDS_GT turns it into ?l. &0 < l /\ ...).          *)
(* - The closed and the open interval are real_interval[a,b] and             *)
(*   real_interval(a,b); the logarithm of BEAL_SEGRE_MESH_GRID_GAIN has a    *)
(*   positive argument by the first three conditions of                      *)
(*   beal_segre_mesh_small.                                                  *)
(* - The statements about a grid quantify over g D d t C net with the        *)
(*   hypothesis beal_segre_mesh_grid g D d t C net, and over the reals       *)
(*   j IN net; the conclusion of BEAL_SEGRE_MESH_EXISTS_GRID is              *)
(*   ?C net. beal_segre_mesh_grid g D d t C net.                             *)
(* Proofs. BEAL_SEGRE_MESH_EXISTS_GRID builds the net explicitly: the        *)
(* points lo / 2 + k d, k <= N, that lie in the interval.                    *)
(* Inputs: Beal/beal_segre_mesh.ml (the type beal_mesh, beal_segre_mesh_mk   *)
(* with BEAL_SEGRE_MESH_MK, beal_segre_mesh_gap, _g, _h, _s, _e, _fits,      *)
(* _gain, BEAL_SEGRE_MESH_GAP_NONNEG, BEAL_SEGRE_MESH_GAIN_GE; through it    *)
(* beal_angle, beal_band, the roof lemmas BEAL_SEGRE_ROOF_CHOICE,            *)
(* BEAL_SEGRE_LINE_LE_ROOF).                                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_segre_mesh.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Small steps.                                                              *)
(* ------------------------------------------------------------------------- *)

(* A small step d for the angle g and the band D: five conditions *)
let beal_segre_mesh_small = new_definition
 `beal_segre_mesh_small (g:beal_angle) (D:beal_band) (d:real) <=>
    &0 < d /\
    &8 * d < beal_band_lo D /\
    beal_band_lo D / &2 + &4 * d < beal_band_hi D / &2 - &4 * d /\
    &12 * d <
    beal_band_lo D *
    (beal_cone_sector_lo (beal_angle_left g) +
     beal_cone_sector_lo (beal_angle_right g) -
     &2 * beal_cone_sector_lo (beal_angle_wide g)) /\
    &12 * d <
    beal_band_lo D *
    (&2 * beal_cone_sector_hi (beal_angle_wide g) -
     (beal_cone_sector_hi (beal_angle_left g) +
      beal_cone_sector_hi (beal_angle_right g)))`;;

let BEAL_SEGRE_MESH_MARGIN_LO = prove
 (`!g. &0 < beal_cone_sector_lo (beal_angle_left g) +
            beal_cone_sector_lo (beal_angle_right g) -
            &2 * beal_cone_sector_lo (beal_angle_wide g)`,
  ASM_SMT_TAC[BEAL_ANGLE_MEAN_LO]);;

let BEAL_SEGRE_MESH_MARGIN_HI = prove
 (`!g. &0 < &2 * beal_cone_sector_hi (beal_angle_wide g) -
            (beal_cone_sector_hi (beal_angle_left g) +
             beal_cone_sector_hi (beal_angle_right g))`,
  ASM_SMT_TAC[BEAL_ANGLE_MEAN_HI]);;

let BEAL_SEGRE_MESH_EVENTUALLY_SMALL = prove
 (`!g D. eventually (\d. beal_segre_mesh_small g D d)
                    (atreal (&0) within {d | &0 < d})`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BEAL_PROF_EVENTUALLY_NHDS_GT; beal_segre_mesh_small] THEN
  MP_TAC(SPEC `D:beal_band` BEAL_BAND_POS) THEN
  MP_TAC(SPEC `D:beal_band` BEAL_BAND_LT) THEN
  REPEAT DISCH_TAC THEN
  ABBREV_TAC
   `a = beal_band_lo D *
        (beal_cone_sector_lo (beal_angle_left g) +
         beal_cone_sector_lo (beal_angle_right g) -
         &2 * beal_cone_sector_lo (beal_angle_wide g))` THEN
  ABBREV_TAC
   `b = beal_band_lo D *
        (&2 * beal_cone_sector_hi (beal_angle_wide g) -
         (beal_cone_sector_hi (beal_angle_left g) +
          beal_cone_sector_hi (beal_angle_right g)))` THEN
  SUBGOAL_THEN `&0 < a /\ &0 < b` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; BEAL_SEGRE_MESH_MARGIN_LO;
     BEAL_SEGRE_MESH_MARGIN_HI];
    ALL_TAC] THEN
  EXISTS_TAC
   `min (min (beal_band_lo D / &8)
             ((beal_band_hi D - beal_band_lo D) / &16))
        (min (a / &12) (b / &12))` THEN
  ASM_REAL_ARITH_TAC);;

let BEAL_SEGRE_MESH_ANGLE_OK = prove
 (`!g D d x y z r1 r2 r.
        beal_segre_mesh_small g D d /\
        x IN beal_cone_sector_set (beal_angle_left g) /\
        y IN beal_cone_sector_set (beal_angle_right g) /\
        beal_band_lo D <= r /\ r1 + r2 = r /\ r1 * x + r2 * y = r * z /\
        abs(r1 - r2) <= &6 * d
        ==> z IN real_interval(beal_cone_sector_lo (beal_angle_wide g),
                               beal_cone_sector_hi (beal_angle_wide g))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_segre_mesh_small; BEAL_CONE_SECTOR_MEM_IFF;
              IN_REAL_INTERVAL] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `D:beal_band` BEAL_BAND_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `abs(x - y) <= &2` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_ANGLE_LEFT_LE; BEAL_ANGLE_RIGHT_LE; BEAL_ANGLE_ALL_LO;
     BEAL_ANGLE_ALL_HI; BEAL_CONE_SECTOR_LE_IFF];
    ALL_TAC] THEN
  SUBGOAL_THEN `r * (&2 * z - (x + y)) = (r1 - r2) * (x - y)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `r * abs(&2 * z - (x + y)) <= &12 * d` ASSUME_TAC THENL
   [SUBGOAL_THEN `r * abs(&2 * z - (x + y)) = abs(r1 - r2) * abs(x - y)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[REAL_ABS_MUL];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(&6 * d) * &2` THEN
    ASM_SMT_TAC[REAL_LE_MUL2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. &12 * d < beal_band_lo D * m /\ &0 < m
        ==> abs(&2 * z - (x + y)) < m`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:real` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LT_LCANCEL_IMP THEN ASM_SMT_TAC[REAL_LET_TRANS;
      REAL_LTE_TRANS; REAL_LE_RMUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_SEGRE_MESH_MARGIN_LO; BEAL_SEGRE_MESH_MARGIN_HI]);;

(* ------------------------------------------------------------------------- *)
(* Grids.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* A grid: the conditions on the data C, net (the step is small, C is        *)
(* large, the net is a finite subset of the interval and dense up to d)      *)
let beal_segre_mesh_grid = new_definition
 `beal_segre_mesh_grid (g:beal_angle) (D:beal_band) (d:real) (t:real)
                       (C:real) (net:real->bool) <=>
    beal_segre_mesh_small g D d /\ &0 <= t /\ &0 < C /\
    t * beal_band_hi D <= C * d pow 2 /\
    FINITE net /\
    net SUBSET real_interval[beal_band_lo D / &2,beal_band_hi D / &2] /\
    (!r. r IN real_interval[beal_band_lo D / &2,beal_band_hi D / &2]
         ==> ?j. j IN net /\ abs(r - j) <= d)`;;

let BEAL_SEGRE_MESH_EXISTS_GRID = prove
 (`!g D d t.
        beal_segre_mesh_small g D d /\ &0 <= t
        ==> ?C net. beal_segre_mesh_grid g D d t C net`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_segre_mesh_grid] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [beal_segre_mesh_small]) THEN
  MP_TAC(SPEC `D:beal_band` BEAL_BAND_HI_POS) THEN DISCH_TAC THEN
  ABBREV_TAC `a = beal_band_lo D / &2` THEN
  ABBREV_TAC `b = beal_band_hi D / &2` THEN
  EXISTS_TAC `t * beal_band_hi D / d pow 2 + &1` THEN
  X_CHOOSE_TAC `N:num` (SPEC `(b - a) / d` REAL_ARCH_SIMPLE) THEN
  EXISTS_TAC `{a + &k * d | k <= N} INTER real_interval[a,b]` THEN
  ASM_REWRITE_TAC[INTER_SUBSET] THEN
  SUBGOAL_THEN `&0 < d pow 2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_DIV];
    SUBGOAL_THEN
     `(t * beal_band_hi D / d pow 2 + &1) * d pow 2 =
      t * beal_band_hi D + d pow 2`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < d pow 2` THEN CONV_TAC REAL_FIELD;
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC FINITE_INTER THEN DISJ1_TAC THEN
    SUBGOAL_THEN
     `{a + &k * d | k <= N} = IMAGE (\k. a + &k * d) {k | k <= N}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
      SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LE]];
    X_GEN_TAC `r:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    MP_TAC(SPEC `(r - a) / d` FLOOR_POS) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
    MP_TAC(SPEC `(r - a) / d` FLOOR) THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ;
      REAL_LT_LDIV_EQ] THEN STRIP_TAC THEN
    EXISTS_TAC `a + &n * d` THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
    REPEAT CONJ_TAC THENL
     [EXISTS_TAC `n:num` THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
      TRANS_TAC REAL_LE_TRANS `(b - a) / d` THEN
      ASM_SMT_TAC[REAL_LE_RDIV_EQ];
      ASM_SMT_TAC[REAL_LE_MUL];
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC]]);;

let beal_segre_mesh_grid_paid = new_definition
 `beal_segre_mesh_grid_paid (D:beal_band) (d:real) (j:real) <=>
    beal_band_lo D / &2 <= j - &3 * d /\ j + &3 * d <= beal_band_hi D / &2`;;

let BEAL_SEGRE_MESH_GRID_POSITIVE = prove
 (`!g D d t C net j.
        beal_segre_mesh_grid g D d t C net /\ j IN net ==> &0 < j`,
  ASM_SMT_TAC[beal_segre_mesh_grid; IN_REAL_INTERVAL; BEAL_BAND_POS]);;

let beal_segre_mesh_grid_bonus = new_definition
 `beal_segre_mesh_grid_bonus (D:beal_band) (d:real) (t:real) (j:real) =
    if beal_segre_mesh_grid_paid D d j then t * (j - &3 * d) else &0`;;

let BEAL_SEGRE_MESH_GRID_BONUS_LE = prove
 (`!g D d t C net j.
        beal_segre_mesh_grid g D d t C net /\ j IN net
        ==> beal_segre_mesh_grid_bonus D d t j <= t * beal_band_hi D`,
  ASM_SMT_TAC[beal_segre_mesh_grid; beal_segre_mesh_grid_bonus;
    beal_segre_mesh_grid_paid; REAL_LE_LMUL;
    BEAL_BAND_HI_POS; REAL_LE_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The mesh of a grid.                                                       *)
(* ------------------------------------------------------------------------- *)

(* The mesh of a grid: the lines are the net points, coded by ixreal *)
let beal_segre_mesh_grid_mesh = new_definition
 `beal_segre_mesh_grid_mesh (D:beal_band) (d:real) (t:real) (C:real)
                            (net:real->bool) =
    beal_segre_mesh_mk (IMAGE ixreal net)
      (\j. (&2 * C) * (@r. j = ixreal r))
      (\j. C * (@r. j = ixreal r) pow 2)
      (\j. beal_segre_mesh_grid_bonus D d t (@r. j = ixreal r))`;;

(* The data of the mesh of a grid (the proof holds the conditions of         *)
(* BEAL_SEGRE_MESH_MK)                                                       *)
let BEAL_SEGRE_MESH_GRID_MESH = prove
 (`!g D d t C net.
        beal_segre_mesh_grid g D d t C net
        ==> beal_segre_mesh_j (beal_segre_mesh_grid_mesh D d t C net) =
            IMAGE ixreal net /\
            (!j. j IN net
                 ==> beal_segre_mesh_h (beal_segre_mesh_grid_mesh D d t C net)
                                       (ixreal j) = (&2 * C) * j /\
                     beal_segre_mesh_s (beal_segre_mesh_grid_mesh D d t C net)
                                       (ixreal j) = C * j pow 2 /\
                     beal_segre_mesh_e (beal_segre_mesh_grid_mesh D d t C net)
                                       (ixreal j) =
                     beal_segre_mesh_grid_bonus D d t j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!a. (@r. ixreal a = ixreal r) = a` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXNUM_INJ];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j IN net ==> &0 < j` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_SEGRE_MESH_GRID_POSITIVE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN net
        ==> beal_segre_mesh_grid_bonus D d t j <= t * beal_band_hi D`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_SEGRE_MESH_GRID_BONUS_LE]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [beal_segre_mesh_grid]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [beal_segre_mesh_small]) THEN
  MP_TAC(SPEC `D:beal_band` BEAL_BAND_POS) THEN
  MP_TAC(SPEC `D:beal_band` BEAL_BAND_LT) THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`IMAGE ixreal net`;
    `\j. (&2 * C) * (@r. j = ixreal r)`;
    `\j. C * (@r. j = ixreal r) pow 2`;
    `\j. beal_segre_mesh_grid_bonus D d t (@r. j = ixreal r)`]
   BEAL_SEGRE_MESH_MK) THEN
  ASM_SIMP_TAC[GSYM beal_segre_mesh_grid_mesh; FINITE_IMAGE; IMAGE_EQ_EMPTY;
    IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MATCH_MP_TAC o REWRITE_RULE[IMP_IMP; GSYM CONJ_ASSOC]) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `beal_band_lo D / &2`) THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SET_TAC[]];
    ASM_SMT_TAC[REAL_EQ_MUL_LCANCEL];
    ASM_SMT_TAC[REAL_LT_MUL];
    ASM_SMT_TAC[REAL_LT_MUL; REAL_POW_LT];
    ASM_SMT_TAC[beal_segre_mesh_grid_bonus; beal_segre_mesh_grid_paid;
      REAL_LE_MUL];
    ASM_SMT_TAC[REAL_LE_TRANS; REAL_LE_LMUL; REAL_POW_LE2;
      IN_REAL_INTERVAL]]);;

let BEAL_SEGRE_MESH_GRID_CHALLENGE = prove
 (`!g D d t C net j k r.
        beal_segre_mesh_grid g D d t C net /\ j IN net /\ k IN net /\
        &0 <= r
        ==> C * ((r - j) pow 2 - (r - k) pow 2) <=
            beal_segre_mesh_gap (beal_segre_mesh_grid_mesh D d t C net)
                                (ixreal j) r`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SEGRE_MESH_GRID_MESH) THEN
  MP_TAC(SPECL
   [`beal_segre_mesh_grid_mesh D d t C net`; `ixreal k`; `r:real`]
   BEAL_SEGRE_MESH_GAP_NONNEG) THEN
  ASM_SIMP_TAC[FUN_IN_IMAGE; beal_segre_mesh_gap] THEN REAL_ARITH_TAC);;

let BEAL_SEGRE_MESH_GRID_CLOSER = prove
 (`!g D d t C net j r.
        beal_segre_mesh_grid g D d t C net /\ j IN net /\
        beal_segre_mesh_grid_paid D d j /\ &3 * d <= abs(r - j)
        ==> ?k. k IN net /\ abs(r - k) + d <= abs(r - j)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_segre_mesh_grid; beal_segre_mesh_small;
              beal_segre_mesh_grid_paid; IN_REAL_INTERVAL] THEN
  ASM_SMT_TAC[]);;

let BEAL_SEGRE_MESH_GRID_CLOSE = prove
 (`!g D d t C net j r.
        beal_segre_mesh_grid g D d t C net /\ j IN net /\ &0 <= r /\
        beal_segre_mesh_grid_paid D d j /\
        beal_segre_mesh_gap (beal_segre_mesh_grid_mesh D d t C net)
                            (ixreal j) r <
        beal_segre_mesh_grid_bonus D d t j
        ==> abs(r - j) < &3 * d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SEGRE_MESH_GRID_CLOSER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL BEAL_SEGRE_MESH_GRID_CHALLENGE) THEN
  MP_TAC(SPEC_ALL BEAL_SEGRE_MESH_GRID_BONUS_LE) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [beal_segre_mesh_grid]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [beal_segre_mesh_small]) THEN
  SUBGOAL_THEN `d pow 2 <= (r - j) pow 2 - (r - k) pow 2` ASSUME_TAC THENL
   [MP_TAC(SPECL [`2`; `abs(r - k) + d`; `abs(r - j)`] REAL_POW_LE2) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW2_ABS; REAL_ARITH
     `(a + d) pow 2 = a pow 2 + &2 * a * d + d pow 2`] THEN
    MP_TAC(SPECL [`abs(r - k)`; `d:real`] REAL_LE_MUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`C:real`; `d pow 2`; `(r - j) pow 2 - (r - k) pow 2`]
    REAL_LE_LMUL) THEN
  ANTS_TAC THEN ASM_REAL_ARITH_TAC);;

let BEAL_SEGRE_MESH_GRID_FITS = prove
 (`!g D d t C net.
        beal_segre_mesh_grid g D d t C net
        ==> beal_segre_mesh_fits (beal_segre_mesh_grid_mesh D d t C net)
                                 g D t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SEGRE_MESH_GRID_MESH) THEN
  ASM_REWRITE_TAC[beal_segre_mesh_fits] THEN
  MAP_EVERY X_GEN_TAC
   [`x:real`; `y:real`; `z:real`; `r1:real`; `r2:real`; `r:real`; `i:idx`] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `j:real`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `beal_segre_mesh_e (beal_segre_mesh_grid_mesh D d t C net) (ixreal j) =
    beal_segre_mesh_grid_bonus D d t j`
  SUBST_ALL_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`beal_segre_mesh_grid_mesh D d t C net`; `ixreal j`; `r1:real`]
   BEAL_SEGRE_MESH_GAP_NONNEG) THEN
  MP_TAC(SPECL
   [`beal_segre_mesh_grid_mesh D d t C net`; `ixreal j`; `r2:real`]
   BEAL_SEGRE_MESH_GAP_NONNEG) THEN
  ASM_SIMP_TAC[FUN_IN_IMAGE] THEN REPEAT DISCH_TAC THEN
  ASM_CASES_TAC `beal_segre_mesh_grid_paid D d j` THENL
   [ALL_TAC;
    ASM_SMT_TAC[beal_segre_mesh_grid_bonus]] THEN
  MP_TAC(SPECL
   [`g:beal_angle`; `D:beal_band`; `d:real`; `t:real`; `C:real`;
    `net:real->bool`; `j:real`; `r1:real`] BEAL_SEGRE_MESH_GRID_CLOSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL
   [`g:beal_angle`; `D:beal_band`; `d:real`; `t:real`; `C:real`;
    `net:real->bool`; `j:real`; `r2:real`] BEAL_SEGRE_MESH_GRID_CLOSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [beal_segre_mesh_grid]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [beal_segre_mesh_grid_paid]) THEN
  SUBGOAL_THEN `r IN beal_band_set D` ASSUME_TAC THENL
   [REWRITE_TAC[BEAL_BAND_MEM_IFF] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_SEGRE_MESH_ANGLE_OK THEN
    MAP_EVERY EXISTS_TAC
     [`D:beal_band`; `d:real`; `x:real`; `y:real`; `r1:real`; `r2:real`;
      `r:real`] THEN
    ASM_SMT_TAC[];
    ASM_REWRITE_TAC[beal_segre_mesh_grid_bonus] THEN
    MP_TAC(SPECL [`t:real`; `&2 * (j - &3 * d)`; `r:real`] REAL_LE_LMUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]);;

let BEAL_SEGRE_MESH_GRID_ACTIVE = prove
 (`!g D d t C net r.
        beal_segre_mesh_grid g D d t C net /\
        r IN real_interval[beal_band_lo D / &2,beal_band_hi D / &2]
        ==> ?j. j IN net /\
                beal_segre_mesh_g (beal_segre_mesh_grid_mesh D d t C net) r =
                beal_segre_mesh_h (beal_segre_mesh_grid_mesh D d t C net)
                                  (ixreal j) -
                beal_segre_mesh_s (beal_segre_mesh_grid_mesh D d t C net)
                                  (ixreal j) / r /\
                abs(r - j) <= d`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SEGRE_MESH_GRID_MESH) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [beal_segre_mesh_grid]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [beal_segre_mesh_small]) THEN
  ABBREV_TAC `M = beal_segre_mesh_grid_mesh D d t C net` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `d < r /\ &0 < r` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_REAL_INTERVAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_segre_mesh_j M`; `beal_segre_mesh_h M`; `beal_segre_mesh_s M`;
    `r:real`] BEAL_SEGRE_ROOF_CHOICE) THEN
  REWRITE_TAC[BEAL_SEGRE_MESH_FIN; BEAL_SEGRE_MESH_NE;
              GSYM beal_segre_mesh_g] THEN
  STRIP_TAC THENL
   [MP_TAC(ISPECL
     [`beal_segre_mesh_j M`; `beal_segre_mesh_h M`; `beal_segre_mesh_s M`;
      `ixreal k`; `r:real`] BEAL_SEGRE_LINE_LE_ROOF) THEN
    ASM_SIMP_TAC[BEAL_SEGRE_MESH_FIN; GSYM beal_segre_mesh_g;
                 FUN_IN_IMAGE] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(&2 * C) * k * r - C * k pow 2 <= &0` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(&2 * C) * k * r - C * k pow 2 =
        r * ((&2 * C) * k - C * k pow 2 / r)`
      SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= r * (--x) ==> r * x <= &0`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (C * k) * (&2 * r - k)` ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_LT_MUL];
      ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `j IN beal_segre_mesh_j M` THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  EXISTS_TAC `a:real` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `beal_segre_mesh_gap M (ixreal a) r = &0` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[beal_segre_mesh_gap] THEN
    UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`g:beal_angle`; `D:beal_band`; `d:real`; `t:real`; `C:real`;
    `net:real->bool`; `a:real`; `k:real`; `r:real`]
   BEAL_SEGRE_MESH_GRID_CHALLENGE) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `abs(r - k)` THEN
  ASM_SMT_TAC[REAL_LE_SQUARE_ABS; REAL_LT_MUL]);;

let BEAL_SEGRE_MESH_GRID_GAIN = prove
 (`!g D d t C net.
        beal_segre_mesh_grid g D d t C net
        ==> log((beal_band_hi D / &2 - &4 * d) /
                (beal_band_lo D / &2 + &4 * d)) *
            (t * (&1 - &8 * d / beal_band_lo D)) <=
            beal_segre_mesh_gain (beal_segre_mesh_grid_mesh D d t C net)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SEGRE_MESH_GRID_MESH) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [beal_segre_mesh_grid]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [beal_segre_mesh_small]) THEN
  MP_TAC(SPEC `D:beal_band` BEAL_BAND_POS) THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`beal_band_lo D / &2 + &4 * d`; `beal_band_hi D / &2 - &4 * d`]
   BEAL_BAND_MK) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL
   [`beal_segre_mesh_grid_mesh D d t C net`;
    `beal_band_mk (beal_band_lo D / &2 + &4 * d)
                  (beal_band_hi D / &2 - &4 * d)`;
    `t * (&1 - &8 * d / beal_band_lo D)`] BEAL_SEGRE_MESH_GAIN_GE) THEN
  ASM_REWRITE_TAC[beal_band_len; BEAL_BAND_MEM_IFF] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `r:real` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SEGRE_MESH_GRID_ACTIVE) THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ixreal j` THEN ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
  SUBGOAL_THEN `beal_segre_mesh_grid_paid D d j` ASSUME_TAC THENL
   [REWRITE_TAC[beal_segre_mesh_grid_paid] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_segre_mesh_grid_bonus; GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&4 * d <= &8 * (d / beal_band_lo D) * r` MP_TAC THENL
   [ASM_SIMP_TAC[real_div] THEN
    MP_TAC(SPECL [`d:real`; `&1 / &2`; `r / beal_band_lo D`]
      REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_IMP_LE] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The result.                                                               *)
(* ------------------------------------------------------------------------- *)

(* Mesh gains can approach logarithmic band length times target height *)
let BEAL_SEGRE_MESH_EXISTS_GAIN_GT = prove
 (`!g D t b.
        &0 <= t /\ b < beal_band_len D * t
        ==> ?M. beal_segre_mesh_fits M g D t /\ b < beal_segre_mesh_gain M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `D:beal_band` BEAL_BAND_POS) THEN
  MP_TAC(SPEC `D:beal_band` BEAL_BAND_LT) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(\d. log((beal_band_hi D / &2 - &4 * d) /
             (beal_band_lo D / &2 + &4 * d)) *
         (t * (&1 - &8 * d / beal_band_lo D)))
    real_continuous atreal (&0)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[o_DEF] REAL_CONTINUOUS_ATREAL_COMPOSE) THEN
     CONJ_TAC THENL
       [MATCH_MP_TAC REAL_CONTINUOUS_DIV_ATREAL THEN REPEAT CONJ_TAC THENL
         [ASM_SIMP_TAC[REAL_CONTINUOUS_SUB; REAL_CONTINUOUS_CONST;
            REAL_CONTINUOUS_LMUL; REAL_CONTINUOUS_AT_ID];
          ASM_SIMP_TAC[REAL_CONTINUOUS_ADD; REAL_CONTINUOUS_CONST;
            REAL_CONTINUOUS_LMUL; REAL_CONTINUOUS_AT_ID];
          ASM_REAL_ARITH_TAC];
        ASM_SMT_TAC[REAL_CONTINUOUS_AT_LOG; REAL_LT_DIV]];
      MATCH_MP_TAC REAL_CONTINUOUS_LMUL THEN
      ASM_SIMP_TAC[REAL_CONTINUOUS_SUB; REAL_CONTINUOUS_CONST;
        REAL_CONTINUOUS_LMUL; real_div; REAL_CONTINUOUS_RMUL;
        REAL_CONTINUOUS_AT_ID]];
    ALL_TAC] THEN
  REWRITE_TAC[real_continuous_atreal] THEN
  DISCH_THEN(MP_TAC o SPEC `beal_band_len D * t - b`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `log((beal_band_hi D / &2 - &4 * &0) / (beal_band_lo D / &2 + &4 * &0)) *
    (t * (&1 - &8 * &0 / beal_band_lo D)) = beal_band_len D * t`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_band_len] THEN
    SUBGOAL_THEN
     `(beal_band_hi D / &2 - &4 * &0) / (beal_band_lo D / &2 + &4 * &0) =
      beal_band_hi D / beal_band_lo D`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < beal_band_lo D` THEN CONV_TAC REAL_FIELD;
      REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_MUL_RZERO] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cont"))) THEN
  MP_TAC(SPEC_ALL BEAL_SEGRE_MESH_EVENTUALLY_SMALL) THEN
  REWRITE_TAC[BEAL_PROF_EVENTUALLY_NHDS_GT] THEN
  DISCH_THEN(X_CHOOSE_THEN `l2:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `d = min l1 l2 / &2` THEN
  SUBGOAL_THEN `&0 < d /\ d < l1 /\ d < l2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_SEGRE_MESH_EXISTS_GRID; BEAL_SEGRE_MESH_GRID_FITS;
    BEAL_SEGRE_MESH_GRID_GAIN]);;

type_invention_error := false;;
