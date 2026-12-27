(* ========================================================================= *)
(* Geometry of the regular bins of the pulse fan: count and width bounds,    *)
(* the open sector of a regular bin as an open slope interval in the right   *)
(* half plane, coverage of bounded slopes by regular bins, and the           *)
(* acceptance of negative and positive input bins.                           *)
(*                                                                           *)
(* Encoding (RH/rh_resonance_geometry_bins.ml): pulse parameters             *)
(* p:num#real with rh_resonance_params q p; the number of regular bins, the  *)
(* mesh and the cuts of the pulse fan are rh_resonance_params_count p,       *)
(* rh_resonance_params_mesh p, rh_resonance_params_fan_cut p; the bins are   *)
(* the set rh_resonance_params_bin p of rh_fan_bin; a bin i is regular if    *)
(* rh_resonance_params_bin_reg i, its closed slope interval is _bin_i p i    *)
(* with the ends _bin_lo p i and _bin_hi p i, its open sector is             *)
(* _bin_sector p i, and it is accepted as a negative or a positive input     *)
(* bin if _bin_accept_x p i or _bin_accept_y p i; the cover of the pulse     *)
(* fan is rh_fan_cover of RH/rh_reflection_fan_basic.ml. The number of       *)
(* bins is CARD (rh_resonance_params_bin p); the last cut has the index      *)
(* rh_resonance_params_count p; the slope of a point is rh_resonance_slope;  *)
(* the open and the closed intervals are real_interval(a,b) and              *)
(* real_interval[a,b].                                                       *)
(* The theorems assume rh_resonance_params q p where it is needed and, for   *)
(* bins, i IN rh_resonance_params_bin p. The auxiliary lemmas                *)
(* RH_RESONANCE_BIN_GEOMETRY_... are internal.                               *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 24 of the 27 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_resonance_geometry_bins.ml";;
needs "RH/rh_resonance_geometry_tactic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Counts, mesh and cuts.                                                    *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_BIN_GEOMETRY_FLOOR_LEMMA = prove
 (`!x. &0 <= x ==> ?n. &n <= x /\ x < &n + &1`,
  ASM_SMT_TAC[FLOOR_POS; FLOOR]);;
let RH_RESONANCE_BIN_GEOMETRY_PARAMS_LEMMA = prove
 (`!q p. rh_resonance_params q p
         ==> &0 < rh_resonance_params_u p /\ &0 < rh_resonance_params_wf p /\
             &0 < rh_resonance_params_g p /\
             rh_resonance_params_wf p < rh_resonance_params_g p /\
             0 < rh_resonance_params_count p /\
             &0 < rh_resonance_params_mesh p /\
             rh_resonance_params_mesh p <= rh_resonance_params_wf p /\
             rh_resonance_params_mesh p * &(rh_resonance_params_count p) =
             &2 * rh_resonance_params_u p /\
             &(rh_resonance_params_count p) + &3 <=
             rh_resonance_params_b p pow 381`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS) THEN
  SUBGOAL_THEN `&10000 <= rh_resonance_params_b p` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `b = rh_resonance_params_b p` THEN
  SUBGOAL_THEN `&1 < b /\ &0 < b` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < rh_resonance_params_u p /\ &0 < rh_resonance_params_wf p /\
                &0 < rh_resonance_params_g p`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_RESONANCE_PARAMS_U_POS; RH_RESONANCE_PARAMS_WF_POS;
                  RH_RESONANCE_PARAMS_G_POS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `rh_resonance_params_wf p < rh_resonance_params_g p`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rh_resonance_params_wf; rh_resonance_params_g] THEN
    MATCH_MP_TAC REAL_LT_INV2 THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
    MATCH_MP_TAC REAL_POW_MONO_LT THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&2 * rh_resonance_params_u p / rh_resonance_params_wf p =
                &2 * b pow 380` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_resonance_params_u; rh_resonance_params_wf; real_div;
     REAL_INV_INV];
    ALL_TAC] THEN
  ABBREV_TAC `c = rh_resonance_params_count p` THEN
  SUBGOAL_THEN `!n. c <= n <=> &2 * b pow 380 <= &n` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_PARAMS_COUNT_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= b pow 380` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `0 < c` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&2 * b pow 380 <= &c` ASSUME_TAC THENL
   [ASM_MESON_TAC[LE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `&c <= &2 * b pow 380 + &1` ASSUME_TAC THENL
   [MP_TAC(SPEC `&2 * b pow 380` RH_RESONANCE_BIN_GEOMETRY_FLOOR_LEMMA) THEN
    ASM_SMT_TAC[REAL_OF_NUM_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &c` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_resonance_params_mesh p * &c = &2 * rh_resonance_params_u p`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rh_resonance_params_mesh] THEN
    UNDISCH_TAC `&0 < &c` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL_EQ];
    SUBGOAL_THEN `rh_resonance_params_mesh p * &c <=
                  rh_resonance_params_wf p * &c` MP_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[REAL_LE_RMUL_EQ]] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `rh_resonance_params_u p = b pow 380 * rh_resonance_params_wf p`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&2 * rh_resonance_params_u p / rh_resonance_params_wf p =
                   &2 * b pow 380` THEN
      UNDISCH_TAC `&0 < rh_resonance_params_wf p` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `(&2 * b pow 380) * rh_resonance_params_wf p <=
                  &c * rh_resonance_params_wf p` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      REAL_ARITH_TAC];
    SUBGOAL_THEN `&10000 * b pow 380 <= b * b pow 380` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
      ASM_REAL_ARITH_TAC]]);;

let RH_RESONANCE_BIN_GEOMETRY_REG_LEMMA = prove
 (`!p i. i IN rh_resonance_params_bin p /\ rh_resonance_params_bin_reg i
         ==> ?j. j < rh_resonance_params_count p /\ i = rh_fan_bin_mid j`,
  REWRITE_TAC[rh_resonance_params_bin; rh_resonance_params_bin_reg;
              rh_fan_bins; IN_UNION; IN_INSERT; NOT_IN_EMPTY; IN_IMAGE;
              IN_ELIM_THM] THEN
  MESON_TAC[distinctness "rh_fan_bin"; injectivity "rh_fan_bin"]);;

let RH_RESONANCE_BIN_GEOMETRY_REG_FACTS = prove
 (`!q p i.
        rh_resonance_params q p /\ i IN rh_resonance_params_bin p /\
        rh_resonance_params_bin_reg i
        ==> ?j. j < rh_resonance_params_count p /\ i = rh_fan_bin_mid j /\
                rh_resonance_params_bin_lo p i =
                --(rh_resonance_params_u p) + rh_resonance_params_mesh p * &j /\
                rh_resonance_params_bin_hi p i =
                rh_resonance_params_bin_lo p i + rh_resonance_params_mesh p /\
                --(rh_resonance_params_u p) <= rh_resonance_params_bin_lo p i /\
                rh_resonance_params_bin_hi p i <= rh_resonance_params_u p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP RH_RESONANCE_BIN_GEOMETRY_PARAMS_LEMMA) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_BIN_GEOMETRY_REG_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[rh_resonance_params_bin_lo;
    rh_resonance_params_bin_hi; rh_resonance_params_fan_cut;
    GSYM REAL_OF_NUM_ADD] THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_resonance_params_mesh p * (&j + &1) <=
                rh_resonance_params_mesh p * &(rh_resonance_params_count p)`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL];
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let RH_RESONANCE_BIN_GEOMETRY_SLOPE_LEMMA = prove
 (`!(P:real^2) a.
        &0 < P$1
        ==> (a * P$1 < P$2 <=> a < rh_resonance_slope P) /\
            (P$2 < a * P$1 <=> rh_resonance_slope P < a) /\
            (a * P$1 <= P$2 <=> a <= rh_resonance_slope P) /\
            (P$2 <= a * P$1 <=> rh_resonance_slope P <= a)`,
  SIMP_TAC[rh_resonance_slope; REAL_LT_RDIV_EQ; REAL_LT_LDIV_EQ;
           REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ]);;

let RH_RESONANCE_BIN_GEOMETRY_DOT = prove
 (`!P:real^2. rh_resonance_params_fan_x dot P = P$1 /\
              rh_resonance_params_fan_y dot P = P$2`,
  ASM_SMT_TAC[rh_resonance_params_fan_x; rh_resonance_params_fan_y; DOT_2;
    VECTOR_2]);;

let RH_RESONANCE_PARAMS_MESH_LE = prove
 (`!q p. rh_resonance_params q p
         ==> rh_resonance_params_mesh p <= rh_resonance_params_wf p`,
  MESON_TAC[RH_RESONANCE_BIN_GEOMETRY_PARAMS_LEMMA]);;

let RH_RESONANCE_PARAMS_CARD_BIN = prove
 (`!p. FINITE (rh_resonance_params_bin p) /\
       CARD (rh_resonance_params_bin p) = rh_resonance_params_count p + 3`,
  REWRITE_TAC[rh_resonance_params_bin; RH_FAN_BIN_CARD]);;

let RH_RESONANCE_PARAMS_CARD_BIN_LE = prove
 (`!q p. rh_resonance_params q p
         ==> &(CARD (rh_resonance_params_bin p)) <=
             rh_resonance_params_b p pow 381`,
  SMT_TAC[RH_RESONANCE_PARAMS_CARD_BIN; RH_RESONANCE_BIN_GEOMETRY_PARAMS_LEMMA]);;

let RH_RESONANCE_PARAMS_CUT_ZERO = prove
 (`!p. rh_resonance_params_fan_cut p 0 = --(rh_resonance_params_u p)`,
  REWRITE_TAC[rh_resonance_params_fan_cut; REAL_MUL_RZERO; REAL_ADD_RID]);;

let RH_RESONANCE_PARAMS_CUT_LAST = prove
 (`!q p. rh_resonance_params q p
         ==> rh_resonance_params_fan_cut p (rh_resonance_params_count p) =
             rh_resonance_params_u p`,
  SMT_TAC[RH_RESONANCE_BIN_GEOMETRY_PARAMS_LEMMA; rh_resonance_params_fan_cut]);;

(* ------------------------------------------------------------------------- *)
(* Regular bins.                                                             *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_PARAMS_BIN_REG_LENGTH = prove
 (`!q p i.
        rh_resonance_params q p /\ i IN rh_resonance_params_bin p /\
        rh_resonance_params_bin_reg i
        ==> rh_resonance_params_bin_hi p i - rh_resonance_params_bin_lo p i =
            rh_resonance_params_mesh p`,
  ASM_SMT_TAC[RH_RESONANCE_BIN_GEOMETRY_REG_FACTS]);;

let RH_RESONANCE_PARAMS_BIN_REG_LO_LT_HI = prove
 (`!q p i.
        rh_resonance_params q p /\ i IN rh_resonance_params_bin p /\
        rh_resonance_params_bin_reg i
        ==> rh_resonance_params_bin_lo p i < rh_resonance_params_bin_hi p i`,
  ASM_SMT_TAC[RH_RESONANCE_BIN_GEOMETRY_REG_FACTS;
    RH_RESONANCE_BIN_GEOMETRY_PARAMS_LEMMA]);;

let RH_RESONANCE_PARAMS_BIN_REG_NEG_U_LE_LO = prove
 (`!q p i.
        rh_resonance_params q p /\ i IN rh_resonance_params_bin p /\
        rh_resonance_params_bin_reg i
        ==> --(rh_resonance_params_u p) <= rh_resonance_params_bin_lo p i`,
  ASM_SMT_TAC[RH_RESONANCE_BIN_GEOMETRY_REG_FACTS]);;

let RH_RESONANCE_PARAMS_BIN_REG_HI_LE_U = prove
 (`!q p i.
        rh_resonance_params q p /\ i IN rh_resonance_params_bin p /\
        rh_resonance_params_bin_reg i
        ==> rh_resonance_params_bin_hi p i <= rh_resonance_params_u p`,
  ASM_SMT_TAC[RH_RESONANCE_BIN_GEOMETRY_REG_FACTS]);;

let RH_RESONANCE_PARAMS_BIN_REG_ABS_LE = prove
 (`!q p i t.
        rh_resonance_params q p /\ i IN rh_resonance_params_bin p /\
        rh_resonance_params_bin_reg i /\ t IN rh_resonance_params_bin_i p i
        ==> abs t <= rh_resonance_params_u p`,
  ASM_SMT_TAC[RH_RESONANCE_BIN_GEOMETRY_REG_FACTS; rh_resonance_params_bin_i;
    IN_REAL_INTERVAL]);;

let RH_RESONANCE_PARAMS_BIN_REG_DIST_LE = prove
 (`!q p i t u.
        rh_resonance_params q p /\ i IN rh_resonance_params_bin p /\
        rh_resonance_params_bin_reg i /\
        t IN rh_resonance_params_bin_i p i /\
        u IN rh_resonance_params_bin_i p i
        ==> abs(t - u) <= rh_resonance_params_wf p`,
  ASM_SMT_TAC[RH_RESONANCE_BIN_GEOMETRY_REG_FACTS;
    RH_RESONANCE_BIN_GEOMETRY_PARAMS_LEMMA; rh_resonance_params_bin_i;
    IN_REAL_INTERVAL]);;

let RH_RESONANCE_PARAMS_BIN_REG_SECTOR_IFF = prove
 (`!q p i (P:real^2).
        rh_resonance_params q p /\ i IN rh_resonance_params_bin p /\
        rh_resonance_params_bin_reg i
        ==> (P IN rh_resonance_params_bin_sector p i <=>
             &0 < P$1 /\
             rh_resonance_slope P IN
             real_interval(rh_resonance_params_bin_lo p i,
                           rh_resonance_params_bin_hi p i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_BIN_GEOMETRY_REG_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  REWRITE_TAC[rh_resonance_params_bin_sector; rh_fan_inside;
              rh_resonance_params_bin_lo; rh_resonance_params_bin_hi;
              IN_ELIM_THM; IN_REAL_INTERVAL; RH_RESONANCE_BIN_GEOMETRY_DOT] THEN
  ASM_CASES_TAC `&0 < (P:real^2)$1` THEN
  ASM_SIMP_TAC[RH_RESONANCE_BIN_GEOMETRY_SLOPE_LEMMA]);;

let RH_RESONANCE_PARAMS_BIN_REG_SECTOR = prove
 (`!q p i (P:real^2).
        rh_resonance_params q p /\ i IN rh_resonance_params_bin p /\
        rh_resonance_params_bin_reg i /\
        P IN rh_resonance_params_bin_sector p i
        ==> &0 < P$1 /\ rh_resonance_slope P IN rh_resonance_params_bin_i p i`,
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_BIN_REG_SECTOR_IFF; rh_resonance_params_bin_i;
    IN_REAL_INTERVAL]);;

let RH_RESONANCE_PARAMS_BIN_REG_COVER = prove
 (`!q p i (P:real^2).
        rh_resonance_params q p /\ i IN rh_resonance_params_bin p /\
        rh_resonance_params_bin_reg i /\
        &0 < P$1 /\ rh_resonance_slope P IN rh_resonance_params_bin_i p i
        ==> P IN rh_fan_cover (rh_resonance_params_count p)
                   rh_resonance_params_fan_x rh_resonance_params_fan_y
                   (rh_resonance_params_fan_cut p) i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_BIN_GEOMETRY_REG_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  UNDISCH_TAC `rh_resonance_slope (P:real^2) IN
               rh_resonance_params_bin_i p (rh_fan_bin_mid j)` THEN
  ASM_SIMP_TAC[rh_fan_cover; rh_resonance_params_bin_i; rh_resonance_params_bin_lo;
    rh_resonance_params_bin_hi; IN_ELIM_THM; IN_REAL_INTERVAL;
    RH_RESONANCE_BIN_GEOMETRY_DOT; RH_RESONANCE_BIN_GEOMETRY_SLOPE_LEMMA;
    REAL_LT_IMP_LE]);;

let RH_RESONANCE_PARAMS_BIN_REG_OF_MEM = prove
 (`!q p i (P:real^2).
        rh_resonance_params q p /\ i IN rh_resonance_params_bin p /\
        P IN rh_resonance_params_bin_sector p i /\ &0 < P$1 /\
        abs(rh_resonance_slope P) <= rh_resonance_params_u p
        ==> rh_resonance_params_bin_reg i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_CUT_LAST) THEN
  UNDISCH_TAC `(P:real^2) IN rh_resonance_params_bin_sector p i` THEN
  STRUCT_CASES_TAC(SPEC `i:rh_fan_bin` (cases "rh_fan_bin")) THEN
  ASM_SIMP_TAC[rh_resonance_params_bin_reg; rh_resonance_params_bin_sector;
                  rh_fan_inside; IN_ELIM_THM; RH_RESONANCE_BIN_GEOMETRY_DOT;
                  distinctness "rh_fan_bin"; injectivity "rh_fan_bin";
                  RH_RESONANCE_PARAMS_CUT_ZERO;
                    RH_RESONANCE_BIN_GEOMETRY_SLOPE_LEMMA] THEN
  FIRST [MESON_TAC[]; ASM_REAL_ARITH_TAC]);;

let RH_RESONANCE_PARAMS_BIN_ACCEPT_X = prove
 (`!q p i t.
        rh_resonance_params q p /\ i IN rh_resonance_params_bin p /\
        rh_resonance_params_bin_reg i /\
        t IN rh_resonance_params_bin_i p i /\
        t <= --(&2 * rh_resonance_params_g p)
        ==> rh_resonance_params_bin_accept_x p i`,
  ASM_SMT_TAC[RH_RESONANCE_BIN_GEOMETRY_REG_FACTS;
    RH_RESONANCE_BIN_GEOMETRY_PARAMS_LEMMA; rh_resonance_params_bin_accept_x;
    rh_resonance_params_bin_i; IN_REAL_INTERVAL]);;

let RH_RESONANCE_PARAMS_BIN_ACCEPT_Y = prove
 (`!q p i t.
        rh_resonance_params q p /\ i IN rh_resonance_params_bin p /\
        rh_resonance_params_bin_reg i /\
        t IN rh_resonance_params_bin_i p i /\
        &2 * rh_resonance_params_g p <= t
        ==> rh_resonance_params_bin_accept_y p i`,
  ASM_SMT_TAC[RH_RESONANCE_BIN_GEOMETRY_REG_FACTS;
    RH_RESONANCE_BIN_GEOMETRY_PARAMS_LEMMA; rh_resonance_params_bin_accept_y;
    rh_resonance_params_bin_i; IN_REAL_INTERVAL]);;

let RH_RESONANCE_PARAMS_EXISTS_REG_BIN = prove
 (`!q p t.
        rh_resonance_params q p /\ abs t <= rh_resonance_params_u p
        ==> ?i. i IN rh_resonance_params_bin p /\
                rh_resonance_params_bin_reg i /\
                t IN rh_resonance_params_bin_i p i`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP RH_RESONANCE_BIN_GEOMETRY_PARAMS_LEMMA) THEN
  SUBGOAL_THEN
   `?j. j < rh_resonance_params_count p /\
        rh_resonance_params_fan_cut p j <= t /\
        t <= rh_resonance_params_fan_cut p (j + 1)`
  STRIP_ASSUME_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[rh_resonance_params_bin; rh_resonance_params_bin_reg;
      rh_resonance_params_bin_i; rh_resonance_params_bin_lo;
      rh_resonance_params_bin_hi; IN_REAL_INTERVAL; rh_fan_bins; IN_IMAGE]] THEN
  REWRITE_TAC[rh_resonance_params_fan_cut; GSYM REAL_OF_NUM_ADD] THEN
  ABBREV_TAC `m = rh_resonance_params_mesh p` THEN
  ABBREV_TAC `c = rh_resonance_params_count p` THEN
  ABBREV_TAC `U = rh_resonance_params_u p` THEN
  MP_TAC(SPEC `(t + U) / m` RH_RESONANCE_BIN_GEOMETRY_FLOOR_LEMMA) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `(n:num) < c` THENL
   [EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `(c:num) - 1` THEN
  SUBGOAL_THEN `&(c - 1) = &c - &1` SUBST1_TAC THENL
   [MATCH_MP_TAC(GSYM REAL_OF_NUM_SUB) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `m * &c <= m * &n` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;
