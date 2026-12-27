(* ========================================================================= *)
(* Sharing geometry with small mass outside the aperture. Two anchors        *)
(* L (2,-1) and L (-3,1) cut out the aperture; their reflections about the   *)
(* axis site, with that site, give the three shares; for L large the frame   *)
(* is good (rh_read_frame_good) and the profile mass is close to the         *)
(* aperture mass (dominated convergence).                                    *)
(*                                                                           *)
(*   RH_READ_FRAME_EXISTS_GOOD     for every e > 0 a good read frame whose   *)
(*                                 profile mass is at most the aperture mass *)
(*                                 plus e                                    *)
(*                                                                           *)
(* Encoding (RH/rh_comparison_frame.ml): a read frame is a pair r with       *)
(* rh_read_frame r; the profile mass is rh_profile_mass (rh_read_frame_f r). *)
(* The lemmas RH_COMPARISON_FRAME_EXISTENCE_... are internal; the frame is   *)
(* written out in their statements.                                          *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_comparison_frame.ml";;
needs "RH/rh_comparison_aperture_mass.ml";;
needs "RH/rh_activation_transfer_momentum.ml";;
needs "RH/rh_clock_geometry_rigid.ml";;
needs "RH/rh_price_geometry_width.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_COMPARISON_FRAME_EXISTENCE_FRAME = prove
 (`!L r. r = ({L % vector[&2; -- &1]:real^2, L % vector[-- &3; &1]},
           (\i:num. if i = 0 then {rh_axis}
                     else if i = 1 then {&2 % rh_axis - L % vector[&2; -- &1]}
                     else {&2 % rh_axis - L % vector[-- &3; &1]}))
         ==> rh_read_frame r /\
             rh_read_frame_anchors r =
               {L % vector[&2; -- &1]:real^2, L % vector[-- &3; &1]}`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[rh_read_frame; rh_read_frame_anchors; rh_read_frame_shares] THEN
  ASM_SMT_TAC[FINITE_INSERT; FINITE_EMPTY]);;

let RH_COMPARISON_FRAME_EXISTENCE_SPAN_SING = prove
 (`!(v:real^2) x. rh_profile_fun (rh_profile_span {v}) x = max (v dot x) (&0)`,
  ASM_SMT_TAC[rh_profile_span; rh_cell_seg; RH_CELL_PROFILE_APPLY; RH_CELL_SEG;
              RH_CELL_SUPPORT_SEG]);;

let RH_COMPARISON_FRAME_EXISTENCE_PROFILE = prove
 (`!L r x. r = ({L % vector[&2; -- &1]:real^2, L % vector[-- &3; &1]},
           (\i:num. if i = 0 then {rh_axis}
                     else if i = 1 then {&2 % rh_axis - L % vector[&2; -- &1]}
                     else {&2 % rh_axis - L % vector[-- &3; &1]}))
           ==> rh_profile_fun (rh_read_frame_f r) x =
               min (max (x$1) (&0))
                   (min (max (&2 * x$1 - L * (&2 * x$1 - x$2)) (&0))
                        (max (&2 * x$1 - L * (x$2 - &3 * x$1)) (&0)))`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[rh_read_frame_f; rh_profile_mask; rh_read_frame_shares] THEN
  SUBGOAL_THEN `{i:num | i < 3} = {0,1,2}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[RH_PROFILE_FINSET_INF_APPLY; FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY;
    IMAGE_CLAUSES; INF_INSERT_FINITE; ARITH_EQ; RH_COMPARISON_FRAME_EXISTENCE_SPAN_SING; DOT_LSUB;
    DOT_LMUL; RH_AXIS_INNER; DOT_2; VECTOR_2] THEN
  REAL_ARITH_TAC);;

let RH_COMPARISON_FRAME_EXISTENCE_IN_PLUS = prove
 (`!L x:real^2.
        &20 <= L /\ &0 < x$1 /\ L * (&2 * x$1 - x$2) < &2 * x$1 /\
        L * (x$2 - &3 * x$1) < &2 * x$1
        ==> x IN rh_aperture_plus`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[rh_aperture_plus; IN_ELIM_THM] THEN
  SUBGOAL_THEN `&20 * x$1 <= L * (x:real^2)$1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < L` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
  FIRST_ASSUM(fun th -> ONCE_REWRITE_TAC[GSYM(MATCH_MP REAL_LT_LMUL_EQ th)]) THEN
  ASM_REAL_ARITH_TAC);;

let RH_COMPARISON_FRAME_EXISTENCE_IN_APERTURE = prove
 (`!L r x:real^2.
        r = ({L % vector[&2; -- &1]:real^2, L % vector[-- &3; &1]},
           (\i:num. if i = 0 then {rh_axis}
                     else if i = 1 then {&2 % rh_axis - L % vector[&2; -- &1]}
                     else {&2 % rh_axis - L % vector[-- &3; &1]})) /\ &20 <= L /\ x IN rh_aperture
        ==> rh_pl_fun (rh_cell_support (rh_read_frame_cell r)) x <= &0 /\
            rh_profile_fun (rh_read_frame_f r) x = x$1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RH_COMPARISON_FRAME_EXISTENCE_PROFILE th]) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  UNDISCH_TAC `(x:real^2) IN rh_aperture` THEN
  REWRITE_TAC[rh_aperture; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= L * ((x:real^2)$2 - &2 * x$1) /\
                &0 <= L * (&3 * x$1 - (x:real^2)$2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SIMP_TAC[rh_read_frame_cell; rh_read_frame_anchors; RH_CELL_SUPPORT_HULL_LE; FINITE_INSERT;
      FINITE_EMPTY; FORALL_IN_INSERT; NOT_IN_EMPTY; REAL_LE_REFL; DOT_LMUL; DOT_2; VECTOR_2] THEN
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

let RH_COMPARISON_FRAME_EXISTENCE_APERTURE_PROFILE = prove
 (`!L r. r = ({L % vector[&2; -- &1]:real^2, L % vector[-- &3; &1]},
           (\i:num. if i = 0 then {rh_axis}
                     else if i = 1 then {&2 % rh_axis - L % vector[&2; -- &1]}
                     else {&2 % rh_axis - L % vector[-- &3; &1]})) /\ &20 <= L
         ==> rh_aperture_profile (rh_profile_fun (rh_read_frame_f r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rh_aperture_profile] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:real^2` THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RH_COMPARISON_FRAME_EXISTENCE_PROFILE th]) THEN
    REAL_ARITH_TAC;
    ASM_MESON_TAC[RH_COMPARISON_FRAME_EXISTENCE_IN_APERTURE];
    X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RH_COMPARISON_FRAME_EXISTENCE_PROFILE th]) THEN
    MP_TAC(SPEC_ALL RH_COMPARISON_FRAME_EXISTENCE_IN_PLUS) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let RH_COMPARISON_FRAME_EXISTENCE_SPAN_ANCHORS = prove
 (`!r x. FINITE (rh_read_frame_anchors r)
         ==> rh_profile_fun (rh_profile_span (rh_read_frame_anchors r)) x =
             rh_pl_fun (rh_cell_support (rh_read_frame_cell r)) x`,
  SIMP_TAC[rh_profile_span; rh_read_frame_cell; RH_CELL_PROFILE_APPLY;
           RH_CELL_HULL]);;

let RH_COMPARISON_FRAME_EXISTENCE_WIDTH = prove
 (`!L r. r = ({L % vector[&2; -- &1]:real^2, L % vector[-- &3; &1]},
           (\i:num. if i = 0 then {rh_axis}
                     else if i = 1 then {&2 % rh_axis - L % vector[&2; -- &1]}
                     else {&2 % rh_axis - L % vector[-- &3; &1]})) /\ &20 <= L
         ==> rh_cell_width (rh_read_frame_cell r) + rh_aperture_mass / &100 <=
             rh_cell_width (rh_cell_sup (rh_read_frame_cell r)
                                        (rh_cell_seg rh_final_site))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `rh_cell (rh_read_frame_cell r)` ASSUME_TAC THENL
   [REWRITE_TAC[rh_read_frame_cell] THEN MATCH_MP_TAC RH_CELL_HULL THEN
    ASM_MESON_TAC[RH_COMPARISON_FRAME_EXISTENCE_FRAME; rh_read_frame];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `d <= b - a ==> a + d <= b`) THEN
  ASM_SIMP_TAC[RH_CELL_WIDTH_SUP_SEG_SUB] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `x / &100 = (&1 / &100) * x`] THEN
  MATCH_MP_TAC RH_MUL_APERTURE_MASS_LE THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_CONTINUOUS_INTEGRABLE_ANGULAR THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_MAX THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_REAL_CONST; CONTINUOUS_MAP_REAL_SUB; rh_final_site; DOT_LMUL;
      RH_AXIS_INNER; CONTINUOUS_MAP_REAL_LMUL; CONTINUOUS_MAP_EUCLIDEAN_COMPONENT;
      CONTINUOUS_MAP_ID; RH_PL_CONTINUOUS; ETA_AX];
    REAL_ARITH_TAC;
    X_GEN_TAC `P:real^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`L:real`; `r:(real^2->bool)#(num->real^2->bool)`;
                   `P:real^2`] RH_COMPARISON_FRAME_EXISTENCE_IN_APERTURE) THEN
    ASM_SMT_TAC[rh_final_site; DOT_LMUL; RH_AXIS_INNER]]);;

let RH_COMPARISON_FRAME_EXISTENCE_INTEGRAL = prove
 (`!L r. r = ({L % vector[&2; -- &1]:real^2, L % vector[-- &3; &1]},
           (\i:num. if i = 0 then {rh_axis}
                     else if i = 1 then {&2 % rh_axis - L % vector[&2; -- &1]}
                     else {&2 % rh_axis - L % vector[-- &3; &1]})) /\ &20 <= L
         ==> rh_aperture_mass <=
             rh_profile_mass (rh_profile_sup (rh_read_frame_f r)
                (rh_profile_span (rh_read_frame_anchors r))) -
             rh_profile_mass (rh_profile_span (rh_read_frame_anchors r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `FINITE (rh_read_frame_anchors r)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_COMPARISON_FRAME_EXISTENCE_FRAME; rh_read_frame];
    ALL_TAC] THEN
  ABBREV_TAC `Fp = rh_read_frame_f r` THEN
  ABBREV_TAC `gp = rh_profile_span (rh_read_frame_anchors r)` THEN
  REWRITE_TAC[rh_profile_mass] THEN
  MP_TAC(ISPECL [`rh_profile_fun (rh_profile_sup Fp gp)`; `rh_profile_fun gp`]
    RH_ANGULAR_INTEGRAL_SUB) THEN
  SIMP_TAC[RH_CONTINUOUS_INTEGRABLE_ANGULAR; RH_PROFILE_CONTINUOUS] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC RH_MUL_APERTURE_MASS_LE THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_CONTINUOUS_INTEGRABLE_ANGULAR; CONTINUOUS_MAP_REAL_SUB; RH_PROFILE_CONTINUOUS];
    REWRITE_TAC[RH_PROFILE_SUP_APPLY] THEN REAL_ARITH_TAC;
    X_GEN_TAC `P:real^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`L:real`; `r:(real^2->bool)#(num->real^2->bool)`;
                   `P:real^2`] RH_COMPARISON_FRAME_EXISTENCE_IN_APERTURE) THEN
    ASM_SMT_TAC[RH_PROFILE_SUP_APPLY; RH_COMPARISON_FRAME_EXISTENCE_SPAN_ANCHORS]]);;

let RH_COMPARISON_FRAME_EXISTENCE_NO_ESCAPE = prove
 (`!L (P:momentum).
        &20 <= L /\ rh_momentum_s P = lib_ereal(&1) /\
        lib_ereal_le (rh_momentum_coord P (L % vector[&2; -- &1]))
                     (lib_ereal(&3 / &4)) /\
        lib_ereal_le (rh_momentum_coord P (L % vector[-- &3; &1]))
                     (lib_ereal(&3 / &4))
        ==> ?x. P = rh_momentum_of x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `P IN IMAGE rh_momentum_of (cball(vec 0:real^2,&5))`
    (fun th -> MP_TAC th THEN REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]) THEN
  MP_TAC(ISPECL [`rh_momentum_rigid P`; `rh_momentum_topology`;
                 `IMAGE rh_momentum_of (cball(vec 0:real^2,&5))`;
                 `rh_momentum_of`; `P:momentum`] LIMIT_IN_CLOSED_IN) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[RH_MOMENTUM_RIGID_NE_BOT; RH_MOMENTUM_TENDSTO_RIGID_OF] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[COMPACT_IN_IMP_CLOSED_IN; RH_MOMENTUM_HAUSDORFF_SPACE; IMAGE_COMPACT_IN;
      RH_MOMENTUM_CONTINUOUS_OF; COMPACT_IN_EUCLIDEAN; COMPACT_CBALL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\Q:momentum. rh_momentum_s Q = lib_ereal(&1) /\
                  lib_ereal_le (rh_momentum_coord Q (L % vector[&2; -- &1]))
                               (lib_ereal(&3 / &4)) /\
                  lib_ereal_le (rh_momentum_coord Q (L % vector[-- &3; &1]))
                               (lib_ereal(&3 / &4))`;
    `P:momentum`] RH_MOMENTUM_STABLE_EVENTUALLY) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT(MATCH_MP_TAC RH_MOMENTUM_STABLE_AND THEN CONJ_TAC) THEN
    ASM_SMT_TAC[RH_MOMENTUM_STABLE_OBS_EQ; RH_MOMENTUM_STABLE_OBS_S; RH_MOMENTUM_STABLE_OBS_COORD;
                rh_momentum_stable_obs];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `x:real^2` THEN
  REWRITE_TAC[RH_MOMENTUM_OF_S; RH_MOMENTUM_OF_COORD; LIB_EREAL_INJ; LIB_EREAL_LE; DOT_LMUL; DOT_2;
    VECTOR_2] THEN STRIP_TAC THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN
  REWRITE_TAC[IN_CBALL_0] THEN
  FIRST_X_ASSUM(let tm = `(x:real^2)$1 = &1` in fun th -> if concl th = tm
    then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th
    else failwith "no") THEN
  SUBGOAL_THEN `&1 <= (x:real^2)$2 /\ x$2 <= &4` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LT] THEN CONJ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`L:real`; `(&2 - (x:real^2)$2) - &1`] REAL_LT_MUL);
      MP_TAC(ISPECL [`L:real`; `((x:real^2)$2 - &3) - &1`] REAL_LT_MUL)] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[NORM_LE_L1; DIMINDEX_2; SUM_2]);;

let RH_COMPARISON_FRAME_EXISTENCE_PLACEMENT = prove
 (`!L r. r = ({L % vector[&2; -- &1]:real^2, L % vector[-- &3; &1]},
           (\i:num. if i = 0 then {rh_axis}
                     else if i = 1 then {&2 % rh_axis - L % vector[&2; -- &1]}
                     else {&2 % rh_axis - L % vector[-- &3; &1]})) /\ &20 <= L
         ==> !P. rh_momentum_s P = lib_ereal(&1)
                 ==> (?u. u IN rh_read_frame_anchors r /\
                          lib_ereal_lt (lib_ereal(&3 / &4))
                                       (rh_momentum_coord P u)) \/
                     (?x:real^2. x IN rh_aperture_plus /\ P = rh_momentum_of x /\
                                 x$1 = &1 /\
                                 !i. i < 3
                                     ==> ?u. u IN rh_read_frame_shares r i /\
                                             lib_ereal_lt (lib_ereal(&3 / &4))
                                                          (rh_momentum_coord P u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  X_GEN_TAC `P:momentum` THEN DISCH_TAC THEN
  REWRITE_TAC[rh_read_frame_anchors; rh_read_frame_shares; EXISTS_IN_INSERT; NOT_IN_EMPTY] THEN
  ASM_CASES_TAC
   `lib_ereal_lt (lib_ereal(&3 / &4))
                 (rh_momentum_coord P (L % vector[&2; -- &1]:real^2)) \/
    lib_ereal_lt (lib_ereal(&3 / &4))
                 (rh_momentum_coord P (L % vector[-- &3; &1]:real^2))`
  THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISJ2_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM; LIB_EREAL_NOT_LT]) THEN
  MP_TAC(SPEC_ALL RH_COMPARISON_FRAME_EXISTENCE_NO_ESCAPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `x:real^2` SUBST_ALL_TAC) THEN
  EXISTS_TAC `x:real^2` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RH_MOMENTUM_OF_S; RH_MOMENTUM_OF_COORD;
                              LIB_EREAL_INJ; LIB_EREAL_LE]) THEN
  REWRITE_TAC[RH_MOMENTUM_OF_COORD; LIB_EREAL_LT] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DOT_LMUL; DOT_2; VECTOR_2]) THEN
  FIRST_X_ASSUM(let tm = `(x:real^2)$1 = &1` in fun th -> if concl th = tm
    then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th
    else failwith "no") THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_COMPARISON_FRAME_EXISTENCE_IN_PLUS];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[EXISTS_IN_INSERT; NOT_IN_EMPTY; DOT_LSUB; DOT_LMUL;
    RH_AXIS_INNER; DOT_2; VECTOR_2] THEN ASM_REAL_ARITH_TAC);;

let RH_COMPARISON_FRAME_EXISTENCE_GOOD = prove
 (`!L r. r = ({L % vector[&2; -- &1]:real^2, L % vector[-- &3; &1]},
           (\i:num. if i = 0 then {rh_axis}
                     else if i = 1 then {&2 % rh_axis - L % vector[&2; -- &1]}
                     else {&2 % rh_axis - L % vector[-- &3; &1]})) /\ &20 <= L ==> rh_read_frame_good r`,
  ASM_SIMP_TAC[rh_read_frame_good; RH_COMPARISON_FRAME_EXISTENCE_APERTURE_PROFILE;
    RH_COMPARISON_FRAME_EXISTENCE_WIDTH; RH_COMPARISON_FRAME_EXISTENCE_INTEGRAL;
    RH_COMPARISON_FRAME_EXISTENCE_PLACEMENT]);;

let RH_COMPARISON_FRAME_EXISTENCE_LARGE = prove
 (`!a c. &0 < a ==> ?N. !n. N <= n ==> c <= (&n + &20) * a`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `c / a` REAL_ARCH_SIMPLE) THEN
  ASM_SMT_TAC[REAL_LE_LDIV_EQ]);;

let RH_COMPARISON_FRAME_EXISTENCE_MIN3 = prove
 (`(!x a b. x <= &0
            ==> min (max x (&0)) (min (max a (&0)) (max b (&0))) = &0) /\
   (!x a b. a <= &0
            ==> min (max x (&0)) (min (max a (&0)) (max b (&0))) = &0) /\
   (!x a b. b <= &0
            ==> min (max x (&0)) (min (max a (&0)) (max b (&0))) = &0) /\
   (!x a b. &0 < x /\ x <= a /\ x <= b
            ==> min (max x (&0)) (min (max a (&0)) (max b (&0))) = x)`,
  REPEAT CONJ_TAC THEN REAL_ARITH_TAC);;

let RH_COMPARISON_FRAME_EXISTENCE_EVENTUAL = prove
 (`!x:real^2. ?N. !n. N <= n
        ==> rh_profile_fun (rh_read_frame_f ({(&n + &20) % vector[&2; -- &1]:real^2, (&n + &20) % vector[-- &3; &1]},
           (\i:num. if i = 0 then {rh_axis}
                     else if i = 1 then {&2 % rh_axis - (&n + &20) % vector[&2; -- &1]}
                     else {&2 % rh_axis - (&n + &20) % vector[-- &3; &1]}))) x =
            (if x IN rh_aperture then x$1 else &0)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!n. rh_profile_fun (rh_read_frame_f ({(&n + &20) % vector[&2; -- &1]:real^2, (&n + &20) % vector[-- &3; &1]},
           (\i:num. if i = 0 then {rh_axis}
                     else if i = 1 then {&2 % rh_axis - (&n + &20) % vector[&2; -- &1]}
                     else {&2 % rh_axis - (&n + &20) % vector[-- &3; &1]}))) x =
        min (max ((x:real^2)$1) (&0))
            (min (max (&2 * x$1 - (&n + &20) * (&2 * x$1 - x$2)) (&0))
                 (max (&2 * x$1 - (&n + &20) * (x$2 - &3 * x$1)) (&0)))`
    (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[RH_COMPARISON_FRAME_EXISTENCE_PROFILE];
    ALL_TAC] THEN
  REWRITE_TAC[rh_aperture; IN_ELIM_THM] THEN
  ASM_CASES_TAC `&0 < (x:real^2)$1` THENL
   [ALL_TAC;
    EXISTS_TAC `0` THEN ASM_SMT_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `&2 * (x:real^2)$1 <= x$2 /\ x$2 <= &3 * x$1` THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `0` THEN X_GEN_TAC `n:num` THEN
    DISCH_TAC THEN
    MATCH_MP_TAC(last(CONJUNCTS RH_COMPARISON_FRAME_EXISTENCE_MIN3)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`&n + &20`; `(x:real^2)$2 - &2 * x$1`] REAL_LE_MUL) THEN
    MP_TAC(ISPECL [`&n + &20`; `&3 * (x:real^2)$1 - x$2`] REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o REWRITE_RULE[DE_MORGAN_THM; REAL_NOT_LE]) THENL
   [MP_TAC(SPECL [`&2 * (x:real^2)$1 - x$2`; `&2 * (x:real^2)$1`]
      RH_COMPARISON_FRAME_EXISTENCE_LARGE) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[];
    MP_TAC(SPECL [`(x:real^2)$2 - &3 * x$1`; `&2 * (x:real^2)$1`]
      RH_COMPARISON_FRAME_EXISTENCE_LARGE) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[]]);;

let RH_COMPARISON_FRAME_EXISTENCE_MASS = prove
 (`!e. &0 < e
       ==> ?n. rh_profile_mass (rh_read_frame_f ({(&n + &20) % vector[&2; -- &1]:real^2, (&n + &20) % vector[-- &3; &1]},
           (\i:num. if i = 0 then {rh_axis}
                     else if i = 1 then {&2 % rh_axis - (&n + &20) % vector[&2; -- &1]}
                     else {&2 % rh_axis - (&n + &20) % vector[-- &3; &1]}))) <= rh_aperture_mass + e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\n t. rh_profile_fun (rh_read_frame_f ({(&n + &20) % vector[&2; -- &1]:real^2, (&n + &20) % vector[-- &3; &1]},
           (\i:num. if i = 0 then {rh_axis}
                     else if i = 1 then {&2 % rh_axis - (&n + &20) % vector[&2; -- &1]}
                     else {&2 % rh_axis - (&n + &20) % vector[-- &3; &1]}))) (vector[cos t; sin t])`;
    `\t. (\P:real^2. if P IN rh_aperture then P$1 else &0)
           (vector[cos t; sin t])`;
    `\t. (\P:real^2. max (P$1) (&0)) (vector[cos t; sin t])`;
    `real_interval[&0,&2 * pi]`] REAL_DOMINATED_CONVERGENCE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE; rh_angular_integrable;
                  RH_CONTINUOUS_INTEGRABLE_ANGULAR; RH_PROFILE_CONTINUOUS];
      ASM_SMT_TAC[ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE;
                  RH_COMPARISON_APERTURE_MASS_HORIZONTAL_INTEGRABLE; rh_angular_integrable];
      MAP_EVERY X_GEN_TAC [`n:num`; `t:real`] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`&n + &20`; `({(&n + &20) % vector[&2; -- &1]:real^2, (&n + &20) % vector[-- &3; &1]},
           (\i:num. if i = 0 then {rh_axis}
                     else if i = 1 then {&2 % rh_axis - (&n + &20) % vector[&2; -- &1]}
                     else {&2 % rh_axis - (&n + &20) % vector[-- &3; &1]}))`;
                     `vector[cos t; sin t]:real^2`]
        RH_COMPARISON_FRAME_EXISTENCE_PROFILE) THEN
      ASM_SMT_TAC[];
      X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN X_GEN_TAC `d:real` THEN
      ASM_SMT_TAC[RH_COMPARISON_FRAME_EXISTENCE_EVENTUAL]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
  DISCH_THEN(MP_TAC o SPEC `&2 * e`) THEN
  ASM_SMT_TAC[rh_profile_mass; rh_aperture_mass; rh_angular_integral;
    RH_CONTINUOUS_INTEGRABLE_ANGULAR; RH_PROFILE_CONTINUOUS;
    RH_COMPARISON_APERTURE_MASS_INTEGRABLE]);;

let RH_READ_FRAME_EXISTS_GOOD = prove
 (`!e. &0 < e
       ==> ?r. rh_read_frame r /\ rh_read_frame_good r /\
               rh_profile_mass (rh_read_frame_f r) <= rh_aperture_mass + e`,
  ASM_SMT_TAC[RH_COMPARISON_FRAME_EXISTENCE_MASS; RH_COMPARISON_FRAME_EXISTENCE_FRAME;
    RH_COMPARISON_FRAME_EXISTENCE_GOOD]);;
