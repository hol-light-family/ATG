(* ========================================================================= *)
(* The peel profile h = 10 max(ell, 0) and the fast-step inequality. The     *)
(* profile guarantees end reads and is held on the letter body; when the     *)
(* source and destination bin times are separated, h at the destination is   *)
(* bounded by a multiple of the length of the momentum move (linear          *)
(* separation in clock coordinates, also for the tail bins).                 *)
(*                                                                           *)
(* Encoding (RH/rh_clock_geometry_frame.ml, RH/rh_clock_geometry_grid.ml,    *)
(* RH/rh_clock_peel_geometry.ml, RH/rh_reflection_fan_tree.ml): clock        *)
(* parameters p with rh_clock_params p, a frame is a sector triple fr with   *)
(* rh_clock_geometry_frame p fr, a grid is the data N, cut with              *)
(* rh_clock_geometry_grid p fr N cut; its bins are rh_fan_bins N, its        *)
(* closed and open bins rh_fan_cover and rh_fan_inside of the data N         *)
(* (rh_clock_geometry_frame_normal fr) rh_axis cut, the time of a bin is     *)
(* rh_clock_geometry_grid_time p cut and the set of the end bins is          *)
(* rh_clock_geometry_grid_ends fr N cut. The profile h is                    *)
(* rh_clock_geometry_frame_h fr. RH_CLOCK_GEOMETRY_GRID_PEEL states          *)
(* rh_clock_peel_geom p u (rh_fan_bins N) inside time ends h for these       *)
(* (the cell set is the set of bins). M, Z, V, a are                         *)
(* rh_clock_params_big_m p, _z p, _v p, _a p; the horizontal coordinate      *)
(* of P is P$1.                                                              *)
(* The lemmas assume rh_clock_params p, the frame validity, the grid         *)
(* predicate and bins in rh_fan_bins N. RH_CLOCK_GEOMETRY_PEEL_WALL and      *)
(* RH_CLOCK_GEOMETRY_PEEL_PAY are internal lemmas.                           *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_fan_tree.ml";;
needs "RH/rh_clock_geometry_grid.ml";;
needs "RH/rh_clock_peel_geometry.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The fast-step inequality (the parameter inequalities                      *)
(* RH_CLOCK_GEOMETRY_PEEL_BASIC, _POWS and _PARAMS stand in                  *)
(* RH/rh_clock_geometry_grid.ml).                                            *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_GEOMETRY_GRID_CONTROL_FAST = prove
 (`!p fr N cut src dst (P:real^2) (Q:real^2).
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        rh_clock_geometry_grid p fr N cut /\
        src IN rh_fan_bins N /\ dst IN rh_fan_bins N /\
        P IN rh_fan_cover N (rh_clock_geometry_frame_normal fr) rh_axis cut src /\
        P + Q IN
        rh_fan_cover N (rh_clock_geometry_frame_normal fr) rh_axis cut dst /\
        rh_clock_params_a p <=
        rh_clock_geometry_grid_time p cut dst -
        rh_clock_geometry_grid_time p cut src /\
        &0 < rh_clock_geometry_frame_ell fr (P + Q)
        ==> rh_clock_params_a p / &2 * rh_clock_geometry_frame_ell fr (P + Q) <=
            rh_clock_params_big_m p pow 4 * norm Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_RATES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_PEEL_PARAMS) THEN
  MP_TAC(ISPECL [`p:rh_clock_params`; `fr:(real#real)#(real#real)#(real#real)`;
                 `N:num`; `cut:num->real`; `src:rh_fan_bin`]
         RH_CLOCK_GEOMETRY_GRID_TIME_BOUNDS) THEN
  MP_TAC(ISPECL [`p:rh_clock_params`; `fr:(real#real)#(real#real)#(real#real)`;
                 `N:num`; `cut:num->real`; `dst:rh_fan_bin`]
         RH_CLOCK_GEOMETRY_GRID_TIME_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_clock_params_big_m p pow 3 * norm(Q:real^2) <=
    rh_clock_params_big_m p pow 4 * norm Q` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `&0 < rh_clock_geometry_frame_ell fr P` THENL
   [MP_TAC(ISPECL [`p:rh_clock_params`; `fr:(real#real)#(real#real)#(real#real)`;
                   `N:num`; `cut:num->real`; `src:rh_fan_bin`; `P:real^2`]
           RH_CLOCK_GEOMETRY_GRID_STAMP) THEN
    MP_TAC(ISPECL [`p:rh_clock_params`; `fr:(real#real)#(real#real)#(real#real)`;
                   `N:num`; `cut:num->real`; `dst:rh_fan_bin`; `P + Q:real^2`]
           RH_CLOCK_GEOMETRY_GRID_STAMP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "d1") (LABEL_TAC "d2")) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s1") (LABEL_TAC "s2")) THEN
    MP_TAC(ISPECL [`fr:(real#real)#(real#real)#(real#real)`;
                   `rh_clock_geometry_grid_time p cut src + rh_clock_params_a p / &100`;
                   `rh_clock_geometry_grid_time p cut dst`; `P + Q:real^2`]
           RH_CLOCK_GEOMETRY_FRAME_LAG_SEP) THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [RH_CLOCK_GEOMETRY_FRAME_LAG_ADD] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `rh_clock_params_a p / &2 * rh_clock_geometry_frame_ell fr (P + Q) <=
      (rh_clock_geometry_grid_time p cut dst -
       (rh_clock_geometry_grid_time p cut src + rh_clock_params_a p / &100)) *
      rh_clock_geometry_frame_ell fr (P + Q)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[rh_clock_geometry_frame_lag; RH_CLOCK_GEOMETRY_FRAME_ABS_LAG_LE];
    SUBGOAL_THEN
     `rh_clock_params_a p / &2 * rh_clock_geometry_frame_ell fr (P + Q) <=
      &1 * rh_clock_geometry_frame_ell fr (P + Q)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[RH_CLOCK_GEOMETRY_FRAME_ELL_ADD; RH_CLOCK_GEOMETRY_FRAME_ABS_ELL_LE]]);;

let rh_clock_geometry_frame_h = new_definition
 `rh_clock_geometry_frame_h (fr:(real#real)#(real#real)#(real#real))
                            (P:real^2) =
    max (&10 * rh_clock_geometry_frame_ell fr P) (&0)`;;

let RH_CLOCK_GEOMETRY_PEEL_POS = prove
 (`!p. rh_clock_params p
       ==> &0 <= rh_clock_params_z p /\ &0 <= rh_clock_params_v p /\
           &0 <= rh_clock_params_big_m p pow 3 /\
           &0 <= rh_clock_params_big_m p pow 4`,
  ASM_SMT_TAC[RH_CLOCK_GEOMETRY_PEEL_PARAMS; rh_clock_params_v;
    REAL_POW_LE; REAL_LE_MUL]);;

let RH_CLOCK_GEOMETRY_PEEL_WALL = prove
 (`!p fr (P:real^2).
     rh_clock_params p /\ rh_clock_geometry_frame p fr
     ==> rh_clock_geometry_frame_h fr P <= rh_clock_params_z p * norm P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_PEEL_PARAMS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_PEEL_POS) THEN
  MP_TAC(SPEC_ALL RH_CLOCK_GEOMETRY_FRAME_ABS_ELL_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(&10 * rh_clock_params_big_m p pow 3) * norm(P:real^2) <=
    rh_clock_params_z p * norm P /\ &0 <= rh_clock_params_z p * norm P`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL; NORM_POS_LE];
    REWRITE_TAC[rh_clock_geometry_frame_h] THEN ASM_REAL_ARITH_TAC]);;

let RH_CLOCK_GEOMETRY_PEEL_PAY = prove
 (`!p fr (u:real^2->real) (Q:real^2).
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        (!P. ~rh_clock_sector_interior (rh_clock_geometry_frame_ix fr) P
             ==> rh_clock_params_z p * norm P <= u P)
        ==> (&20 / rh_clock_params_a p * rh_clock_params_big_m p pow 4) *
            norm Q <= max (u Q) (rh_clock_params_v p * Q$1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_RATES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_PEEL_PARAMS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_PEEL_POS) THEN
  ASM_CASES_TAC `rh_clock_sector_interior (rh_clock_geometry_frame_ix fr) Q`
  THENL
   [SUBGOAL_THEN
     `(&20 / rh_clock_params_a p * rh_clock_params_big_m p pow 4) * norm Q <=
      (&20 / rh_clock_params_a p * rh_clock_params_big_m p pow 4) *
      ((&1 + rh_clock_params_big_m p) * (Q:real^2)$1) /\
      ((&20 / rh_clock_params_a p * rh_clock_params_big_m p pow 4) *
       (&1 + rh_clock_params_big_m p)) * Q$1 <=
      rh_clock_params_v p * Q$1` MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_MUL; REAL_LE_DIV; RH_CLOCK_GEOMETRY_FRAME_NORM_BIT;
        rh_clock_sector_interior];
      REWRITE_TAC[REAL_MUL_ASSOC] THEN REAL_ARITH_TAC];
    SUBGOAL_THEN
     `(&20 / rh_clock_params_a p * rh_clock_params_big_m p pow 4) *
      norm(Q:real^2) <= rh_clock_params_z p * norm Q` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[NORM_POS_LE];
      ASM_SMT_TAC[]]]);;

let RH_CLOCK_GEOMETRY_GRID_PEEL = prove
 (`!p fr N cut (u:real^2->real).
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        rh_clock_geometry_grid p fr N cut /\
        (!P. &0 <= u P) /\
        (!P. ~rh_clock_sector_interior (rh_clock_geometry_frame_ix fr) P
             ==> rh_clock_params_z p * norm P <= u P)
        ==> rh_clock_peel_geom p u (rh_fan_bins N)
              (rh_fan_inside N (rh_clock_geometry_frame_normal fr) rh_axis cut)
              (rh_clock_geometry_grid_time p cut)
              (rh_clock_geometry_grid_ends fr N cut)
              (rh_clock_geometry_frame_h fr)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_RATES) THEN
  REWRITE_TAC[rh_clock_peel_geom] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_clock_geometry_frame_h] THEN REAL_ARITH_TAC;
    REWRITE_TAC[rh_clock_geometry_frame_h; RH_CLOCK_GEOMETRY_FRAME_ELL_ADD] THEN
    REAL_ARITH_TAC;
    ASM_SIMP_TAC[RH_CLOCK_GEOMETRY_PEEL_WALL];
    ASM_SMT_TAC[RH_CLOCK_GEOMETRY_FRAME_ELL_BIT; rh_clock_geometry_frame_h;
      RH_CLOCK_GEOMETRY_PEEL_WALL];
    X_GEN_TAC `i:rh_fan_bin` THEN DISCH_TAC THEN
    X_GEN_TAC `P:real^2` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL RH_CLOCK_GEOMETRY_FRAME_ELL_OUTPUT) THEN
    ASM_SIMP_TAC[RH_CLOCK_GEOMETRY_GRID_END_INSIDE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < (P:real^2)$1` ASSUME_TAC THENL
     [ASM_MESON_TAC[rh_clock_sector_interior; RH_CLOCK_GEOMETRY_GRID_END_INSIDE];
        ALL_TAC] THEN
    SUBGOAL_THEN `(&2 * rh_clock_geometry_rho p) * (P:real^2)$1 <=
                  (&9 / &10) * P$1` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[rh_clock_geometry_frame_h] THEN ASM_REAL_ARITH_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL RH_CLOCK_GEOMETRY_PEEL_PAY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= u(Q:real^2)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[rh_clock_geometry_frame_h] THEN
    ASM_CASES_TAC `&0 < rh_clock_geometry_frame_ell fr (P + Q)` THENL
     [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MP_TAC(SPEC_ALL RH_CLOCK_GEOMETRY_GRID_CONTROL_FAST) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[RH_FAN_INSIDE_SUBSET_COVER; SUBSET]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `&10 * rh_clock_geometry_frame_ell fr (P + Q) <=
      (&20 / rh_clock_params_a p * rh_clock_params_big_m p pow 4) * norm(Q:real^2)`
    MP_TAC THENL
     [SUBGOAL_THEN
       `&20 / rh_clock_params_a p *
        (rh_clock_params_a p / &2 * rh_clock_geometry_frame_ell fr (P + Q)) <=
        &20 / rh_clock_params_a p *
        (rh_clock_params_big_m p pow 4 * norm(Q:real^2))` MP_TAC THENL
       [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_DIV];
        ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `a = a' /\ b = b' ==> a <= b ==> a' <= b'`) THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `&0 < rh_clock_params_a p` THEN CONV_TAC REAL_FIELD;
        REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC]]);;
