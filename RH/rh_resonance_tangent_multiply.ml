(* ========================================================================= *)
(* The filtered multiplication identity (the heart of the depth transfer     *)
(* lemma of the ERH paper). For a fixed pair of input bins the product of    *)
(* the representatives is congruent to the sum of the representatives over   *)
(* the retained packets; localization to a routed region where the exact     *)
(* genuine-vector identity is patched in.                                    *)
(*                                                                           *)
(*   rh_resonance_tangent_down p, _up p     the points of slope at most      *)
(*                                          -2 g, at least 2 g               *)
(*                                          (g = rh_resonance_params_g p)    *)
(*   rh_resonance_tangent_routed p l i b c  the routed region: the points of *)
(*                                          the zone i + 1 with slope in the *)
(*                                          slope interval of a retained bin *)
(*   RH_RESONANCE_TANGENT_OFF_ZONE          a point of a zone outside the    *)
(*                                          sector of a bin is off the bin   *)
(*   RH_RESONANCE_TANGENT_READY_SECTOR      a representative is tight on the *)
(*                                          zone inside the sector of a bin  *)
(*                                          off which the signal is high     *)
(*   RH_RESONANCE_TANGENT_MULTIPLY          the multiplication identity      *)
(*                                                                           *)
(* Encoding: as in RH/rh_resonance_tangent_split.ml. The bins are the set    *)
(* rh_resonance_params_bin p (bins are hypotheses); the sector of b, the     *)
(* slope interval of w and retention are                                     *)
(* rh_resonance_params_bin_sector p b, rh_resonance_params_bin_i p w,        *)
(* rh_resonance_params_bin_retain p b c w d; the region off b is             *)
(* rh_resonance_tangent_off p b; zones, representatives and the lift are     *)
(* rh_resonance_tangent_zone p l, rh_resonance_tangent_rep q r iota has p l, *)
(* rh_resonance_tangent_lift iota n. In RH_RESONANCE_TANGENT_MULTIPLY the    *)
(* set s is a subset of the bins with membership given by retention; the     *)
(* sums over bins are ring_sum over s or over rh_resonance_params_bin p in   *)
(* the ring of signals rh_resonance_tangent_sig_ring q Es n or in the ring   *)
(* of vectors rh_resonance_tangent_vec r n; the product of x and y is taken  *)
(* in the ring of signals; the signals z w are in the ring of signals for    *)
(* the bins w. The lemmas RH_RESONANCE_TANGENT_MULTIPLY_ADD_ROUTED,          *)
(* _SECTOR_ROUTED, _OFF_ROUTED, _PIN, _PRODUCT_HIGH and _SUM_HIGH are        *)
(* internal.                                                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_tangent_split.ml";;
needs "RH/rh_resonance_tangent_zones.ml";;
needs "RH/rh_resonance_geometry_fraction.ml";;
needs "RH/rh_reflection_fan_tree.ml";;
needs "RH/rh_resonance_geometry_tactic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_resonance_tangent_down = new_definition
 `rh_resonance_tangent_down (p:num#real) =
    {P:real^2 | rh_resonance_slope P <= --(&2 * rh_resonance_params_g p)}`;;

let rh_resonance_tangent_up = new_definition
 `rh_resonance_tangent_up (p:num#real) =
    {P:real^2 | &2 * rh_resonance_params_g p <= rh_resonance_slope P}`;;

let rh_resonance_tangent_routed = new_definition
 `rh_resonance_tangent_routed (p:num#real) (l:real#real#real) (i:num)
                              (b:rh_fan_bin) (c:rh_fan_bin) =
    {P:real^2 | P IN rh_resonance_tangent_zone p l (i + 1) /\
                ?w. w IN rh_resonance_params_bin p /\
                    rh_resonance_params_bin_retain p b c w (i + 1) /\
                    rh_resonance_slope P IN rh_resonance_params_bin_i p w}`;;

let RH_RESONANCE_TANGENT_OFF_ZONE = prove
 (`!q (p:num#real) (l:real#real#real) i b (P:real^2).
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        1 <= i /\ P IN rh_resonance_tangent_zone p l i /\
        ~(P IN rh_resonance_params_bin_sector p b)
        ==> P IN rh_resonance_tangent_off p b`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_resonance_tangent_off; IN_ELIM_THM] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS) THEN
  SUBGOAL_THEN
   `rh_resonance_params_b p pow 4 <= rh_resonance_params_w p`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_resonance_params_w] THEN MATCH_MP_TAC REAL_POW_MONO THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
  ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `rh_resonance_params_w p` THEN
  ASM_SIMP_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; RH_RESONANCE_PARAMS_W_POS; COMPONENT_LE_NORM;
    RH_RESONANCE_TANGENT_ZONE_ONE]);;

let RH_RESONANCE_TANGENT_READY_SECTOR = prove
 (`!q (Es:E->bool) (r:A ring) iota has (p:num#real) (l:real#real#real) i n
    x b.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        x IN ring_carrier (rh_resonance_tangent_sig_ring q Es n) /\
        rh_resonance_tangent_ready q p iota has n i x /\
        rh_resonance_tangent_high p has n (rh_resonance_tangent_lift iota n x)
          (rh_resonance_tangent_off p b)
        ==> rh_resonance_tangent_tight p l has i n
              (rh_resonance_tangent_rep q r iota has p l i n x)
              (rh_resonance_tangent_zone p l i INTER
               rh_resonance_params_bin_sector p b)`,
  REPEAT STRIP_TAC THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_READY_TIGHTEN THEN
  ASM_REWRITE_TAC[] THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_HIGH_RESTRICT THEN
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_SPLIT_LIFT_IN; RH_RESONANCE_TANGENT_OFF_ZONE;
    rh_resonance_tangent_ready]);;

let RH_RESONANCE_TANGENT_MULTIPLY_FINITE_BIN = prove
 (`!p:num#real. FINITE (rh_resonance_params_bin p)`,
  MATCH_ACCEPT_TAC RH_RESONANCE_CIRCUIT_MAP_FINITE_BIN);;

let RH_RESONANCE_TANGENT_MULTIPLY_RING_LEMMA = prove
 (`!(V:B ring) a b c d.
        a IN ring_carrier V /\ b IN ring_carrier V /\
        c IN ring_carrier V /\ d IN ring_carrier V
        ==> ring_sub V a b = ring_sub V (ring_sub V c b) (ring_sub V c a) /\
            ring_sub V (ring_add V a b) c = ring_add V a (ring_sub V b c) /\
            ring_sub V (ring_mul V a b) (ring_mul V c d) =
            ring_add V (ring_mul V (ring_sub V a c) b)
                       (ring_mul V c (ring_sub V b d))`,
  RING_TAC);;

let RH_RESONANCE_TANGENT_MULTIPLY_ADD_ROUTED = prove
 (`!q (p:num#real) (l:real#real#real) i b c (P:real^2) Q.
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        b IN rh_resonance_params_bin p /\ c IN rh_resonance_params_bin p /\
        1 <= i /\
        P IN (rh_resonance_tangent_zone p l 1 INTER
              rh_resonance_params_bin_sector p b) INTER
             rh_resonance_tangent_down p /\
        Q IN (rh_resonance_tangent_zone p l i INTER
              rh_resonance_params_bin_sector p c) INTER
             rh_resonance_tangent_up p
        ==> P + Q IN rh_resonance_tangent_routed p l i b c`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_INTER; rh_resonance_tangent_down; rh_resonance_tangent_up;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN
  REWRITE_TAC[rh_resonance_tangent_routed; IN_ELIM_THM] THEN
  SUBGOAL_THEN `P + Q IN rh_resonance_tangent_zone p l (i + 1)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_ADD_MEM_ZONE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (P:real^2)$1 /\ &0 < (Q:real^2)$1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_ZONE_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_resonance_params_bin_reg b /\ rh_resonance_params_bin_reg c`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_PARAMS_BIN_REG_OF_MEM;
      RH_RESONANCE_TANGENT_ZONE_SLOPE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_resonance_slope P IN rh_resonance_params_bin_i p b /\
    rh_resonance_slope Q IN rh_resonance_params_bin_i p c`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_RESONANCE_PARAMS_BIN_REG_SECTOR]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_PARAMS_BIN_EXISTS_RETAIN THEN
  MAP_EVERY EXISTS_TAC [`P:real^2`; `Q:real^2`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_PARAMS_BIN_ACCEPT_X];
    ASM_SIMP_TAC[RH_RESONANCE_PARAMS_BIN_ACCEPT_Y];
    RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_ZONE_RATIO THEN
    ASM_SMT_TAC[]]);;

let RH_RESONANCE_TANGENT_MULTIPLY_SECTOR_ROUTED = prove
 (`!q (p:num#real) (l:real#real#real) i b c w.
        rh_resonance_params q p /\ w IN rh_resonance_params_bin p /\
        rh_resonance_params_bin_retain p b c w (i + 1)
        ==> rh_resonance_tangent_zone p l (i + 1) INTER
            rh_resonance_params_bin_sector p w SUBSET
            rh_resonance_tangent_routed p l i b c`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUBSET; IN_INTER; rh_resonance_tangent_routed; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_BIN_REG_SECTOR;
    RH_RESONANCE_PARAMS_BIN_RETAIN_REG]);;

let RH_RESONANCE_TANGENT_MULTIPLY_OFF_ROUTED = prove
 (`!q (p:num#real) (l:real#real#real) i b c w.
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        w IN rh_resonance_params_bin p /\
        ~rh_resonance_params_bin_retain p b c w (i + 1)
        ==> rh_resonance_tangent_routed p l i b c SUBSET
            rh_resonance_tangent_off p w`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUBSET; rh_resonance_tangent_routed; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_OFF_ZONE; RH_FAN_UNIQUE; RH_RESONANCE_PARAMS_FAN;
    rh_resonance_params_bin; rh_resonance_params_bin_sector;
    RH_RESONANCE_PARAMS_BIN_REG_COVER; RH_RESONANCE_PARAMS_BIN_RETAIN_REG;
    RH_RESONANCE_TANGENT_ZONE_POS]);;

let RH_RESONANCE_TANGENT_MULTIPLY_PIN = prove
 (`!q (p:num#real) (l:real#real#real) i b c (P:real^2) Q.
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        b IN rh_resonance_params_bin p /\ c IN rh_resonance_params_bin p /\
        1 <= i /\ i + 1 <= rh_resonance_params_k p /\
        P + Q IN rh_resonance_tangent_routed p l i b c /\
        ~(P IN rh_resonance_tangent_off p b) /\
        ~(Q IN rh_resonance_tangent_off p c)
        ==> P IN rh_resonance_tangent_strip p l 1 /\
            Q IN rh_resonance_tangent_strip p l i`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_resonance_tangent_routed; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `b:rh_fan_bin`; `c:rh_fan_bin`;
                `w:rh_fan_bin`; `i:num`; `P:real^2`; `Q:real^2`;
                `P + Q:real^2`] RH_RESONANCE_PARAMS_BIN_RETAIN_PIN_OF_NEAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      UNDISCH_TAC `~((P:real^2) IN rh_resonance_tangent_off p b)` THEN
      REWRITE_TAC[rh_resonance_tangent_off; IN_ELIM_THM; DE_MORGAN_THM;
                  REAL_NOT_LE] THEN
      MESON_TAC[REAL_LT_IMP_LE];
      UNDISCH_TAC `~((Q:real^2) IN rh_resonance_tangent_off p c)` THEN
      REWRITE_TAC[rh_resonance_tangent_off; IN_ELIM_THM; DE_MORGAN_THM;
                  REAL_NOT_LE] THEN
      MESON_TAC[REAL_LT_IMP_LE];
      ASM_SIMP_TAC[RH_RESONANCE_TANGENT_ZONE_POS; ARITH_RULE `1 <= i + 1`];
      ASM_SIMP_TAC[RH_RESONANCE_TANGENT_ZONE_UPPER; ARITH_RULE `1 <= i + 1`]];
    ASM_SIMP_TAC[RH_RESONANCE_TANGENT_STRIP_OF_PIN; REAL_DIV_1]]);;

let RH_RESONANCE_TANGENT_MULTIPLY_PRODUCT_HIGH = prove
 (`!q (Es:E->bool) (r:A ring) iota has (p:num#real) (l:real#real#real) i n
    x y b c.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        b IN rh_resonance_params_bin p /\ c IN rh_resonance_params_bin p /\
        x IN ring_carrier (rh_resonance_tangent_sig_ring q Es n) /\
        y IN ring_carrier (rh_resonance_tangent_sig_ring q Es n) /\
        i + 1 <= rh_resonance_params_k p /\
        rh_resonance_tangent_ready q p iota has n 1 x /\
        rh_resonance_tangent_ready q p iota has n i y /\
        rh_resonance_tangent_high p has n (rh_resonance_tangent_lift iota n x)
          (rh_resonance_tangent_off p b) /\
        rh_resonance_tangent_high p has n (rh_resonance_tangent_lift iota n y)
          (rh_resonance_tangent_off p c)
        ==> rh_resonance_tangent_high p has n
              (ring_sub (rh_resonance_tangent_vec r n)
                 (rh_resonance_tangent_lift iota n
                    (ring_mul (rh_resonance_tangent_sig_ring q Es n) x y))
                 (ring_mul (rh_resonance_tangent_vec r n)
                    (rh_resonance_tangent_rep q r iota has p l 1 n x)
                    (rh_resonance_tangent_rep q r iota has p l i n y)))
              (rh_resonance_tangent_routed p l i b c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `n:num` o
    MATCH_MP RH_RESONANCE_TANGENT_LIFT_HOM) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  MP_TAC(ISPECL
    [`rh_resonance_tangent_vec (r:A ring) n`;
     `rh_resonance_tangent_lift (iota:(E->int)->A) n (x:num->E->int)`;
     `rh_resonance_tangent_lift (iota:(E->int)->A) n (y:num->E->int)`;
     `rh_resonance_tangent_rep q (r:A ring) (iota:(E->int)->A) has p l 1 n
        (x:num->E->int)`;
     `rh_resonance_tangent_rep q (r:A ring) (iota:(E->int)->A) has p l i n
        (y:num->E->int)`]
    RH_RESONANCE_TANGENT_MULTIPLY_RING_LEMMA) THEN
  ASM_SIMP_TAC[RH_RESONANCE_TANGENT_REP_IN;
               RH_RESONANCE_TANGENT_SPLIT_LIFT_IN] THEN
  DISCH_THEN(SUBST1_TAC o el 2 o CONJUNCTS) THEN
  REWRITE_TAC[GSYM rh_resonance_tangent_rem; rh_resonance_tangent_high] THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_DEEP_ADD THEN
  ASM_SIMP_TAC[GSYM rh_resonance_tangent_high; RING_MUL;
    RH_RESONANCE_TANGENT_REP_IN; RH_RESONANCE_TANGENT_SPLIT_LIFT_IN] THEN
  CONJ_TAC THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_HIGH_MUL THENL
   [MAP_EVERY EXISTS_TAC
     [`rh_resonance_tangent_off p b UNION rh_resonance_tangent_strip p l 1`;
      `rh_resonance_tangent_off p c`];
    MAP_EVERY EXISTS_TAC
     [`rh_resonance_tangent_off p b`;
      `rh_resonance_tangent_off p c UNION rh_resonance_tangent_strip p l i`]] THEN
  ASM_SIMP_TAC[RH_RESONANCE_TANGENT_REP_IN; RH_RESONANCE_TANGENT_SPLIT_LIFT_IN;
               RH_RESONANCE_TANGENT_READY_HIGH_OFF] THEN
  (CONJ_TAC THENL
    [ASM_SMT_TAC[RH_RESONANCE_TANGENT_HIGH_UNION; RH_RESONANCE_TANGENT_REP_IN;
                 RH_RESONANCE_TANGENT_READY_REM_OFF;
                 RH_RESONANCE_TANGENT_READY_REM_HIGH];
     ASM_SMT_TAC[RH_RESONANCE_TANGENT_MULTIPLY_PIN; rh_resonance_tangent_ready]]));;

let RH_RESONANCE_TANGENT_MULTIPLY_SUM_HIGH = prove
 (`!q (Es:E->bool) (r:A ring) iota has (p:num#real) (l:real#real#real) i n
    (z:rh_fan_bin->num->E->int) b c s.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        (!w. w IN rh_resonance_params_bin p
             ==> z w IN ring_carrier (rh_resonance_tangent_sig_ring q Es n)) /\
        s SUBSET rh_resonance_params_bin p /\
        (!w. w IN rh_resonance_params_bin p
             ==> (w IN s <=> rh_resonance_params_bin_retain p b c w (i + 1))) /\
        (!w. w IN s
             ==> rh_resonance_tangent_ready q p iota has n (i + 1) (z w)) /\
        (!w. w IN rh_resonance_params_bin p
             ==> rh_resonance_tangent_high p has n
                   (rh_resonance_tangent_lift iota n (z w))
                   (rh_resonance_tangent_off p w))
        ==> rh_resonance_tangent_high p has n
              (ring_sub (rh_resonance_tangent_vec r n)
                 (rh_resonance_tangent_lift iota n
                    (ring_sum (rh_resonance_tangent_sig_ring q Es n)
                       (rh_resonance_params_bin p) z))
                 (ring_sum (rh_resonance_tangent_vec r n) s
                    (\w. rh_resonance_tangent_rep q r iota has p l (i + 1) n
                           (z w))))
              (rh_resonance_tangent_routed p l i b c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `n:num` o
    MATCH_MP RH_RESONANCE_TANGENT_LIFT_HOM) THEN
  SUBGOAL_THEN
   `FINITE (s:rh_fan_bin->bool) /\
    (!w. w IN s ==> w IN rh_resonance_params_bin p) /\
    (!w. w IN rh_resonance_params_bin p
         ==> rh_resonance_tangent_lift (iota:(E->int)->A) n
               ((z:rh_fan_bin->num->E->int) w) IN
             ring_carrier (rh_resonance_tangent_vec (r:A ring) n) /\
             rh_resonance_tangent_rep q r iota has p l (i + 1) n (z w) IN
             ring_carrier (rh_resonance_tangent_vec r n) /\
             rh_resonance_tangent_rem q r iota has p l (i + 1) n (z w) IN
             ring_carrier (rh_resonance_tangent_vec r n))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; SUBSET; RH_RESONANCE_TANGENT_MULTIPLY_FINITE_BIN;
                  RH_RESONANCE_TANGENT_REP_IN;
                  RH_RESONANCE_TANGENT_SPLIT_LIFT_IN];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM th;
                                     RH_RESONANCE_TANGENT_MULTIPLY_FINITE_BIN]) THEN
  REWRITE_TAC[o_DEF] THEN
  SUBGOAL_THEN
   `rh_resonance_params_bin p = (rh_resonance_params_bin p DIFF s) UNION s`
  (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o LAND_CONV o RATOR_CONV o
                              RAND_CONV) [th]) THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_UNION; FINITE_DIFF; RING_SUM; GSYM RING_SUM_SUB;
    RH_RESONANCE_TANGENT_MULTIPLY_FINITE_BIN;
    SET_RULE `DISJOINT (t DIFF s) (s:rh_fan_bin->bool)`;
    RING_RULE `!r a b c:B. a IN ring_carrier r /\ b IN ring_carrier r /\ c IN
    ring_carrier r ==> ring_sub r (ring_add r a b) c = ring_add r a (ring_sub r b
    c)`; GSYM rh_resonance_tangent_rem; rh_resonance_tangent_high] THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_DEEP_ADD THEN
  ASM_REWRITE_TAC[RING_SUM] THEN CONJ_TAC THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_DEEP_SUM THEN
  ASM_SIMP_TAC[FINITE_DIFF; RH_RESONANCE_TANGENT_MULTIPLY_FINITE_BIN] THEN
  X_GEN_TAC `w:rh_fan_bin` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM rh_resonance_tangent_high] THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_HIGH_RESTRICT;
      RH_RESONANCE_TANGENT_MULTIPLY_OFF_ROUTED];
    RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_HIGH_RESTRICT THEN
    EXISTS_TAC `rh_resonance_tangent_strip p l (i + 1)` THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RH_RESONANCE_TANGENT_READY_REM_HIGH];
      TRANS_TAC SUBSET_TRANS `rh_resonance_tangent_zone p l (i + 1)` THEN
      ASM_SIMP_TAC[RH_RESONANCE_TANGENT_ZONE_STRIP; SUBSET;
        rh_resonance_tangent_routed; IN_ELIM_THM]]]);;

let RH_RESONANCE_TANGENT_MULTIPLY = prove
 (`!q (Es:E->bool) (r:A ring) iota has (p:num#real) (l:real#real#real) i n
    x y (z:rh_fan_bin->num->E->int) b c s.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        b IN rh_resonance_params_bin p /\ c IN rh_resonance_params_bin p /\
        x IN ring_carrier (rh_resonance_tangent_sig_ring q Es n) /\
        y IN ring_carrier (rh_resonance_tangent_sig_ring q Es n) /\
        (!w. w IN rh_resonance_params_bin p
             ==> z w IN ring_carrier (rh_resonance_tangent_sig_ring q Es n)) /\
        i + 1 <= rh_resonance_params_k p /\
        rh_resonance_tangent_ready q p iota has n 1 x /\
        rh_resonance_tangent_ready q p iota has n i y /\
        rh_resonance_tangent_high p has n (rh_resonance_tangent_lift iota n x)
          (rh_resonance_tangent_off p b) /\
        rh_resonance_tangent_high p has n (rh_resonance_tangent_lift iota n y)
          (rh_resonance_tangent_off p c) /\
        rh_resonance_tangent_tight p l has 1 n
          (rh_resonance_tangent_rep q r iota has p l 1 n x)
          (rh_resonance_tangent_down p) /\
        rh_resonance_tangent_tight p l has i n
          (rh_resonance_tangent_rep q r iota has p l i n y)
          (rh_resonance_tangent_up p) /\
        s SUBSET rh_resonance_params_bin p /\
        (!w. w IN rh_resonance_params_bin p
             ==> (w IN s <=> rh_resonance_params_bin_retain p b c w (i + 1))) /\
        (!w. w IN s ==> rh_resonance_tangent_ready q p iota has n (i + 1) (z w)) /\
        (!w. w IN rh_resonance_params_bin p
             ==> rh_resonance_tangent_high p has n
                   (rh_resonance_tangent_lift iota n (z w))
                   (rh_resonance_tangent_off p w)) /\
        ring_sum (rh_resonance_tangent_sig_ring q Es n)
          (rh_resonance_params_bin p) z =
        ring_mul (rh_resonance_tangent_sig_ring q Es n) x y
        ==> rh_resonance_tangent_cong r p l has (i + 1) n
              (ring_sum (rh_resonance_tangent_vec r n) s
                 (\w. rh_resonance_tangent_rep q r iota has p l (i + 1) n (z w)))
              (ring_mul (rh_resonance_tangent_vec r n)
                 (rh_resonance_tangent_rep q r iota has p l 1 n x)
                 (rh_resonance_tangent_rep q r iota has p l i n y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `1 <= i /\ FINITE (s:rh_fan_bin->bool) /\
    (!w. w IN s ==> w IN rh_resonance_params_bin p) /\
    (!w. w IN s
         ==> rh_resonance_tangent_rep q (r:A ring) (iota:(E->int)->A) has p l
               (i + 1) n ((z:rh_fan_bin->num->E->int) w) IN
             ring_carrier (rh_resonance_tangent_vec r n))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_resonance_tangent_ready; FINITE_SUBSET; SUBSET;
                  RH_RESONANCE_TANGENT_MULTIPLY_FINITE_BIN;
                  RH_RESONANCE_TANGENT_REP_IN];
    ALL_TAC] THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_TIGHT_PATCH THEN
  EXISTS_TAC `rh_resonance_tangent_routed p l i b c` THEN
  ASM_SIMP_TAC[RING_SUM; RING_MUL; RH_RESONANCE_TANGENT_REP_IN] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_TIGHT_SUM; RH_RESONANCE_TANGENT_TIGHT_ENLARGE;
      RH_RESONANCE_TANGENT_READY_SECTOR;
      RH_RESONANCE_TANGENT_MULTIPLY_SECTOR_ROUTED];
    SUBST1_TAC(ARITH_RULE `i + 1 = 1 + i`) THEN
    RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_TIGHT_MUL THEN
    MAP_EVERY EXISTS_TAC
     [`(rh_resonance_tangent_zone p l 1 INTER
        rh_resonance_params_bin_sector p b) INTER rh_resonance_tangent_down p`;
      `(rh_resonance_tangent_zone p l i INTER
        rh_resonance_params_bin_sector p c) INTER rh_resonance_tangent_up p`] THEN
    ASM_SIMP_TAC[RH_RESONANCE_TANGENT_REP_IN] THEN REPEAT CONJ_TAC THENL
     [RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_TIGHT_INTER THEN
      ASM_SIMP_TAC[RH_RESONANCE_TANGENT_REP_IN;
                   RH_RESONANCE_TANGENT_READY_SECTOR];
      RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_TIGHT_INTER THEN
      ASM_SIMP_TAC[RH_RESONANCE_TANGENT_REP_IN;
                   RH_RESONANCE_TANGENT_READY_SECTOR];
      ASM_MESON_TAC[RH_RESONANCE_TANGENT_MULTIPLY_ADD_ROUTED]];
    REWRITE_TAC[rh_resonance_tangent_routed; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RH_RESONANCE_TANGENT_ZONE_PAID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_resonance_tangent_lift (iota:(E->int)->A) n
      (ring_mul (rh_resonance_tangent_sig_ring q Es n) x y) IN
    ring_carrier (rh_resonance_tangent_vec (r:A ring) n)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_SPLIT_LIFT_IN; RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
    [`rh_resonance_tangent_vec (r:A ring) n`;
     `ring_sum (rh_resonance_tangent_vec (r:A ring) n) s
        (\w. rh_resonance_tangent_rep q r (iota:(E->int)->A) has p l (i + 1) n
               ((z:rh_fan_bin->num->E->int) w))`;
     `ring_mul (rh_resonance_tangent_vec (r:A ring) n)
        (rh_resonance_tangent_rep q (r:A ring) (iota:(E->int)->A) has p l 1 n
           (x:num->E->int))
        (rh_resonance_tangent_rep q r iota has p l i n (y:num->E->int))`;
     `rh_resonance_tangent_lift (iota:(E->int)->A) n
        (ring_mul (rh_resonance_tangent_sig_ring q Es n) x y)`;
     `rh_resonance_tangent_lift (iota:(E->int)->A) n
        (ring_mul (rh_resonance_tangent_sig_ring q Es n) x y)`]
    RH_RESONANCE_TANGENT_MULTIPLY_RING_LEMMA) THEN
  ASM_SIMP_TAC[RING_SUM; RING_MUL; RH_RESONANCE_TANGENT_REP_IN] THEN
  DISCH_THEN(SUBST1_TAC o el 0 o CONJUNCTS) THEN
  REWRITE_TAC[rh_resonance_tangent_high] THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_DEEP_SUB THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUM; RING_MUL; RH_RESONANCE_TANGENT_REP_IN;
    GSYM rh_resonance_tangent_high] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[RH_RESONANCE_TANGENT_MULTIPLY_PRODUCT_HIGH];
    UNDISCH_TAC
     `ring_sum (rh_resonance_tangent_sig_ring q Es n)
        (rh_resonance_params_bin p) (z:rh_fan_bin->num->E->int) =
      ring_mul (rh_resonance_tangent_sig_ring q Es n) x y` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RH_RESONANCE_TANGENT_MULTIPLY_SUM_HIGH]]);;
