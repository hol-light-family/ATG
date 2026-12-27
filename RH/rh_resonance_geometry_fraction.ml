(* ========================================================================= *)
(* Geometry of the horizontal fraction test (the definition of retention in  *)
(* the ERH paper). For separated bins the retention ratio is stable: if      *)
(* some triple in the bins is good, every triple satisfies the estimate      *)
(* with twice the tolerance (RH_RESONANCE_PARAMS_BIN_RETAIN_STABLE). Hence   *)
(* when two input momenta in those sectors (or very small) sum to a          *)
(* momentum in the retained output sector, each factor receives nearly the   *)
(* desired horizontal momentum (_BIN_RETAIN_PIN_OF_NEAR); conversely a       *)
(* horizontal fraction within tolerance gives retention (_BIN_RETAIN,        *)
(* _BIN_EXISTS_RETAIN).                                                      *)
(*                                                                           *)
(* Encoding (RH/rh_resonance_geometry_bins.ml and                            *)
(* RH/rh_resonance_geometry_bin_geometry.ml). Pulse parameters p:num#real    *)
(* with rh_resonance_params q p; the bins of p are the set                   *)
(* rh_resonance_params_bin p of rh_fan_bin, with the functions               *)
(* rh_resonance_params_bin_reg, _bin_i p, _bin_sector p, _bin_accept_x p,    *)
(* _bin_accept_y p, _bin_retain p; the scales g, chi, W, B are               *)
(* rh_resonance_params_g, _chi, _w, _b; the slope of a point is              *)
(* rh_resonance_slope; the coordinates of P are P$1, P$2; casts of           *)
(* naturals are &n.                                                          *)
(* The theorems assume rh_resonance_params q p and bins in                   *)
(* rh_resonance_params_bin p. The bounds on the parameters come from         *)
(* RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS of                                    *)
(* RH/rh_resonance_geometry_tactic.ml. RH_RESONANCE_PARAMS_BIN_NEAR_SECTOR   *)
(* and _BIN_RETAIN_NEAR_HORIZONTAL are lemmas for _BIN_RETAIN_PIN_OF_NEAR.   *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_geometry_bin_geometry.ml";;
needs "RH/rh_resonance_geometry_tactic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The gap between accepted input bins and stability of retention.           *)
(* ------------------------------------------------------------------------- *)

let RH_FRACTION_INV_LEMMA = prove
 (`!B c m n.
        &1 <= B /\ n <= m /\ &0 <= c /\ c * B pow n <= B pow m
        ==> c * inv(B pow m) <= inv(B pow n)`,
  ASM_SMT_TAC[REAL_POW_LT; real_div; REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ]);;

let RH_FRACTION_GAP_POW = prove
 (`!B c m n. &10 pow 4 <= B /\ m < n /\ &0 <= c /\ c <= &10 pow 4
             ==> c * B pow m <= B pow n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(n:num) = m + (n - m)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[REAL_POW_ADD]] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `B:real` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
  MATCH_MP_TAC REAL_POW_MONO THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_ARITH_TAC]);;

let RH_FRACTION_GAP_INV = prove
 (`!B c m n. &10 pow 4 <= B /\ n < m /\ &0 <= c /\ c <= &10 pow 4
             ==> c * inv(B pow m) <= inv(B pow n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_FRACTION_INV_LEMMA THEN
  ASM_SIMP_TAC[RH_FRACTION_GAP_POW; LT_IMP_LE] THEN ASM_REAL_ARITH_TAC);;

let RH_FRACTION_POW_DIV = prove
 (`!B m n. ~(B = &0) /\ m <= n
           ==> B pow n * inv(B pow m) = B pow (n - m) /\
               inv(B pow n) * B pow m = inv(B pow (n - m))`,
  ASM_SMT_TAC[REAL_POW_SUB; REAL_INV_MUL; REAL_INV_INV]);;

let RH_FRACTION_PULSE_LEMMA = prove
 (`!q p. rh_resonance_params q p
         ==> &0 < rh_resonance_params_g p /\
             &0 < rh_resonance_params_wf p /\
             &0 < rh_resonance_params_chi p /\
             rh_resonance_params_chi p <= &1 /\
             &6 * rh_resonance_params_wf p <=
             rh_resonance_params_chi p * rh_resonance_params_g p /\
             (&1 + rh_resonance_params_u p) * rh_resonance_params_b p pow 4 <=
             rh_resonance_params_w p * inv(rh_resonance_params_b p pow 300) /\
             &2 * rh_resonance_params_chi p * rh_resonance_params_b p pow 2 +
             &2 * inv(rh_resonance_params_b p pow 300) /
             rh_resonance_params_g p <= inv(rh_resonance_params_b p pow 8)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS) THEN
  REWRITE_TAC[rh_resonance_params_g; rh_resonance_params_wf;
              rh_resonance_params_chi; rh_resonance_params_u;
              rh_resonance_params_w] THEN
  ABBREV_TAC `B = rh_resonance_params_b p` THEN
  SUBGOAL_THEN `~(B = &0) /\ &1 <= B` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `&10 pow 4 <= B` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!k. &0 < B pow k` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_INV_EQ] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_INV_LE_1; REAL_POW_LE_1];
    ASM_SMT_TAC[REAL_INV_MUL; REAL_POW_ADD; RH_FRACTION_GAP_INV];
    MP_TAC(SPECL [`B:real`; `300`; `5000`] RH_FRACTION_POW_DIV) THEN
    MP_TAC(SPECL [`B:real`; `&2`; `134`; `4700`] RH_FRACTION_GAP_POW) THEN
    MP_TAC(SPECL [`B:real`; `4`; `130`] REAL_POW_ADD) THEN
    MP_TAC(SPECL [`B:real`; `&1`; `4`; `134`] RH_FRACTION_GAP_POW) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC;
    REWRITE_TAC[real_div; REAL_INV_INV] THEN
    MP_TAC(SPECL [`B:real`; `2`; `12`] RH_FRACTION_POW_DIV) THEN
    MP_TAC(SPECL [`B:real`; `200`; `300`] RH_FRACTION_POW_DIV) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`B:real`; `&4`; `10`; `8`] RH_FRACTION_GAP_INV) THEN
    MP_TAC(SPECL [`B:real`; `&4`; `100`; `8`] RH_FRACTION_GAP_INV) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC]);;

let RH_RESONANCE_PARAMS_BIN_GAP = prove
 (`!q p x y a b.
        rh_resonance_params q p /\
        rh_resonance_params_bin_accept_x p x /\
        rh_resonance_params_bin_accept_y p y /\
        a IN rh_resonance_params_bin_i p x /\
        b IN rh_resonance_params_bin_i p y
        ==> rh_resonance_params_g p <= b - a`,
  ASM_SMT_TAC[rh_resonance_params_bin_accept_x; rh_resonance_params_bin_accept_y;
    rh_resonance_params_bin_i; IN_REAL_INTERVAL; RH_RESONANCE_PARAMS_G_POS]);;

let RH_RESONANCE_PARAMS_BIN_RETAIN_REG = prove
 (`!p x y w n.
        rh_resonance_params_bin_retain p x y w n
        ==> rh_resonance_params_bin_reg x /\ rh_resonance_params_bin_reg y /\
            rh_resonance_params_bin_reg w`,
  ASM_SIMP_TAC[rh_resonance_params_bin_retain; rh_resonance_params_bin_accept_x;
    rh_resonance_params_bin_accept_y]);;

let RH_FRACTION_ABS_MUL_LEMMA = prove
 (`!r u c e. abs r <= c /\ abs u <= e ==> abs(r * u) <= c * e`,
  ASM_SIMP_TAC[REAL_ABS_MUL; REAL_LE_MUL2; REAL_ABS_POS]);;

let RH_FRACTION_INV_N_LEMMA = prove
 (`!n. abs(&1 / &n) <= &1`,
  ASM_SMT_TAC[real_div; REAL_ABS_0; REAL_ABS_INV; REAL_INV_LE_1; REAL_OF_NUM_LE]);;

let RH_RESONANCE_PARAMS_BIN_RETAIN_STABLE = prove
 (`!q p x y w n a b c.
        rh_resonance_params q p /\
        x IN rh_resonance_params_bin p /\ y IN rh_resonance_params_bin p /\
        w IN rh_resonance_params_bin p /\
        rh_resonance_params_bin_retain p x y w n /\
        a IN rh_resonance_params_bin_i p x /\
        b IN rh_resonance_params_bin_i p y /\
        c IN rh_resonance_params_bin_i p w
        ==> abs((b - c) / (b - a) - &1 / &n) <=
            &2 * rh_resonance_params_chi p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_FRACTION_PULSE_LEMMA) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_BIN_RETAIN_REG) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [rh_resonance_params_bin_retain]) THEN
  MAP_EVERY (fun (u,v) ->
    MP_TAC(SPECL [`q:num`; `p:num#real`; `x:rh_fan_bin`; `y:rh_fan_bin`;
                  u; v] RH_RESONANCE_PARAMS_BIN_GAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [`a:real`,`b:real`; `a':real`,`b':real`] THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `y:rh_fan_bin`; `b:real`; `b':real`]
               RH_RESONANCE_PARAMS_BIN_REG_DIST_LE) THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `x:rh_fan_bin`; `a:real`; `a':real`]
               RH_RESONANCE_PARAMS_BIN_REG_DIST_LE) THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `w:rh_fan_bin`; `c:real`; `c':real`]
               RH_RESONANCE_PARAMS_BIN_REG_DIST_LE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `r = (b' - c') / (b' - a')` THEN
  SUBGOAL_THEN `abs r <= &2` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_FRACTION_INV_N_LEMMA];
    ALL_TAC] THEN
  SUBGOAL_THEN `r * (b' - a') = b' - c'` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN UNDISCH_TAC `rh_resonance_params_g p <= b' - a'` THEN
    UNDISCH_TAC `&0 < rh_resonance_params_g p` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((b - c) / (b - a) - r) <= rh_resonance_params_chi p`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < b - a` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(b - c) / (b - a) - r =
                  ((b - b') - (c - c') - r * ((b - b') - (a - a'))) / (b - a)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `r * (b' - a') = b' - c'` THEN
      UNDISCH_TAC `&0 < b - a` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`;
                 REAL_LE_LDIV_EQ] THEN
    TRANS_TAC REAL_LE_TRANS `&6 * rh_resonance_params_wf p` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RH_FRACTION_ABS_MUL_LEMMA];
      ASM_SMT_TAC[REAL_LE_TRANS; REAL_LE_LMUL]];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Pinning the horizontal momenta.                                           *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_PARAMS_BIN_NEAR_SECTOR = prove
 (`!q p x (X:real^2).
        rh_resonance_params q p /\ x IN rh_resonance_params_bin p /\
        rh_resonance_params_bin_reg x /\
        (X IN rh_resonance_params_bin_sector p x \/
         rh_resonance_params_w p * norm X <= rh_resonance_params_b p pow 4)
        ==> ?a. a IN rh_resonance_params_bin_i p x /\
                abs(X$2 - a * X$1) <= inv(rh_resonance_params_b p pow 300)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_FRACTION_PULSE_LEMMA) THEN
  SUBGOAL_THEN `&0 < inv(rh_resonance_params_b p pow 300)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_INV; REAL_POW_LT; RH_RESONANCE_PARAMS_B_POS];
    ALL_TAC] THEN
  STRIP_TAC THENL
   [MP_TAC(SPECL [`q:num`; `p:num#real`; `x:rh_fan_bin`; `X:real^2`]
                 RH_RESONANCE_PARAMS_BIN_REG_SECTOR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC `rh_resonance_slope X` THEN ASM_SMT_TAC[rh_resonance_slope;
      REAL_DIV_RMUL];
    EXISTS_TAC `rh_resonance_params_bin_lo p x` THEN
    SUBGOAL_THEN
     `rh_resonance_params_bin_lo p x IN rh_resonance_params_bin_i p x`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[rh_resonance_params_bin_i; IN_REAL_INTERVAL;
       RH_RESONANCE_PARAMS_BIN_REG_LO_LT_HI];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(SPECL [`q:num`; `p:num#real`; `x:rh_fan_bin`;
                  `rh_resonance_params_bin_lo p x`]
                 RH_RESONANCE_PARAMS_BIN_REG_ABS_LE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `abs((X:real^2)$1) <= norm X /\ abs(X$2) <= norm X`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[COMPONENT_LE_NORM];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < rh_resonance_params_w p` ASSUME_TAC THENL
     [ASM_MESON_TAC[RH_RESONANCE_PARAMS_W_POS]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(&1 + rh_resonance_params_u p) * norm(X:real^2)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RH_FRACTION_ABS_MUL_LEMMA];
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_TRANS; REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ]]);;

let RH_RESONANCE_PARAMS_BIN_RETAIN_NEAR_HORIZONTAL = prove
 (`!q p x y w n (X:real^2) (Y:real^2) (P:real^2).
        rh_resonance_params q p /\
        x IN rh_resonance_params_bin p /\ y IN rh_resonance_params_bin p /\
        w IN rh_resonance_params_bin p /\
        rh_resonance_params_bin_retain p x y w n /\
        (X IN rh_resonance_params_bin_sector p x \/
         rh_resonance_params_w p * norm X <= rh_resonance_params_b p pow 4) /\
        (Y IN rh_resonance_params_bin_sector p y \/
         rh_resonance_params_w p * norm Y <= rh_resonance_params_b p pow 4) /\
        X + Y = P /\ &0 < P$1 /\ P$1 <= rh_resonance_params_b p pow 2 /\
        rh_resonance_slope P IN rh_resonance_params_bin_i p w
        ==> abs(X$1 - P$1 / &n) <= inv(rh_resonance_params_b p pow 8)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_FRACTION_PULSE_LEMMA) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_BIN_RETAIN_REG) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_PARAMS_BIN_NEAR_SECTOR) THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `y:rh_fan_bin`; `Y:real^2`]
               RH_RESONANCE_PARAMS_BIN_NEAR_SECTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [rh_resonance_params_bin_retain]) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_PARAMS_BIN_GAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < b - a` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `X$1 - P$1 / &n =
    ((b - rh_resonance_slope P) / (b - a) - &1 / &n) * P$1 +
    (((X:real^2)$2 - a * X$1) + ((Y:real^2)$2 - b * Y$1)) / (b - a)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    REWRITE_TAC[rh_resonance_slope; VECTOR_ADD_COMPONENT] THEN
    UNDISCH_TAC `&0 < b - a` THEN
    UNDISCH_TAC `&0 < ((X:real^2) + Y)$1` THEN
    REWRITE_TAC[VECTOR_ADD_COMPONENT] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&2 * rh_resonance_params_chi p * rh_resonance_params_b p
    pow 2 + &2 * inv(rh_resonance_params_b p pow 300) / rh_resonance_params_g p`
    THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `abs u <= a /\ abs v <= b ==> abs(u + v) <= a + b`) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_ABS_MUL; REAL_MUL_ASSOC; REAL_LE_MUL2;
      RH_RESONANCE_PARAMS_BIN_RETAIN_STABLE];
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(&2 * inv(rh_resonance_params_b p pow 300)) / (b - a)` THEN
    ASM_SMT_TAC[real_div; REAL_MUL_ASSOC; REAL_LE_LMUL;
      REAL_LE_INV; REAL_LE_INV2]]);;

let RH_RESONANCE_PARAMS_BIN_RETAIN_PIN_OF_NEAR = prove
 (`!q p x y w d (X:real^2) (Y:real^2) (P:real^2).
        rh_resonance_params q p /\
        x IN rh_resonance_params_bin p /\ y IN rh_resonance_params_bin p /\
        w IN rh_resonance_params_bin p /\
        rh_resonance_params_bin_retain p x y w (d + 1) /\ 0 < d /\
        (X IN rh_resonance_params_bin_sector p x \/
         rh_resonance_params_w p * norm X <= rh_resonance_params_b p pow 4) /\
        (Y IN rh_resonance_params_bin_sector p y \/
         rh_resonance_params_w p * norm Y <= rh_resonance_params_b p pow 4) /\
        X + Y = P /\ &0 < P$1 /\ P$1 <= rh_resonance_params_b p pow 2 /\
        rh_resonance_slope P IN rh_resonance_params_bin_i p w
        ==> abs(X$1 - P$1 / &(d + 1)) <= inv(rh_resonance_params_b p pow 8) /\
            abs(Y$1 / &d - P$1 / &(d + 1)) <=
            inv(rh_resonance_params_b p pow 8)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `x:rh_fan_bin`; `y:rh_fan_bin`;
                `w:rh_fan_bin`; `d + 1`; `X:real^2`; `Y:real^2`; `P:real^2`]
               RH_RESONANCE_PARAMS_BIN_RETAIN_NEAR_HORIZONTAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(X:real^2)$1 + (Y:real^2)$1 = (P:real^2)$1` ASSUME_TAC THENL
   [ASM_SMT_TAC[VECTOR_ADD_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= &d` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(Y:real^2)$1 / &d - (P:real^2)$1 / &(d + 1) =
    --((X:real^2)$1 - P$1 / &(d + 1)) / &d`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    UNDISCH_TAC `(X:real^2)$1 + (Y:real^2)$1 = (P:real^2)$1` THEN
    UNDISCH_TAC `&1 <= &d` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_NEG; REAL_ABS_NUM] THEN
  TRANS_TAC REAL_LE_TRANS `abs((X:real^2)$1 - (P:real^2)$1 / &(d + 1))` THEN
  SUBGOAL_THEN `&0 < &d` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_ABS_POS]);;

(* ------------------------------------------------------------------------- *)
(* Retention from a horizontal fraction within tolerance.                    *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_PARAMS_BIN_RETAIN = prove
 (`!q p x y w n (X:real^2) (Y:real^2) (P:real^2).
        rh_resonance_params q p /\
        x IN rh_resonance_params_bin p /\ y IN rh_resonance_params_bin p /\
        w IN rh_resonance_params_bin p /\
        rh_resonance_params_bin_accept_x p x /\
        rh_resonance_params_bin_accept_y p y /\
        rh_resonance_params_bin_reg w /\
        &0 < X$1 /\ &0 < Y$1 /\ X + Y = P /\
        rh_resonance_slope X IN rh_resonance_params_bin_i p x /\
        rh_resonance_slope Y IN rh_resonance_params_bin_i p y /\
        rh_resonance_slope P IN rh_resonance_params_bin_i p w /\
        abs(X$1 / P$1 - &1 / &n) <= rh_resonance_params_chi p
        ==> rh_resonance_params_bin_retain p x y w n`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[rh_resonance_params_bin_retain] THEN
  MAP_EVERY EXISTS_TAC [`rh_resonance_slope X`; `rh_resonance_slope Y`;
                        `rh_resonance_slope P`] THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `x:rh_fan_bin`; `y:rh_fan_bin`;
                `rh_resonance_slope X`; `rh_resonance_slope Y`]
               RH_RESONANCE_PARAMS_BIN_GAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_G_POS) THEN
  SUBGOAL_THEN
   `(rh_resonance_slope Y - rh_resonance_slope P) /
    (rh_resonance_slope Y - rh_resonance_slope X) = (X:real^2)$1 / (P:real^2)$1`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `~(rh_resonance_slope Y - rh_resonance_slope X = &0)`
  MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[rh_resonance_slope; VECTOR_ADD_COMPONENT] THEN
  UNDISCH_TAC `&0 < (X:real^2)$1` THEN UNDISCH_TAC `&0 < (Y:real^2)$1` THEN
  CONV_TAC REAL_FIELD);;

let RH_RESONANCE_PARAMS_BIN_EXISTS_RETAIN = prove
 (`!q p x y n (X:real^2) (Y:real^2) (P:real^2).
        rh_resonance_params q p /\
        x IN rh_resonance_params_bin p /\ y IN rh_resonance_params_bin p /\
        rh_resonance_params_bin_accept_x p x /\
        rh_resonance_params_bin_accept_y p y /\
        &0 < X$1 /\ &0 < Y$1 /\ X + Y = P /\
        rh_resonance_slope X IN rh_resonance_params_bin_i p x /\
        rh_resonance_slope Y IN rh_resonance_params_bin_i p y /\
        abs(X$1 / P$1 - &1 / &n) <= rh_resonance_params_chi p
        ==> ?w. w IN rh_resonance_params_bin p /\
                rh_resonance_params_bin_retain p x y w n /\
                rh_resonance_slope P IN rh_resonance_params_bin_i p w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs(rh_resonance_slope P) <= rh_resonance_params_u p`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`q:num`; `p:num#real`; `x:rh_fan_bin`;
                  `rh_resonance_slope X`] RH_RESONANCE_PARAMS_BIN_REG_ABS_LE) THEN
    MP_TAC(SPECL [`q:num`; `p:num#real`; `y:rh_fan_bin`;
                  `rh_resonance_slope Y`] RH_RESONANCE_PARAMS_BIN_REG_ABS_LE) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[rh_resonance_params_bin_accept_x;
                                rh_resonance_params_bin_accept_y]) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[rh_resonance_slope; VECTOR_ADD_COMPONENT; REAL_ABS_DIV;
      REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_LDIV_EQ; REAL_LT_ADD] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN ASM_SMT_TAC[RH_RESONANCE_PARAMS_EXISTS_REG_BIN;
    RH_RESONANCE_PARAMS_BIN_RETAIN]);;
