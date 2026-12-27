(* ========================================================================= *)
(* The numerical core of the localization. The affine comparison bound of a  *)
(* tangent is dominated globally, and possible shallowness against it is     *)
(* confined to a zone which is additive in the degree; the degree-zero       *)
(* controller and the buffered zone.                                         *)
(*                                                                           *)
(* Encoding. Pulse parameters (p:num#real with rh_resonance_params q p),     *)
(* scales and psi: RH/rh_resonance_params.ml,                                *)
(* RH/rh_resonance_tangent_psi.ml. A tangent is a triple l:real#real#real    *)
(* with rh_resonance_tangent q p (rh_resonance_params_psi q p) l             *)
(* (RH/rh_resonance_tangent_defs.ml); its components are                     *)
(* rh_resonance_tangent_a l, _c l, _t0 l. The plane is real^2, the           *)
(* coordinates of a point P are P$1, P$2; a degree i enters as the real &i.  *)
(*  - The affine comparison bound, the deviation, the zone, the strip, the   *)
(*    penalty and the buffered zone of l are rh_resonance_tangent_aff p l,   *)
(*    _dev l, _zone p l, _strip p l, _penalty p l, _buffer p l; the          *)
(*    degree-zero controller and its zone are rh_resonance_tangent_ctrl p    *)
(*    and _ctrl_zone p.                                                      *)
(*  - The theorems about l assume rh_resonance_params q p and                *)
(*    rh_resonance_tangent q p (rh_resonance_params_psi q p) l;              *)
(*    RH_RESONANCE_TANGENT_HZ_ONE, _AFF_ADD, _SLOPE_DECOMP and the lemmas    *)
(*    _LOCATE_DEV_EQ, _LOCATE_DEV_LT, _LOCATE_DEV_SHIFT on the deviation     *)
(*    need neither. The lemmas RH_RESONANCE_TANGENT_LOCATE_DEV_EQ,           *)
(*    _LOCATE_DEV_SHIFT, _LOCATE_IN_BAND, _LOCATE_AFF_GLOBAL,                *)
(*    _LOCATE_PENALTY_FAR, _LOCATE_AFF_CTRL, _LOCATE_CTRL_SMALL are          *)
(*    internal.                                                              *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_tangent_psi.ml";;
needs "RH/rh_resonance_geometry_tactic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary numeric lemmas on powers of the pulse base.                     *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_TANGENT_LOCATE_GROW = prove
 (`!B c m n. &10000 <= B /\ m < n /\ c <= &10000 ==> c * B pow m <= B pow n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `B pow n = B pow (n - m) * B pow m` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `B:real` THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
      MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM_ARITH_TAC]];
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC]);;

let RH_RESONANCE_TANGENT_LOCATE_GROW_INV = prove
 (`!B c m n. &10000 <= B /\ m < n /\ c <= &10000
             ==> c * inv(B pow n) <= inv(B pow m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `inv(B pow m) = B pow (n - m) * inv(B pow n)` SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_POW_ADD; REAL_INV_MUL; REAL_MUL_ASSOC; REAL_MUL_RINV;
     REAL_POW_NZ; REAL_MUL_LID];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `B:real` THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
      MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM_ARITH_TAC]];
    ASM_SMT_TAC[REAL_LE_INV; REAL_POW_LE]]);;

let RH_RESONANCE_TANGENT_LOCATE_POW_DIV = prove
 (`!B m n. ~(B = &0) /\ n <= m ==> B pow m * inv(B pow n) = B pow (m - n)`,
  ASM_SMT_TAC[REAL_POW_ADD; REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_POW_NZ;
    REAL_MUL_RID]);;

let RH_RESONANCE_TANGENT_LOCATE_POW_DIV_INV = prove
 (`!B m n. ~(B = &0) /\ m <= n
           ==> B pow m * inv(B pow n) = inv(B pow (n - m))`,
  ASM_SMT_TAC[REAL_POW_ADD; REAL_INV_MUL; REAL_MUL_ASSOC; REAL_MUL_RINV;
    REAL_POW_NZ; REAL_MUL_LID]);;

let rh_resonance_tangent_locate_grow_tac =
  FIRST [MATCH_MP_TAC RH_RESONANCE_TANGENT_LOCATE_GROW;
         MATCH_MP_TAC RH_RESONANCE_TANGENT_LOCATE_GROW_INV] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[];;

let RH_RESONANCE_TANGENT_LOCATE_NUM = prove
 (`!q p. rh_resonance_params q p
         ==> &1 <= rh_resonance_params_b p /\
             &0 < rh_resonance_params_w0 p /\
             &0 < rh_resonance_params_eta p /\
             &0 < rh_resonance_params_zeta p /\
             &0 < rh_resonance_params_kappa p /\
             &0 < rh_resonance_params_t p /\
             &0 < rh_resonance_params_u p /\
             &0 < inv(rh_resonance_params_b p pow 3) /\
             &1 <= rh_resonance_params_t p /\
             &0 <= rh_resonance_params_kappa p * rh_resonance_params_t p /\
             rh_resonance_params_kappa p * rh_resonance_params_t p <= &1 / &2 /\
             rh_resonance_params_kappa p <= &1 /\
             rh_resonance_params_kappa p <= rh_resonance_params_w p /\
             &3 <= rh_resonance_params_w p /\
             rh_resonance_params_zeta p <= &1 /\
             &3 * rh_resonance_params_w0 p <=
             inv(rh_resonance_params_b p pow 3) / &2 /\
             &2 * inv(rh_resonance_params_b p pow 3) <=
             rh_resonance_params_eta p / &2 /\
             rh_resonance_params_b p pow 20 *
             inv(rh_resonance_params_b p pow 3) =
             rh_resonance_params_b p pow 17 /\
             &2 * rh_resonance_params_b p pow 4 <=
             rh_resonance_params_b p pow 17 /\
             rh_resonance_params_b p * inv(rh_resonance_params_b p pow 3)
             <= &1 /\
             rh_resonance_params_b p <= rh_resonance_params_b p pow 20 /\
             rh_resonance_params_b p * &q <= rh_resonance_params_b p pow 2 /\
             rh_resonance_params_b p pow 2 + &3 <=
             rh_resonance_params_b p pow 17 /\
             &(rh_resonance_params_k p) <= rh_resonance_params_b p /\
             rh_resonance_params_zeta p <=
             rh_resonance_params_kappa p * rh_resonance_params_u p /\
             &4 <= rh_resonance_params_b p pow 6000 /\
             &2 * rh_resonance_params_zeta p <= rh_resonance_params_b p pow 4 /\
             rh_resonance_params_b p pow 4 <=
             rh_resonance_params_b p pow 6000 * rh_resonance_params_w0 p /\
             &2 * rh_resonance_params_b p pow 4 <=
             rh_resonance_params_b p pow 6000 /\
             &1 + rh_resonance_params_b p pow 2 + rh_resonance_params_zeta p <=
             rh_resonance_params_b p pow 4`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS) THEN
  SUBGOAL_THEN `&10000 <= rh_resonance_params_b p` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[rh_resonance_params_w0; rh_resonance_params_eta;
              rh_resonance_params_zeta; rh_resonance_params_kappa;
              rh_resonance_params_sigma; rh_resonance_params_t;
              rh_resonance_params_u; rh_resonance_params_w] THEN
  ABBREV_TAC `B = rh_resonance_params_b p` THEN
  SUBGOAL_THEN `~(B = &0) /\ &0 < B /\ &1 <= B` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!n. &0 < B pow n /\ &0 < inv(B pow n) /\
                    &0 <= B pow n /\ &0 <= inv(B pow n)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LT; REAL_LT_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `inv(B pow 45) / B pow 120 = inv(B pow 165)` SUBST1_TAC THENL
   [ASM_SMT_TAC[real_div; REAL_INV_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `inv(B pow 165) * B pow 120 = inv(B pow 45)` SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_LOCATE_POW_DIV_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `inv(B pow 165) * B pow 130 = inv(B pow 35)` SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_LOCATE_POW_DIV_INV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_RESONANCE_TANGENT_LOCATE_POW_DIV; ARITH] THEN
  SUBGOAL_THEN `B * inv(B pow 3) = inv(B pow 2)` SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_POW_1; RH_RESONANCE_TANGENT_LOCATE_POW_DIV_INV];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
                       [rh_resonance_tangent_locate_grow_tac; ALL_TAC])
   [`&2 * inv(B pow 45) <= inv(B pow 0)`;
    `&1 * inv(B pow 165) <= inv(B pow 0)`;
    `&3 * B pow 0 <= B pow 5000`;
    `&1 * inv(B pow 40) <= inv(B pow 0)`;
    `&6 * inv(B pow 15) <= inv(B pow 3)`;
    `&4 * inv(B pow 3) <= inv(B pow 2)`;
    `&2 * B pow 4 <= B pow 17`;
    `&1 * inv(B pow 2) <= inv(B pow 0)`;
    `&1 * B pow 1 <= B pow 20`;
    `&4 * B pow 2 <= B pow 17`;
    `&1 * inv(B pow 40) <= inv(B pow 35)`;
    `&4 * B pow 0 <= B pow 6000`;
    `&2 * B pow 0 <= B pow 4`;
    `&1 * B pow 4 <= B pow 5985`;
    `&2 * B pow 4 <= B pow 6000`;
    `&3 * B pow 2 <= B pow 4`;
    `&1 * B pow 0 <= B pow 2`;
    `&1 * B pow 0 <= B pow 120`] THEN
  ASM_SMT_TAC[REAL_POW_2; REAL_LE_LMUL]);;

let RH_RESONANCE_TANGENT_LOCATE_TANGENT = prove
 (`!q p (l:real#real#real).
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l
        ==> &1 + rh_resonance_params_eta p <= rh_resonance_tangent_t0 l /\
            rh_resonance_tangent_t0 l <= &q - rh_resonance_params_eta p /\
            &0 <= rh_resonance_tangent_a l /\ rh_resonance_tangent_a l <= &1 /\
            rh_resonance_tangent_c l <= &0 /\
            (!t. &1 <= t /\ t <= &q
                 ==> rh_resonance_tangent_a l * t + rh_resonance_tangent_c l <=
                     rh_resonance_params_psi q p t) /\
            (!t. &1 <= t /\ t <= &q /\
                 rh_resonance_params_w0 p <= abs(t - rh_resonance_tangent_t0 l)
                 ==> rh_resonance_tangent_a l * t + rh_resonance_tangent_c l +
                     rh_resonance_params_zeta p <=
                     rh_resonance_params_psi q p t) /\
            (!t. &1 <= t /\ t <= &q ==> rh_resonance_params_psi q p t <= &q)`,
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_PSI_COVER; rh_resonance_tangent;
    rh_resonance_tangent_cover; IN_REAL_INTERVAL]);;

(* ------------------------------------------------------------------------- *)
(* The affine bound, the deviation, zones, strips and penalties.             *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_tangent_aff = new_definition
 `rh_resonance_tangent_aff (p:num#real) (l:real#real#real) (i:num)
                           (P:real^2) =
    rh_resonance_tangent_a l * P$1 + &i * rh_resonance_tangent_c l -
    rh_resonance_params_kappa p * (&2 * rh_resonance_params_t p * P$1 + P$2)`;;

let rh_resonance_tangent_dev = new_definition
 `rh_resonance_tangent_dev (l:real#real#real) (i:num) (P:real^2) =
    abs(P$1 / &i - rh_resonance_tangent_t0 l)`;;

let rh_resonance_tangent_zone = new_definition
 `rh_resonance_tangent_zone (p:num#real) (l:real#real#real) (i:num) =
    {P:real^2 | rh_resonance_tangent_dev l i P < rh_resonance_params_w0 p /\
                --(&2 * rh_resonance_params_t p) * P$1 <= P$2 /\
                P$2 < rh_resonance_params_u p * P$1}`;;

let rh_resonance_tangent_strip = new_definition
 `rh_resonance_tangent_strip (p:num#real) (l:real#real#real) (i:num) =
    {P:real^2 | rh_resonance_tangent_dev l i P <=
                inv(rh_resonance_params_b p pow 3) / &2}`;;

let rh_resonance_tangent_penalty = new_definition
 `rh_resonance_tangent_penalty (p:num#real) (l:real#real#real) (i:num)
                               (P:real^2) =
    rh_resonance_params_b p pow 20 *
    (rh_resonance_tangent_dev l i P - inv(rh_resonance_params_b p pow 3))`;;

let RH_RESONANCE_TANGENT_LOCATE_DEV_EQ = prove
 (`!(l:real#real#real) i (P:real^2).
        1 <= i
        ==> rh_resonance_tangent_dev l i P =
            abs(P$1 - &i * rh_resonance_tangent_t0 l) / &i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_tangent_dev] THEN
  SUBGOAL_THEN `&0 < &i` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(P:real^2)$1 / &i - rh_resonance_tangent_t0 l =
                (P$1 - &i * rh_resonance_tangent_t0 l) / &i`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < &i` THEN CONV_TAC REAL_FIELD;
    REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_NUM]]);;

let RH_RESONANCE_TANGENT_LOCATE_DEV_LT = prove
 (`!(l:real#real#real) i (P:real^2) e.
        1 <= i
        ==> (rh_resonance_tangent_dev l i P < e <=>
             abs(P$1 - &i * rh_resonance_tangent_t0 l) < e * &i) /\
            (rh_resonance_tangent_dev l i P <= e <=>
             abs(P$1 - &i * rh_resonance_tangent_t0 l) <= e * &i)`,
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_LOCATE_DEV_EQ; REAL_LT_LDIV_EQ;
    REAL_LE_LDIV_EQ]);;

let RH_RESONANCE_TANGENT_LOCATE_DEV_SHIFT = prove
 (`!(l:real#real#real) i (P:real^2) Q.
        1 <= i
        ==> abs(rh_resonance_tangent_dev l i (P + Q) -
                rh_resonance_tangent_dev l i Q) <= abs(P$1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &i /\ &1 <= &i` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((P:real^2)$1 / &i) <= abs(P$1)` MP_TAC THENL
   [ASM_SMT_TAC[REAL_ABS_DIV; REAL_ABS_NUM; REAL_LE_LDIV_EQ; REAL_MUL_RID;
                REAL_LE_LMUL; REAL_ABS_POS];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_resonance_tangent_dev; VECTOR_ADD_COMPONENT; real_div]);;

let RH_RESONANCE_TANGENT_AFF_ADD = prove
 (`!(p:num#real) (l:real#real#real) i j (P:real^2) Q.
        rh_resonance_tangent_aff p l (i + j) (P + Q) =
        rh_resonance_tangent_aff p l i P + rh_resonance_tangent_aff p l j Q`,
  REWRITE_TAC[rh_resonance_tangent_aff; VECTOR_ADD_COMPONENT;
              GSYM REAL_OF_NUM_ADD] THEN
  REAL_ARITH_TAC);;

let RH_RESONANCE_TANGENT_ADD_MEM_ZONE = prove
 (`!q p (l:real#real#real) i j (P:real^2) Q.
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        1 <= i /\ 1 <= j /\
        P IN rh_resonance_tangent_zone p l i /\
        Q IN rh_resonance_tangent_zone p l j
        ==> P + Q IN rh_resonance_tangent_zone p l (i + j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= i + j` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `(Q:real^2) IN rh_resonance_tangent_zone p l j` THEN
  UNDISCH_TAC `(P:real^2) IN rh_resonance_tangent_zone p l i` THEN
  ASM_SIMP_TAC[rh_resonance_tangent_zone; IN_ELIM_THM;
               RH_RESONANCE_TANGENT_LOCATE_DEV_LT; VECTOR_ADD_COMPONENT;
               GSYM REAL_OF_NUM_ADD] THEN
  REAL_ARITH_TAC);;

let RH_RESONANCE_TANGENT_ZONE_STRIP = prove
 (`!q p (l:real#real#real) i.
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l
        ==> rh_resonance_tangent_zone p l i SUBSET
            rh_resonance_tangent_strip p l i`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_LOCATE_NUM) THEN
  REWRITE_TAC[SUBSET; rh_resonance_tangent_zone; rh_resonance_tangent_strip;
              IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC);;

let RH_RESONANCE_TANGENT_LOCATE_IN_BAND = prove
 (`!q p (l:real#real#real) i (P:real^2).
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        rh_resonance_tangent_dev l i P < &2 * inv(rh_resonance_params_b p pow 3)
        ==> P$1 / &i IN real_interval[&1 + rh_resonance_params_eta p / &2,
                                      &q - rh_resonance_params_eta p / &2]`,
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_LOCATE_NUM; RH_RESONANCE_TANGENT_LOCATE_TANGENT;
    rh_resonance_tangent_dev; IN_REAL_INTERVAL]);;

let RH_RESONANCE_TANGENT_ZONE_BAND = prove
 (`!q p (l:real#real#real) i (P:real^2).
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        P IN rh_resonance_tangent_zone p l i
        ==> P$1 / &i IN real_interval[&1,&q]`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_LOCATE_NUM) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_LOCATE_IN_BAND) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `(P:real^2) IN rh_resonance_tangent_zone p l i` THEN
    REWRITE_TAC[rh_resonance_tangent_zone; IN_ELIM_THM] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC]);;

let RH_RESONANCE_TANGENT_STRIP_PENALTY = prove
 (`!q p (l:real#real#real) i (P:real^2).
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        P IN rh_resonance_tangent_strip p l i
        ==> rh_resonance_params_b p pow 4 <=
            --(rh_resonance_tangent_penalty p l i P)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_LOCATE_NUM) THEN
  UNDISCH_TAC `(P:real^2) IN rh_resonance_tangent_strip p l i` THEN
  REWRITE_TAC[rh_resonance_tangent_strip; rh_resonance_tangent_penalty;
              IN_ELIM_THM] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `rh_resonance_params_b p pow 20 *
    (inv(rh_resonance_params_b p pow 3) / &2) <=
    rh_resonance_params_b p pow 20 *
    (inv(rh_resonance_params_b p pow 3) - rh_resonance_tangent_dev l i P)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

let RH_RESONANCE_TANGENT_HZ_ONE = prove
 (`!i x. 1 <= i /\ &1 <= x / &i ==> &1 <= x`,
  ASM_SMT_TAC[REAL_LE_RDIV_EQ]);;

let RH_RESONANCE_TANGENT_ZONE_ONE = prove
 (`!q p (l:real#real#real) i (P:real^2).
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        1 <= i /\ P IN rh_resonance_tangent_zone p l i
        ==> &1 <= P$1`,
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_HZ_ONE; RH_RESONANCE_TANGENT_ZONE_BAND;
    IN_REAL_INTERVAL]);;

let RH_RESONANCE_TANGENT_SLOPE_DECOMP = prove
 (`!(p:num#real) (l:real#real#real) i (P:real^2).
        1 <= i
        ==> rh_resonance_tangent_aff p l i P =
            &i * (rh_resonance_tangent_a l * (P$1 / &i) +
                  rh_resonance_tangent_c l) -
            rh_resonance_params_kappa p *
            (&2 * rh_resonance_params_t p * P$1 + P$2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_tangent_aff] THEN
  SUBGOAL_THEN `&0 < &i` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let RH_RESONANCE_TANGENT_ZONE_AFF = prove
 (`!q p (l:real#real#real) i (P:real^2).
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        1 <= i /\ i <= rh_resonance_params_k p /\
        P IN rh_resonance_tangent_zone p l i
        ==> rh_resonance_tangent_aff p l i P <= rh_resonance_params_b p pow 2`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_LOCATE_NUM) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_ZONE_BAND) THEN
  ASM_SIMP_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  UNDISCH_TAC `(P:real^2) IN rh_resonance_tangent_zone p l i` THEN
  REWRITE_TAC[rh_resonance_tangent_zone; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_RESONANCE_TANGENT_SLOPE_DECOMP] THEN
  ABBREV_TAC `x = (P:real^2)$1 / &i` THEN
  SUBGOAL_THEN
   `&i * (rh_resonance_tangent_a l * x + rh_resonance_tangent_c l) <=
    &i * &q`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; RH_RESONANCE_TANGENT_LOCATE_TANGENT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= rh_resonance_params_kappa p *
          (&2 * rh_resonance_params_t p * (P:real^2)$1 + P$2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&i * &q <= rh_resonance_params_b p * &q` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Localization.                                                             *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_TANGENT_LOCATE_AFF_GLOBAL = prove
 (`!q p (l:real#real#real) i (P:real^2).
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l
        ==> rh_resonance_tangent_aff p l i P <=
            abs(P$1) + rh_resonance_params_kappa p *
                       max (&0) (--(rh_resonance_params_t p) * P$1 - P$2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_LOCATE_NUM) THEN
  REWRITE_TAC[rh_resonance_tangent_aff] THEN
  ABBREV_TAC `M = max (&0) (--(rh_resonance_params_t p) * (P:real^2)$1 - P$2)` THEN
  SUBGOAL_THEN
   `(rh_resonance_tangent_a l -
     rh_resonance_params_kappa p * rh_resonance_params_t p) * (P:real^2)$1
    <= abs(P$1)`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `abs((rh_resonance_tangent_a l -
           rh_resonance_params_kappa p * rh_resonance_params_t p) *
          (P:real^2)$1)` THEN
    REWRITE_TAC[REAL_ABS_LE; REAL_ABS_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; RH_RESONANCE_TANGENT_LOCATE_TANGENT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&i * rh_resonance_tangent_c l <= &0` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x * --c ==> x * c <= &0`) THEN
    ASM_SMT_TAC[REAL_LE_MUL; RH_RESONANCE_TANGENT_LOCATE_TANGENT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_resonance_params_kappa p *
    (--(rh_resonance_params_t p) * (P:real^2)$1 - P$2) <=
    rh_resonance_params_kappa p * M`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let RH_RESONANCE_TANGENT_LOCATE_PENALTY_FAR = prove
 (`!q p (l:real#real#real) i (P:real^2).
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        1 <= i /\ i <= rh_resonance_params_k p /\
        &2 * inv(rh_resonance_params_b p pow 3) <= rh_resonance_tangent_dev l i P
        ==> abs(P$1) + rh_resonance_params_zeta p <=
            rh_resonance_tangent_penalty p l i P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_LOCATE_NUM) THEN
  ABBREV_TAC `D = rh_resonance_tangent_dev l i P` THEN
  SUBGOAL_THEN `&0 <= &i * rh_resonance_tangent_t0 l /\
                &i * rh_resonance_tangent_t0 l <= &i * &q`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_LMUL; RH_RESONANCE_TANGENT_LOCATE_TANGENT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&i * D <= rh_resonance_params_b p * D /\
                &i * &q <= rh_resonance_params_b p * &q`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rh_resonance_params_b p pow 20 - rh_resonance_params_b p) *
    (&2 * inv(rh_resonance_params_b p pow 3)) <=
    (rh_resonance_params_b p pow 20 - rh_resonance_params_b p) * D`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[rh_resonance_tangent_penalty; RH_RESONANCE_TANGENT_LOCATE_DEV_EQ;
    REAL_DIV_LMUL]);;

let RH_RESONANCE_TANGENT_LOCATE = prove
 (`!q p (l:real#real#real) i (P:real^2) d.
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        1 <= i /\ i <= rh_resonance_params_k p /\
        rh_resonance_params_w p *
        max (&0) (--(rh_resonance_params_t p) * P$1 - P$2) <= d /\
        (P$1 / &i IN real_interval[&1 + rh_resonance_params_eta p / &2,
                                   &q - rh_resonance_params_eta p / &2]
         ==> &i * rh_resonance_params_psi q p (P$1 / &i) <= d) /\
        d + max (&0) (rh_resonance_tangent_penalty p l i P) <
        rh_resonance_tangent_aff p l i P + rh_resonance_params_zeta p
        ==> rh_resonance_tangent_aff p l i P <=
            d + max (&0) (rh_resonance_tangent_penalty p l i P) /\
            P IN rh_resonance_tangent_zone p l i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_LOCATE_NUM) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_LOCATE_TANGENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_LOCATE_AFF_GLOBAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `M = max (&0) (--(rh_resonance_params_t p) * (P:real^2)$1 - P$2)` THEN
  ABBREV_TAC `N = max (&0) (rh_resonance_tangent_penalty p l i P)` THEN
  SUBGOAL_THEN
   `rh_resonance_params_kappa p * M <= rh_resonance_params_w p * M /\
    &3 * M <= rh_resonance_params_w p * M /\
    rh_resonance_params_kappa p * M <= M`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_resonance_tangent_dev l i P < &2 * inv(rh_resonance_params_b p pow 3)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_NOT_LE; RH_RESONANCE_TANGENT_LOCATE_PENALTY_FAR];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_LOCATE_IN_BAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_SLOPE_DECOMP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `x = (P:real^2)$1 / &i` THEN
  SUBGOAL_THEN `&1 <= x /\ x <= &q` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_REAL_INTERVAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= (P:real^2)$1` ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_RESONANCE_TANGENT_HZ_ONE]; ALL_TAC] THEN
  SUBGOAL_THEN `--(&2 * rh_resonance_params_t p) * (P:real^2)$1 <= P$2`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(P:real^2)$1 <= rh_resonance_params_t p * P$1`
    ASSUME_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= rh_resonance_params_kappa p *
          (&2 * rh_resonance_params_t p * (P:real^2)$1 + P$2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&i * (rh_resonance_tangent_a l * x + rh_resonance_tangent_c l) <=
    &i * rh_resonance_params_psi q p x`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POS]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_resonance_tangent_zone; IN_ELIM_THM;
    rh_resonance_tangent_dev] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `&i * (rh_resonance_tangent_a l * x + rh_resonance_tangent_c l +
            rh_resonance_params_zeta p) <=
      &i * rh_resonance_params_psi q p x`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POS]; ALL_TAC] THEN
    SUBGOAL_THEN `rh_resonance_params_zeta p <= &i * rh_resonance_params_zeta p`
    ASSUME_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      ASM_SIMP_TAC[REAL_LE_RMUL; REAL_LT_IMP_LE; REAL_OF_NUM_LE]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `rh_resonance_params_kappa p *
    (rh_resonance_params_u p * (P:real^2)$1) <=
    rh_resonance_params_kappa p * P$2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_resonance_params_kappa p * rh_resonance_params_u p <=
    (rh_resonance_params_kappa p * rh_resonance_params_u p) * (P:real^2)$1`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LE_MUL; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= (rh_resonance_params_kappa p * rh_resonance_params_t p) *
          (P:real^2)$1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The degree-zero controller and the buffered zone.                         *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_tangent_ctrl = new_definition
 `rh_resonance_tangent_ctrl (p:num#real) (P:real^2) =
    rh_resonance_params_b p pow 6000 * (abs(P$1) + max (--(P$2)) (&0))`;;

let rh_resonance_tangent_ctrl_zone = new_definition
 `rh_resonance_tangent_ctrl_zone (p:num#real) =
    {P:real^2 | rh_resonance_tangent_ctrl p P <
                rh_resonance_params_b p pow 4}`;;

let rh_resonance_tangent_buffer = new_definition
 `rh_resonance_tangent_buffer (p:num#real) (l:real#real#real) (i:num) =
    {P:real^2 | rh_resonance_tangent_dev l i P <=
                &2 * rh_resonance_params_w0 p /\
                rh_resonance_tangent_aff p l i P <=
                &1 + rh_resonance_params_b p pow 2}`;;

let RH_RESONANCE_TANGENT_LOCATE_AFF_CTRL = prove
 (`!q p (l:real#real#real) (P:real^2).
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l
        ==> rh_resonance_tangent_aff p l 0 P <=
            &2 * (abs(P$1) + max (--(P$2)) (&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_LOCATE_NUM) THEN
  REWRITE_TAC[rh_resonance_tangent_aff; REAL_MUL_LZERO] THEN
  ABBREV_TAC `M = max (--((P:real^2)$2)) (&0)` THEN
  SUBGOAL_THEN `&0 <= M /\ --((P:real^2)$2) <= M` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(rh_resonance_tangent_a l -
     &2 * rh_resonance_params_kappa p * rh_resonance_params_t p) *
    (P:real^2)$1 <= abs(P$1)`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `abs((rh_resonance_tangent_a l -
           &2 * rh_resonance_params_kappa p * rh_resonance_params_t p) *
          (P:real^2)$1)` THEN
    REWRITE_TAC[REAL_ABS_LE; REAL_ABS_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; RH_RESONANCE_TANGENT_LOCATE_TANGENT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_resonance_params_kappa p * --((P:real^2)$2) <=
    rh_resonance_params_kappa p * M /\
    rh_resonance_params_kappa p * M <= M`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let RH_RESONANCE_TANGENT_LOCATE_CTRL_SMALL = prove
 (`!q p (P:real^2).
        rh_resonance_params q p /\ P IN rh_resonance_tangent_ctrl_zone p
        ==> abs(P$1) <= rh_resonance_params_w0 p /\
            abs(P$1) + max (--(P$2)) (&0) <= &1 / &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_LOCATE_NUM) THEN
  UNDISCH_TAC `(P:real^2) IN rh_resonance_tangent_ctrl_zone p` THEN
  REWRITE_TAC[rh_resonance_tangent_ctrl_zone; rh_resonance_tangent_ctrl;
              IN_ELIM_THM] THEN
  ABBREV_TAC `X = abs((P:real^2)$1) + max (--(P$2)) (&0)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `X < rh_resonance_params_w0 p` ASSUME_TAC THENL
   [MP_TAC(SPECL [`X:real`; `rh_resonance_params_w0 p`;
                  `rh_resonance_params_b p pow 6000`] REAL_LT_LMUL_EQ) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `X < &1 / &2` ASSUME_TAC THENL
   [MP_TAC(SPECL [`X:real`; `&1 / &2`;
                  `rh_resonance_params_b p pow 6000`] REAL_LT_LMUL_EQ) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let RH_RESONANCE_TANGENT_CTRL_DOMINATES = prove
 (`!q p (l:real#real#real) (P:real^2).
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l
        ==> rh_resonance_tangent_aff p l 0 P <= rh_resonance_tangent_ctrl p P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_LOCATE_NUM) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_LOCATE_AFF_CTRL) THEN
  ASM_REWRITE_TAC[rh_resonance_tangent_ctrl] THEN
  ABBREV_TAC `X = abs((P:real^2)$1) + max (--(P$2)) (&0)` THEN
  SUBGOAL_THEN `&0 <= X` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&4 * X <= rh_resonance_params_b p pow 6000 * X` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let RH_RESONANCE_TANGENT_CTRL_DOMINATES_PRIME = prove
 (`!q p (l:real#real#real) (P:real^2).
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        ~(P IN rh_resonance_tangent_ctrl_zone p)
        ==> rh_resonance_tangent_aff p l 0 P + rh_resonance_params_zeta p <=
            rh_resonance_tangent_ctrl p P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_LOCATE_NUM) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_LOCATE_AFF_CTRL) THEN
  UNDISCH_TAC `~((P:real^2) IN rh_resonance_tangent_ctrl_zone p)` THEN
  ASM_REWRITE_TAC[rh_resonance_tangent_ctrl_zone; rh_resonance_tangent_ctrl;
                  IN_ELIM_THM; REAL_NOT_LT] THEN
  ABBREV_TAC `X = abs((P:real^2)$1) + max (--(P$2)) (&0)` THEN
  SUBGOAL_THEN `&0 <= X` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&4 * X <= rh_resonance_params_b p pow 6000 * X` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let RH_RESONANCE_TANGENT_CTRL_ADD_BUFFER = prove
 (`!q p (l:real#real#real) i (P:real^2) Q.
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        1 <= i /\ i <= rh_resonance_params_k p /\
        P IN rh_resonance_tangent_ctrl_zone p /\
        Q IN rh_resonance_tangent_zone p l i
        ==> P + Q IN rh_resonance_tangent_buffer p l i`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_LOCATE_NUM) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_LOCATE_CTRL_SMALL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_LOCATE_AFF_CTRL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `l:real#real#real`; `i:num`;
                `Q:real^2`] RH_RESONANCE_TANGENT_ZONE_AFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_LOCATE_DEV_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num#real`; `l:real#real#real`; `0:num`; `i:num`;
                `P:real^2`; `Q:real^2`] RH_RESONANCE_TANGENT_AFF_ADD) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN DISCH_TAC THEN
  UNDISCH_TAC `(Q:real^2) IN rh_resonance_tangent_zone p l i` THEN
  ASM_REWRITE_TAC[rh_resonance_tangent_zone; rh_resonance_tangent_buffer;
                  IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REAL_ARITH_TAC);;

let RH_RESONANCE_TANGENT_ZONE_BUFFER = prove
 (`!q p (l:real#real#real) i.
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        1 <= i /\ i <= rh_resonance_params_k p
        ==> rh_resonance_tangent_zone p l i SUBSET
            rh_resonance_tangent_buffer p l i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `P:real^2` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `l:real#real#real`; `i:num`;
                `vec 0:real^2`; `P:real^2`]
    RH_RESONANCE_TANGENT_CTRL_ADD_BUFFER) THEN
  ASM_REWRITE_TAC[VECTOR_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[rh_resonance_tangent_ctrl_zone; rh_resonance_tangent_ctrl;
              IN_ELIM_THM; VEC_COMPONENT] THEN
  ASM_SMT_TAC[REAL_POW_LT; RH_RESONANCE_PARAMS_B_POS]);;

let RH_RESONANCE_TANGENT_BUFFER_SHIFT = prove
 (`!q p (l:real#real#real) i (P:real^2) Q.
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        1 <= i /\ P IN rh_resonance_tangent_ctrl_zone p /\
        P + Q IN rh_resonance_tangent_buffer p l i
        ==> Q IN rh_resonance_tangent_strip p l i`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_LOCATE_NUM) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_LOCATE_CTRL_SMALL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_LOCATE_DEV_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `(P:real^2) + Q IN rh_resonance_tangent_buffer p l i` THEN
  REWRITE_TAC[rh_resonance_tangent_buffer; rh_resonance_tangent_strip;
              IN_ELIM_THM] THEN
  ASM_REAL_ARITH_TAC);;

let RH_RESONANCE_TANGENT_BUFFER_STRIP = prove
 (`!q p (l:real#real#real) i.
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l
        ==> rh_resonance_tangent_buffer p l i SUBSET
            rh_resonance_tangent_strip p l i`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_LOCATE_NUM) THEN
  REWRITE_TAC[SUBSET; rh_resonance_tangent_buffer; rh_resonance_tangent_strip;
              IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC);;

let RH_RESONANCE_TANGENT_BUFFER_PAID = prove
 (`!q p (l:real#real#real) i (P:real^2).
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        P IN rh_resonance_tangent_buffer p l i
        ==> rh_resonance_tangent_aff p l i P + rh_resonance_params_zeta p <=
            rh_resonance_params_b p pow 4`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_LOCATE_NUM) THEN
  UNDISCH_TAC `(P:real^2) IN rh_resonance_tangent_buffer p l i` THEN
  REWRITE_TAC[rh_resonance_tangent_buffer; IN_ELIM_THM] THEN
  ASM_REAL_ARITH_TAC);;

let RH_RESONANCE_TANGENT_ZONE_PAID = prove
 (`!q p (l:real#real#real) i (P:real^2).
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        1 <= i /\ i <= rh_resonance_params_k p /\
        P IN rh_resonance_tangent_zone p l i
        ==> rh_resonance_tangent_aff p l i P + rh_resonance_params_zeta p <=
            rh_resonance_params_b p pow 4`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_RESONANCE_TANGENT_BUFFER_PAID THEN
  EXISTS_TAC `q:num` THEN ASM_SMT_TAC[RH_RESONANCE_TANGENT_ZONE_BUFFER]);;
