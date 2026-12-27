(* ========================================================================= *)
(* Sector taps, interpolation: the readings of a focused probe shifted to    *)
(* three sites on a line interpolate (beal_pc_read_interp), hence so do      *)
(* masked taps and the sector taps beal_pc_read_tap_mod in the depth.        *)
(*                                                                           *)
(*   BEAL_PC_READ_READ_SHIFT_FOCUS         the reading of the shift of a     *)
(*                                         focused probe is the reading of   *)
(*                                         the focus of the shifted probe    *)
(*   BEAL_PC_READ_INTERP_READ_FOCUS_SHIFT  interpolation for a focused probe *)
(*   BEAL_PC_READ_INTERP_READ_MASK         interpolation for masked taps     *)
(*   BEAL_PC_READ_INTERP_TAP_MOD           interpolation for sector taps, in *)
(*                                         the depth                         *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The first three theorems are for a FAMILY of environments               *)
(*   A:I->beal_env with beal_pc_envs A; Y is a family of finite abelian      *)
(*   groups Y:I->(idx)group (given by the probe P, or beal_pc_groups Y);     *)
(*   f:I->idx->idx is a family of maps into the Y i, typed at ALL i on the   *)
(*   carriers; that f i is typed on I eventually is                          *)
(*   eventually (\i. beal_cone_env_typed (A i) si (f i)) (FST L), and        *)
(*   J <= I is beal_cone_sector_le sj si.                                    *)
(* - P is a probe on J: beal_pc_probe L sj Y P. Its focus on I at b,         *)
(*   shifted by a, is                                                        *)
(*   beal_pc_probe_shift L si Y (beal_pc_probe_focus L sj Y P si b) a; its   *)
(*   shift by a, focused on I at 0, is beal_pc_probe_focus L sj Y            *)
(*   (beal_pc_probe_shift L sj Y P a) si (vec 0); the mask of J at 0 and a   *)
(*   is beal_pc_probe_mask L si Y sj (vec 0) a; the reading of a probe Q on  *)
(*   I through f is beal_pc_probe_read L si Y A Q f.                         *)
(* - Sites are points of real^2; the third site on the line of a and b is    *)
(*   c = (&1 - t) % a + t % b; r in I is r IN beal_cone_sector_set si.       *)
(* - BEAL_PC_READ_READ_SHIFT_FOCUS is an equation: both sides are readings   *)
(*   (normalized predicates).                                                *)
(* - BEAL_PC_READ_INTERP_TAP_MOD: A is one environment, the readings are on  *)
(*   \i. A, f an integer of k on the carrier                                 *)
(*   (Beal/beal_sector_tap_definitions.ml).                                  *)
(* Inputs: Beal/beal_sector_tap_basic.ml (BEAL_PC_WORLD_HAS_CHANGE_FOCUS)    *)
(* and through it the definitions and the probe laws                         *)
(* (BEAL_PC_PROBE_SHIFT_FOCUS, BEAL_PC_WORLD_SEES_READ,                      *)
(* BEAL_PC_WORLD_AT_COOL_ON, BEAL_PC_READ_INTERP_READ_SHIFT,                 *)
(* BEAL_PC_PROBE_SHIFT_TAP).                                                 *)
(* Proofs. BEAL_PC_READ_READ_SHIFT_FOCUS: BEAL_PC_PROBE_SHIFT_FOCUS,         *)
(* BEAL_PC_READ_EXT, BEAL_PC_WORLD_SEES_READ, BEAL_PC_WORLD_AT_COOL_ON,      *)
(* BEAL_PC_WORLD_HAS_CHANGE_FOCUS. BEAL_PC_READ_INTERP_READ_FOCUS_SHIFT:     *)
(* BEAL_PC_READ_INTERP_READ_SHIFT at the focus with exterior                 *)
(* beal_cone_up (--M), with M from BEAL_STAP_INTERPOLATION_TEMP_BOUND (the   *)
(* temperature of a site is bounded above on a sector; it is affine in the   *)
(* slope, so no compactness argument is needed).                             *)
(* BEAL_PC_READ_INTERP_READ_MASK: the case P = beal_pc_probe_tap L sj Y      *)
(* (vec 0), with BEAL_PC_PROBE_SHIFT_TAP. BEAL_PC_READ_INTERP_TAP_MOD: from  *)
(* BEAL_PC_READ_INTERP_READ_MASK.                                            *)
(* Used in Beal/beal_calibration_polar_row.ml (BEAL_PC_READ_INTERP_TAP_MOD)  *)
(* and Beal/beal_width_pure.ml (BEAL_PC_READ_INTERP_READ_MASK).              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sector_tap_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Readings of shifted and focused probes.                                   *)
(* ------------------------------------------------------------------------- *)

(* P a probe on J for Y, A a family of environments, f a family of maps      *)
(* into the Y i, typed on I eventually                                       *)
let BEAL_PC_READ_READ_SHIFT_FOCUS = prove
 (`!(L:beal_series) A si sj Y P f a b.
        beal_pc_series L /\ beal_pc_envs A /\
        beal_pc_probe L sj Y P /\
        (!i x. x IN beal_cone_env_carrier (A i)
               ==> f i x IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) (FST L) /\
        beal_cone_sector_le sj si /\
        (!r. r IN beal_cone_sector_set si
             ==> beal_cone_temp r (b + a) <= &0)
        ==> beal_pc_probe_read L si Y A
              (beal_pc_probe_shift L si Y
                 (beal_pc_probe_focus L sj Y P si b) a) f =
            beal_pc_probe_read L si Y A
              (beal_pc_probe_focus L sj Y
                 (beal_pc_probe_shift L sj Y P a) si (vec 0)) f`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_SHIFT_FOCUS] THEN
  ABBREV_TAC `PS = beal_pc_probe_shift (L:beal_series) sj Y P a` THEN
  SUBGOAL_THEN `beal_pc_probe (L:beal_series) sj Y PS` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_SHIFT];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_EXT THEN
  MAP_EVERY EXISTS_TAC [`L:beal_series`; `A:I->beal_env`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_READ THEN ASM_SIMP_TAC[BEAL_PC_PROBE_FOCUS];
    MATCH_MP_TAC BEAL_PC_PROBE_READ THEN ASM_SIMP_TAC[BEAL_PC_PROBE_FOCUS];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_READ; BEAL_PC_PROBE_FOCUS] THEN
  SUBGOAL_THEN
   `beal_pc_world_at (L:beal_series) W (b + a)
      (\(i:I) (w:beal_pc_samples). (f:I->idx->idx) i ((x:beal_val) i w))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_WORLD_AT_COOL_ON; BEAL_CONE_TEMP_ZERO;
      BEAL_PC_WORLD_ASSIGNS_TYPED; BEAL_PC_WORLD_AT_MAP;
      BEAL_PC_WORLD_ASSIGNS_ZERO];
    ALL_TAC] THEN
  EQ_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_CHANGE_FOCUS; BEAL_PC_WORLD_AT_MAP;
    BEAL_PC_WORLD_ASSIGNS_ZERO]);;

(* The temperature of a site is bounded above on a sector (the temperature   *)
(* is affine in r)                                                           *)
let BEAL_STAP_INTERPOLATION_TEMP_BOUND = prove
 (`!si (a:real^2).
        ?M. !r. r IN beal_cone_sector_set si ==> beal_cone_temp r a <= M`,
  REPEAT GEN_TAC THEN
  EXISTS_TAC
   `abs((a:real^2)$1) *
    (abs(beal_cone_sector_lo si) + abs(beal_cone_sector_hi si)) +
    abs(a$2)` THEN
  REWRITE_TAC[BEAL_CONE_SECTOR_MEM_IFF; beal_cone_temp] THEN
  X_GEN_TAC `r:real` THEN STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `x <= abs p * q /\ y <= abs y ==> x + y <= abs p * q + abs y`) THEN
  REWRITE_TAC[REAL_ABS_LE] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs((a:real^2)$1) * abs(r:real)` THEN ASM_SMT_TAC[REAL_ABS_MUL;
    REAL_LE_LMUL]);;

let BEAL_PC_READ_INTERP_READ_FOCUS_SHIFT = prove
 (`!(L:beal_series) A si sj Y P f (t:real) a b c.
        beal_pc_series L /\ beal_pc_envs A /\
        beal_pc_probe L sj Y P /\
        (!i x. x IN beal_cone_env_carrier (A i)
               ==> f i x IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) (FST L) /\
        beal_cone_sector_le sj si /\
        c = (&1 - t) % a + t % b
        ==> beal_pc_read_interp L A t
              (beal_pc_probe_read L si Y A
                 (beal_pc_probe_focus L sj Y
                    (beal_pc_probe_shift L sj Y P a) si (vec 0)) f)
              (beal_pc_probe_read L si Y A
                 (beal_pc_probe_focus L sj Y
                    (beal_pc_probe_shift L sj Y P b) si (vec 0)) f)
              (beal_pc_probe_read L si Y A
                 (beal_pc_probe_focus L sj Y
                    (beal_pc_probe_shift L sj Y P c) si (vec 0)) f)`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_TAC `Ma:real`
   (SPEC_ALL BEAL_STAP_INTERPOLATION_TEMP_BOUND) THEN
  X_CHOOSE_TAC `Mb:real`
   (SPECL [`si:beal_sector`; `b:real^2`]
      BEAL_STAP_INTERPOLATION_TEMP_BOUND) THEN
  X_CHOOSE_TAC `Mc:real`
   (SPECL [`si:beal_sector`; `c:real^2`]
      BEAL_STAP_INTERPOLATION_TEMP_BOUND) THEN
  ABBREV_TAC `M = abs Ma + abs Mb + abs Mc` THEN
  SUBGOAL_THEN
   `!d. (!r. r IN beal_cone_sector_set si ==> beal_cone_temp r d <= M)
        ==> beal_pc_probe_read (L:beal_series) si Y A
              (beal_pc_probe_focus L sj Y
                 (beal_pc_probe_shift L sj Y P d) si (vec 0)) f =
            beal_pc_probe_read L si Y A
              (beal_pc_probe_shift L si Y
                 (beal_pc_probe_focus L sj Y P si (beal_cone_up (--M))) d) f`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_READ_SHIFT_FOCUS; BEAL_CONE_TEMP_ADD;
     BEAL_CONE_TEMP_UP];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PC_READ_INTERP_READ_SHIFT; BEAL_PC_PROBE_FOCUS]);;

let BEAL_PC_READ_INTERP_READ_MASK = prove
 (`!(L:beal_series) A si sj Y f (t:real) a b c.
        beal_pc_series L /\ beal_pc_envs A /\ beal_pc_groups Y /\
        (!i x. x IN beal_cone_env_carrier (A i)
               ==> f i x IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) (FST L) /\
        beal_cone_sector_le sj si /\
        c = (&1 - t) % a + t % b
        ==> beal_pc_read_interp L A t
              (beal_pc_probe_read L si Y A
                 (beal_pc_probe_mask L si Y sj (vec 0) a) f)
              (beal_pc_probe_read L si Y A
                 (beal_pc_probe_mask L si Y sj (vec 0) b) f)
              (beal_pc_probe_read L si Y A
                 (beal_pc_probe_mask L si Y sj (vec 0) c) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `A:I->beal_env`; `si:beal_sector`; `sj:beal_sector`;
    `Y:I->(idx)group`; `beal_pc_probe_tap (L:beal_series) sj Y (vec 0)`;
    `f:I->idx->idx`; `t:real`; `a:real^2`; `b:real^2`; `c:real^2`]
   BEAL_PC_READ_INTERP_READ_FOCUS_SHIFT) THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_TAP; BEAL_PC_PROBE_SHIFT_TAP;
               VECTOR_ADD_LID; beal_pc_probe_mask]);;

(* ------------------------------------------------------------------------- *)
(* Interpolation of sector taps in the depth.                                *)
(* ------------------------------------------------------------------------- *)

(* Every modulus, also the exact tap *)
let BEAL_PC_READ_INTERP_TAP_MOD = prove
 (`!(L:beal_series) (k:K ring) A c m f (t:real) (d0:real) (d1:real)
    (d:real).
        beal_pc_series L /\ number_field k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        (!y. y IN beal_cone_env_carrier A
             ==> f y IN ring_carrier (ring_of_integers k)) /\
        beal_cone_env_typed A (beal_cut_i c) f /\
        d = (&1 - t) * d0 + t * d1
        ==> beal_pc_read_interp L (\i. A) t
              (beal_pc_read_tap_mod L k A c d0 m f)
              (beal_pc_read_tap_mod L k A c d1 m f)
              (beal_pc_read_tap_mod L k A c d m f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pc_read_tap_mod] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[BEAL_PC_READ_INTERP_READ_MASK; beal_pc_envs;
    BEAL_CUT_LE; RING_ADDITIVE_GROUP; BEAL_CONE_UP_ADD; BEAL_CONE_UP_MUL;
    BEAL_STAP_MOD_RING_GROUPS; BEAL_STAP_SEQ_NE_ZERO; BEAL_STAP_MOD_MAP_IN;
    ALWAYS_EVENTUALLY; BEAL_CONE_ENV_TYPED_POST]);;

type_invention_error := false;;
