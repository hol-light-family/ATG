(* ========================================================================= *)
(* Signal profiles: the input levels and slope costs of the N signal slots   *)
(* of a sensor, the part of the cap profile dedicated to a slot (the         *)
(* channel) and the depth at the input.                                      *)
(*                                                                           *)
(*   :beal_sens_port = (num->real)#(num->real)                               *)
(*                                 the pair (level,slope)                    *)
(*   beal_sens_port_level p, _slope p   its components                       *)
(*   beal_sens_port_line p j r     the line of the slot j: level + slope / r *)
(*   beal_sens_port_channel N p c lower j r                                  *)
(*                                 the channel of the slot j                 *)
(*   beal_sens_port_depth N p c lower j                                      *)
(*                                 the depth at the input (a function        *)
(*                                 real->real)                               *)
(*   beal_sens_port_valid N p      the validity of a port                    *)
(*   BEAL_SENS_PORT_VALID_LEVEL    the first of its two conjuncts            *)
(*                                                                           *)
(* Encoding (as Beal/beal_sensor_curve.ml).                                  *)
(* - A port is the pair (level,slope) of functions num->real; an index is    *)
(*   j:num with j < N; N is the first argument of beal_sens_port_channel,    *)
(*   _depth, _valid. The curve c of the channel and the depth has N + 1      *)
(*   lines (indices j < N + 1); a port has N.                                *)
(* - lower is a bool; the condition of the channel is                        *)
(*   lower ==> !k. k < N /\ ~(k = j) ==> ... (k ranges over the indices      *)
(*   k < N).                                                                 *)
(* - BEAL_SENS_PORT_CHANNEL_EQ_CAP, _CHANNEL_UPPER,                          *)
(*   _CHANNEL_LE, _DEPTH_LE, _DEPTH_ZERO, _MEASURABLE_LINE,                  *)
(*   _MEASURABLE_CHANNEL and _RADIAL_CHANNEL hold for every j:num (no        *)
(*   hypothesis j < N: the channel is the cap or 0 for whatever j; the       *)
(*   condition only ranges over k < N).                                      *)
(* Theorems: those of the last note; for a valid port                        *)
(* BEAL_SENS_PORT_VALID_RADIAL_DEPTH, _VALID_LINE_NONNEG,                    *)
(* _VALID_LISTEN_OTHER; BEAL_SENS_PORT_TUPLE (the components of a literal    *)
(* pair) and the first conjunct of the validity.                             *)
(* Inputs: Beal/beal_sensor_noise_profile.ml (beal_sens_listen and the       *)
(* profiles of a curve) and through it Beal/beal_sensor_curve.ml,            *)
(* Beal/beal_profile_radial.ml.                                              *)
(* Proofs. BEAL_SENS_PORT_MEASURABLE_CHANNEL: the set where the condition    *)
(* holds is the whole real line (lower false) or a finite intersection of    *)
(* sets {r | cap r <= line k r} (BEAL_SENS_MEASURABLE_SET_FORALL_LT, _SET_LE *)
(* of Beal/beal_sensor_noise_profile.ml), then REAL_MEASURABLE_ON_CASES.     *)
(* Arithmetic priority: real. Every index binder is annotated (j:num).       *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 29 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_noise_profile.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Ports: input levels and slope costs for the signal slots.                 *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_sens_port",`:(num->real)#(num->real)`);;

let beal_sens_port_level = new_definition
 `beal_sens_port_level (p:beal_sens_port) = FST p`;;

let beal_sens_port_slope = new_definition
 `beal_sens_port_slope (p:beal_sens_port) = SND p`;;

(* The components of a literal pair *)
let BEAL_SENS_PORT_TUPLE = prove
 (`!(lv:num->real) (sl:num->real).
        beal_sens_port_level (lv,sl) = lv /\
        beal_sens_port_slope (lv,sl) = sl`,
  REWRITE_TAC[beal_sens_port_level; beal_sens_port_slope]);;

let beal_sens_port_line = new_definition
 `beal_sens_port_line (p:beal_sens_port) (j:num) (r:real) =
    beal_sens_port_level p j + beal_sens_port_slope p j / r`;;

(* The channel: part of the cap profile dedicated to this slot. Either the   *)
(* whole cap (for upper bounds), or restricted to frequencies where we have  *)
(* to listen to no other slot (for lower bounds).                            *)
let beal_sens_port_channel = new_definition
 `beal_sens_port_channel (N:num) (p:beal_sens_port) (c:beal_sens_curve)
                         (lower:bool) (j:num) (r:real) =
    if lower ==> (!k:num. k < N /\ ~(k = j)
                          ==> beal_sens_curve_cap N c r <=
                              beal_sens_port_line p k r)
    then beal_sens_curve_cap N c r else &0`;;

(* The depth at the input *)
let beal_sens_port_depth = new_definition
 `beal_sens_port_depth (N:num) (p:beal_sens_port) (c:beal_sens_curve)
                       (lower:bool) (j:num) =
    beal_sens_listen (beal_sens_port_level p j) (beal_sens_port_slope p j)
                     (beal_sens_port_channel N p c lower j)`;;

let beal_sens_port_valid = new_definition
 `beal_sens_port_valid (N:num) (p:beal_sens_port) <=>
    (!j:num. j < N ==> &0 <= beal_sens_port_level p j) /\
    (!j:num. j < N ==> &0 <= beal_sens_port_slope p j)`;;

let BEAL_SENS_PORT_VALID_LEVEL = prove
 (`!(N:num) p (j:num).
        beal_sens_port_valid N p /\ j < N ==> &0 <= beal_sens_port_level p j`,
  SIMP_TAC[beal_sens_port_valid]);;

(* ------------------------------------------------------------------------- *)
(* The channel and the depth.                                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_SENS_PORT_CHANNEL_EQ_CAP = prove
 (`!(N:num) p c lower (j:num) r.
        (!k:num. k < N /\ ~(k = j)
                 ==> beal_sens_curve_cap N c r <= beal_sens_port_line p k r)
        ==> beal_sens_port_channel N p c lower j r =
            beal_sens_curve_cap N c r`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[beal_sens_port_channel]);;

let BEAL_SENS_PORT_CHANNEL_UPPER = prove
 (`!(N:num) p c (j:num).
        beal_sens_port_channel N p c F j = beal_sens_curve_cap N c`,
  REWRITE_TAC[FUN_EQ_THM; beal_sens_port_channel]);;

let BEAL_SENS_PORT_MEASURABLE_LINE = prove
 (`!p (j:num). beal_sens_port_line p j real_measurable_on (:real)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `beal_sens_port_line p j =
    (\r. beal_sens_port_level p j + beal_sens_port_slope p j / r)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_sens_port_line]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_MEASURABLE_ON_ADD THEN
  REWRITE_TAC[REAL_MEASURABLE_ON_CONST; BEAL_PROF_MEASURABLE_DIV]);;

let BEAL_SENS_PORT_MEASURABLE_CHANNEL = prove
 (`!(N:num) p c lower (j:num).
        beal_sens_port_channel N p c lower j real_measurable_on (:real)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `beal_sens_port_channel N p c lower j =
    (\r. if lower ==> (!k:num. k < N /\ ~(k = j)
                               ==> beal_sens_curve_cap N c r <=
                                   beal_sens_port_line p k r)
         then beal_sens_curve_cap N c r else &0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_sens_port_channel]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_MEASURABLE_ON_CASES THEN
  REWRITE_TAC[ETA_AX; BEAL_SENS_CURVE_MEASURABLE_CAP;
              REAL_MEASURABLE_ON_CONST] THEN
  ASM_CASES_TAC `lower:bool` THEN
  ASM_REWRITE_TAC[SET_RULE `{r | T} = (:real)`; REAL_LEBESGUE_MEASURABLE_UNIV;
    IMP_CONJ] THEN
  MP_TAC(ISPEC
   `\(k:num) r. ~(k = j) ==> beal_sens_curve_cap N c r <=
                             beal_sens_port_line p k r`
   BEAL_SENS_MEASURABLE_SET_FORALL_LT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `k:num` THEN ASM_CASES_TAC `k = j:num` THEN
    ASM_REWRITE_TAC[SET_RULE `{r | T} = (:real)`;
                    REAL_LEBESGUE_MEASURABLE_UNIV] THEN
    ASM_SMT_TAC[BEAL_SENS_MEASURABLE_SET_LE; BEAL_SENS_CURVE_MEASURABLE_CAP;
      BEAL_SENS_PORT_MEASURABLE_LINE];
    DISCH_THEN(ACCEPT_TAC o SPEC `N:num`)]);;

let BEAL_SENS_PORT_CHANNEL_LE = prove
 (`!(N:num) p c lower (j:num) r.
        beal_sens_curve_valid N c /\ &0 < r
        ==> beal_sens_port_channel N p c lower j r <=
            beal_sens_curve_cap N c r`,
  ASM_SMT_TAC[beal_sens_port_channel; BEAL_PROF_RADIAL_LE;
    BEAL_SENS_CURVE_VALID_RADIAL_CAP]);;

let BEAL_SENS_PORT_RADIAL_CHANNEL = prove
 (`!(N:num) p c lower (j:num).
        beal_sens_curve_valid N c
        ==> beal_prof_radial (&0) (beal_sens_port_channel N p c lower j)`,
  ASM_SMT_TAC[BEAL_PROF_RADIAL_OF_LE; BEAL_SENS_CURVE_VALID_RADIAL_CAP;
    BEAL_SENS_PORT_MEASURABLE_CHANNEL; beal_sens_port_channel;
    BEAL_PROF_RADIAL_LE]);;

let BEAL_SENS_PORT_DEPTH_LE = prove
 (`!(N:num) p c lower (j:num) r.
        beal_sens_curve_valid N c /\ &0 < r
        ==> beal_sens_port_depth N p c lower j r <=
            max (&0) (beal_sens_curve_cap N c r - beal_sens_port_line p j r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SENS_PORT_CHANNEL_LE) THEN
  ASM_REWRITE_TAC[beal_sens_port_depth; beal_sens_listen;
                  beal_sens_port_line] THEN
  REAL_ARITH_TAC);;

let BEAL_SENS_PORT_DEPTH_ZERO = prove
 (`!(N:num) p c lower (j:num) r.
        beal_sens_curve_valid N c /\ &0 < r /\
        beal_sens_curve_cap N c r <= beal_sens_port_line p j r
        ==> beal_sens_port_depth N p c lower j r = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SENS_PORT_CHANNEL_LE) THEN
  POP_ASSUM MP_TAC THEN
  ASM_REWRITE_TAC[beal_sens_port_depth; beal_sens_listen;
                  beal_sens_port_line] THEN
  REAL_ARITH_TAC);;

let BEAL_SENS_PORT_VALID_RADIAL_DEPTH = prove
 (`!(N:num) p c lower (j:num).
        beal_sens_port_valid N p /\ beal_sens_curve_valid N c /\ j < N
        ==> beal_prof_radial (&0) (beal_sens_port_depth N p c lower j)`,
  ASM_SMT_TAC[beal_sens_port_depth; BEAL_SENS_RADIAL_LISTEN;
    BEAL_SENS_PORT_RADIAL_CHANNEL; beal_sens_port_valid]);;

let BEAL_SENS_PORT_VALID_LINE_NONNEG = prove
 (`!(N:num) p r (j:num).
        beal_sens_port_valid N p /\ &0 < r /\ j < N
        ==> &0 <= beal_sens_port_line p j r`,
  ASM_SMT_TAC[beal_sens_port_valid; beal_sens_port_line; REAL_LE_DIV]);;

let BEAL_SENS_PORT_VALID_LISTEN_OTHER = prove
 (`!(N:num) p c (j:num) (k:num) r.
        beal_sens_port_valid N p /\ j < N /\ k < N /\ ~(k = j) /\ &0 < r
        ==> beal_sens_listen (beal_sens_port_level p k)
                             (beal_sens_port_slope p k)
                             (beal_sens_port_channel N p c T j) r = &0`,
  ASM_SMT_TAC[BEAL_SENS_LISTEN_EQ_ZERO; beal_sens_port_line;
    beal_sens_port_channel; BEAL_SENS_PORT_VALID_LINE_NONNEG]);;

type_invention_error := false;;
