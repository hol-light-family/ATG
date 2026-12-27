(* ========================================================================= *)
(* The cost of the full reading (the identity tap at height h) of the        *)
(* environment of a packet, in any series: twice h times the mass of a side  *)
(* times the sum of the logarithms of the sizes of the alphabets             *)
(* (BEAL_PACKET_COST_TAP_ID).                                                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - L:beal_series is any series, with beal_pc_series L; the full reading is *)
(*   beal_pc_read_tap L (\i. beal_packet_env A P) (beal_cone_up h)           *)
(*   (\(i:I) (x:idx). x), the form of BEAL_PC_READ_COST_TAP_ID_PI and        *)
(*   _ATOM_UP of Beal/beal_probe_calculus_tuples.ml.                         *)
(* - The cost is a sequence I->real specified up to beal_asym_eq: the        *)
(*   statement is beal_asym_eq (FST L) (cost) (\i. c).                       *)
(* - K is the type of the field; the packet is P with beal_packet k q A P    *)
(*   over A:idx->bool with FINITE A; the sum over the leaves is sum A; the   *)
(*   size of an alphabet is its CARD; the mass of a side is                  *)
(*   beal_angle_omega (beal_packet_angle P).                                 *)
(* - Degenerate arguments: log at the cardinal of an alphabet, which is      *)
(*   finite and nonempty for a IN A by beal_packet k q A P; CARD of a finite *)
(*   set.                                                                    *)
(* - The validity of the packet is used only through the finite nonempty     *)
(*   alphabets; k and q occur in no other place.                             *)
(* Inputs: Beal/beal_packet.ml (the environment of a packet),                *)
(* Beal/beal_probe_calculus_tuples.ml (BEAL_PC_READ_COST_TAP_ID_PI,          *)
(* BEAL_PC_READ_COST_TAP_ID_ATOM_UP; through it the laws of the probe        *)
(* calculus).                                                                *)
(* The proof. Unfold beal_packet_env; BEAL_PC_READ_COST_TAP_ID_PI over A     *)
(* (FINITE A; each factor has finite nonempty carriers: BEAL_CONE_ENV_PI,    *)
(* BEAL_CONE_ENV_ATOM and the leaves of the packet) and over ixnums 2        *)
(* (TR_BASIC_FINITE_IXNUMS); BEAL_PC_READ_COST_TAP_ID_ATOM_UP at each atom   *)
(* (&0 <= h); the mass of a side is omega (BEAL_ANGLE_MASS_SIDE of           *)
(* Beal/beal_angle.ml); the sum over ixnums 2 of a constant is twice the     *)
(* constant (CARD (ixnums 2) = 2); lib_rlog (&n) = log (&n) for 0 < n        *)
(* (LIB_RLOG_NUM); the congruence of beal_asym_eq under finite sums and its  *)
(* transitivity (Beal/beal_asymptotic.ml). The step "_TAP_ID_PI, then the    *)
(* letters cost constants, then their sum" is the lemma                      *)
(* BEAL_PACKET_COST_TAP_ID_PI_CONST, used over A and over ixnums 2.          *)
(* Arithmetic priority: real. Natural-number binder (q) annotated.           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_packet.ml";;
needs "Beal/beal_probe_calculus_tuples.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The cost of the identity tap on a tuple of environments whose letters'    *)
(* taps cost the constants c j: it is their sum (BEAL_PC_READ_COST_TAP_ID_PI *)
(* and BEAL_ASYM_EQ_SUM)                                                     *)
let BEAL_PACKET_COST_TAP_ID_PI_CONST = prove
 (`!(L:beal_series) (J:idx->bool) A a (c:idx->real) r.
        beal_pc_series L /\ FINITE J /\
        (!j. j IN J ==> beal_pc_envs (A j)) /\
        (!j. j IN J
             ==> beal_asym_eq (FST L)
                   (beal_pc_read_cost L (A j)
                      (beal_pc_read_tap L (A j) a (\(i:I) (x:idx). x)))
                   (\i. c j)) /\
        sum J c = r
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L (\i. beal_cone_env_pi J (\j. A j i))
                 (beal_pc_read_tap L (\i. beal_cone_env_pi J (\j. A j i)) a
                    (\(i:I) (x:idx). x)))
              (\i. r)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ser fin envs cost sum" THEN
  TRANS_TAC BEAL_ASYM_EQ_TRANS `\i:I. sum J (\j:idx. beal_pc_read_cost
    (L:beal_series) (A j) (beal_pc_read_tap L (A j) a (\(i:I) (x:idx). x)) i)`
    THEN
  ASM_SIMP_TAC[BEAL_PC_READ_COST_TAP_ID_PI] THEN
  REMOVE_THEN "sum" (SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`FST (L:beal_series)`; `J:idx->bool`;
    `\j:idx. beal_pc_read_cost (L:beal_series) (A j)
               (beal_pc_read_tap L (A j) a (\(i:I) (x:idx). x))`;
    `\(j:idx) (i:I). (c:idx->real) j`] BEAL_ASYM_EQ_SUM) THEN
  ASM_SIMP_TAC[]);;

let BEAL_PACKET_COST_TAP_ID = prove
 (`!(L:beal_series) (k:K ring) (q:num) A P h.
        beal_pc_series L /\
        FINITE A /\
        beal_packet k q A P /\
        &0 <= h
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L (\i. beal_packet_env A P)
                 (beal_pc_read_tap L (\i. beal_packet_env A P)
                                   (beal_cone_up h) (\(i:I) (x:idx). x)))
              (\i. &2 * h * beal_angle_omega (beal_packet_angle P) *
                   sum A (\a. log(&(CARD(beal_packet_leaf_alpha
                                           (beal_packet_leaf P a))))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!a. a IN A
        ==> FINITE (beal_packet_leaf_alpha
                      (beal_packet_leaf (P:beal_packet) a)) /\
            ~(beal_packet_leaf_alpha (beal_packet_leaf P a) = {})`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PACKET_LEAF; beal_packet_is_leaf];
    ALL_TAC] THEN
  REWRITE_TAC[beal_packet_env] THEN
  (* the tuple over the leaves *)
  MATCH_MP_TAC BEAL_PACKET_COST_TAP_ID_PI_CONST THEN
  EXISTS_TAC
   `\a. &2 * h * beal_angle_omega (beal_packet_angle (P:beal_packet)) *
        log(&(CARD(beal_packet_leaf_alpha (beal_packet_leaf P a))))` THEN
  ASM_REWRITE_TAC[SUM_LMUL] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[beal_pc_envs; BEAL_CONE_ENV_PI; TR_BASIC_FINITE_IXNUMS;
      BEAL_CONE_ENV_ATOM; TR_BASIC_FINITE_IXPI; TR_BASIC_IXPI_EQ_EMPTY];
    ALL_TAC] THEN
  X_GEN_TAC `a:idx` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:idx`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  (* the pair of sides of one leaf *)
  MATCH_MP_TAC BEAL_PACKET_COST_TAP_ID_PI_CONST THEN
  EXISTS_TAC
   `\b. (beal_cone_sector_mass
           (beal_angle_side (beal_packet_angle (P:beal_packet))
                            (b = Ixn 1)) * h) *
        lib_rlog(&(CARD(beal_packet_leaf_alpha (beal_packet_leaf P a))))` THEN
  ASM_REWRITE_TAC[TR_BASIC_FINITE_IXNUMS] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[beal_pc_envs; BEAL_CONE_ENV_ATOM];
    ASM_SMT_TAC[BEAL_PC_READ_COST_TAP_ID_ATOM_UP];
    ASM_SIMP_TAC[BEAL_ANGLE_MASS_SIDE; SUM_CONST; TR_BASIC_FINITE_IXNUMS;
      TR_BASIC_CARD_IXNUMS; LIB_RLOG_NUM; CARD_EQ_0] THEN REAL_ARITH_TAC]);;

type_invention_error := false;;
