(* ========================================================================= *)
(* Reading a capped tent on an independent label. The catalyst mask caps     *)
(* the mask of a tent u with the affine clause of the pair (s, 0); its       *)
(* profile is negative at the origin. Given a small tent applied to w, a     *)
(* shared index c available at the two axis sites +-C (so tapped along the   *)
(* segment by convexity) and a copy of z + c w at the cap site s, the        *)
(* system reads z with the catalyst profile.                                 *)
(*                                                                           *)
(*   rh_activation_tent_catalyst u s          the catalyst mask              *)
(*   RH_ACTIVATION_TENT_CATALYST              it is a mask                   *)
(*   RH_ACTIVATION_TENT_CATALYST_NEG          its profile is negative at 0   *)
(*   RH_ACTIVATION_TENT_SMALL_READ_CATALYST   the read of z                  *)
(*                                                                           *)
(* Encoding (RH/rh_activation_extraction_cap.ml,                             *)
(* RH/rh_activation_sensor_mask.ml, RH/rh_activation_extraction_cover.ml,    *)
(* RH/rh_pressure_mask_embedding.ml).                                        *)
(*  - The capped mask is rh_mask_cap (rh_activation_tent_mask u) a, defined  *)
(*    for every a; that the catalyst is a mask is                            *)
(*    RH_ACTIVATION_TENT_CATALYST (from RH_MASK_CAP_VALID and                *)
(*    RH_ACTIVATION_TENT_MASK_NEG). The pair (s, 0) is rh_pair_mk s (&0).    *)
(*  - A small tent is rh_activation_tent_small u C; a mask applied is        *)
(*    rh_mask_applied r M TT j z; that the label view has f at the site s    *)
(*    is rh_view_has (rh_bose_label TT) s f; the axis site of C is           *)
(*    C % rh_axis; z + c w on labels is                                      *)
(*    \l. ring_add r (z l) (ring_mul r (c l) (w l)); a label signal z as a   *)
(*    signal is rh_signal_c r (rh_bose_l TT) z, and reading is rh_bose_read. *)
(*  - The typing is explicit: rh_activation_tent u, rh_bose r TT, the label  *)
(*    signals w, c, z with values in the carrier of r on the labels.         *)
(* RH/rh_pressure_mask_read.ml is loaded for the proofs. Internal lemmas:    *)
(* RH_ACTIVATION_TENT_AXIS_TAPS (a signal tapped at the two axis sites +-C   *)
(* is tapped along the segment) and RH_ACTIVATION_TENT_MASK_MUL.             *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_extraction_cap.ml";;
needs "RH/rh_activation_extraction_cover.ml";;
needs "RH/rh_activation_sensor_mask.ml";;
needs "RH/rh_pressure_mask_embedding.ml";;
needs "RH/rh_pressure_mask_read.ml";;
needs "Tensor/rh_price_view_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_activation_tent_catalyst = new_definition
 `rh_activation_tent_catalyst (u:rh_activation_tent) (s:real^2) =
    rh_mask_cap (rh_activation_tent_mask u) (rh_pair_mk s (&0))`;;

let RH_ACTIVATION_TENT_CATALYST = prove
 (`!(u:rh_activation_tent) (s:real^2).
        rh_activation_tent u
        ==> rh_mask_valid (rh_activation_tent_catalyst u s)`,
  ASM_SMT_TAC[rh_activation_tent_catalyst; RH_MASK_CAP_VALID;
    RH_ACTIVATION_TENT_MASK_VALID; RH_ACTIVATION_TENT_MASK_NEG; RH_PAIR_MK_PROJ]);;

let RH_ACTIVATION_TENT_CATALYST_NEG = prove
 (`!(u:rh_activation_tent) (s:real^2).
        rh_activation_tent u
        ==> rh_pl_fun (rh_mask_profile (rh_activation_tent_catalyst u s))
                      (vec 0) < &0`,
  ASM_SMT_TAC[rh_activation_tent_catalyst; RH_MASK_PROFILE_CAP;
    RH_ACTIVATION_TENT_MASK_VALID; RH_PL_INF_APPLY; RH_ACTIVATION_TENT_MASK_NEG]);;

let RH_ACTIVATION_TENT_SIGNAL_C_IN = prove
 (`!(r:A ring) (Ls:idx->bool) (Xs:idx->bool) (f:idx->A).
        (!l. l IN Ls ==> f l IN ring_carrier r)
        ==> (rh_signal_c r Ls f:idx->(idx->num)->A) IN
            ring_carrier (rh_signal_ring r Ls Xs)`,
  MATCH_ACCEPT_TAC RH_BOSE_SIGNAL_C_IN);;

let RH_ACTIVATION_TENT_PAIR_SEGMENT = prove
 (`!u v (s:real^2) t.
        u % rh_pair_mk s (&0) + v % rh_pair_mk t (&0) =
        rh_pair_mk (u % s + v % t) (&0)`,
  REWRITE_TAC[rh_pair_mk; GSYM PASTECART_CMUL; PASTECART_ADD; LIFT_NUM;
              VECTOR_MUL_RZERO; VECTOR_ADD_LID]);;

let RH_ACTIVATION_TENT_AXIS_TAPS = prove
 (`!(r:A ring) (TT:(A)rh_bose) (w:idx->(idx->num)->A) C a.
        rh_bose_taps r TT w (rh_pair_mk ((--C) % rh_axis) (&0)) /\
        rh_bose_taps r TT w (rh_pair_mk (C % rh_axis) (&0)) /\ abs a <= C
        ==> rh_bose_taps r TT w (rh_pair_mk (a % rh_axis) (&0))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `C = &0` THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `TT:(A)rh_bose`; `w:idx->(idx->num)->A`;
                 `rh_pair_mk ((--C) % rh_axis) (&0)`;
                 `rh_pair_mk (C % rh_axis) (&0)`;
                 `(C - a) / (&2 * C)`; `(C + a) / (&2 * C)`]
         RH_BOSE_TAPS_CONVEX_RULE) THEN
  ASM_REWRITE_TAC[RH_ACTIVATION_TENT_PAIR_SEGMENT] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `~(C = &0)` THEN CONV_TAC REAL_FIELD];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[VECTOR_MUL_ASSOC; GSYM VECTOR_ADD_RDISTRIB] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `~(C = &0)` THEN CONV_TAC REAL_FIELD]);;

let RH_ACTIVATION_TENT_AUX = prove
 (`!(r:A ring) (TT:(A)rh_bose) x c a.
        rh_bose_taps r TT x a /\
        rh_bose_taps r TT c (rh_pair_mk (rh_pair_site a) (&0))
        ==> rh_bose_read r TT (ring_mul (rh_bose_signals r TT) c x)
              (rh_pair_pl a)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(CONJUNCT1 RH_BOSE_READ_RULE_LEMMA) THEN
  SUBGOAL_THEN `a = rh_pair_mk (rh_pair_site a) (&0 + rh_pair_b a)`
  SUBST1_TAC THENL [REWRITE_TAC[REAL_ADD_LID; RH_PAIR_MK_PROJ]; ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_TAPS_MUL_RULE THEN ASM_REWRITE_TAC[RH_PAIR_MK_PROJ]);;

let RH_ACTIVATION_TENT_MASK_MUL = prove
 (`!(r:A ring) (TT:(A)rh_bose) M (j:idx->idx) w c.
        rh_bose r TT /\ rh_mask_valid M /\ rh_mask_applied r M TT j w /\
        w IN ring_carrier (rh_bose_signals r TT) /\
        c IN ring_carrier (rh_bose_signals r TT) /\
        (!i. i IN rh_mask_i M
             ==> rh_bose_taps r TT c
                   (rh_pair_mk (rh_pair_site (rh_mask_head M i)) (&0))) /\
        (!y i. y IN rh_mask_y M /\ i IN ixoption (rh_mask_j M y)
               ==> rh_bose_taps r TT c
                     (rh_pair_mk (rh_pair_site (rh_mask_side_facet M y i)) (&0)))
        ==> rh_bose_read r TT (ring_mul (rh_bose_signals r TT) c w)
              (rh_mask_profile M)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN rh_mask_y M ==> (j:idx->idx) y IN rh_bose_x (TT:(A)rh_bose)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_mask_applied]; ALL_TAC] THEN
  ABBREV_TAC `sh = rh_mask_share (r:A ring) (rh_bose_l (TT:(A)rh_bose))
                     (rh_bose_x TT) M j (w:idx->(idx->num)->A)` THEN
  SUBGOAL_THEN
   `!k. k IN ixoption (rh_mask_y M)
        ==> (sh:idx->idx->(idx->num)->A) k IN
            ring_carrier (rh_bose_signals r TT)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RH_MASK_IXOPTION_LEMMA] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "sh" THENL
     [ASM_SIMP_TAC[RH_MASK_SHARE_NONE; GSYM rh_bose_signals; RING_SUB; RING_SUM];
      ASM_SIMP_TAC[RH_MASK_SHARE_SOME; rh_bose_signals; RH_SIGNAL_VAR]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `w = ring_sum (rh_bose_signals r TT) (ixoption (rh_mask_y M))
          (sh:idx->idx->(idx->num)->A)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[rh_bose_signals; RH_MASK_SUM_SHARE];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (ixoption (rh_mask_y M))` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXOPTION; rh_mask_valid];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_SUM_LMUL] THEN
  MATCH_MP_TAC RH_BOSE_READ_SUM THEN ASM_REWRITE_TAC[RH_MASK_IXOPTION_LEMMA] THEN
  GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(last(CONJUNCTS RH_BOSE_READ_RULE_LEMMA)) THENL
   [ASM_SMT_TAC[RH_MASK_PROFILE_LE_HEAD; rh_mask_head_profile;
      RH_BOSE_READ_SUP_PRIME; rh_mask_valid; RH_ACTIVATION_TENT_AUX;
      RH_MASK_APPLIED_HEAD];
    EXISTS_TAC `rh_mask_side_profile M y` THEN
    ASM_SIMP_TAC[RH_MASK_PROFILE_LE_SIDE; rh_mask_side_profile] THEN
    MATCH_MP_TAC RH_BOSE_READ_SUP_PRIME THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_FINITE_IXOPTION; rh_mask_valid];
      REWRITE_TAC[RH_MASK_IXOPTION_LEMMA];
      ALL_TAC] THEN
    X_GEN_TAC `n:idx` THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC RH_ACTIVATION_TENT_AUX THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
    EXPAND_TAC "sh" THEN ASM_SIMP_TAC[RH_MASK_SHARE_SOME;
      RH_MASK_APPLIED_SIDE_FACET]]);;

let RH_ACTIVATION_TENT_C_MUL = prove
 (`!(r:A ring) (Ls:idx->bool) (Xs:idx->bool) (c:idx->A) w.
        (!l. l IN Ls ==> c l IN ring_carrier r /\ w l IN ring_carrier r)
        ==> (rh_signal_c r Ls (\l. ring_mul r (c l) (w l)):idx->(idx->num)->A) =
            ring_mul (rh_signal_ring r Ls Xs) (rh_signal_c r Ls c)
                     (rh_signal_c r Ls w)`,
  ASM_SIMP_TAC[RH_SIGNAL_RING; rh_signal_c; FUN_EQ_THM; RESTRICTION;
    POLY_CONST_MUL]);;

let RH_ACTIVATION_TENT_C_SUB_MUL = prove
 (`!(r:A ring) (Ls:idx->bool) (Xs:idx->bool) (z:idx->A) c w.
        (!l. l IN Ls
             ==> z l IN ring_carrier r /\ c l IN ring_carrier r /\
                 w l IN ring_carrier r)
        ==> ring_sub (rh_signal_ring r Ls Xs)
              (rh_signal_c r Ls (\l. ring_add r (z l) (ring_mul r (c l) (w l))))
              (rh_signal_c r Ls (\l. ring_mul r (c l) (w l))) =
            (rh_signal_c r Ls z:idx->(idx->num)->A)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub; RH_SIGNAL_RING; rh_signal_c;
    FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `l:idx` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[GSYM POLY_CONST_NEG; GSYM POLY_CONST_ADD] THEN
  X_GEN_TAC `m:idx->num` THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:idx`) THEN ASM_REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`(w:idx->A) l`,`w0:A`) THEN SPEC_TAC(`(c:idx->A) l`,`c0:A`) THEN
  SPEC_TAC(`(z:idx->A) l`,`z0:A`) THEN
  RING_TAC);;

let RH_ACTIVATION_TENT_SMALL_READ_CATALYST = prove
 (`!(r:A ring) (TT:(A)rh_bose) (u:rh_activation_tent) (C:real) (s:real^2)
    (j:idx->idx) (w:idx->A) (c:idx->A) (z:idx->A).
        rh_bose r TT /\ rh_activation_tent u /\ rh_activation_tent_small u C /\
        (!l. l IN rh_bose_l TT
             ==> w l IN ring_carrier r /\ c l IN ring_carrier r /\
                 z l IN ring_carrier r) /\
        rh_mask_applied r (rh_activation_tent_mask u) TT j
          (rh_signal_c r (rh_bose_l TT) w) /\
        rh_view_has (rh_bose_label TT) ((--C) % rh_axis) c /\
        rh_view_has (rh_bose_label TT) (C % rh_axis) c /\
        rh_view_has (rh_bose_label TT) s
          (\l. ring_add r (z l) (ring_mul r (c l) (w l)))
        ==> rh_bose_read r TT (rh_signal_c r (rh_bose_l TT) z)
              (rh_mask_profile (rh_activation_tent_catalyst u s))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!a. abs a <= C
        ==> rh_bose_taps (r:A ring) TT (rh_signal_c r (rh_bose_l TT) c)
              (rh_pair_mk (a % rh_axis) (&0))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_ACTIVATION_TENT_AXIS_TAPS THEN
    EXISTS_TAC `C:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC RH_BOSE_TAPS_HAS_RULE THEN ASM_SIMP_TAC[RH_VIEW_HAS_CENTER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose_read (r:A ring) TT
      (rh_signal_c r (rh_bose_l TT) (\l. ring_mul r (c l) (w l)))
      (rh_mask_profile (rh_activation_tent_mask u))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `rh_bose_l (TT:(A)rh_bose)`;
                   `rh_bose_x (TT:(A)rh_bose)`; `c:idx->A`; `w:idx->A`]
           RH_ACTIVATION_TENT_C_MUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM rh_bose_signals] THEN
    MATCH_MP_TAC RH_ACTIVATION_TENT_MASK_MUL THEN
    EXISTS_TAC `j:idx->idx` THEN
    ASM_SIMP_TAC[RH_ACTIVATION_TENT_MASK_VALID; rh_bose_signals;
                 RH_ACTIVATION_TENT_SIGNAL_C_IN] THEN
    UNDISCH_TAC `rh_activation_tent_small u C` THEN
    REWRITE_TAC[rh_activation_tent_small; rh_activation_tent_mask; rh_mask_head;
                rh_mask_i; rh_mask_y; rh_mask_j; rh_mask_side_facet; rh_mask_row;
                rh_mask_side; IN_SING] THEN
    ASM_SMT_TAC[RH_ACTIVATION_LINE_PAIR_SITE; RH_MASK_IXOPTION_LEMMA;
      RH_MASK_CAP_HD_IXSOME];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose_read (r:A ring) TT
      (rh_signal_c r (rh_bose_l TT)
         (\l. ring_add r (z l) (ring_mul r (c l) (w l))))
      (rh_pair_pl (rh_pair_mk s (&0)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(CONJUNCT1 RH_BOSE_READ_RULE_LEMMA) THEN
    MATCH_MP_TAC RH_BOSE_TAPS_HAS_RULE THEN
    ASM_SIMP_TAC[RH_VIEW_HAS_CENTER; RING_ADD; RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `TT:(A)rh_bose`;
     `rh_signal_c (r:A ring) (rh_bose_l (TT:(A)rh_bose))
        (\l. ring_add r ((z:idx->A) l) (ring_mul r ((c:idx->A) l) ((w:idx->A) l))):
        idx->(idx->num)->A`;
     `rh_signal_c (r:A ring) (rh_bose_l (TT:(A)rh_bose))
        (\l. ring_mul r ((c:idx->A) l) ((w:idx->A) l)):idx->(idx->num)->A`;
     `rh_pair_pl (rh_pair_mk s (&0))`;
     `rh_mask_profile (rh_activation_tent_mask u)`] RH_BOSE_READ_SUB) THEN
  ASM_SIMP_TAC[rh_bose_signals; RH_ACTIVATION_TENT_C_SUB_MUL] THEN
  ASM_SMT_TAC[RH_BOSE_READ_RULE_LEMMA; rh_activation_tent_catalyst;
    RH_MASK_PROFILE_CAP; RH_ACTIVATION_TENT_MASK_VALID; rh_pl_le;
    RH_PL_INF_APPLY]);;
