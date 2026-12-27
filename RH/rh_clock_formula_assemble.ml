(* ========================================================================= *)
(* The correction formula theorem from the template theorem                  *)
(* (RH_CLOCK_FORMULA_OF_TEMPLATE). The calculus of represented formulas      *)
(* (RH/rh_clock_formula_packed.ml) is applied to the template term by        *)
(* term, one rounding on integer coefficients and one on their sum, and      *)
(* the mass and leaf estimates are checked with B^2 Newton rounds.           *)
(*                                                                           *)
(* Encoding (RH/rh_clock_formula_api.ml and                                  *)
(* RH/rh_clock_window_definitions.ml). The correction formula theorem for    *)
(* the cell type C and the ring type R is rh_clock_formula_thm cty rty,      *)
(* polymorphic, with the phantom arguments cty:C->bool and rty:R->bool;      *)
(* that there is a template is rh_clock_window_has_template c t B a b m k    *)
(* rty for a cell set c:C->bool. A hypothesis cannot be polymorphic, so      *)
(* the template hypothesis is asked for the finite cell sets c of the type   *)
(* C of the conclusion (the proof applies it only there), with FINITE c      *)
(* and the span condition for cells in c. The estimates                      *)
(* RH_ASSEMBLE_COVERS, _BASE_BOUND, _CAPACITY, _LEAVES_BOUND and             *)
(* _MASS_BOUND are proved by arithmetic; they and the other lemmas           *)
(* RH_ASSEMBLE_... (among them RH_ASSEMBLE_REP_TERM) are internal.           *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_clock_formula_api.ml";;
needs "RH/rh_clock_window_definitions.ml";;
needs "RH/rh_clock_formula_packed.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_ASSEMBLE_NINE = prove
 (`!x. &36 <= x ==> &9 * x <= exp x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `exp x = exp(x / &2) * exp(x / &2)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(&1 + x / &2) * (&1 + x / &2)` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `&0 <= x * (x / &4 - &8)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ASM_SMT_TAC[REAL_LE_MUL2; REAL_EXP_LE_X]]);;

let RH_ASSEMBLE_TWO_POW = prove
 (`!n. exp(&n / &2) <= &2 pow n`,
  GEN_TAC THEN REWRITE_TAC[real_div; REAL_EXP_N] THEN
  ASM_SMT_TAC[REAL_POW_LE2; REAL_EXP_POS_LE; REAL_EXP_BOUND_LEMMA]);;

let RH_ASSEMBLE_PARAMS = prove
 (`!p. rh_clock_params p
       ==> &1000000 <= &(rh_clock_params_big_b p) /\
           &1 <= &(rh_clock_params_m p) /\
           &(rh_clock_params_m p) <= exp(&(rh_clock_params_big_b p)) /\
           &(rh_clock_params_k p) =
           &4 * &(rh_clock_params_m p) * &(rh_clock_params_big_b p)`,
  ASM_SMT_TAC[RH_CLOCK_PARAMS_BOUNDS; rh_clock_params_k; REAL_OF_NUM_MUL;
    EXP_EQ_0]);;

let RH_ASSEMBLE_EIGHT_MB = prove
 (`!p. rh_clock_params p
       ==> &9 * &(rh_clock_params_m p) * &(rh_clock_params_big_b p) <=
           exp(&2 * &(rh_clock_params_big_b p))`,
  GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP RH_ASSEMBLE_PARAMS) THEN
  ABBREV_TAC `B = &(rh_clock_params_big_b p)` THEN
  ABBREV_TAC `m = &(rh_clock_params_m p)` THEN
  REWRITE_TAC[REAL_ARITH `&2 * B = B + B`; REAL_EXP_ADD] THEN
  SUBGOAL_THEN `&9 * B <= exp B` ASSUME_TAC THENL
   [MATCH_MP_TAC RH_ASSEMBLE_NINE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `&9 * m * B = m * (&9 * B)`] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC);;

let RH_ASSEMBLE_COVERS = prove
 (`!p. rh_clock_params p
       ==> 2 * rh_clock_params_k p < 2 EXP (rh_clock_params_big_b p EXP 2)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_ASSEMBLE_EIGHT_MB) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_ASSEMBLE_PARAMS) THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_MUL;
    GSYM REAL_OF_NUM_POW] THEN
  MP_TAC(SPEC `rh_clock_params_big_b p EXP 2` RH_ASSEMBLE_TWO_POW) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_POW] THEN
  ABBREV_TAC `B = &(rh_clock_params_big_b p)` THEN
  ABBREV_TAC `m = &(rh_clock_params_m p)` THEN DISCH_TAC THEN
  TRANS_TAC REAL_LET_TRANS `exp(&2 * B)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    TRANS_TAC REAL_LTE_TRANS `exp(B pow 2 / &2)` THEN
    ASM_REWRITE_TAC[REAL_EXP_MONO_LT] THEN
    SUBGOAL_THEN `&8 * B <= B pow 2` MP_TAC THENL
     [ASM_SMT_TAC[REAL_POW_2; REAL_LE_RMUL];
      ASM_REAL_ARITH_TAC]]);;

let RH_ASSEMBLE_POWLE = prove
 (`!B c i j. &0 <= c /\ c <= B /\ i < j /\ &1 <= B
             ==> c * B pow i <= B pow j`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `B pow (i + 1)` THEN ASM_SMT_TAC[REAL_POW_ADD; REAL_LE_RMUL;
    REAL_POW_LE; REAL_POW_MONO]);;

let RH_ASSEMBLE_BASE_BOUND = prove
 (`!p (c:C->bool) t.
        rh_clock_formula_setup p c t
        ==> &(rh_clock_formula_setup_base p c) <=
            exp(&(rh_clock_params_big_b p) pow 8)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_clock_formula_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_ASSEMBLE_EIGHT_MB) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_ASSEMBLE_PARAMS) THEN
  ASM_REWRITE_TAC[rh_clock_formula_setup_base; GSYM REAL_OF_NUM_MAX;
    REAL_MAX_LE; GSYM REAL_OF_NUM_POW; GSYM REAL_OF_NUM_ADD;
    GSYM REAL_OF_NUM_MUL] THEN
  ABBREV_TAC `B = &(rh_clock_params_big_b p)` THEN
  ABBREV_TAC `m = &(rh_clock_params_m p)` THEN
  REPEAT CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&1 + B pow 8` THEN
    REWRITE_TAC[REAL_EXP_LE_X] THEN
    MP_TAC(SPECL [`B:real`; `&99`; `0`; `8`] RH_ASSEMBLE_POWLE) THEN
    ASM_SMT_TAC[];
    TRANS_TAC REAL_LE_TRANS `exp(&(rh_clock_params_big_b p) pow 4) pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM REAL_EXP_N; REAL_EXP_MONO_LE] THEN
    MP_TAC(SPECL [`B:real`; `&2`; `4`; `8`] RH_ASSEMBLE_POWLE) THEN
    ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `exp(&2 * B) pow (2 * rh_clock_params_big_b p + 4)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
       [SUBGOAL_THEN `&0 <= m * B` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
        SUBGOAL_THEN `&1 <= m * B` MP_TAC THENL
         [TRANS_TAC REAL_LE_TRANS `&1 * &1` THEN
          CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
          MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC]];
      ASM_REWRITE_TAC[GSYM REAL_EXP_N; REAL_EXP_MONO_LE; GSYM REAL_OF_NUM_ADD;
        GSYM REAL_OF_NUM_MUL] THEN
      MP_TAC(SPECL [`B:real`; `&12`; `2`; `8`] RH_ASSEMBLE_POWLE) THEN
      ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN
        ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `B <= B pow 2` MP_TAC THENL
       [REWRITE_TAC[REAL_POW_2] THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC]]]);;

let RH_ASSEMBLE_CAPACITY = prove
 (`!p (c:C->bool) t.
        rh_clock_formula_setup p c t
        ==> &(rh_clock_formula_setup_base p c EXP
              (7 * rh_clock_params_big_b p EXP 2 + 13)) <=
            exp(&(rh_clock_params_big_b p) pow 16)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_ASSEMBLE_BASE_BOUND) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [rh_clock_formula_setup])
    THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP RH_ASSEMBLE_PARAMS) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_POW] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `exp(&(rh_clock_params_big_b p) pow 8) pow
              (7 * rh_clock_params_big_b p EXP 2 + 13)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_EXP_N; REAL_EXP_MONO_LE; GSYM REAL_OF_NUM_ADD;
    GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
  ABBREV_TAC `B = &(rh_clock_params_big_b p)` THEN
  SUBGOAL_THEN `&7 * B pow 2 + &13 <= B pow 8` ASSUME_TAC THENL
   [MP_TAC(SPECL [`B:real`; `&20`; `2`; `8`] RH_ASSEMBLE_POWLE) THEN
    ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= B pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `B pow 16 = B pow 8 * B pow 8` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_ADD] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_LE]);;

let RH_ASSEMBLE_LEAVES_BOUND = prove
 (`!p (c:C->bool) t.
        rh_clock_formula_setup p c t
        ==> &(rh_clock_formula_setup_base p c EXP
              (7 * rh_clock_params_big_b p EXP 2 + 13) *
              (2 * rh_clock_params_k p)) <=
            exp(&(rh_clock_params_big_b p) pow 30)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_ASSEMBLE_CAPACITY) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [rh_clock_formula_setup])
    THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC(MATCH_MP RH_ASSEMBLE_PARAMS th) THEN
                       ASSUME_TAC(MATCH_MP RH_ASSEMBLE_EIGHT_MB th)) THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  TRANS_TAC REAL_LE_TRANS `exp(&(rh_clock_params_big_b p) pow 16) * exp(&2 *
    &(rh_clock_params_big_b p))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL2];
    REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
    ABBREV_TAC `B = &(rh_clock_params_big_b p)` THEN
    MP_TAC(SPECL [`B:real`; `&3`; `16`; `30`] RH_ASSEMBLE_POWLE) THEN
    ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `B <= B pow 16` MP_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
      MATCH_MP_TAC REAL_POW_MONO THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC]]);;

let RH_ASSEMBLE_MASS_BOUND = prove
 (`!p (c:C->bool) t.
        rh_clock_formula_setup p c t
        ==> &((rh_clock_formula_setup_base p c EXP
               (7 * rh_clock_params_big_b p EXP 2 + 13)) EXP
              (2 * rh_clock_params_k p)) <=
            exp(&(rh_clock_params_m p) * &(rh_clock_params_big_b p) pow 30)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_ASSEMBLE_CAPACITY) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [rh_clock_formula_setup])
    THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP RH_ASSEMBLE_PARAMS) THEN
  GEN_REWRITE_TAC (LAND_CONV) [GSYM REAL_OF_NUM_POW] THEN
  TRANS_TAC REAL_LE_TRANS `exp(&(rh_clock_params_big_b p) pow 16) pow (2 *
    rh_clock_params_k p)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM REAL_EXP_N; REAL_EXP_MONO_LE; GSYM REAL_OF_NUM_MUL] THEN
  ABBREV_TAC `B = &(rh_clock_params_big_b p)` THEN
  ABBREV_TAC `m = &(rh_clock_params_m p)` THEN
  SUBGOAL_THEN `m * (&8 * B pow 17) <= m * B pow 30` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN
     CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RH_ASSEMBLE_POWLE THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `x = y ==> y <= z ==> x <= z`) THEN
    CONV_TAC REAL_RING]);;

let RH_ASSEMBLE_COEFF_BOUND = prove
 (`!p (c:C->bool).
        2 EXP (12 * rh_clock_params_k p) <=
        rh_clock_formula_setup_base p c EXP (2 * rh_clock_params_k p)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `12 * rh_clock_params_k p = 6 * (2 * rh_clock_params_k p)`
  SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[EXP_EXP; EXP_MONO_LE_IMP; RH_CLOCK_FORMULA_SETUP_BASE_GE]);;

let RH_ASSEMBLE_CHARGE_REPLICATE = prove
 (`!h. rh_clock_formula_charge
         (rh_clock_window_mset_replicate h rh_clock_letter_bit) =
       rh_clock_formula_charge_mk h 0 0 F`,
  GEN_TAC THEN
  REWRITE_TAC[rh_clock_formula_charge; rh_clock_window_mset_card;
              rh_clock_window_mset_replicate] THEN
  ASM_CASES_TAC `h = 0` THEN
    ASM_REWRITE_TAC[COND_ID; EMPTY_GSPEC; NSUM_CLAUSES] THEN
  SUBGOAL_THEN `{y | ~((if y = rh_clock_letter_bit then h else 0) = 0)} =
                {rh_clock_letter_bit}` SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[NSUM_SING; rh_clock_letter_cost; rh_clock_letter_scaled;
                MULT_CLAUSES]]);;

let RH_ASSEMBLE_REPLICATE_FACTS = prove
 (`!p h. h <= 2 * rh_clock_params_k p
         ==> rh_clock_window_multiset
               (rh_clock_window_mset_replicate h rh_clock_letter_bit) /\
             (!l. ~(rh_clock_window_mset_replicate h rh_clock_letter_bit l = 0)
                  ==> l IN rh_clock_letters (rh_clock_params_big_b p)) /\
             rh_clock_window_mset_card
               (rh_clock_window_mset_replicate h rh_clock_letter_bit) <=
             2 * rh_clock_params_k p`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[rh_clock_window_multiset; rh_clock_window_mset_replicate] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{rh_clock_letter_bit}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_clock_letters; RH_ASSEMBLE_CHARGE_REPLICATE;
    rh_clock_formula_charge; rh_clock_window_mset_replicate]);;

let RH_ASSEMBLE_REP_TERM = prove
 (`!p (c:C->bool) t e.
        rh_clock_formula_setup p c t /\
        rh_clock_window_term (rh_clock_params_big_b p) e /\
        rh_clock_window_term_bounds (rh_clock_params_big_b p)
          (rh_clock_params_m p) (rh_clock_params_k p) e
        ==> rh_clock_formula_rep p c t (7 * rh_clock_params_big_b p EXP 2 + 11)
              (rh_clock_formula_charge_mk (2 * rh_clock_params_k p)
                 (rh_clock_params_d p - rh_clock_params_m p)
                 (rh_clock_params_d p) T)
              (\(r:R sring) TT.
                  rh_clock_window_term_eval r c t (rh_clock_params_a p)
                    (rh_clock_params_b p) TT e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_clock_params p` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_formula_setup]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_ASSEMBLE_COVERS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_window_term])
    THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [rh_clock_window_term_bounds]) THEN
  ABBREV_TAC `n = rh_clock_params_big_b p EXP 2` THEN
  ABBREV_TAC `sl = rh_clock_window_term_slots e` THEN
  ABBREV_TAC `hh = rh_clock_window_term_high e` THEN
  (* the inserted window *)
  MP_TAC(ISPECL [`p:rh_clock_params`; `c:C->bool`; `t:C->real`; `n:num`;
                 `rh_clock_window_term_pad e`]
    (INST_TYPE [`:R`,`:A`] RH_CLOCK_FORMULA_PACKED_INSERT)) THEN
  ASM_REWRITE_TAC[rh_clock_formula_packed] THEN
  DISCH_THEN(MP_TAC o SPEC `sl:rh_clock_letter->num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "ins") THEN
  (* the high bits *)
  MP_TAC(ISPECL [`p:rh_clock_params`; `c:C->bool`; `t:C->real`;
                 `rh_clock_params_b p`; `n:num`]
    (INST_TYPE [`:R`,`:A`] RH_CLOCK_FORMULA_PACKED_FACTORS)) THEN
  ASM_REWRITE_TAC[rh_clock_formula_packed] THEN
  DISCH_THEN(MP_TAC o SPEC
   `rh_clock_window_mset_replicate hh rh_clock_letter_bit` o CONJUNCT1) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RH_ASSEMBLE_REPLICATE_FACTS THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `7 * n + 11` o MATCH_MP
    (REWRITE_RULE[IMP_CONJ] RH_CLOCK_FORMULA_REP_MONO)) THEN
  REWRITE_TAC[ARITH_RULE `7 * (n:num) + 1 <= 7 * n + 11`] THEN
  DISCH_THEN(LABEL_TAC "high") THEN
  (* the tail *)
  SUBGOAL_THEN
   `rh_clock_formula_rep p c t (7 * n + 11)
      (rh_clock_formula_charge_mk 1 0 0 F)
      (\(r:R sring) TT. if rh_clock_window_term_extra e
                        then TT rh_clock_letter_bit
                        else rh_clock_matrix_one r (c:C->bool))`
  (LABEL_TAC "tail") THENL
   [ASM_CASES_TAC `rh_clock_window_term_extra e` THEN ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL [`p:rh_clock_params`; `c:C->bool`; `t:C->real`;
                     `rh_clock_letter_bit`]
        (INST_TYPE [`:R`,`:A`] RH_CLOCK_FORMULA_REP_LETTER)) THEN
      ASM_SMT_TAC[rh_clock_letters; rh_clock_letter_cost;
        rh_clock_letter_scaled; RH_CLOCK_FORMULA_REP_MONO];
      MP_TAC(ISPECL [`p:rh_clock_params`; `c:C->bool`; `t:C->real`;
                     `7 * n + 11`]
        (INST_TYPE [`:R`,`:A`] RH_CLOCK_FORMULA_REP_ONE)) THEN
      ASM_SMT_TAC[RH_CLOCK_FORMULA_REP_WEAKEN; rh_clock_formula_charge_zero;
        rh_clock_formula_charge_deg; rh_clock_formula_charge_low;
        rh_clock_formula_charge_scaled; rh_clock_formula_charge_force]];
    ALL_TAC] THEN
  (* products *)
  USE_THEN "ins" (fun ins -> USE_THEN "high" (fun high ->
    MP_TAC(MATCH_MP
      (ISPECL [`p:rh_clock_params`; `c:C->bool`; `t:C->real`; `7 * n + 11`]
         (INST_TYPE [`:R`,`:A`] RH_CLOCK_FORMULA_REP_MUL))
      (CONJ (ASSUME `rh_clock_formula_setup p (c:C->bool) t`)
            (CONJ ins high))))) THEN
  DISCH_THEN(LABEL_TAC "core") THEN
  USE_THEN "core" (fun core -> USE_THEN "tail" (fun tail ->
    MP_TAC(MATCH_MP
      (ISPECL [`p:rh_clock_params`; `c:C->bool`; `t:C->real`; `7 * n + 11`]
         (INST_TYPE [`:R`,`:A`] RH_CLOCK_FORMULA_REP_MUL))
      (CONJ (ASSUME `rh_clock_formula_setup p (c:C->bool) t`)
            (CONJ core tail))))) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_CLOCK_FORMULA_REP_WEAKEN THEN
  FIRST_X_ASSUM(fun th -> EXISTS_TAC (rand(rator(concl th))) THEN
    MP_TAC th) THEN
  ASM_REWRITE_TAC[rh_clock_window_term_eval] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[rh_clock_formula_charge_add;
    rh_clock_formula_charge_deg; rh_clock_formula_charge_low;
    rh_clock_formula_charge_scaled; rh_clock_formula_charge_force;
    RH_ASSEMBLE_CHARGE_REPLICATE; rh_clock_formula_charge;
    rh_clock_params_d] THEN
  ASM_SMT_TAC[rh_clock_formula_charge_zero; rh_clock_formula_charge_deg;
    rh_clock_formula_charge_low; rh_clock_formula_charge_scaled]);;

let RH_ASSEMBLE_MARK_EQ = prove
 (`!p (t:C->real).
        rh_clock_formula_mark p t =
        \i j l. rh_clock_letter_is_pad l /\ rh_clock_params_a p <= t i - t j`,
  REWRITE_TAC[FUN_EQ_THM; rh_clock_formula_mark]);;

let RH_ASSEMBLE_AB = prove
 (`!p. rh_clock_params p
       ==> &1000000 <= &(rh_clock_params_q p) /\
           &0 < rh_clock_params_a p /\
           rh_clock_params_a p <= rh_clock_params_b p`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_ASSEMBLE_PARAMS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_PARAMS_LOWER) THEN
  SUBGOAL_THEN `&1000000 <= &(rh_clock_params_q p)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[rh_clock_params_a; rh_clock_params_b] THEN
  ABBREV_TAC `q = &(rh_clock_params_q p)` THEN
  ABBREV_TAC `kk = &(rh_clock_params_k p)` THEN
  SUBGOAL_THEN `&1 <= kk` ASSUME_TAC THENL
   [EXPAND_TAC "kk" THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `&4 * &1 * &1` THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; REAL_LT_MUL];
    MAP_EVERY UNDISCH_TAC [`&1000000 <= q`; `&1 <= kk`] THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `&0 < q * kk` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&1 / (&10 * q * kk) = (&1 / &10) / (q * kk) /\
                  &10 / (q * kk) = &10 / (q * kk)` (fun th -> REWRITE_TAC[th])
                    THENL
     [CONJ_TAC THENL [UNDISCH_TAC `&0 < q * kk` THEN CONV_TAC REAL_FIELD;
                      REFL_TAC];
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN REAL_ARITH_TAC]]);;

let RH_CLOCK_FORMULA_OF_TEMPLATE = prove
 (`!(cty:C->bool) (rty:R->bool).
        (!(c:C->bool) (t:C->real) a b B m k.
            FINITE c /\ 0 < m /\ 0 < B /\ k = 4 * m * B /\
            &0 < a /\ a <= b /\
            (!i j. i IN c /\ j IN c ==> t i - t j < &2 * &m * &B * b)
            ==> rh_clock_window_has_template c t B a b m k rty)
        ==> rh_clock_formula_thm cty rty`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "tmpl") THEN
  REWRITE_TAC[rh_clock_formula_thm] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `rh_clock_formula_setup p (c:C->bool) t` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rh_clock_formula_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_ASSEMBLE_PARAMS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_ASSEMBLE_AB) THEN
  REMOVE_THEN "tmpl" (MP_TAC o SPECL
   [`c:C->bool`; `t:C->real`; `rh_clock_params_a p`; `rh_clock_params_b p`;
    `rh_clock_params_big_b p`; `rh_clock_params_m p`;
    `rh_clock_params_k p`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[rh_clock_params_k; GSYM REAL_OF_NUM_LT] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    TRANS_TAC REAL_LET_TRANS `&4 / &(rh_clock_params_q p)` THEN
    ASM_SIMP_TAC[rh_clock_params_b] THEN
    SUBGOAL_THEN
     `&2 * &(rh_clock_params_m p) * &(rh_clock_params_big_b p) *
      &10 / (&(rh_clock_params_q p) *
             (&4 * &(rh_clock_params_m p) * &(rh_clock_params_big_b p))) =
      &5 / &(rh_clock_params_q p)`
    SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`&1000000 <= &(rh_clock_params_q p)`;
        `&1 <= &(rh_clock_params_m p)`;
        `&1000000 <= &(rh_clock_params_big_b p)`] THEN
      CONV_TAC REAL_FIELD;
      ASM_SIMP_TAC[REAL_LT_DIV2_EQ; REAL_ARITH `&1000000 <= x ==> &0 < x`] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[rh_clock_window_has_template] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:rh_clock_window_term->bool`
    (X_CHOOSE_THEN `cf:rh_clock_window_term->int` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `n = rh_clock_params_big_b p EXP 2` THEN
  SUBGOAL_THEN
   `rh_clock_formula_rep p (c:C->bool) (t:C->real) (7 * n + 13)
      (rh_clock_formula_charge_mk (2 * rh_clock_params_k p)
         (rh_clock_params_d p - rh_clock_params_m p) (rh_clock_params_d p) T)
      (\(r:R sring) (TT:rh_clock_letter->C->C->R).
          sring_sum (rh_clock_matrix_sring r c) s
            (\e. rh_clock_matrix_smul r c (sring_of_int r (cf e))
                   (rh_clock_window_term_eval r c t (rh_clock_params_a p)
                      (rh_clock_params_b p) TT e)))`
  MP_TAC THENL
   [REWRITE_TAC[ARITH_RULE `7 * n + 13 = (7 * n + 12) + 1`] THEN
    MATCH_MP_TAC(INST_TYPE [`:rh_clock_window_term`,`:I`; `:R`,`:A`]
      RH_CLOCK_FORMULA_REP_SUM) THEN
    ASM_REWRITE_TAC[rh_clock_formula_charge_deg] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[rh_clock_params_k; MULT_EQ_0];
      ASM_SMT_TAC[rh_clock_formula_setup_base];
      X_GEN_TAC `e:rh_clock_window_term` THEN DISCH_TAC THEN
      REWRITE_TAC[ARITH_RULE `7 * n + 12 = (7 * n + 11) + 1`] THEN
      MATCH_MP_TAC(INST_TYPE [`:R`,`:A`] RH_CLOCK_FORMULA_REP_ZSMUL) THEN
      ASM_REWRITE_TAC[rh_clock_formula_charge_deg] THEN
      ASM_SMT_TAC[RH_ASSEMBLE_REP_TERM; RH_ASSEMBLE_COEFF_BOUND]];
    ALL_TAC] THEN
  REWRITE_TAC[rh_clock_formula_rep; rh_clock_formula_cert] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(C,rh_clock_letter)rh_clock_expr`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `f:(C,rh_clock_letter)rh_clock_expr` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_clock_formula_charge_deg;
    rh_clock_formula_charge_low; rh_clock_formula_charge_scaled;
    rh_clock_formula_charge_force; RH_ASSEMBLE_MARK_EQ]) THEN
  ASM_REWRITE_TAC[rh_clock_is_correction] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_ASSEMBLE_LEAVES_BOUND; REAL_OF_NUM_LE];
    ASM_SMT_TAC[RH_ASSEMBLE_MASS_BOUND];
    ASM_SMT_TAC[rh_clock_formula_input]]);;
