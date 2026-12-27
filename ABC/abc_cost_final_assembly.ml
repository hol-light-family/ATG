(* ========================================================================= *)
(* Assembly of the price argument. A winning target label forces a price     *)
(* jump (ABC_COST_PRICE_JUMP): for a smaller increment ABC_COST_MARKED_BOUND *)
(* applies, a residue is chosen that permits decoding and recovery on the    *)
(* matching tensor, and the activation inequality contradicts the numbers    *)
(* (ABC_COST_FINAL_MISMATCH). Transport and saving are then incompatible     *)
(* (ABC_COST_NO_TRANSPORT_OF): a pigeonhole estimate (ABC_COST_SMALL_STEP)   *)
(* gives a label with a small increment.                                     *)
(*                                                                           *)
(*   ABC_COST_PRICE_JUMP                  the price jump at a winning label  *)
(*   ABC_COST_NO_TRANSPORT_OF             no transport, given the prices     *)
(*                                                                           *)
(* Encoding (conventions of ABC/abc_cost_data.ml, ABC/abc_cost_stack.ml,     *)
(* ABC/abc_cost_upper_defs.ml, ABC/abc_cost_focus_spec.ml,                   *)
(* ABC/abc_height_price_spec.ml, ABC/abc_cost_marked_spec.ml).               *)
(* - The price jump quantifies over all number fields: no proposition        *)
(*   names it; what it states is the statement of ABC_COST_PRICE_JUMP,       *)
(*   polymorphic in the type A of the field k:A ring. Its hypotheses:        *)
(*   field k, number_field k, a valid scale sc, data d (abc_cost_data k sc   *)
(*   on the labels j < N, N = abc_scale_big_n sc), a cold price H            *)
(*   (rh_cold_price k H) with a menu (abc_height_price_menu k H) and         *)
(*   recovery (abc_cost_recovery k H), a label i < N with 1 <= i; that d     *)
(*   wins at i, is tall and is decodable are abc_loose_probe_data_wins of    *)
(*   the loose probe data, abc_cost_data_tall on the labels j < N at         *)
(*   abc_cost_threshold sc, and abc_cost_data_decodable k sc d. The prices   *)
(*   compared are rh_flex_price_real H (abc_cost_data_layout sc d)           *)
(*   (abc_cost_data_u k sc d j) at j = i and j = i + 1; the jump is          *)
(*   &1 / &(abc_scale_mstar sc).                                             *)
(* - ABC_COST_NO_TRANSPORT_OF has one hypothesis, the prices: for every      *)
(*   ring k:A ring with field k and number_field k a cold price with menu    *)
(*   and recovery (ABC_COST_PRICES of ABC/abc_cost_main.ml supplies it). No  *)
(*   proposition names its consequent, which states for the fields k:A ring  *)
(*   that transport and saving are incompatible (encoding: the head of       *)
(*   ABC/abc_cost_data.ml). The theorems hold for every type A.              *)
(* - The proofs cite the theorems of the parts, for which this file needs    *)
(*   four more files: ABC_COST_BOUND_SPEC of                                 *)
(*   ABC/abc_cost_stack_bound_apply.ml (both proofs), ABC_COST_MARKED_BOUND  *)
(*   of ABC/abc_cost_marked_result.ml, ABC_COST_TEST_SPEC of                 *)
(*   ABC/abc_cost_restore_result.ml and ABC_COST_ACTIVATION of               *)
(*   ABC/abc_cost_focus_result.ml (the proof of ABC_COST_PRICE_JUMP; the     *)
(*   last for the number field k:A ring and the residue field                *)
(*   integer_mod_ring p : int ring); ABC_COST_PRICE_JUMP itself in the       *)
(*   proof of ABC_COST_NO_TRANSPORT_OF.                                      *)
(* - Lemmas: ABC_COST_FINAL_ASSEMBLY_MARKED_INTEGRAL and _FOCUS_INTEGRAL     *)
(*   (marked and focus tensors of integral tensors are integral).            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_stack_bound_interface.ml";;
needs "ABC/abc_cost_marked_spec.ml";;
needs "ABC/abc_cost_restore_spec.ml";;
needs "ABC/abc_cost_final_select.ml";;
needs "ABC/abc_cost_final_numbers.ml";;
needs "ABC/abc_cost_copy.ml";;
needs "ABC/abc_cost_log_card.ml";;
needs "ABC/abc_scale_bounds.ml";;
needs "Tensor/rh_price_basic.ml";;
needs "ABC/abc_cost_stack_bound_apply.ml";;
needs "ABC/abc_cost_marked_result.ml";;
needs "ABC/abc_cost_restore_result.ml";;
needs "ABC/abc_cost_focus_result.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: integrality of marked and focus tensors.                 *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_FINAL_ASSEMBLY_MARKED_INTEGRAL = prove
 (`!(k:A ring) m U C (X:idx->bool) z.
        (!x. x IN X ==> U x IN ring_carrier (ring_of_integers k) /\
                        C x IN ring_carrier (ring_of_integers k)) /\
        z IN ixprod (ixnums m) (ixpow X m)
        ==> abc_cost_marked_tensor k m U C z IN
            ring_carrier (ring_of_integers k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_cost_marked_tensor] THEN
  MATCH_MP_TAC(el 4 (CONJUNCTS
    (SPEC_ALL ABC_COST_STACK_BOUND_INTERFACE_OI))) THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ixapp {i:num | i < m} (ixsnd z) j IN (X:idx->bool)` MP_TAC THENL
   [MATCH_MP_TAC TR_BASIC_IXAPP_IN_IXPI THEN ASM_SMT_TAC[FINITE_NUMSEG_LT;
     ixpow; TR_BASIC_IXPROD_FST_SND];
    COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;

let ABC_COST_FINAL_ASSEMBLY_FOCUS_INTEGRAL = prove
 (`!(k:A ring) m U C (L:(real^2)layout) sm sa st y.
        (!x. x IN tr_tensor_layout_fmt L
             ==> U x IN ring_carrier (ring_of_integers k) /\
                 C x IN ring_carrier (ring_of_integers k)) /\
        y IN tr_tensor_layout_fmt (abc_cost_focal L sm sa st m)
        ==> abc_cost_focus k m U C y IN ring_carrier (ring_of_integers k)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ABC_COST_FOCAL_FMT; abc_cost_focus_idx] THEN STRIP_TAC THEN
  REWRITE_TAC[abc_cost_focus] THEN ASM_SMT_TAC[ABC_COST_STACK_BOUND_INTERFACE_OI;
    ABC_COST_FINAL_ASSEMBLY_MARKED_INTEGRAL; TR_BASIC_IXPROD_FST_SND]);;

(* ------------------------------------------------------------------------- *)
(* The assembly.                                                             *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_PRICE_JUMP = prove
 (`!(k:A ring) (sc:real#num) (d:(A,num)abc_cost_data)
     (H:plane_price) (i:num).
        field k /\ number_field k /\ abc_scale sc /\
        abc_cost_data k sc {j | j < abc_scale_big_n sc} d /\
        rh_cold_price k H /\ abc_height_price_menu k H /\
        abc_cost_recovery k H /\
        i < abc_scale_big_n sc /\ 1 <= i /\
        abc_loose_probe_data_wins k sc
          (abc_cost_data_to_loose_probe_data d) i /\
        abc_cost_data_tall {j | j < abc_scale_big_n sc} d
          (abc_cost_threshold sc) /\
        abc_cost_data_decodable k sc d
        ==> rh_flex_price_real H (abc_cost_data_layout sc d)
              (abc_cost_data_u k sc d i) + &1 / &(abc_scale_mstar sc) <
            rh_flex_price_real H (abc_cost_data_layout sc d)
              (abc_cost_data_u k sc d (i + 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL ABC_COST_MARKED_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fee") THEN
  MP_TAC(SPEC_ALL ABC_COST_BOUND_SPEC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `i:num`) (MP_TAC o SPEC `i:num`)) THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 < i <=> 1 <= i`; abc_cost_data_in_range] THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt (abc_cost_data_layout sc d)
        ==> abc_cost_data_u k sc d i x IN
            ring_carrier (ring_of_integers (k:A ring)) /\
            abc_cost_data_c k sc d i x IN ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_COST_STACK_BOUND_INTERFACE_U_INTEGRAL;
                 ABC_COST_STACK_BOUND_INTERFACE_C_INTEGRAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `sc:real#num`; `d:(A,num)abc_cost_data`; `H:plane_price`;
    `max (&2) (tr_tensor_flat_width (abc_cost_scene_sites (abc_scale_scene sc)))`;
    `abc_cost_focal (abc_cost_data_layout sc (d:(A,num)abc_cost_data))
       (abc_cost_scene_m (abc_scale_scene sc))
       (abc_cost_scene_a (abc_scale_scene sc))
       (abc_cost_scene_t (abc_scale_scene sc)) (abc_scale_mstar sc)`;
    `abc_cost_focus (k:A ring) (abc_scale_mstar sc) (abc_cost_data_u k sc d i)
       (abc_cost_data_c k sc (d:(A,num)abc_cost_data) i)`]
   ABC_COST_DATA_SELECT_RESIDUE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ABC_COST_FINAL_ASSEMBLY_FOCUS_INTEGRAL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `res:(A)abc_cost_data_residue`
   (X_CHOOSE_THEN `cheap:(real^2)layout->(idx->int)->real->bool`
   (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL
   [`k:A ring`; `sc:real#num`; `d:(A,num)abc_cost_data`; `p:num`;
    `res:(A)abc_cost_data_residue`;
    `cheap:(real^2)layout->(idx->int)->real->bool`;
    `max (&2) (tr_tensor_flat_width (abc_cost_scene_sites (abc_scale_scene sc)))`;
    `b:num`] ABC_COST_TEST_SPEC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LE_MAX; REAL_LE_REFL] THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP ABC_COST_UPPER_PRICE_RECOVERS_MID);
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [abc_cost_data_residue]) THEN
  MP_TAC(ISPECL
   [`sc:real#num`;
    `rh_flex_price_real (H:plane_price)
       (abc_cost_data_layout sc d) (abc_cost_data_u k sc d i)`;
    `abc_cost_data_p sc (d:(A,num)abc_cost_data)`;
    `log(&(CARD (ixpow (abc_cost_data_residue_v
                          (res:(A)abc_cost_data_residue)) (abc_scale_n sc))))`;
    `log(&(CARD (ixpow (abc_cost_data_residue_b
                          (res:(A)abc_cost_data_residue)) (abc_scale_n sc))))`]
   ABC_COST_FINAL_MISMATCH) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_CARD_IXPOW; REAL_OF_NUM_POW; LOG_POW; REAL_ADD_LDISTRIB;
     REAL_LE_LMUL; CARD_EQ_0];
    DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o INST
   [`abc_cost_scene_m (abc_scale_scene sc)`,`sm:real^2`;
    `abc_cost_scene_sites (abc_scale_scene sc)`,`s:real^2->bool`;
    `abc_scale_mstar sc`,`m:num`; `H:plane_price`, `P:plane_price`;
    `rh_flex_price_real (H:plane_price)
       (abc_cost_data_layout sc d) (abc_cost_data_u k sc d i)`,`u:real`;
    `abc_cost_data_p sc (d:(A,num)abc_cost_data) -
     &3 * &(abc_scale_n sc) * abc_scale_s sc pow 120`,`c:real`;
    `abc_cost_marking_cost sc`,`fee:real`;
    `max (&2) (tr_tensor_flat_width (abc_cost_scene_sites (abc_scale_scene sc)))`,
    `wb:real`; `b:num`,`sb:num`] o
   PART_MATCH (last o conjuncts o lhand) ABC_COST_ACTIVATION o concl) THEN
  ASM_SIMP_TAC[ETA_AX; FIELD_INTEGER_MOD_RING; TR_BASIC_FINITE_IXPOW;
    TR_BASIC_IXPOW_EQ_EMPTY; ABC_COST_SCENE_SITES_FINITE; ABC_COST_SCENE_A_MEM;
    ABC_COST_SCENE_M_MEM; ABC_COST_SCENE_T_MEM; ABC_COST_SCENE_BONUS; REAL_LE_MAX;
    REAL_LE_REFL; ABC_COST_STACK_BOUND_INTERFACE_FINITE;
    ARITH_RULE `2 <= n <=> 1 < n`; ABC_SCALE_MSTAR_GT_ONE;
    ABC_COST_DATA_LAYOUT_SUPP; NOT_IMP] THEN CONJ_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXISTS_TAC `abc_cost_data_base_layout sc (d:(A,num)abc_cost_data)` THEN
      REWRITE_TAC[abc_cost_data_layout];
      ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_REAL; RING_OF_INTEGERS_SUBSET;
        RH_COLD_PRICE_PRICE];
      ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_REAL; RH_BOT_LE; RING_OF_INTEGERS_SUBSET;
        RH_COLD_PRICE_PRICE];
      ASM_SMT_TAC[abc_cost_marking_cost; REAL_LE_MUL; RH_PRICE_WIDTH_NONNEG;
        RH_COLD_PRICE_PRICE; ABC_COST_SCENE_SITES_FINITE;
        ABC_COST_SCENE_SITES_NONEMPTY; REAL_LE_DIV; ABC_SCALE_ZETA_POS];
      ASM_SMT_TAC[ABC_COST_FOCAL_FMT]];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_COST_RESTORE_RESULT_RLOG; ABC_COST_RESTORE_RESULT_IXPOW]);;

let ABC_COST_NO_TRANSPORT_OF = prove
 (`(!k:A ring.
        field k /\ number_field k
        ==> ?H:plane_price.
              rh_cold_price k H /\ abc_height_price_menu k H /\
              abc_cost_recovery k H)
   ==>
    !sc. abc_scale sc
         ==> ?h0. !(k:A ring) (d:(A,num)abc_cost_data).
                    field k /\ number_field k /\
                    abc_cost_data k sc {i | i < abc_scale_big_n sc} d /\
                    (!i. i < abc_scale_big_n sc
                         ==> abc_loose_probe_data_wins k sc
                               (abc_cost_data_to_loose_probe_data d) i) /\
                    abc_cost_data_tall {i | i < abc_scale_big_n sc} d h0
                    ==> ~abc_cost_data_decodable k sc d`,
  DISCH_THEN(LABEL_TAC "prices") THEN X_GEN_TAC `sc:real#num` THEN DISCH_TAC THEN
  EXISTS_TAC `abc_cost_threshold sc` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_TAC THEN REMOVE_THEN "prices" (MP_TAC o SPEC `k:A ring`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `H:plane_price` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL ABC_COST_BOUND_SPEC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`sc:real#num`;
    `\j. rh_flex_price_real (H:plane_price)
           (abc_cost_data_layout sc (d:(A,num)abc_cost_data))
           (abc_cost_data_u (k:A ring) sc d j)`] ABC_COST_SMALL_STEP) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ABC_SCALE_BIG_N_POS; abc_cost_data_in_range];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL ABC_COST_PRICE_JUMP) THEN
  ASM_SIMP_TAC[] THEN RULE_ASSUM_TAC BETA_RULE THEN
  SUBGOAL_THEN
   `&1 / (&2 * &(abc_scale_mstar sc)) <= &1 / &(abc_scale_mstar sc)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[real_div; REAL_MUL_LID; REAL_LE_INV2];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;
