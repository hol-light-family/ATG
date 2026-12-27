(* ------------------------------------------------------------------------- *)
(* First compression on the host: a fast host is computed by one slab on the *)
(* terminals of a processor (TR_TENSOR_DIAGONAL_PHASE_A_HOST_SLAB);          *)
(* compressing this one-slab library gives a kit and a cost gate, i.e. a bus *)
(* whose loom is small, bounded and correct; its value is within 1/4 of the  *)
(* host value (TR_TENSOR_DIAGONAL_PHASE_A_NEAR), and the loom gives a soup   *)
(* with the phase A bounds (TR_TENSOR_DIAGONAL_LOOM_EXISTS_SOUP of           *)
(* Tensor/tr_tensor_diagonal_phase_a_speed.ml). Hence                        *)
(* tr_tensor_diagonal_has_compression implies tr_tensor_diagonal_phase_a     *)
(* (TR_TENSOR_DIAGONAL_PHASE_A_FINAL).                                       *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_final.ml,              *)
(* Tensor/tr_tensor_diagonal_grammar_spec.ml,                                *)
(* Tensor/tr_tensor_diagonal_phase_a_bus.ml and                              *)
(* Tensor/tr_tensor_diagonal_phase_a_loom_host.ml):                          *)
(* - The parameters p = 10 pow 1300 and z = peak + 10 pow 10 are the         *)
(*   constants tr_tensor_diagonal_phase_a_p and tr_tensor_diagonal_phase_a_z *)
(*   (pass their definitions to DIAG_BOUND_TAC as equation hints).           *)
(* - The compression of the one-slab library is the predicate                *)
(*   tr_tensor_diagonal_phase_a_comp s sl C kit: the compression data        *)
(*   tr_tensor_diagonal_grammar_compression (gate C, kits kit with records,  *)
(*   keys and statistics in num) for the library with index set {0}, arity   *)
(*   tr_tensor_diagonal_scale_arity s and slab sl at 0. Its bus is           *)
(*   tr_tensor_diagonal_mk_bus (kit 0) C.                                    *)
(* - Slabs have vertex and state types num (as in                            *)
(*   tr_tensor_diagonal_has_compression and                                  *)
(*   TR_TENSOR_DIAGONAL_CODEC_FAST_SLAB); the validity of a slab is the      *)
(*   hypothesis tr_tensor_diagonal_slab. Hosts are functions                 *)
(*   (num->bool)->bool->num->(num->num->bool)->int.                          *)
(*   tr_tensor_diagonal_phase_a_works quantifies over the invocations        *)
(*   u IN tr_tensor_diagonal_scale_invoc s.                                  *)
(* - The validity of a scale is the hypothesis tr_tensor_diagonal_scale s;   *)
(*   the sums are over the finite sets of pids, calls and invocations;       *)
(*   inputs x range over all functions (the values only depend on the pids). *)
(*   TR_TENSOR_DIAGONAL_PHASE_A_ASK_EASY uses the domain of the invocation   *)
(*   codec as carrier.                                                       *)
(* - TR_TENSOR_DIAGONAL_PHASE_A_FINAL and                                    *)
(*   TR_TENSOR_DIAGONAL_COMPRESSION_IMPLIES_PHASE_A_ASSEMBLY_STEP both state *)
(*   the implication from tr_tensor_diagonal_has_compression to              *)
(*   tr_tensor_diagonal_phase_a (no proposition names it).                   *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_final.ml";;
needs "Tensor/tr_tensor_diagonal_meso_spec.ml";;
needs "Tensor/tr_tensor_diagonal_disk_spec.ml";;
needs "Tensor/tr_tensor_diagonal_phase_a_weave.ml";;
needs "Tensor/tr_tensor_diagonal_phase_a_loom_host.ml";;
needs "Tensor/tr_tensor_diagonal_host_codec.ml";;
needs "Tensor/tr_tensor_diagonal_bound.ml";;
needs "Tensor/tr_tensor_diagonal_dsl_grid.ml";;
needs "Tensor/tr_tensor_diagonal_dsl_logic.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Parameters and sizes.                                                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_phase_a_p = new_definition
 `tr_tensor_diagonal_phase_a_p = 10 EXP 1300`;;

let tr_tensor_diagonal_phase_a_z = new_definition
 `tr_tensor_diagonal_phase_a_z = tr_tensor_diagonal_peak + 10 EXP 10`;;

let TR_TENSOR_DIAGONAL_PHASE_A_ARITY_POS = prove
 (`!s. tr_tensor_diagonal_scale s ==> 0 < tr_tensor_diagonal_scale_arity s`,
  ASM_SMT_TAC[tr_tensor_diagonal_scale_arity; LT_MULT; TR_TENSOR_DIAGONAL_SCALE_L_POS;
    tr_tensor_diagonal_scale_n;
    TR_TENSOR_DIAGONAL_SCALE_B_POS]);;

let TR_TENSOR_DIAGONAL_PHASE_A_HEADER_LEN_LE = prove
 (`!s. tr_tensor_diagonal_scale_header_len s <= 3 * tr_tensor_diagonal_scale_L s + 2`,
  REWRITE_TAC[tr_tensor_diagonal_scale_header_len; TR_TENSOR_DIAGONAL_SCALE_HEADER_LEN]);;

let TR_TENSOR_DIAGONAL_PHASE_A_ARITY_BOUND = prove
 (`!s. tr_tensor_diagonal_scale s
       ==> tr_tensor_diagonal_scale_arity s <= tr_tensor_diagonal_scale_B s tr_tensor_diagonal_phase_a_z`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_scale_arity; tr_tensor_diagonal_phase_a_z] THEN
  DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [TR_TENSOR_DIAGONAL_PHASE_A_HEADER_LEN_LE] []);;

let TR_TENSOR_DIAGONAL_PHASE_A_PID_FACTS = prove
 (`!s. FINITE (tr_tensor_diagonal_scale_pid s) /\ CARD (tr_tensor_diagonal_scale_pid s) = tr_tensor_diagonal_scale_N s`,
  GEN_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_scale_pid s =
                cartesian_product {i:num | i < tr_tensor_diagonal_scale_L s} (\i. (:bool))` SUBST1_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_scale_pid; cartesian_product; IN_UNIV]; ALL_TAC] THEN
  SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE; FINITE_NUMSEG_LT; FINITE_BOOL; TR_TENSOR_DIAGONAL_MAP_CARD_CP; CARD_BOOL;
           NPRODUCT_CONST; CARD_NUMSEG_LT; tr_tensor_diagonal_scale_N]);;

let TR_TENSOR_DIAGONAL_PHASE_A_TOTAL = prove
 (`!s. tr_tensor_diagonal_scale s
       ==> nsum (tr_tensor_diagonal_scale_pid s) (\p. tr_tensor_diagonal_scale_arity s) <=
           tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_B s tr_tensor_diagonal_phase_a_z`,
  ASM_SMT_TAC[NSUM_CONST; TR_TENSOR_DIAGONAL_PHASE_A_PID_FACTS; LE_MULT_LCANCEL;
    TR_TENSOR_DIAGONAL_PHASE_A_ARITY_BOUND]);;

let TR_TENSOR_DIAGONAL_PHASE_A_WORDS = prove
 (`!n. FINITE {u:num->bool | EXTENSIONAL {j:num | j < n} u} /\
       CARD {u:num->bool | EXTENSIONAL {j:num | j < n} u} = 2 EXP n`,
  GEN_TAC THEN
  SUBGOAL_THEN `{u:num->bool | EXTENSIONAL {j:num | j < n} u} =
                cartesian_product {j:num | j < n} (\j. (:bool))` SUBST1_TAC THENL
   [REWRITE_TAC[cartesian_product; IN_UNIV]; ALL_TAC] THEN
  SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE; FINITE_NUMSEG_LT; FINITE_BOOL; TR_TENSOR_DIAGONAL_MAP_CARD_CP; CARD_BOOL;
           NPRODUCT_CONST; CARD_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_PHASE_A_CABLES = prove
 (`!s. FINITE (tr_tensor_diagonal_scale_cables s) /\
       CARD (tr_tensor_diagonal_scale_cables s) = (2 EXP tr_tensor_diagonal_scale_n s) EXP tr_tensor_diagonal_scale_L s`,
  GEN_TAC THEN SIMP_TAC[tr_tensor_diagonal_scale_cables; FINITE_CARTESIAN_PRODUCT_FINITE;
    FINITE_NUMSEG_LT; TR_TENSOR_DIAGONAL_PHASE_A_WORDS; TR_TENSOR_DIAGONAL_MAP_CARD_CP;
    NPRODUCT_CONST; CARD_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_PHASE_A_CALLS = prove
 (`!s. tr_tensor_diagonal_scale s
       ==> FINITE (tr_tensor_diagonal_scale_call s) /\
           CARD (tr_tensor_diagonal_scale_call s) <=
           2 EXP (tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_B s tr_tensor_diagonal_phase_a_z)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE (cartesian_product (tr_tensor_diagonal_scale_pid s) (\p. tr_tensor_diagonal_scale_cables s)) /\
                CARD (cartesian_product (tr_tensor_diagonal_scale_pid s) (\p. tr_tensor_diagonal_scale_cables s)) =
                ((2 EXP tr_tensor_diagonal_scale_n s) EXP tr_tensor_diagonal_scale_L s) EXP tr_tensor_diagonal_scale_N s`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE; TR_TENSOR_DIAGONAL_PHASE_A_PID_FACTS; TR_TENSOR_DIAGONAL_PHASE_A_CABLES;
             TR_TENSOR_DIAGONAL_MAP_CARD_CP; NPRODUCT_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_scale_wiring s SUBSET
                cartesian_product (tr_tensor_diagonal_scale_pid s) (\p. tr_tensor_diagonal_scale_cables s)`
  ASSUME_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_scale_wiring; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_scale_call; FINITE_CROSS; CARD_CROSS; FINITE_SUBSET;
    tr_tensor_diagonal_scale_pin; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  TRANS_TAC LE_TRANS `(tr_tensor_diagonal_scale_D s + 1) *
                      ((2 EXP tr_tensor_diagonal_scale_n s) EXP tr_tensor_diagonal_scale_L s) EXP tr_tensor_diagonal_scale_N s` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[LE_MULT_LCANCEL; CARD_SUBSET];
    REWRITE_TAC[tr_tensor_diagonal_phase_a_z] THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []]);;

(* ------------------------------------------------------------------------- *)
(* The compression of the one-slab library and its bus.                      *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_phase_a_comp = new_definition
 `tr_tensor_diagonal_phase_a_comp s (sl:(num,num)tr_tensor_diagonal_slab)
      (C:(num)tr_tensor_diagonal_cost_gate) (kit:num->(num,num,num)tr_tensor_diagonal_kit) <=>
    tr_tensor_diagonal_grammar_compression s tr_tensor_diagonal_phase_a_z 100 {0}
      (\a:num. tr_tensor_diagonal_scale_arity s) (\a:num. sl) C kit`;;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS = prove
 (`!s (sl:(num,num)tr_tensor_diagonal_slab) C kit.
     tr_tensor_diagonal_phase_a_comp s sl C kit
     ==> tr_tensor_diagonal_bus s (tr_tensor_diagonal_mk_bus (kit 0) C)`,
  ASM_SMT_TAC[tr_tensor_diagonal_phase_a_comp; tr_tensor_diagonal_grammar_compression;
    tr_tensor_diagonal_bus;
    tr_tensor_diagonal_bus_kit; tr_tensor_diagonal_bus_gate]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SMALL = prove
 (`!s (sl:(num,num)tr_tensor_diagonal_slab) C kit.
     tr_tensor_diagonal_phase_a_comp s sl C kit
     ==> tr_tensor_diagonal_bus_small s (tr_tensor_diagonal_mk_bus (kit 0) C)`,
  ASM_SMT_TAC[tr_tensor_diagonal_phase_a_comp; tr_tensor_diagonal_grammar_compression;
    tr_tensor_diagonal_bus_small;
    tr_tensor_diagonal_bus_kit; tr_tensor_diagonal_bus_gate; tr_tensor_diagonal_grammar_tiny]);;

let TR_TENSOR_DIAGONAL_PHASE_A_BOUNDED = prove
 (`!s (sl:(num,num)tr_tensor_diagonal_slab) C kit.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_phase_a_comp s sl C kit
     ==> tr_tensor_diagonal_bus_bounded s (tr_tensor_diagonal_mk_bus (kit 0) C)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_phase_a_comp; tr_tensor_diagonal_grammar_compression; IN_SING] THEN
  STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_bus_bounded; TR_TENSOR_DIAGONAL_PHASE_A_BUS_IN_DEAL;
              tr_tensor_diagonal_bus_accepted; tr_tensor_diagonal_bus_exponent] THEN
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_bus_cost s (tr_tensor_diagonal_mk_bus ((kit:num->(num,num,num)tr_tensor_diagonal_kit) 0) C) t =
                tr_tensor_diagonal_bundle_cost (tr_tensor_diagonal_scale_pid s) (\p. kit 0) (SND t)` SUBST1_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_bus_cost; tr_tensor_diagonal_bundle_cost; tr_tensor_diagonal_bus_kit]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_bus_kit; tr_tensor_diagonal_bus_gate] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `tr_tensor_diagonal_scale_pid s` TR_TENSOR_DIAGONAL_PHASE_A_RX_ENUM) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_PHASE_A_PID_FACTS] THEN
  ABBREV_TAC `Ix = {i:num | i < tr_tensor_diagonal_scale_N s}` THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->num->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
    [`Ix:num->bool`; `\i:num. 0`; `\i. tr_tensor_diagonal_scale_query s x (FST (t:(num#((num->bool)->num->num->bool))#((num->bool)->num->num))) ((e:num->num->bool) i)`;
     `tr_tensor_diagonal_scale_shift (FST (FST (t:(num#((num->bool)->num->num->bool))#((num->bool)->num->num))))`;
     `RESTRICTION Ix (\i. SND (t:(num#((num->bool)->num->num->bool))#((num->bool)->num->num))
       ((e:num->num->bool) i))`]) THEN
  MP_TAC(ISPECL [`Ix:num->bool`; `tr_tensor_diagonal_scale_pid s`; `e:num->num->bool`;
                 `\p:num->bool. (kit:num->(num,num,num)tr_tensor_diagonal_kit) 0`;
                 `SND (t:(num#((num->bool)->num->num->bool))#((num->bool)->num->num))`]
         TR_TENSOR_DIAGONAL_PHASE_A_RX_COST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `nsum Ix (\i. tr_tensor_diagonal_mcard (RESTRICTION Ix (\i. SND (t:(num#((num->bool)->num->num->bool))#((num->bool)->num->num)) ((e:num->num->bool) i)) i)) =
                nsum (tr_tensor_diagonal_scale_pid s) (\p. tr_tensor_diagonal_mcard (SND t p))` SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `nsum Ix (\i. (\p. tr_tensor_diagonal_mcard (SND (t:(num#((num->bool)->num->num->bool))#((num->bool)->num->num)) p)) ((e:num->num->bool) i))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSUM_EQ THEN SIMP_TAC[RESTRICTION];
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_PHASE_A_RX_NSUM THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[TR_TENSOR_DIAGONAL_SCALE_SHIFT_NONPOS] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "Ix" THEN REWRITE_TAC[FINITE_NUMSEG_LT];
      MP_TAC(ISPECL [`Ix:num->bool`; `tr_tensor_diagonal_scale_pid s`; `e:num->num->bool`;
                     `\p:num->bool. tr_tensor_diagonal_scale_arity s`] TR_TENSOR_DIAGONAL_PHASE_A_RX_NSUM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_PHASE_A_TOTAL THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_CARTESIAN_PRODUCT];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC LE_TRANS `tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_B s tr_tensor_diagonal_phase_a_z *
                      tr_tensor_diagonal_scale_B s 1` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[tr_tensor_diagonal_scale_loom_cap; tr_tensor_diagonal_phase_a_z] THEN
  DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []);;

(* ------------------------------------------------------------------------- *)
(* A slab computing the host.                                                *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_phase_a_works = new_definition
 `tr_tensor_diagonal_phase_a_works s (sl:(num,num)tr_tensor_diagonal_slab)
      (Fh:(num->bool)->bool->num->(num->num->bool)->int) <=>
    !u. u IN tr_tensor_diagonal_scale_invoc s
        ==> tr_tensor_diagonal_slab_value sl (tr_tensor_diagonal_scale_ask s u) = tr_tensor_diagonal_host_run Fh u`;;

let TR_TENSOR_DIAGONAL_PHASE_A_WIRING_FINITE = prove
 (`!s. FINITE (tr_tensor_diagonal_scale_wiring s)`,
  MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_HOST_VERIFY_WIRING_FINITE);;

let TR_TENSOR_DIAGONAL_PHASE_A_SUM_HOST = prove
 (`!s (sl:(num,num)tr_tensor_diagonal_slab) Fh x.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_phase_a_works s sl Fh
     ==> tr_tensor_diagonal_host_val s Fh x =
         sum (tr_tensor_diagonal_scale_call s)
           (\a. &2 zpow tr_tensor_diagonal_scale_shift (FST a) *
                real_of_int (iproduct (tr_tensor_diagonal_scale_pid s)
                               (\p. tr_tensor_diagonal_slab_value sl (tr_tensor_diagonal_scale_query s x a p))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_val; tr_tensor_diagonal_host_pin_counts; int_isum] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [tr_tensor_diagonal_scale_call] THEN
  SIMP_TAC[TR_TENSOR_DIAGONAL_GSOCK_SUM_CROSS; TR_TENSOR_DIAGONAL_PHASE_A_WIRING_FINITE;
    tr_tensor_diagonal_scale_pin; FINITE_NUMSEG_LT; GSYM SUM_LMUL] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `c:(num->bool)->num->num->bool` THEN DISCH_TAC THEN
  BETA_TAC THEN REWRITE_TAC[tr_tensor_diagonal_scale_shift] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC IPRODUCT_EQ THEN X_GEN_TAC `p:num->bool` THEN DISCH_TAC THEN BETA_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_scale_query] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_scale_invoke x (i:num,c:(num->bool)->num->num->bool) p IN
                tr_tensor_diagonal_scale_invoc s` ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_PHASE_A_BUS_INVOKE_IN THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_scale_call; IN_CROSS; tr_tensor_diagonal_scale_pin; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_phase_a_works; tr_tensor_diagonal_host_run;
    tr_tensor_diagonal_scale_invoke;
    tr_tensor_diagonal_scale_header_of]);;

let TR_TENSOR_DIAGONAL_PHASE_A_NEAR = prove
 (`!s (sl:(num,num)tr_tensor_diagonal_slab) C kit Fh x.
     tr_tensor_diagonal_scale s /\
     tr_tensor_diagonal_slab (tr_tensor_diagonal_scale_arity s) sl /\
     tr_tensor_diagonal_phase_a_comp s sl C kit /\ tr_tensor_diagonal_phase_a_works s sl Fh
     ==> tr_tensor_diagonal_near (&1 / &4) (tr_tensor_diagonal_host_val s Fh x)
           (tr_tensor_diagonal_loom_val s (tr_tensor_diagonal_bus_loom s (tr_tensor_diagonal_mk_bus (kit 0) C)) x)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_BUS_LOOM_VAL; TR_TENSOR_DIAGONAL_PHASE_A_SUM_HOST;
               TR_TENSOR_DIAGONAL_PHASE_A_BUS; TR_TENSOR_DIAGONAL_PHASE_A_BOUNDED;
               TR_TENSOR_DIAGONAL_BUS_CORRECT] THEN
  REWRITE_TAC[tr_tensor_diagonal_bus_kit; tr_tensor_diagonal_bus_gate] THEN
  SUBGOAL_THEN `&1 / &4 = tr_tensor_diagonal_err 2` SUBST1_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_err] THEN CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_NEAR_SUM_BUDGET THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_B s tr_tensor_diagonal_phase_a_z *
     tr_tensor_diagonal_scale_B s 1`;
    `tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_B s tr_tensor_diagonal_phase_a_z`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[TR_TENSOR_DIAGONAL_PHASE_A_CALLS];
    ALL_TAC;
    ASM_MESON_TAC[TR_TENSOR_DIAGONAL_PHASE_A_CALLS];
    REWRITE_TAC[tr_tensor_diagonal_phase_a_z] THEN DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []] THEN
  X_GEN_TAC `c:num#((num->bool)->num->num->bool)` THEN DISCH_TAC THEN BETA_TAC THEN
  MP_TAC(ISPEC `tr_tensor_diagonal_scale_pid s` TR_TENSOR_DIAGONAL_PHASE_A_RX_ENUM) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_PHASE_A_PID_FACTS] THEN
  ABBREV_TAC `Ix = {i:num | i < tr_tensor_diagonal_scale_N s}` THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->num->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE (Ix:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Ix" THEN REWRITE_TAC[FINITE_NUMSEG_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `nsum Ix (\i:num. tr_tensor_diagonal_scale_arity s) <=
                tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_B s tr_tensor_diagonal_phase_a_z` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_RX_NSUM; TR_TENSOR_DIAGONAL_PHASE_A_TOTAL];
    ALL_TAC] THEN
  UNDISCH_TAC `tr_tensor_diagonal_phase_a_comp s (sl:(num,num)tr_tensor_diagonal_slab) C kit` THEN
  REWRITE_TAC[tr_tensor_diagonal_phase_a_comp; tr_tensor_diagonal_grammar_compression; IN_SING] THEN
  DISCH_THEN(MP_TAC o SPECL [`Ix:num->bool`; `\i:num. 0`;
                             `\i. tr_tensor_diagonal_scale_query s x (c:num#((num->bool)->num->num->bool)) ((e:num->num->bool) i)`;
                             `tr_tensor_diagonal_scale_shift (FST (c:num#((num->bool)->num->num->bool)))`] o
             CONJUNCT1 o funpow 7 CONJUNCT2) THEN
  MP_TAC(ISPECL [`Ix:num->bool`; `tr_tensor_diagonal_scale_pid s`; `e:num->num->bool`;
                 `\p:num->bool. tr_tensor_diagonal_slab_value (sl:(num,num)tr_tensor_diagonal_slab)
                                  (tr_tensor_diagonal_scale_query s x (c:num#((num->bool)->num->num->bool)) p)`]
         TR_TENSOR_DIAGONAL_PHASE_A_RX_IPRODUCT) THEN
  MP_TAC(ISPECL [`Ix:num->bool`; `tr_tensor_diagonal_scale_pid s`; `e:num->num->bool`;
                 `\p:num->bool. (kit:num->(num,num,num)tr_tensor_diagonal_kit) 0`; `C:(num)tr_tensor_diagonal_cost_gate`;
                 `tr_tensor_diagonal_scale_query s x (c:num#((num->bool)->num->num->bool))`;
                 `tr_tensor_diagonal_scale_shift (FST (c:num#((num->bool)->num->num->bool)))`]
         TR_TENSOR_DIAGONAL_PHASE_A_RX_BUNDLE) THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_SCALE_SHIFT_NONPOS] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let TR_TENSOR_DIAGONAL_PHASE_A_ASK_EASY = prove
 (`!s w k.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_word {i:num | i < tr_tensor_diagonal_scale_arity s}) w
       (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_scale_invoc_codec s))
       (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_scale_invoc_codec s)) k (tr_tensor_diagonal_scale_ask s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_easy; tr_tensor_diagonal_codec_word; tr_tensor_diagonal_codec_idx;
              tr_tensor_diagonal_codec_val; IN_ELIM_THM] THEN
  X_GEN_TAC `t:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP TR_TENSOR_DIAGONAL_SCALE_TERMINAL_CASES) THENL
   [EXISTS_TAC `\a. tr_tensor_diagonal_codec_val (tr_tensor_diagonal_scale_invoc_codec s) a
                      (INL (tr_tensor_diagonal_scale_header_index s t))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_SRC THEN
      ASM_SMT_TAC[tr_tensor_diagonal_scale_invoc_codec; tr_tensor_diagonal_codec_prod;
        tr_tensor_diagonal_codec_idx;
        IN_IMAGE; TR_TENSOR_DIAGONAL_SCALE_HEADER_INDEX; BIJ; INJ];
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SCALE_ASK_EARLY; tr_tensor_diagonal_scale_header_bit;
        tr_tensor_diagonal_scale_invoc_codec; tr_tensor_diagonal_codec_prod;
        tr_tensor_diagonal_codec_val; tr_tensor_diagonal_sum_elim]];
    FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `\a. tr_tensor_diagonal_codec_val (tr_tensor_diagonal_scale_invoc_codec s) a
                      (INR (i:num,j:num))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_SRC THEN
      REWRITE_TAC[tr_tensor_diagonal_scale_invoc_codec; tr_tensor_diagonal_codec_prod; tr_tensor_diagonal_codec_idx;
                  tr_tensor_diagonal_scale_cables_codec; tr_tensor_diagonal_codec_pi; tr_tensor_diagonal_codec_word] THEN
      ASM_SMT_TAC[IN_IMAGE];
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SCALE_ASK_CABLE; tr_tensor_diagonal_scale_invoc_codec;
        tr_tensor_diagonal_codec_prod; tr_tensor_diagonal_scale_cables_codec;
        tr_tensor_diagonal_codec_pi; tr_tensor_diagonal_codec_word; tr_tensor_diagonal_codec_val;
        tr_tensor_diagonal_sum_elim]]]);;

let TR_TENSOR_DIAGONAL_PHASE_A_ASK_SUM = prove
 (`!s Fh u.
     u IN tr_tensor_diagonal_scale_invoc s
     ==> isum (tr_tensor_diagonal_scale_invoc s)
           (\v. if tr_tensor_diagonal_scale_ask s v = tr_tensor_diagonal_scale_ask s u
                then tr_tensor_diagonal_host_run Fh v else &0) =
         tr_tensor_diagonal_host_run Fh u`,
  ASM_SMT_TAC[ISUM_EQ; TR_TENSOR_DIAGONAL_SCALE_ASK_INJ; ISUM_DELTA]);;

let TR_TENSOR_DIAGONAL_PHASE_A_ASK_EQ = prove
 (`!s u v. tr_tensor_diagonal_scale_ask s u = tr_tensor_diagonal_scale_ask s v <=>
           !j. j < tr_tensor_diagonal_scale_arity s
               ==> (tr_tensor_diagonal_scale_ask s u j <=> tr_tensor_diagonal_scale_ask s v j)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[FUN_EQ_THM; tr_tensor_diagonal_scale_ask; RESTRICTION; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_PHASE_A_HOST_SLAB = prove
 (`!s Fh.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_host_fast s Fh
     ==> ?sl:(num,num)tr_tensor_diagonal_slab.
           tr_tensor_diagonal_slab (tr_tensor_diagonal_scale_arity s) sl /\
           tr_tensor_diagonal_slab_small sl (tr_tensor_diagonal_scale_B s tr_tensor_diagonal_phase_a_p)
             (tr_tensor_diagonal_scale_B s 100) /\
           tr_tensor_diagonal_phase_a_works s sl Fh`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[tr_tensor_diagonal_host_fast] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_scale_invoc_codec s`; `tr_tensor_diagonal_scale_B s 50`;
                 `tr_tensor_diagonal_scale_B s (10 EXP 1200)`; `tr_tensor_diagonal_scale_arity s`;
                 `tr_tensor_diagonal_scale_ask s`; `tr_tensor_diagonal_host_run Fh`]
         TR_TENSOR_DIAGONAL_CODEC_FAST_SLAB) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS];
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
      EXISTS_TAC `tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak + 10 EXP 9)` THEN
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SCALE_FAST_INVOC_CODEC] THEN
      DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] [];
      REWRITE_TAC[TR_TENSOR_DIAGONAL_PHASE_A_ASK_EASY];
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS; FORALL_PAIR_THM;
        tr_tensor_diagonal_scale_invoc; tr_tensor_diagonal_scale_header; IN_CROSS;
        tr_tensor_diagonal_host_run]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sl:(num,num)tr_tensor_diagonal_slab` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `sl:(num,num)tr_tensor_diagonal_slab` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_SLAB_SMALL_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`(tr_tensor_diagonal_scale_arity s + tr_tensor_diagonal_scale_B s (10 EXP 1200) + 6) EXP 4`;
      `tr_tensor_diagonal_scale_B s 50 + 10`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_A_ARITY_BOUND) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_phase_a_z; tr_tensor_diagonal_phase_a_p] THEN DISCH_TAC THEN
    CONJ_TAC THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
      [ASSUME `tr_tensor_diagonal_scale_arity s <= tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak + 10 EXP 10)`] [];
    REWRITE_TAC[tr_tensor_diagonal_phase_a_works] THEN
    X_GEN_TAC `u:((num->bool)#bool#num)#(num->num->bool)` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS; GSYM TR_TENSOR_DIAGONAL_PHASE_A_ASK_EQ;
      TR_TENSOR_DIAGONAL_PHASE_A_ASK_SUM]]);;

(* ------------------------------------------------------------------------- *)
(* Compression implies phase A.                                              *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_PHASE_A_FINAL = prove
 (`tr_tensor_diagonal_has_compression ==> tr_tensor_diagonal_phase_a`,
  REWRITE_TAC[tr_tensor_diagonal_has_compression;
              tr_tensor_diagonal_phase_a] THEN
  DISCH_THEN(MP_TAC o SPECL [`tr_tensor_diagonal_phase_a_p`; `tr_tensor_diagonal_phase_a_z`; `100`]) THEN
  REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `T0:num` (LABEL_TAC "comp")) THEN
  EXISTS_TAC `T0:num` THEN X_GEN_TAC `s:tr_tensor_diagonal_scale` THEN STRIP_TAC THEN
  X_GEN_TAC `Fh:(num->bool)->bool->num->(num->num->bool)->int` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_A_HOST_SLAB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sl:(num,num)tr_tensor_diagonal_slab` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "comp" (MP_TAC o SPEC `s:tr_tensor_diagonal_scale`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`{0}`; `\a:num. tr_tensor_diagonal_scale_arity s`;
                             `\a:num. (sl:(num,num)tr_tensor_diagonal_slab)`]) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_ARITY_POS; tr_tensor_diagonal_phase_a_comp;
    TR_TENSOR_DIAGONAL_PHASE_A_BUS; TR_TENSOR_DIAGONAL_LOOM_EXISTS_SOUP;
    TR_TENSOR_DIAGONAL_BUS_LOOM; TR_TENSOR_DIAGONAL_BUS_SMALL_FAST;
    TR_TENSOR_DIAGONAL_PHASE_A_SMALL; TR_TENSOR_DIAGONAL_BUS_REGULAR;
    TR_TENSOR_DIAGONAL_BUS_CORRECT; TR_TENSOR_DIAGONAL_PHASE_A_NEAR]);;

let TR_TENSOR_DIAGONAL_COMPRESSION_IMPLIES_PHASE_A_ASSEMBLY_STEP = prove
 (`tr_tensor_diagonal_has_compression ==> tr_tensor_diagonal_phase_a`,
  ACCEPT_TAC TR_TENSOR_DIAGONAL_PHASE_A_FINAL);;
