(* ------------------------------------------------------------------------- *)
(* Correctness of weaving: from the local environment checks and the         *)
(* marking constraint of a valid multiset of bus records one recovers a deal *)
(* (a call and one kit configuration per processor, consistent with the      *)
(* input and with reverse matching across cables) whose records are the      *)
(* multiset (TR_TENSOR_DIAGONAL_BUS_EXTRACT). Conversely every deal is       *)
(* woven, uniquely (socket injectivity) and regularly, with the sparsity     *)
(* given by the cables, so that the bus is correct                           *)
(* (tr_tensor_diagonal_bus_correct: TR_TENSOR_DIAGONAL_BUS_CORRECT).         *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_phase_a_bus.ml and     *)
(* Tensor/tr_tensor_diagonal_phase_a_loom.ml):                               *)
(* - Darts of records are pairs (record, port); of a dart d the pid is       *)
(*   FST (FST (FST d)), the pin SND (SND (FST (FST d))) and the kit record   *)
(*   SND (FST d). The reversed slot index is n - 1 - j; slot indices are     *)
(*   typed (i < L, j < n). The typing of vertex sets and maps is explicit.   *)
(* - The lemmas TR_TENSOR_DIAGONAL_BUS_WEAVE_... serve                       *)
(*   TR_TENSOR_DIAGONAL_BUS_EXTRACT, the lemmas                              *)
(*   TR_TENSOR_DIAGONAL_BUS_RUN_... serve TR_TENSOR_DIAGONAL_BUS_CORRECT.    *)
(*   Their vertex sets are explicit carriers; the joined cable map lives on  *)
(*   tr_tensor_diagonal_sigma of the pids and is transported to vertex sets  *)
(*   of numbers by TR_TENSOR_DIAGONAL_BUS_WEAVE_NEAT_NUM.                    *)
(* - TR_TENSOR_DIAGONAL_BUS_EXTRACT: inputs x are any functions (values only *)
(*   matter on the pids); the deal is a member of                            *)
(*   tr_tensor_diagonal_bus_deal.                                            *)
(* - TR_TENSOR_DIAGONAL_BUS_CORRECT: the validity of the scale s and of the  *)
(*   bus B are hypotheses. That limited maps are sparse is no hypothesis:    *)
(*   the proof of TR_TENSOR_DIAGONAL_BUS_RUN_NEAT cites                      *)
(*   TR_TENSOR_DIAGONAL_SPARSE_GENUS_ANY, for which this file needs          *)
(*   Tensor/tr_tensor_diagonal_disk_routing.ml.                              *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_disk_spec.ml";;
needs "Tensor/tr_tensor_diagonal_phase_a_bus.ml";;
needs "Tensor/tr_tensor_diagonal_disk_routing.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Linkage of woven records.                                                 *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_BUS_LINKED = prove
 (`!s (B:diagonal_bus) (V:A->bool) G f d.
     tr_tensor_diagonal_loom_woven (tr_tensor_diagonal_bus_loom s B) V G f /\
     d IN tr_tensor_diagonal_dart V
     ==> tr_tensor_diagonal_bus_linked s B (tr_tensor_diagonal_on_dart f d) (tr_tensor_diagonal_on_dart f (G d))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_loom_woven; TR_TENSOR_DIAGONAL_MAP_IN_DART] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC `FST (d:A#num)`) THEN ASM_REWRITE_TAC[tr_tensor_diagonal_bus_loom;
    tr_tensor_diagonal_loom_test; tr_tensor_diagonal_map_env] THEN
  DISCH_THEN(MP_TAC o SPEC `SND (d:A#num)` o CONJUNCT2) THEN ASM_SIMP_TAC[RESTRICTION;
    tr_tensor_diagonal_port; IN_ELIM_THM; tr_tensor_diagonal_on_dart]);;

let TR_TENSOR_DIAGONAL_BUS_LINKED_SLOT = prove
 (`!s (B:diagonal_bus) (d:(((num->bool)#bool#num)#R)#num) d' i j.
     tr_tensor_diagonal_bus_linked s B d d' /\
     i < tr_tensor_diagonal_scale_L s /\ j < tr_tensor_diagonal_scale_n s /\
     tr_tensor_diagonal_bus_slot s B (tr_tensor_diagonal_bus_forget d) i j
     ==> FST (FST (FST d')) = tr_tensor_diagonal_scale_neighbor s (FST (FST (FST d))) i /\
         tr_tensor_diagonal_bus_slot s B (tr_tensor_diagonal_bus_forget d') i (tr_tensor_diagonal_scale_n s - 1 - j) /\
         SND (SND (FST (FST d'))) = SND (SND (FST (FST d))) /\
         (tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B)) (SND (FST d)) <=>
          tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B)) (SND (FST d')))`,
  REPEAT GEN_TAC THEN
  ASM_SMT_TAC[tr_tensor_diagonal_bus_linked; tr_tensor_diagonal_bus_internal;
    tr_tensor_diagonal_bus_bridge;
    TR_TENSOR_DIAGONAL_SCALE_CABLE_TERM_INJECTIVE; tr_tensor_diagonal_bus_slot;
      tr_tensor_diagonal_scale_cable;
    tr_tensor_diagonal_bus_forget]);;

(* ------------------------------------------------------------------------- *)
(* Extraction and correctness.                                               *)
(* ------------------------------------------------------------------------- *)

(* Lemmas for TR_TENSOR_DIAGONAL_BUS_EXTRACT: the processor slices of a      *)
(* woven multiset, their inner maps and panels, pins, line, call and deal,   *)
(* with their facts.                                                         *)

let TR_TENSOR_DIAGONAL_BUS_WEAVE_RECORD_IN = prove
 (`!s (B:diagonal_bus) r.
     r IN tr_tensor_diagonal_bus_record s B
     ==> FST (FST r) IN tr_tensor_diagonal_scale_pid s /\
         SND (SND (FST r)) IN tr_tensor_diagonal_scale_pin s /\
         SND r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B))`,
  ASM_SMT_TAC[tr_tensor_diagonal_bus_record; tr_tensor_diagonal_scale_header; IN_CROSS_FST_SND]);;

let TR_TENSOR_DIAGONAL_BUS_WEAVE_INNER_FLIP = prove
 (`!s B V G f p d.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ FINITE (V:num->bool) /\ tr_tensor_diagonal_map V (G:num#num->num#num) /\ (!v. v IN V ==> (f:num->((num->bool)#bool#num)#R) v IN tr_tensor_diagonal_bus_record s B) /\ tr_tensor_diagonal_loom_woven (tr_tensor_diagonal_bus_loom s B) V G f /\
     d IN tr_tensor_diagonal_dart {v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}
     ==> FST (f (FST (tr_tensor_diagonal_map_induce (G:num#num->num#num) (\v:num. FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p) d))) = FST (f (FST d)) /\
         tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) (SND (f (FST (tr_tensor_diagonal_map_induce (G:num#num->num#num) (\v:num. FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p) d)))) (SND (tr_tensor_diagonal_map_induce (G:num#num->num#num) (\v:num. FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p) d)) =
         tr_tensor_diagonal_swap (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) (SND (f (FST d))) (SND d))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `B:diagonal_bus`; `V:num->bool`;
                 `G:num#num->num#num`; `f:num->((num->bool)#bool#num)#R`; `d:num#num`] TR_TENSOR_DIAGONAL_BUS_LINKED) THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART] THEN
  REWRITE_TAC[tr_tensor_diagonal_bus_linked; tr_tensor_diagonal_bus_internal; tr_tensor_diagonal_bus_bridge;
              tr_tensor_diagonal_bus_forget; tr_tensor_diagonal_on_dart; tr_tensor_diagonal_bus_fits] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_INDUCE_FLIP_OF_POS; TR_TENSOR_DIAGONAL_MAP_INDUCE_FLIP_OF_NEG;
    tr_tensor_diagonal_scale_neighbor]);;

let TR_TENSOR_DIAGONAL_BUS_WEAVE_MATCH = prove
 (`!s B V G f p.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ FINITE (V:num->bool) /\ tr_tensor_diagonal_map V (G:num#num->num#num) /\ (!v. v IN V ==> (f:num->((num->bool)#bool#num)#R) v IN tr_tensor_diagonal_bus_record s B) /\ tr_tensor_diagonal_loom_woven (tr_tensor_diagonal_bus_loom s B) V G f
     ==> tr_tensor_diagonal_map_match ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}) (tr_tensor_diagonal_map_induce (G:num#num->num#num) (\v:num. FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p))
           (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_map_match; tr_tensor_diagonal_on_ports] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BUS_WEAVE_INNER_FLIP]);;

let TR_TENSOR_DIAGONAL_BUS_WEAVE_ROOTED = prove
 (`!s B V G f x p.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ FINITE (V:num->bool) /\ tr_tensor_diagonal_map V (G:num#num->num#num) /\ (!v. v IN V ==> (f:num->((num->bool)#bool#num)#R) v IN tr_tensor_diagonal_bus_record s B) /\ tr_tensor_diagonal_loom_woven (tr_tensor_diagonal_bus_loom s B) V G f /\ tr_tensor_diagonal_loom_inputs s (tr_tensor_diagonal_bus_loom s (B:diagonal_bus)) (x:(num->bool)->bool) (tr_tensor_diagonal_multiset_tab (V:num->bool) (f:num->((num->bool)#bool#num)#R)) /\ p IN tr_tensor_diagonal_scale_pid s
     ==> ?v. v IN V /\ FST (FST (f v)) = p /\ tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) (SND (f v)) = SOME 0 /\ FST (SND (FST (f v))) = x p /\
             (!w. w IN V /\ FST (FST (f w)) = p /\ tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) (SND (f w)) = SOME 0 ==> w = v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `tr_tensor_diagonal_loom_inputs s (tr_tensor_diagonal_bus_loom s (B:diagonal_bus)) (x:(num->bool)->bool) (tr_tensor_diagonal_multiset_tab (V:num->bool) (f:num->((num->bool)#bool#num)#R))` THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_loom_inputs; tr_tensor_diagonal_bus_loom;
    tr_tensor_diagonal_loom_label; tr_tensor_diagonal_loom_mark;
    TR_TENSOR_DIAGONAL_MULTISET_FILTER_TAB; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB; FINITE_RESTRICT;
    TR_TENSOR_DIAGONAL_MULTISET_TAB_EQ_IFF; TR_TENSOR_DIAGONAL_PHASE_A_BUS_PID_FINITE] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_equiv; tr_tensor_diagonal_bus_marked]);;

let TR_TENSOR_DIAGONAL_BUS_WEAVE_ROOT_SET = prove
 (`!s B V G f x p.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ FINITE (V:num->bool) /\ tr_tensor_diagonal_map V (G:num#num->num#num) /\ (!v. v IN V ==> (f:num->((num->bool)#bool#num)#R) v IN tr_tensor_diagonal_bus_record s B) /\ tr_tensor_diagonal_loom_woven (tr_tensor_diagonal_bus_loom s B) V G f /\ tr_tensor_diagonal_loom_inputs s (tr_tensor_diagonal_bus_loom s (B:diagonal_bus)) (x:(num->bool)->bool) (tr_tensor_diagonal_multiset_tab (V:num->bool) (f:num->((num->bool)#bool#num)#R)) /\ p IN tr_tensor_diagonal_scale_pid s
     ==> ?v. {w | w IN {v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p} /\ (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) w = SOME 0} = {v}`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_BUS_WEAVE_ROOTED) THEN
  ASM_SMT_TAC[o_THM]);;

let TR_TENSOR_DIAGONAL_BUS_WEAVE_ROOTS = prove
 (`!s B V G f x p.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ FINITE (V:num->bool) /\ tr_tensor_diagonal_map V (G:num#num->num#num) /\ (!v. v IN V ==> (f:num->((num->bool)#bool#num)#R) v IN tr_tensor_diagonal_bus_record s B) /\ tr_tensor_diagonal_loom_woven (tr_tensor_diagonal_bus_loom s B) V G f /\ tr_tensor_diagonal_loom_inputs s (tr_tensor_diagonal_bus_loom s (B:diagonal_bus)) (x:(num->bool)->bool) (tr_tensor_diagonal_multiset_tab (V:num->bool) (f:num->((num->bool)#bool#num)#R)) /\ p IN tr_tensor_diagonal_scale_pid s
     ==> tr_tensor_diagonal_knit_roots (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) (tr_tensor_diagonal_multiset_tab ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}) (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) = 1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `v:num` o MATCH_MP TR_TENSOR_DIAGONAL_BUS_WEAVE_ROOT_SET) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_knit_roots; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB; FINITE_RESTRICT;
    TR_TENSOR_DIAGONAL_MULTISET_COUNT_TAB] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[o_THM]) THEN ASM_REWRITE_TAC[CARD_SING]);;

let TR_TENSOR_DIAGONAL_BUS_WEAVE_PANEL = prove
 (`!s B V G f x p.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ FINITE (V:num->bool) /\ tr_tensor_diagonal_map V (G:num#num->num#num) /\ (!v. v IN V ==> (f:num->((num->bool)#bool#num)#R) v IN tr_tensor_diagonal_bus_record s B) /\ tr_tensor_diagonal_loom_woven (tr_tensor_diagonal_bus_loom s B) V G f /\ tr_tensor_diagonal_loom_inputs s (tr_tensor_diagonal_bus_loom s (B:diagonal_bus)) (x:(num->bool)->bool) (tr_tensor_diagonal_multiset_tab (V:num->bool) (f:num->((num->bool)#bool#num)#R)) /\ p IN tr_tensor_diagonal_scale_pid s
     ==> tr_tensor_diagonal_map_panel (tr_tensor_diagonal_scale_arity s) ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}) (tr_tensor_diagonal_map_induce (G:num#num->num#num) (\v:num. FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p)) (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `v:num` o MATCH_MP TR_TENSOR_DIAGONAL_BUS_WEAVE_ROOT_SET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_BUS_WEAVE_ROOTS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  MP_TAC(SPECL [`{v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}`; `tr_tensor_diagonal_map_induce (G:num#num->num#num) (\v:num. FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p)`; `(\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))`] (CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT1(CONJUNCT1
    (REWRITE_RULE[tr_tensor_diagonal_bus; tr_tensor_diagonal_kit; tr_tensor_diagonal_knit]
       (ASSUME `tr_tensor_diagonal_bus s (B:diagonal_bus)`))))))))) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; TR_TENSOR_DIAGONAL_MAP_INDUCE] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `{w | w IN {v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p} /\ (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) w = SOME 0} = {v}` THEN
    DISCH_THEN(MP_TAC o SPEC `v:num` o GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING; GSYM MEMBER_NOT_EMPTY] THEN MESON_TAC[];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BUS_WEAVE_RECORD_IN];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_BUS_WEAVE_MATCH THEN EXISTS_TAC `s:tr_tensor_diagonal_scale` THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC `tr_tensor_diagonal_knit_roots (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) (tr_tensor_diagonal_multiset_tab ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}) (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) = 1` THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_knit_roots; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB; FINITE_RESTRICT] THEN
    REWRITE_TAC[o_DEF] THEN ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_BUS_WEAVE_CABLE_LT = prove
 (`!s i j. i < tr_tensor_diagonal_scale_L s /\ j < tr_tensor_diagonal_scale_n s
           ==> tr_tensor_diagonal_scale_cable s i j < tr_tensor_diagonal_scale_arity s /\
               0 < tr_tensor_diagonal_scale_arity s`,
  ASM_SMT_TAC[tr_tensor_diagonal_scale_cable; tr_tensor_diagonal_scale_arity;
    TR_TENSOR_DIAGONAL_SCALE_CABLE_TERM_LT]);;

let TR_TENSOR_DIAGONAL_BUS_WEAVE_ARITY_POS = prove
 (`!s. 0 < tr_tensor_diagonal_scale_arity s`,
  GEN_TAC THEN MP_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `0`; `0`] TR_TENSOR_DIAGONAL_BUS_WEAVE_CABLE_LT) THEN
  SIMP_TAC[TR_TENSOR_DIAGONAL_SCALE_L_POS; TR_TENSOR_DIAGONAL_SCALE_LOWER_N_POS]);;

let TR_TENSOR_DIAGONAL_BUS_WEAVE_HEAD_EQ = prove
 (`!s B V G f x p v.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ FINITE (V:num->bool) /\ tr_tensor_diagonal_map V (G:num#num->num#num) /\ (!v. v IN V ==> (f:num->((num->bool)#bool#num)#R) v IN tr_tensor_diagonal_bus_record s B) /\ tr_tensor_diagonal_loom_woven (tr_tensor_diagonal_bus_loom s B) V G f /\ tr_tensor_diagonal_loom_inputs s (tr_tensor_diagonal_bus_loom s (B:diagonal_bus)) (x:(num->bool)->bool) (tr_tensor_diagonal_multiset_tab (V:num->bool) (f:num->((num->bool)#bool#num)#R)) /\ p IN tr_tensor_diagonal_scale_pid s /\ v IN {v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}
     ==> FST (f v) = (p,x p,SND (SND (FST ((f:num->((num->bool)#bool#num)#R) (tr_tensor_diagonal_map_panel_root ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}) (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) 0)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_BUS_WEAVE_PANEL) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_scale_arity s`; `{v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}`; `tr_tensor_diagonal_map_induce (G:num#num->num#num) (\v:num. FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p)`; `tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))`; `0`]
    TR_TENSOR_DIAGONAL_MAP_PANEL_TERMINAL_ROOT) THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_BUS_WEAVE_ARITY_POS] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_BUS_WEAVE_ROOTED) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v0:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map_panel_root ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}) (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) 0 = v0` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM; o_THM]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FST ((f:num->((num->bool)#bool#num)#R) (tr_tensor_diagonal_map_panel_root ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}) (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) 0)) = FST (f v)` MP_TAC THENL
   [MP_TAC(ISPECL [`{v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}`; `tr_tensor_diagonal_map_induce (G:num#num->num#num) (\v:num. FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p)`; `\v:num. FST ((f:num->((num->bool)#bool#num)#R) v)`; `tr_tensor_diagonal_map_panel_root ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}) (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) 0`; `v:num`]
      TR_TENSOR_DIAGONAL_MAP_REACH_CONST) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_map_panel; tr_tensor_diagonal_map_preconn]) THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `d:num#num` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_BUS_WEAVE_INNER_FLIP) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_BUS_WEAVE_PAIR = prove
 (`!s B V G f x p i j.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ FINITE (V:num->bool) /\ tr_tensor_diagonal_map V (G:num#num->num#num) /\ (!v. v IN V ==> (f:num->((num->bool)#bool#num)#R) v IN tr_tensor_diagonal_bus_record s B) /\ tr_tensor_diagonal_loom_woven (tr_tensor_diagonal_bus_loom s B) V G f /\ tr_tensor_diagonal_loom_inputs s (tr_tensor_diagonal_bus_loom s (B:diagonal_bus)) (x:(num->bool)->bool) (tr_tensor_diagonal_multiset_tab (V:num->bool) (f:num->((num->bool)#bool#num)#R)) /\ p IN tr_tensor_diagonal_scale_pid s /\
     i < tr_tensor_diagonal_scale_L s /\ j < tr_tensor_diagonal_scale_n s
     ==> (tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) (SND (f (tr_tensor_diagonal_map_panel_root ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}) (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) (tr_tensor_diagonal_scale_cable s i j)))) <=>
          tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))
            (SND (f (tr_tensor_diagonal_map_panel_root ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = (tr_tensor_diagonal_scale_neighbor s p i)}) (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) (tr_tensor_diagonal_scale_cable s i (tr_tensor_diagonal_scale_n s - 1 - j)))))) /\
         SND (SND (FST ((f:num->((num->bool)#bool#num)#R) (tr_tensor_diagonal_map_panel_root ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = (tr_tensor_diagonal_scale_neighbor s p i)}) (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) 0)))) = SND (SND (FST ((f:num->((num->bool)#bool#num)#R) (tr_tensor_diagonal_map_panel_root ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}) (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) 0))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_scale_neighbor s p i IN tr_tensor_diagonal_scale_pid s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_PID]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_BUS_WEAVE_PANEL) THEN
  MP_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `B:diagonal_bus`; `V:num->bool`;
                `G:num#num->num#num`; `f:num->((num->bool)#bool#num)#R`; `x:(num->bool)->bool`;
                `tr_tensor_diagonal_scale_neighbor s p i`] TR_TENSOR_DIAGONAL_BUS_WEAVE_PANEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pq") THEN DISCH_THEN(LABEL_TAC "pp") THEN
  ABBREV_TAC `v = tr_tensor_diagonal_map_panel_root ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}) (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) (tr_tensor_diagonal_scale_cable s i j)` THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_scale_arity s`; `{v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}`; `tr_tensor_diagonal_map_induce (G:num#num->num#num) (\v:num. FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p)`; `tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))`;
                 `tr_tensor_diagonal_scale_cable s i j`] TR_TENSOR_DIAGONAL_MAP_PANEL_TERMINAL_ROOT) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_BUS_WEAVE_CABLE_LT; IN_ELIM_THM; o_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `B:diagonal_bus`;
                 `tr_tensor_diagonal_on_dart (f:num->((num->bool)#bool#num)#R) (v,0)`;
                 `tr_tensor_diagonal_on_dart (f:num->((num->bool)#bool#num)#R) ((G:num#num->num#num) (v,0))`; `i:num`; `j:num`]
    TR_TENSOR_DIAGONAL_BUS_LINKED_SLOT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BUS_LINKED; TR_TENSOR_DIAGONAL_MAP_IN_DART;
      tr_tensor_diagonal_bus_slot; tr_tensor_diagonal_bus_forget; tr_tensor_diagonal_on_dart];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_bus_slot; tr_tensor_diagonal_bus_forget;
    tr_tensor_diagonal_on_dart] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:num->bool`; `G:num#num->num#num`; `v:num`; `0`] TR_TENSOR_DIAGONAL_MAP_FLIP_IN) THEN
  ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FST ((G:num#num->num#num) (v,0)) = tr_tensor_diagonal_map_panel_root ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = (tr_tensor_diagonal_scale_neighbor s p i)}) (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) (tr_tensor_diagonal_scale_cable s i (tr_tensor_diagonal_scale_n s - 1 - j))`
  (SUBST_ALL_TAC o SYM) THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_PANEL_EQ_ROOT THEN
    MAP_EVERY EXISTS_TAC [`tr_tensor_diagonal_scale_arity s`; `tr_tensor_diagonal_map_induce (G:num#num->num#num) (\v:num. FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = (tr_tensor_diagonal_scale_neighbor s p i))`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; o_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_BUS_WEAVE_HEAD_EQ) THEN
  MP_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `B:diagonal_bus`; `V:num->bool`;
                `G:num#num->num#num`; `f:num->((num->bool)#bool#num)#R`; `x:(num->bool)->bool`;
                `tr_tensor_diagonal_scale_neighbor s p i`; `FST ((G:num#num->num#num) (v,0))`]
    TR_TENSOR_DIAGONAL_BUS_WEAVE_HEAD_EQ) THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_BUS_WEAVE_PIN_CONST = prove
 (`!s B V G f x p.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ FINITE (V:num->bool) /\ tr_tensor_diagonal_map V (G:num#num->num#num) /\ (!v. v IN V ==> (f:num->((num->bool)#bool#num)#R) v IN tr_tensor_diagonal_bus_record s B) /\ tr_tensor_diagonal_loom_woven (tr_tensor_diagonal_bus_loom s B) V G f /\ tr_tensor_diagonal_loom_inputs s (tr_tensor_diagonal_bus_loom s (B:diagonal_bus)) (x:(num->bool)->bool) (tr_tensor_diagonal_multiset_tab (V:num->bool) (f:num->((num->bool)#bool#num)#R)) /\ p IN tr_tensor_diagonal_scale_pid s
     ==> SND (SND (FST ((f:num->((num->bool)#bool#num)#R) (tr_tensor_diagonal_map_panel_root ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}) (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) 0)))) = SND (SND (FST ((f:num->((num->bool)#bool#num)#R) (tr_tensor_diagonal_map_panel_root ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = (tr_tensor_diagonal_scale_origin s)}) (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) 0))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `\q:num->bool. SND (SND (FST ((f:num->((num->bool)#bool#num)#R) (tr_tensor_diagonal_map_panel_root ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = q}) (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) 0))))`; `p:num->bool`;
                 `tr_tensor_diagonal_scale_origin s`] TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_CONST) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_SCALE_ORIGIN_PID] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_BUS_WEAVE_PAIR; TR_TENSOR_DIAGONAL_SCALE_LOWER_N_POS]);;

let TR_TENSOR_DIAGONAL_BUS_WEAVE_CABLE_IN = prove
 (`!s (g:num->num->bool).
     RESTRICTION {d:num | d < tr_tensor_diagonal_scale_L s}
       (\d. RESTRICTION {j:num | j < tr_tensor_diagonal_scale_n s} (g d)) IN tr_tensor_diagonal_scale_cables s`,
  ASM_SMT_TAC[tr_tensor_diagonal_scale_cables; RESTRICTION_IN_CARTESIAN_PRODUCT;
    TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL; RESTRICTION]);;

let TR_TENSOR_DIAGONAL_BUS_WEAVE_CALL_IN = prove
 (`!s B V G f x.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ FINITE (V:num->bool) /\ tr_tensor_diagonal_map V (G:num#num->num#num) /\ (!v. v IN V ==> (f:num->((num->bool)#bool#num)#R) v IN tr_tensor_diagonal_bus_record s B) /\ tr_tensor_diagonal_loom_woven (tr_tensor_diagonal_bus_loom s B) V G f /\ tr_tensor_diagonal_loom_inputs s (tr_tensor_diagonal_bus_loom s (B:diagonal_bus)) (x:(num->bool)->bool) (tr_tensor_diagonal_multiset_tab (V:num->bool) (f:num->((num->bool)#bool#num)#R))
     ==> (SND (SND (FST ((f:num->((num->bool)#bool#num)#R) (tr_tensor_diagonal_map_panel_root ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = (tr_tensor_diagonal_scale_origin s)}) (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) 0)))),RESTRICTION (tr_tensor_diagonal_scale_pid s) (\p. RESTRICTION {i:num | i < tr_tensor_diagonal_scale_L s} (\i. RESTRICTION {j:num | j < tr_tensor_diagonal_scale_n s} (\j. tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) (SND ((f:num->((num->bool)#bool#num)#R) (tr_tensor_diagonal_map_panel_root ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}) (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) (tr_tensor_diagonal_scale_cable s i j)))))))) IN tr_tensor_diagonal_scale_call s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_scale_call; IN_CROSS] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `B:diagonal_bus`; `V:num->bool`;
                  `G:num#num->num#num`; `f:num->((num->bool)#bool#num)#R`; `x:(num->bool)->bool`; `tr_tensor_diagonal_scale_origin s`]
      TR_TENSOR_DIAGONAL_BUS_WEAVE_PANEL) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SCALE_ORIGIN_PID; TR_TENSOR_DIAGONAL_MAP_PANEL_TERMINAL_ROOT;
      TR_TENSOR_DIAGONAL_BUS_WEAVE_ARITY_POS; TR_TENSOR_DIAGONAL_BUS_WEAVE_RECORD_IN];
    REWRITE_TAC[tr_tensor_diagonal_scale_wiring; IN_ELIM_THM; RESTRICTION_IN_CARTESIAN_PRODUCT;
                TR_TENSOR_DIAGONAL_BUS_WEAVE_CABLE_IN; tr_tensor_diagonal_scale_paired] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `tr_tensor_diagonal_scale_neighbor s p i IN tr_tensor_diagonal_scale_pid s /\
                  tr_tensor_diagonal_scale_n s - 1 - j < tr_tensor_diagonal_scale_n s` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_PID] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; TR_TENSOR_DIAGONAL_BUS_WEAVE_PAIR]]);;

let TR_TENSOR_DIAGONAL_BUS_WEAVE_HEAD_CALL = prove
 (`!s B V G f x p v.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ FINITE (V:num->bool) /\ tr_tensor_diagonal_map V (G:num#num->num#num) /\ (!v. v IN V ==> (f:num->((num->bool)#bool#num)#R) v IN tr_tensor_diagonal_bus_record s B) /\ tr_tensor_diagonal_loom_woven (tr_tensor_diagonal_bus_loom s B) V G f /\ tr_tensor_diagonal_loom_inputs s (tr_tensor_diagonal_bus_loom s (B:diagonal_bus)) (x:(num->bool)->bool) (tr_tensor_diagonal_multiset_tab (V:num->bool) (f:num->((num->bool)#bool#num)#R)) /\ p IN tr_tensor_diagonal_scale_pid s /\ v IN {v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}
     ==> FST (f v) = tr_tensor_diagonal_scale_header_of x (SND (SND (FST ((f:num->((num->bool)#bool#num)#R) (tr_tensor_diagonal_map_panel_root ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = (tr_tensor_diagonal_scale_origin s)}) (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) 0)))),RESTRICTION (tr_tensor_diagonal_scale_pid s) (\p. RESTRICTION {i:num | i < tr_tensor_diagonal_scale_L s} (\i. RESTRICTION {j:num | j < tr_tensor_diagonal_scale_n s} (\j. tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) (SND ((f:num->((num->bool)#bool#num)#R) (tr_tensor_diagonal_map_panel_root ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}) (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) (tr_tensor_diagonal_scale_cable s i j)))))))) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_BUS_WEAVE_HEAD_EQ) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_BUS_WEAVE_PIN_CONST) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[tr_tensor_diagonal_scale_header_of]);;

let TR_TENSOR_DIAGONAL_BUS_WEAVE_VALID = prove
 (`!s B V G f x p.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ FINITE (V:num->bool) /\ tr_tensor_diagonal_map V (G:num#num->num#num) /\ (!v. v IN V ==> (f:num->((num->bool)#bool#num)#R) v IN tr_tensor_diagonal_bus_record s B) /\ tr_tensor_diagonal_loom_woven (tr_tensor_diagonal_bus_loom s B) V G f /\ tr_tensor_diagonal_loom_inputs s (tr_tensor_diagonal_bus_loom s (B:diagonal_bus)) (x:(num->bool)->bool) (tr_tensor_diagonal_multiset_tab (V:num->bool) (f:num->((num->bool)#bool#num)#R)) /\ p IN tr_tensor_diagonal_scale_pid s
     ==> tr_tensor_diagonal_knit_valid (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) (tr_tensor_diagonal_scale_query s x (SND (SND (FST ((f:num->((num->bool)#bool#num)#R) (tr_tensor_diagonal_map_panel_root ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = (tr_tensor_diagonal_scale_origin s)}) (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) 0)))),RESTRICTION (tr_tensor_diagonal_scale_pid s) (\p. RESTRICTION {i:num | i < tr_tensor_diagonal_scale_L s} (\i. RESTRICTION {j:num | j < tr_tensor_diagonal_scale_n s} (\j. tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) (SND ((f:num->((num->bool)#bool#num)#R) (tr_tensor_diagonal_map_panel_root ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}) (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) (tr_tensor_diagonal_scale_cable s i j)))))))) p)
           (tr_tensor_diagonal_multiset_tab ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}) (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p})` ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_RESTRICT]; ALL_TAC] THEN
  SUBGOAL_THEN `!v. v IN {v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p} ==> SND ((f:num->((num->bool)#bool#num)#R) v) IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BUS_WEAVE_RECORD_IN];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_BUS_WEAVE_PANEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_knit_valid] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BAL_TAB; TR_TENSOR_DIAGONAL_MAP_INDUCE;
      TR_TENSOR_DIAGONAL_BUS_WEAVE_MATCH];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_BUS_WEAVE_ROOTS THEN
    MAP_EVERY EXISTS_TAC [`s:tr_tensor_diagonal_scale`; `G:num#num->num#num`; `x:(num->bool)->bool`] THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_KNIT_EXPOSES_TAB] THEN
    MAP_EVERY X_GEN_TAC [`v:num`; `t:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `t < tr_tensor_diagonal_scale_arity s` ASSUME_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_bus; tr_tensor_diagonal_kit; tr_tensor_diagonal_knit];
      ALL_TAC] THEN
    REWRITE_TAC[tr_tensor_diagonal_scale_query; tr_tensor_diagonal_scale_invoke] THEN
    FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP TR_TENSOR_DIAGONAL_SCALE_TERMINAL_CASES) THENL
     [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SCALE_ASK_EARLY] THEN
      MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_BUS_WEAVE_HEAD_CALL) THEN
      ASM_SMT_TAC[tr_tensor_diagonal_loom_woven; tr_tensor_diagonal_bus_loom;
        tr_tensor_diagonal_loom_test; TR_TENSOR_DIAGONAL_MAP_ENV_SELF;
        tr_tensor_diagonal_bus_preamble];
      FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SCALE_ASK_CABLE; RESTRICTION; IN_ELIM_THM] THEN
      SUBGOAL_THEN `v = tr_tensor_diagonal_map_panel_root ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}) (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) (tr_tensor_diagonal_scale_cable s i j)` (fun th -> REWRITE_TAC[SYM th]) THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_PANEL_EQ_ROOT THEN
      MAP_EVERY EXISTS_TAC [`tr_tensor_diagonal_scale_arity s`; `tr_tensor_diagonal_map_induce (G:num#num->num#num) (\v:num. FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p)`] THEN
      ASM_REWRITE_TAC[o_THM]]]);;

let TR_TENSOR_DIAGONAL_BUS_WEAVE_DEAL_IN = prove
 (`!s B V G f x.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ FINITE (V:num->bool) /\ tr_tensor_diagonal_map V (G:num#num->num#num) /\ (!v. v IN V ==> (f:num->((num->bool)#bool#num)#R) v IN tr_tensor_diagonal_bus_record s B) /\ tr_tensor_diagonal_loom_woven (tr_tensor_diagonal_bus_loom s B) V G f /\ tr_tensor_diagonal_loom_inputs s (tr_tensor_diagonal_bus_loom s (B:diagonal_bus)) (x:(num->bool)->bool) (tr_tensor_diagonal_multiset_tab (V:num->bool) (f:num->((num->bool)#bool#num)#R))
     ==> ((SND (SND (FST ((f:num->((num->bool)#bool#num)#R) (tr_tensor_diagonal_map_panel_root ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = (tr_tensor_diagonal_scale_origin s)}) (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) 0)))),RESTRICTION (tr_tensor_diagonal_scale_pid s) (\p. RESTRICTION {i:num | i < tr_tensor_diagonal_scale_L s} (\i. RESTRICTION {j:num | j < tr_tensor_diagonal_scale_n s} (\j. tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) (SND ((f:num->((num->bool)#bool#num)#R) (tr_tensor_diagonal_map_panel_root ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}) (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) (tr_tensor_diagonal_scale_cable s i j)))))))),RESTRICTION (tr_tensor_diagonal_scale_pid s) (\p. tr_tensor_diagonal_multiset_tab ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}) (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v)))) IN tr_tensor_diagonal_bus_deal s B x`,
  ASM_SIMP_TAC[tr_tensor_diagonal_bus_deal; IN_ELIM_PAIR_THM; TR_TENSOR_DIAGONAL_BUS_WEAVE_CALL_IN;
    RESTRICTION_IN_CARTESIAN_PRODUCT; tr_tensor_diagonal_knit_cfg; IN_ELIM_THM;
    TR_TENSOR_DIAGONAL_BUS_WEAVE_VALID]);;

let TR_TENSOR_DIAGONAL_BUS_WEAVE_RECORDS = prove
 (`!s B V G f x.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ FINITE (V:num->bool) /\ tr_tensor_diagonal_map V (G:num#num->num#num) /\ (!v. v IN V ==> (f:num->((num->bool)#bool#num)#R) v IN tr_tensor_diagonal_bus_record s B) /\ tr_tensor_diagonal_loom_woven (tr_tensor_diagonal_bus_loom s B) V G f /\ tr_tensor_diagonal_loom_inputs s (tr_tensor_diagonal_bus_loom s (B:diagonal_bus)) (x:(num->bool)->bool) (tr_tensor_diagonal_multiset_tab (V:num->bool) (f:num->((num->bool)#bool#num)#R))
     ==> tr_tensor_diagonal_bus_records s x ((SND (SND (FST ((f:num->((num->bool)#bool#num)#R) (tr_tensor_diagonal_map_panel_root ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = (tr_tensor_diagonal_scale_origin s)}) (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) 0)))),RESTRICTION (tr_tensor_diagonal_scale_pid s) (\p. RESTRICTION {i:num | i < tr_tensor_diagonal_scale_L s} (\i. RESTRICTION {j:num | j < tr_tensor_diagonal_scale_n s} (\j. tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) (SND ((f:num->((num->bool)#bool#num)#R) (tr_tensor_diagonal_map_panel_root ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}) (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v))) (tr_tensor_diagonal_scale_cable s i j)))))))),RESTRICTION (tr_tensor_diagonal_scale_pid s) (\p. tr_tensor_diagonal_multiset_tab ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}) (\v:num. SND ((f:num->((num->bool)#bool#num)#R) v)))) = tr_tensor_diagonal_multiset_tab V f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!v. v IN V ==> FST (FST ((f:num->((num->bool)#bool#num)#R) v)) IN tr_tensor_diagonal_scale_pid s` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BUS_WEAVE_RECORD_IN];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `\r. nsum (tr_tensor_diagonal_scale_pid s) (\p. tr_tensor_diagonal_multiset_tab ({v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}) (f:num->((num->bool)#bool#num)#R) r)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_bus_records] THEN ABS_TAC THEN
    MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `p:num->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB; FINITE_RESTRICT] THEN
    AP_THM_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_GSOCK_TAB_CONG THEN
    X_GEN_TAC `v:num` THEN DISCH_TAC THEN BETA_TAC THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_BUS_WEAVE_HEAD_CALL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_scale_pid s`; `\p:num->bool. {v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p}`;
                 `\pv:(num->bool)#num. (f:num->((num->bool)#bool#num)#R) (SND pv)`] TR_TENSOR_DIAGONAL_MULTISET_TAB_SIGMA) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_A_BUS_PID_FINITE; FINITE_RESTRICT; ETA_AX] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_sigma (tr_tensor_diagonal_scale_pid s) (\p:num->bool. {v:num | v IN V /\ FST (FST ((f:num->((num->bool)#bool#num)#R) v)) = p})`; `V:num->bool`;
                 `SND:(num->bool)#num->num`; `\v:num. FST (FST ((f:num->((num->bool)#bool#num)#R) v)),v`; `f:num->((num->bool)#bool#num)#R`]
    TR_TENSOR_DIAGONAL_MULTISET_TAB_REINDEX) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_PHASE_A_BUS_SIGMA_FINITE THEN
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_A_BUS_PID_FINITE; FINITE_RESTRICT];
      REWRITE_TAC[tr_tensor_diagonal_equiv; tr_tensor_diagonal_sigma; IN_ELIM_THM; PAIR_EQ] THEN
      ASM_SMT_TAC[]];
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

let TR_TENSOR_DIAGONAL_BUS_EXTRACT = prove
 (`!s (B:diagonal_bus) x m.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s B /\
     tr_tensor_diagonal_loom_valid s (tr_tensor_diagonal_bus_loom s B) x m
     ==> ?t. t IN tr_tensor_diagonal_bus_deal s B x /\ tr_tensor_diagonal_bus_records s x t = m`,
  ASM_SMT_TAC[tr_tensor_diagonal_loom_valid; tr_tensor_diagonal_loom_checks;
    tr_tensor_diagonal_loom_weavable; TR_TENSOR_DIAGONAL_PHASE_A_BUS_LOOM_R;
    TR_TENSOR_DIAGONAL_BUS_WEAVE_DEAL_IN; TR_TENSOR_DIAGONAL_BUS_WEAVE_RECORDS]);;

(* Lemmas for TR_TENSOR_DIAGONAL_BUS_CORRECT: one tabulation and one         *)
(* matching per processor, the records, the joined cable map over            *)
(* tr_tensor_diagonal_sigma of the pids and its woven, injective, unique,    *)
(* connected and sparse structure, transported to vertex sets of numbers     *)
(* by TR_TENSOR_DIAGONAL_BUS_WEAVE_NEAT_NUM.                                 *)

let TR_TENSOR_DIAGONAL_BUS_WEAVE_NEAT_NUM = prove
 (`!s (L:(D,R)tr_tensor_diagonal_loom) (V:A->bool) f G.
     FINITE V /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> f v IN tr_tensor_diagonal_loom_R L) /\
     tr_tensor_diagonal_loom_neat s L V G f
     ==> ?(W:num->bool) (f':num->R) G'.
           FINITE W /\ tr_tensor_diagonal_map W G' /\ (!v. v IN W ==> f' v IN tr_tensor_diagonal_loom_R L) /\
           tr_tensor_diagonal_multiset_tab W f' = tr_tensor_diagonal_multiset_tab V f /\
           tr_tensor_diagonal_loom_neat s L W G' f'`,
  REPEAT STRIP_TAC THEN
  TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_NUM_COPY_TAC THEN
  UNDISCH_THEN `W:num->bool = IMAGE (e:A->num) V` (K ALL_TAC) THEN
  MAP_EVERY EXISTS_TAC [`W:num->bool`; `\w:num. (f:A->R) ((e':num->A) w)`;
                        `tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->num) e'`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!w. w IN W
        ==> tr_tensor_diagonal_map_env (tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->num) e')
              (\w. (f:A->R) ((e':num->A) w)) w =
            tr_tensor_diagonal_map_env G f (e' w)` ASSUME_TAC THENL
   [TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_FORALL_W_TAC THEN X_GEN_TAC `v:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(e':num->A) ((e:A->num) v) = v` SUBST1_TAC THENL
     [TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_FACTS_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_ENV THEN
    MAP_EVERY EXISTS_TAC [`V:A->bool`; `W:num->bool`; `e':num->A`] THEN ASM_REWRITE_TAC[] THEN
    TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_FACTS_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_FORALL_W_TAC THEN
    TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_FACTS_TAC THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_MULTISET_TAB_REINDEX THEN EXISTS_TAC `e:A->num` THEN
    ONCE_REWRITE_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_SYM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `tr_tensor_diagonal_loom_neat s (L:(D,R)tr_tensor_diagonal_loom) (V:A->bool) G f` THEN
  REWRITE_TAC[tr_tensor_diagonal_loom_neat; tr_tensor_diagonal_loom_woven] THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
   [wv; inj; uniq; pc; sp] ->
    ASSUME_TAC wv THEN ASSUME_TAC pc THEN ASSUME_TAC sp THEN
    TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_FACTS_TAC THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `w:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`w1:num`; `w2:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(e':num->A) w1 = e' w2` (fun th -> MP_TAC(AP_TERM `e:A->num` th) THEN ASM_SIMP_TAC[]) THEN
      MATCH_MP_TAC inj THEN ASM_SIMP_TAC[];
      X_GEN_TAC `H:num#num->num#num` THEN STRIP_TAC THEN
      ABBREV_TAC `H0 = tr_tensor_diagonal_map_rename (H:num#num->num#num) (e':num->A) (e:A->num)` THEN
      SUBGOAL_THEN `!d. d IN tr_tensor_diagonal_dart (W:num->bool)
                        ==> (H0:A#num->A#num) (tr_tensor_diagonal_on_dart (e':num->A) d) =
                            tr_tensor_diagonal_on_dart e' ((H:num#num->num#num) d)` ASSUME_TAC THENL
       [EXPAND_TAC "H0" THEN ASM_SMT_TAC[tr_tensor_diagonal_map_rename; tr_tensor_diagonal_on_dart;
         TR_TENSOR_DIAGONAL_MAP_IN_DART];
        ALL_TAC] THEN
      SUBGOAL_THEN `!d. d IN tr_tensor_diagonal_dart (V:A->bool) ==> (H0:A#num->A#num) d = G d`
        ASSUME_TAC THENL
       [MP_TAC(SPEC `H0:A#num->A#num` uniq) THEN
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_ENV;
          TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_SYM; TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_MAP];
        ALL_TAC] THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_on_dart;
        tr_tensor_diagonal_map];
      ASM_SMT_TAC[];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_SPARSE]]
   | _ -> failwith "neat"));;

let TR_TENSOR_DIAGONAL_BUS_RUN_PANELS = prove
 (`!s B x t Ix g Gp.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) IN tr_tensor_diagonal_bus_deal s B (x:(num->bool)->bool) /\ (!p. p IN tr_tensor_diagonal_scale_pid s ==> FINITE ((Ix:(num->bool)->num->bool) p) /\ (!j. j IN (Ix:(num->bool)->num->bool) p ==> (g:(num->bool)->num->R) p j IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) /\ tr_tensor_diagonal_multiset_tab ((Ix:(num->bool)->num->bool) p) ((g:(num->bool)->num->R) p) = SND (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) p /\ tr_tensor_diagonal_map ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) /\ tr_tensor_diagonal_map_match ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) ((g:(num->bool)->num->R) p))) ==> tr_tensor_diagonal_scale_cable_panels s (tr_tensor_diagonal_scale_header_len s) (Ix:(num->bool)->num->bool) (Gp:(num->bool)->num#num->num#num) (\p:num->bool. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (g:(num->bool)->num->R) p)`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[tr_tensor_diagonal_scale_cable_panels;
    TR_TENSOR_DIAGONAL_KNIT_VALID_SOUND; TR_TENSOR_DIAGONAL_PHASE_A_BUS_BUS_KNIT;
    TR_TENSOR_DIAGONAL_PHASE_A_BUS_DEAL_VALID; tr_tensor_diagonal_scale_arity]);;

let TR_TENSOR_DIAGONAL_BUS_RUN_BIT = prove
 (`!s B x t Ix g Gp p v a.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) IN tr_tensor_diagonal_bus_deal s B (x:(num->bool)->bool) /\ (!p. p IN tr_tensor_diagonal_scale_pid s ==> FINITE ((Ix:(num->bool)->num->bool) p) /\ (!j. j IN (Ix:(num->bool)->num->bool) p ==> (g:(num->bool)->num->R) p j IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) /\ tr_tensor_diagonal_multiset_tab ((Ix:(num->bool)->num->bool) p) ((g:(num->bool)->num->R) p) = SND (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) p /\ tr_tensor_diagonal_map ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) /\ tr_tensor_diagonal_map_match ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) ((g:(num->bool)->num->R) p))) /\ p IN tr_tensor_diagonal_scale_pid s /\ v IN (Ix:(num->bool)->num->bool) p /\
     tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) ((g:(num->bool)->num->R) p v) = SOME a
     ==> (tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) ((g:(num->bool)->num->R) p v) <=> tr_tensor_diagonal_scale_query s x (FST (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num))) p a)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_BUS_DEAL_VALID; tr_tensor_diagonal_knit_valid;
    TR_TENSOR_DIAGONAL_KNIT_EXPOSES_TAB]);;

let TR_TENSOR_DIAGONAL_BUS_RUN_PREAMBLE = prove
 (`!s B x t Ix g Gp p w.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) IN tr_tensor_diagonal_bus_deal s B (x:(num->bool)->bool) /\ (!p. p IN tr_tensor_diagonal_scale_pid s ==> FINITE ((Ix:(num->bool)->num->bool) p) /\ (!j. j IN (Ix:(num->bool)->num->bool) p ==> (g:(num->bool)->num->R) p j IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) /\ tr_tensor_diagonal_multiset_tab ((Ix:(num->bool)->num->bool) p) ((g:(num->bool)->num->R) p) = SND (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) p /\ tr_tensor_diagonal_map ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) /\ tr_tensor_diagonal_map_match ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) ((g:(num->bool)->num->R) p))) /\ p IN tr_tensor_diagonal_scale_pid s /\ w IN (Ix:(num->bool)->num->bool) p
     ==> tr_tensor_diagonal_bus_preamble s B (tr_tensor_diagonal_scale_header_of (x:(num->bool)->bool) (FST (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num))) p,(g:(num->bool)->num->R) p w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_bus_preamble] THEN
  X_GEN_TAC `a:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `B:diagonal_bus`; `x:(num->bool)->bool`; `(t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num))`; `(Ix:(num->bool)->num->bool)`; `(g:(num->bool)->num->R)`; `(Gp:(num->bool)->num#num->num#num)`; `p:num->bool`; `w:num`; `a:num`] TR_TENSOR_DIAGONAL_BUS_RUN_BIT) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_scale_query; tr_tensor_diagonal_scale_invoke;
    TR_TENSOR_DIAGONAL_SCALE_ASK_EARLY]);;

let TR_TENSOR_DIAGONAL_BUS_RUN_RECORD_IN = prove
 (`!s B x t Ix g Gp p w.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) IN tr_tensor_diagonal_bus_deal s B (x:(num->bool)->bool) /\ (!p. p IN tr_tensor_diagonal_scale_pid s ==> FINITE ((Ix:(num->bool)->num->bool) p) /\ (!j. j IN (Ix:(num->bool)->num->bool) p ==> (g:(num->bool)->num->R) p j IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) /\ tr_tensor_diagonal_multiset_tab ((Ix:(num->bool)->num->bool) p) ((g:(num->bool)->num->R) p) = SND (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) p /\ tr_tensor_diagonal_map ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) /\ tr_tensor_diagonal_map_match ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) ((g:(num->bool)->num->R) p))) /\ p IN tr_tensor_diagonal_scale_pid s /\ w IN (Ix:(num->bool)->num->bool) p
     ==> (tr_tensor_diagonal_scale_header_of (x:(num->bool)->bool) (FST (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num))) p,(g:(num->bool)->num->R) p w) IN tr_tensor_diagonal_bus_record s B`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_BUS_DEAL_CALL; tr_tensor_diagonal_bus_record;
    tr_tensor_diagonal_scale_header; tr_tensor_diagonal_scale_header_of; IN_CROSS]);;

let TR_TENSOR_DIAGONAL_BUS_RUN_SLOT = prove
 (`!s B x t Ix g Gp p i j.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) IN tr_tensor_diagonal_bus_deal s B (x:(num->bool)->bool) /\ (!p. p IN tr_tensor_diagonal_scale_pid s ==> FINITE ((Ix:(num->bool)->num->bool) p) /\ (!j. j IN (Ix:(num->bool)->num->bool) p ==> (g:(num->bool)->num->R) p j IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) /\ tr_tensor_diagonal_multiset_tab ((Ix:(num->bool)->num->bool) p) ((g:(num->bool)->num->R) p) = SND (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) p /\ tr_tensor_diagonal_map ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) /\ tr_tensor_diagonal_map_match ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) ((g:(num->bool)->num->R) p))) /\ p IN tr_tensor_diagonal_scale_pid s /\
     i < tr_tensor_diagonal_scale_L s /\ j < tr_tensor_diagonal_scale_n s
     ==> FST (tr_tensor_diagonal_scale_cable_stub s (tr_tensor_diagonal_scale_header_len s) (Ix:(num->bool)->num->bool) (\p:num->bool. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (g:(num->bool)->num->R) p) p (i,j)) IN (Ix:(num->bool)->num->bool) p /\ SND (tr_tensor_diagonal_scale_cable_stub s (tr_tensor_diagonal_scale_header_len s) (Ix:(num->bool)->num->bool) (\p:num->bool. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (g:(num->bool)->num->R) p) p (i,j)) = 0 /\
         (Gp:(num->bool)->num#num->num#num) p (tr_tensor_diagonal_scale_cable_stub s (tr_tensor_diagonal_scale_header_len s) (Ix:(num->bool)->num->bool) (\p:num->bool. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (g:(num->bool)->num->R) p) p (i,j)) = tr_tensor_diagonal_scale_cable_stub s (tr_tensor_diagonal_scale_header_len s) (Ix:(num->bool)->num->bool) (\p:num->bool. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (g:(num->bool)->num->R) p) p (i,j) /\
         tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) ((g:(num->bool)->num->R) p (FST (tr_tensor_diagonal_scale_cable_stub s (tr_tensor_diagonal_scale_header_len s) (Ix:(num->bool)->num->bool) (\p:num->bool. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (g:(num->bool)->num->R) p) p (i,j)))) =
         SOME (tr_tensor_diagonal_scale_cable s i j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_BUS_RUN_PANELS) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SCALE_CABLE_STUB_FACTS; TR_TENSOR_DIAGONAL_MAP_IN_DART; o_THM;
    tr_tensor_diagonal_scale_cable]);;

let TR_TENSOR_DIAGONAL_BUS_RUN_EQ_STUB = prove
 (`!s B x t Ix g Gp p w u i j.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) IN tr_tensor_diagonal_bus_deal s B (x:(num->bool)->bool) /\ (!p. p IN tr_tensor_diagonal_scale_pid s ==> FINITE ((Ix:(num->bool)->num->bool) p) /\ (!j. j IN (Ix:(num->bool)->num->bool) p ==> (g:(num->bool)->num->R) p j IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) /\ tr_tensor_diagonal_multiset_tab ((Ix:(num->bool)->num->bool) p) ((g:(num->bool)->num->R) p) = SND (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) p /\ tr_tensor_diagonal_map ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) /\ tr_tensor_diagonal_map_match ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) ((g:(num->bool)->num->R) p))) /\ p IN tr_tensor_diagonal_scale_pid s /\ w IN (Ix:(num->bool)->num->bool) p /\
     i < tr_tensor_diagonal_scale_L s /\ j < tr_tensor_diagonal_scale_n s /\
     tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) ((g:(num->bool)->num->R) p w) = SOME (tr_tensor_diagonal_scale_cable s i j) /\ u = 0
     ==> (w,u) = tr_tensor_diagonal_scale_cable_stub s (tr_tensor_diagonal_scale_header_len s) (Ix:(num->bool)->num->bool) (\p:num->bool. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (g:(num->bool)->num->R) p) p (i,j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_BUS_RUN_PANELS) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_scale_cable_panels] THEN DISCH_THEN(MP_TAC o SPEC
    `p:num->bool`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_scale_cable_stub; PAIR_EQ] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_PANEL_EQ_ROOT THEN
  MAP_EVERY EXISTS_TAC [`tr_tensor_diagonal_scale_header_len s + tr_tensor_diagonal_scale_L s * tr_tensor_diagonal_scale_n s`; `(Gp:(num->bool)->num#num->num#num) p`] THEN
  ASM_REWRITE_TAC[o_THM; GSYM tr_tensor_diagonal_scale_cable]);;

let TR_TENSOR_DIAGONAL_BUS_RUN_BIT_STUB = prove
 (`!s B x t Ix g Gp p i j.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) IN tr_tensor_diagonal_bus_deal s B (x:(num->bool)->bool) /\ (!p. p IN tr_tensor_diagonal_scale_pid s ==> FINITE ((Ix:(num->bool)->num->bool) p) /\ (!j. j IN (Ix:(num->bool)->num->bool) p ==> (g:(num->bool)->num->R) p j IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) /\ tr_tensor_diagonal_multiset_tab ((Ix:(num->bool)->num->bool) p) ((g:(num->bool)->num->R) p) = SND (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) p /\ tr_tensor_diagonal_map ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) /\ tr_tensor_diagonal_map_match ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) ((g:(num->bool)->num->R) p))) /\ p IN tr_tensor_diagonal_scale_pid s /\
     i < tr_tensor_diagonal_scale_L s /\ j < tr_tensor_diagonal_scale_n s
     ==> (tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) ((g:(num->bool)->num->R) p (FST (tr_tensor_diagonal_scale_cable_stub s (tr_tensor_diagonal_scale_header_len s) (Ix:(num->bool)->num->bool) (\p:num->bool. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (g:(num->bool)->num->R) p) p (i,j)))) <=> SND (FST (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num))) p i j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_BUS_RUN_SLOT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `B:diagonal_bus`; `x:(num->bool)->bool`; `(t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num))`; `(Ix:(num->bool)->num->bool)`; `(g:(num->bool)->num->R)`; `(Gp:(num->bool)->num#num->num#num)`; `p:num->bool`; `FST (tr_tensor_diagonal_scale_cable_stub s (tr_tensor_diagonal_scale_header_len s) (Ix:(num->bool)->num->bool) (\p:num->bool. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (g:(num->bool)->num->R) p) p (i,j))`; `tr_tensor_diagonal_scale_cable s i j`]
    TR_TENSOR_DIAGONAL_BUS_RUN_BIT) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_scale_query; tr_tensor_diagonal_scale_invoke;
    TR_TENSOR_DIAGONAL_SCALE_ASK_CABLE]);;

let TR_TENSOR_DIAGONAL_BUS_RUN_INJ = prove
 (`!s B x t Ix g Gp p w w'.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) IN tr_tensor_diagonal_bus_deal s B (x:(num->bool)->bool) /\ (!p. p IN tr_tensor_diagonal_scale_pid s ==> FINITE ((Ix:(num->bool)->num->bool) p) /\ (!j. j IN (Ix:(num->bool)->num->bool) p ==> (g:(num->bool)->num->R) p j IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) /\ tr_tensor_diagonal_multiset_tab ((Ix:(num->bool)->num->bool) p) ((g:(num->bool)->num->R) p) = SND (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) p /\ tr_tensor_diagonal_map ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) /\ tr_tensor_diagonal_map_match ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) ((g:(num->bool)->num->R) p))) /\ p IN tr_tensor_diagonal_scale_pid s /\ w IN (Ix:(num->bool)->num->bool) p /\ w' IN (Ix:(num->bool)->num->bool) p /\ (g:(num->bool)->num->R) p w = (g:(num->bool)->num->R) p w'
     ==> w = w'`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_KNIT_VALID_INJ; TR_TENSOR_DIAGONAL_PHASE_A_BUS_BUS_KNIT;
    TR_TENSOR_DIAGONAL_PHASE_A_BUS_DEAL_VALID]);;

let TR_TENSOR_DIAGONAL_BUS_RUN_LINK_FORWARD = prove
 (`!s B x t Ix g Gp p w u.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) IN tr_tensor_diagonal_bus_deal s B (x:(num->bool)->bool) /\ (!p. p IN tr_tensor_diagonal_scale_pid s ==> FINITE ((Ix:(num->bool)->num->bool) p) /\ (!j. j IN (Ix:(num->bool)->num->bool) p ==> (g:(num->bool)->num->R) p j IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) /\ tr_tensor_diagonal_multiset_tab ((Ix:(num->bool)->num->bool) p) ((g:(num->bool)->num->R) p) = SND (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) p /\ tr_tensor_diagonal_map ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) /\ tr_tensor_diagonal_map_match ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) ((g:(num->bool)->num->R) p))) /\ p IN tr_tensor_diagonal_scale_pid s /\ w IN (Ix:(num->bool)->num->bool) p /\ u < 4
     ==> tr_tensor_diagonal_bus_linked s B ((tr_tensor_diagonal_scale_header_of (x:(num->bool)->bool) (FST (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num))) p,(g:(num->bool)->num->R) p w),u)
           (tr_tensor_diagonal_on_dart (\ij:(num->bool)#num. tr_tensor_diagonal_scale_header_of (x:(num->bool)->bool) (FST (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num))) (FST ij),(g:(num->bool)->num->R) (FST ij) (SND ij)) (tr_tensor_diagonal_scale_join_cables s (tr_tensor_diagonal_scale_header_len s) (Ix:(num->bool)->num->bool) (Gp:(num->bool)->num#num->num#num) (\p:num->bool. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (g:(num->bool)->num->R) p) ((p,w),u)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_BUS_RUN_PANELS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `p IN
    tr_tensor_diagonal_scale_pid s`) o SPEC `p:num->bool`) THEN
  ASM_CASES_TAC `?i j. i < tr_tensor_diagonal_scale_L s /\ j < tr_tensor_diagonal_scale_n s /\
                       tr_tensor_diagonal_scale_cable_stub s (tr_tensor_diagonal_scale_header_len s) (Ix:(num->bool)->num->bool) (\p:num->bool. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (g:(num->bool)->num->R) p) p (i,j) = (w:num,u:num)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_BUS_RUN_SLOT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_THEN `u = 0` SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `tr_tensor_diagonal_scale_header_len s`; `(Ix:(num->bool)->num->bool)`; `(Gp:(num->bool)->num#num->num#num)`; `(\p:num->bool. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (g:(num->bool)->num->R) p)`; `p:num->bool`; `i:num`; `j:num`]
      TR_TENSOR_DIAGONAL_SCALE_JOIN_CABLES_FLIP_STUB) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_map_embed_dart] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `tr_tensor_diagonal_scale_neighbor s p i IN tr_tensor_diagonal_scale_pid s /\
                  tr_tensor_diagonal_scale_n s - 1 - j < tr_tensor_diagonal_scale_n s` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_PID] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `B:diagonal_bus`; `x:(num->bool)->bool`; `(t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num))`; `(Ix:(num->bool)->num->bool)`; `(g:(num->bool)->num->R)`; `(Gp:(num->bool)->num#num->num#num)`; `tr_tensor_diagonal_scale_neighbor s p i`; `i:num`; `tr_tensor_diagonal_scale_n s - 1 - j`]
      TR_TENSOR_DIAGONAL_BUS_RUN_SLOT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_BUS_RUN_BIT_STUB) THEN
    MP_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `B:diagonal_bus`; `x:(num->bool)->bool`; `(t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num))`; `(Ix:(num->bool)->num->bool)`; `(g:(num->bool)->num->R)`; `(Gp:(num->bool)->num#num->num#num)`; `tr_tensor_diagonal_scale_neighbor s p i`; `i:num`; `tr_tensor_diagonal_scale_n s - 1 - j`]
      TR_TENSOR_DIAGONAL_BUS_RUN_BIT_STUB) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `SND (FST (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num))) p i j <=>
                  SND (FST (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num))) (tr_tensor_diagonal_scale_neighbor s p i) i (tr_tensor_diagonal_scale_n s - 1 - j)`
    ASSUME_TAC THENL
     [MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_A_BUS_DEAL_CALL) THEN
      ASM_SIMP_TAC[tr_tensor_diagonal_scale_wiring; IN_ELIM_THM; tr_tensor_diagonal_scale_paired];
      ALL_TAC] THEN
    REWRITE_TAC[tr_tensor_diagonal_on_dart; tr_tensor_diagonal_bus_linked; tr_tensor_diagonal_bus_bridge;
                tr_tensor_diagonal_bus_forget; tr_tensor_diagonal_bus_slot; tr_tensor_diagonal_bus_fits;
                tr_tensor_diagonal_scale_header_of] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_map_match; TR_TENSOR_DIAGONAL_MAP_IN_DART;
      tr_tensor_diagonal_on_ports];
    MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `tr_tensor_diagonal_scale_header_len s`; `(Ix:(num->bool)->num->bool)`; `(Gp:(num->bool)->num#num->num#num)`; `(\p:num->bool. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (g:(num->bool)->num->R) p)`; `p:num->bool`; `(w:num,u:num)`]
      TR_TENSOR_DIAGONAL_SCALE_JOIN_CABLES_FLIP_OTHER) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_map_embed_dart; TR_TENSOR_DIAGONAL_MAP_IN_DART] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_on_dart; tr_tensor_diagonal_bus_linked; tr_tensor_diagonal_bus_internal;
                tr_tensor_diagonal_bus_forget; tr_tensor_diagonal_bus_fits] THEN
    DISJ1_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[tr_tensor_diagonal_bus_slot; NOT_EXISTS_THM] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg (concl th) && is_exists (dest_neg (concl th)))) THEN
      REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`i:num`; `j:num`] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_BUS_RUN_EQ_STUB) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ASM_SMT_TAC[tr_tensor_diagonal_map_match; TR_TENSOR_DIAGONAL_MAP_IN_DART;
        tr_tensor_diagonal_on_ports]]]);;

let TR_TENSOR_DIAGONAL_BUS_RUN_WOVEN = prove
 (`!s B x t Ix g Gp.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) IN tr_tensor_diagonal_bus_deal s B (x:(num->bool)->bool) /\ (!p. p IN tr_tensor_diagonal_scale_pid s ==> FINITE ((Ix:(num->bool)->num->bool) p) /\ (!j. j IN (Ix:(num->bool)->num->bool) p ==> (g:(num->bool)->num->R) p j IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) /\ tr_tensor_diagonal_multiset_tab ((Ix:(num->bool)->num->bool) p) ((g:(num->bool)->num->R) p) = SND (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) p /\ tr_tensor_diagonal_map ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) /\ tr_tensor_diagonal_map_match ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) ((g:(num->bool)->num->R) p))) ==> tr_tensor_diagonal_loom_woven (tr_tensor_diagonal_bus_loom s B) (tr_tensor_diagonal_sigma (tr_tensor_diagonal_scale_pid s) (Ix:(num->bool)->num->bool)) (tr_tensor_diagonal_scale_join_cables s (tr_tensor_diagonal_scale_header_len s) (Ix:(num->bool)->num->bool) (Gp:(num->bool)->num#num->num#num) (\p:num->bool. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (g:(num->bool)->num->R) p)) (\ij:(num->bool)#num. tr_tensor_diagonal_scale_header_of (x:(num->bool)->bool) (FST (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num))) (FST ij),(g:(num->bool)->num->R) (FST ij) (SND ij))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_loom_woven; FORALL_PAIR_THM; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA] THEN
  MAP_EVERY X_GEN_TAC [`p:num->bool`; `w:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_bus_loom; tr_tensor_diagonal_loom_test; tr_tensor_diagonal_map_env] THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_BUS_RUN_PREAMBLE) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `u:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION; tr_tensor_diagonal_port;
      IN_ELIM_THM; TR_TENSOR_DIAGONAL_BUS_RUN_LINK_FORWARD]]);;

let TR_TENSOR_DIAGONAL_BUS_RUN_LINK_BACK = prove
 (`!s B x t Ix g Gp p w u q w' u'.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) IN tr_tensor_diagonal_bus_deal s B (x:(num->bool)->bool) /\ (!p. p IN tr_tensor_diagonal_scale_pid s ==> FINITE ((Ix:(num->bool)->num->bool) p) /\ (!j. j IN (Ix:(num->bool)->num->bool) p ==> (g:(num->bool)->num->R) p j IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) /\ tr_tensor_diagonal_multiset_tab ((Ix:(num->bool)->num->bool) p) ((g:(num->bool)->num->R) p) = SND (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) p /\ tr_tensor_diagonal_map ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) /\ tr_tensor_diagonal_map_match ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) ((g:(num->bool)->num->R) p))) /\ p IN tr_tensor_diagonal_scale_pid s /\ w IN (Ix:(num->bool)->num->bool) p /\ u < 4 /\
     q IN tr_tensor_diagonal_scale_pid s /\ w' IN (Ix:(num->bool)->num->bool) q /\ u' < 4 /\
     tr_tensor_diagonal_bus_linked s B ((tr_tensor_diagonal_scale_header_of (x:(num->bool)->bool) (FST (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num))) p,(g:(num->bool)->num->R) p w),u) ((tr_tensor_diagonal_scale_header_of (x:(num->bool)->bool) (FST (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num))) q,(g:(num->bool)->num->R) q w'),u')
     ==> ((q,w'),u') = tr_tensor_diagonal_scale_join_cables s (tr_tensor_diagonal_scale_header_len s) (Ix:(num->bool)->num->bool) (Gp:(num->bool)->num#num->num#num) (\p:num->bool. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (g:(num->bool)->num->R) p) ((p,w),u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_BUS_RUN_PANELS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `p IN
    tr_tensor_diagonal_scale_pid s`) o SPEC `p:num->bool`) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term (fun t -> is_const t &&
    fst(dest_const t) = "tr_tensor_diagonal_bus_linked")) (concl th))) THEN
  REWRITE_TAC[tr_tensor_diagonal_bus_linked; tr_tensor_diagonal_bus_internal; tr_tensor_diagonal_bus_bridge;
              tr_tensor_diagonal_bus_forget; tr_tensor_diagonal_bus_fits; tr_tensor_diagonal_bus_slot;
              tr_tensor_diagonal_scale_header_of; PAIR_EQ] THEN
  STRIP_TAC THEN REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq (concl th) && not (lhs (concl th) = rhs (concl th)) && can (find_term ((=) (lhs (concl th)))) (rhs (concl th))))) THENL
   [UNDISCH_THEN `q:num->bool = p` SUBST_ALL_TAC THEN
    SUBGOAL_THEN `~(?i j. i < tr_tensor_diagonal_scale_L s /\ j < tr_tensor_diagonal_scale_n s /\
                          tr_tensor_diagonal_scale_cable_stub s (tr_tensor_diagonal_scale_header_len s) (Ix:(num->bool)->num->bool) (\p:num->bool. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (g:(num->bool)->num->R) p) p (i,j) = (w:num,u:num))` ASSUME_TAC THENL
     [REWRITE_TAC[NOT_EXISTS_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_BUS_RUN_SLOT) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `tr_tensor_diagonal_scale_header_len s`; `(Ix:(num->bool)->num->bool)`; `(Gp:(num->bool)->num#num->num#num)`; `(\p:num->bool. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (g:(num->bool)->num->R) p)`; `p:num->bool`; `(w:num,u:num)`]
      TR_TENSOR_DIAGONAL_SCALE_JOIN_CABLES_FLIP_OTHER) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_map_embed_dart; TR_TENSOR_DIAGONAL_MAP_IN_DART] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(w':num,u':num) = (Gp:(num->bool)->num#num->num#num) p (w,u)` (fun th -> SUBST1_TAC(SYM th) THEN REWRITE_TAC[]) THEN
    SUBGOAL_THEN `(Gp:(num->bool)->num#num->num#num) p (w,u) IN tr_tensor_diagonal_dart ((Ix:(num->bool)->num->bool) p)` ASSUME_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_map; TR_TENSOR_DIAGONAL_MAP_IN_DART];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`tr_tensor_diagonal_scale_arity s`; `tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))`; `tr_tensor_diagonal_scale_query s x (FST (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num))) p`;
                   `SND (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) p`; `(Ix:(num->bool)->num->bool) p`; `(g:(num->bool)->num->R) p`] TR_TENSOR_DIAGONAL_KNIT_VALID_SOCK_INJ) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_BUS_BUS_KNIT; TR_TENSOR_DIAGONAL_PHASE_A_BUS_DEAL_VALID;
      TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_map_match; tr_tensor_diagonal_on_ports];
    UNDISCH_THEN `q = tr_tensor_diagonal_scale_neighbor s p i` SUBST_ALL_TAC THEN
    SUBGOAL_THEN `tr_tensor_diagonal_scale_n s - 1 - j < tr_tensor_diagonal_scale_n s` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_BUS_RUN_EQ_STUB) THEN
    MP_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `B:diagonal_bus`; `x:(num->bool)->bool`; `(t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num))`; `(Ix:(num->bool)->num->bool)`; `(g:(num->bool)->num->R)`; `(Gp:(num->bool)->num#num->num#num)`; `tr_tensor_diagonal_scale_neighbor s p i`; `w':num`; `u':num`; `i:num`;
                  `tr_tensor_diagonal_scale_n s - 1 - j`] TR_TENSOR_DIAGONAL_BUS_RUN_EQ_STUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `tr_tensor_diagonal_scale_header_len s`; `(Ix:(num->bool)->num->bool)`; `(Gp:(num->bool)->num#num->num#num)`; `(\p:num->bool. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (g:(num->bool)->num->R) p)`; `p:num->bool`; `i:num`; `j:num`]
      TR_TENSOR_DIAGONAL_SCALE_JOIN_CABLES_FLIP_STUB) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_map_embed_dart] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

let TR_TENSOR_DIAGONAL_BUS_RUN_UNIQUE = prove
 (`!s B x t Ix g Gp (H:((num->bool)#num)#num->((num->bool)#num)#num).
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) IN tr_tensor_diagonal_bus_deal s B (x:(num->bool)->bool) /\ (!p. p IN tr_tensor_diagonal_scale_pid s ==> FINITE ((Ix:(num->bool)->num->bool) p) /\ (!j. j IN (Ix:(num->bool)->num->bool) p ==> (g:(num->bool)->num->R) p j IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) /\ tr_tensor_diagonal_multiset_tab ((Ix:(num->bool)->num->bool) p) ((g:(num->bool)->num->R) p) = SND (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) p /\ tr_tensor_diagonal_map ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) /\ tr_tensor_diagonal_map_match ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) ((g:(num->bool)->num->R) p))) /\ tr_tensor_diagonal_map (tr_tensor_diagonal_sigma (tr_tensor_diagonal_scale_pid s) (Ix:(num->bool)->num->bool)) H /\
     tr_tensor_diagonal_loom_woven (tr_tensor_diagonal_bus_loom s B) (tr_tensor_diagonal_sigma (tr_tensor_diagonal_scale_pid s) (Ix:(num->bool)->num->bool)) H (\ij:(num->bool)#num. tr_tensor_diagonal_scale_header_of (x:(num->bool)->bool) (FST (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num))) (FST ij),(g:(num->bool)->num->R) (FST ij) (SND ij))
     ==> !d. d IN tr_tensor_diagonal_dart (tr_tensor_diagonal_sigma (tr_tensor_diagonal_scale_pid s) (Ix:(num->bool)->num->bool)) ==> H d = tr_tensor_diagonal_scale_join_cables s (tr_tensor_diagonal_scale_header_len s) (Ix:(num->bool)->num->bool) (Gp:(num->bool)->num#num->num#num) (\p:num->bool. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (g:(num->bool)->num->R) p) d`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA;
    TR_TENSOR_DIAGONAL_BUS_LINKED; tr_tensor_diagonal_map; tr_tensor_diagonal_on_dart;
    TR_TENSOR_DIAGONAL_BUS_RUN_LINK_BACK]);;

let TR_TENSOR_DIAGONAL_BUS_RUN_FINITE = prove
 (`!s B x t Ix g Gp. tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) IN tr_tensor_diagonal_bus_deal s B (x:(num->bool)->bool) /\ (!p. p IN tr_tensor_diagonal_scale_pid s ==> FINITE ((Ix:(num->bool)->num->bool) p) /\ (!j. j IN (Ix:(num->bool)->num->bool) p ==> (g:(num->bool)->num->R) p j IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) /\ tr_tensor_diagonal_multiset_tab ((Ix:(num->bool)->num->bool) p) ((g:(num->bool)->num->R) p) = SND (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) p /\ tr_tensor_diagonal_map ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) /\ tr_tensor_diagonal_map_match ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) ((g:(num->bool)->num->R) p))) ==> FINITE (tr_tensor_diagonal_sigma (tr_tensor_diagonal_scale_pid s) (Ix:(num->bool)->num->bool))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_PHASE_A_BUS_SIGMA_FINITE THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_A_BUS_PID_FINITE]);;

let TR_TENSOR_DIAGONAL_BUS_RUN_NEAT = prove
 (`!s B x t Ix g Gp.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) IN tr_tensor_diagonal_bus_deal s B (x:(num->bool)->bool) /\ (!p. p IN tr_tensor_diagonal_scale_pid s ==> FINITE ((Ix:(num->bool)->num->bool) p) /\ (!j. j IN (Ix:(num->bool)->num->bool) p ==> (g:(num->bool)->num->R) p j IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) /\ tr_tensor_diagonal_multiset_tab ((Ix:(num->bool)->num->bool) p) ((g:(num->bool)->num->R) p) = SND (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) p /\ tr_tensor_diagonal_map ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) /\ tr_tensor_diagonal_map_match ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) ((g:(num->bool)->num->R) p)))
     ==> tr_tensor_diagonal_loom_neat s (tr_tensor_diagonal_bus_loom s B) (tr_tensor_diagonal_sigma (tr_tensor_diagonal_scale_pid s) (Ix:(num->bool)->num->bool)) (tr_tensor_diagonal_scale_join_cables s (tr_tensor_diagonal_scale_header_len s) (Ix:(num->bool)->num->bool) (Gp:(num->bool)->num#num->num#num) (\p:num->bool. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) o (g:(num->bool)->num->R) p)) (\ij:(num->bool)#num. tr_tensor_diagonal_scale_header_of (x:(num->bool)->bool) (FST (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num))) (FST ij),(g:(num->bool)->num->R) (FST ij) (SND ij))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_BUS_RUN_PANELS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_loom_neat] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_BUS_RUN_WOVEN];
    REWRITE_TAC[FORALL_PAIR_THM; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA; PAIR_EQ; tr_tensor_diagonal_scale_header_of] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BUS_RUN_INJ];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BUS_RUN_UNIQUE];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_SCALE_JOIN_CABLES_PRECONN THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SPARSE_GENUS_ANY; TR_TENSOR_DIAGONAL_BUS_RUN_FINITE;
      TR_TENSOR_DIAGONAL_SCALE_JOIN_CABLES_MAP; TR_TENSOR_DIAGONAL_SCALE_JOIN_CABLES_LIMITED]]);;

let TR_TENSOR_DIAGONAL_BUS_RUN_EXISTS = prove
 (`!s B x t.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\
     (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) IN tr_tensor_diagonal_bus_deal s B (x:(num->bool)->bool)
     ==> ?Ix g Gp. tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s (B:diagonal_bus) /\ (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) IN tr_tensor_diagonal_bus_deal s B (x:(num->bool)->bool) /\ (!p. p IN tr_tensor_diagonal_scale_pid s ==> FINITE ((Ix:(num->bool)->num->bool) p) /\ (!j. j IN (Ix:(num->bool)->num->bool) p ==> (g:(num->bool)->num->R) p j IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) /\ tr_tensor_diagonal_multiset_tab ((Ix:(num->bool)->num->bool) p) ((g:(num->bool)->num->R) p) = SND (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) p /\ tr_tensor_diagonal_map ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) /\ tr_tensor_diagonal_map_match ((Ix:(num->bool)->num->bool) p) ((Gp:(num->bool)->num#num->num#num) p) (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) ((g:(num->bool)->num->R) p))) /\
                   tr_tensor_diagonal_bus_records s x t = tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_sigma (tr_tensor_diagonal_scale_pid s) (Ix:(num->bool)->num->bool)) (\ij:(num->bool)#num. tr_tensor_diagonal_scale_header_of (x:(num->bool)->bool) (FST (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num))) (FST ij),(g:(num->bool)->num->R) (FST ij) (SND ij))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `Ix:(num->bool)->num->bool` (X_CHOOSE_THEN `g:(num->bool)->num->R`
    STRIP_ASSUME_TAC) o MATCH_MP TR_TENSOR_DIAGONAL_PHASE_A_BUS_RECORDS_DEAL) THEN
  SUBGOAL_THEN
   `!p. ?G. p IN tr_tensor_diagonal_scale_pid s
            ==> tr_tensor_diagonal_map ((Ix:(num->bool)->num->bool) p) G /\
                tr_tensor_diagonal_map_match ((Ix:(num->bool)->num->bool) p) G
                  (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) ((g:(num->bool)->num->R) p))`
  MP_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_KNIT_VALID_EXISTS_MATCH;
      TR_TENSOR_DIAGONAL_PHASE_A_BUS_DEAL_VALID];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `Gp:(num->bool)->num#num->num#num`)] THEN
  MAP_EVERY EXISTS_TAC [`(Ix:(num->bool)->num->bool)`; `(g:(num->bool)->num->R)`;
    `(Gp:(num->bool)->num#num->num#num)`] THEN ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_BUS_CORRECT = prove
 (`!s (B:diagonal_bus).
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s B
     ==> tr_tensor_diagonal_bus_correct s B`,
  ASM_SMT_TAC[tr_tensor_diagonal_bus_correct; TR_TENSOR_DIAGONAL_BUS_RUN_EXISTS;
    TR_TENSOR_DIAGONAL_BUS_WEAVE_NEAT_NUM; TR_TENSOR_DIAGONAL_PHASE_A_BUS_LOOM_R;
    TR_TENSOR_DIAGONAL_BUS_RUN_FINITE; TR_TENSOR_DIAGONAL_SCALE_JOIN_CABLES_MAP;
    TR_TENSOR_DIAGONAL_BUS_RUN_PANELS; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA;
    TR_TENSOR_DIAGONAL_BUS_RUN_RECORD_IN; TR_TENSOR_DIAGONAL_BUS_RUN_NEAT;
    TR_TENSOR_DIAGONAL_BUS_EXTRACT]);;
