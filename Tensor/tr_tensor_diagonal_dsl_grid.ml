(* ------------------------------------------------------------------------- *)
(* The grid port map (rows of horizontal edges, columns of vertical edges;   *)
(* tr_tensor_diagonal_loom_grid_grid), its disk property by sweeping rows    *)
(* (TR_TENSOR_DIAGONAL_LOOM_GRID_DISK), its panel with terminals on the top  *)
(* row (TR_TENSOR_DIAGONAL_LOOM_GRID_PANEL), and the slab installing a       *)
(* realization loom: a fast weighted enumeration becomes a small slab with   *)
(* the same value (TR_TENSOR_DIAGONAL_CODEC_FAST_SLAB).                      *)
(*                                                                           *)
(* Encoding:                                                                 *)
(* - The vertices are the number pairs (i,j) with i < n + 1 and j < m + 1    *)
(*   (the set tr_tensor_diagonal_loom_grid_v n m); ports 0, 1, 2, 3 are up,  *)
(*   right, down, left; the grid map is the flip function                    *)
(*   tr_tensor_diagonal_loom_grid_turn n m.                                  *)
(* - TR_TENSOR_DIAGONAL_CODEC_FAST_SLAB produces a slab with vertex and      *)
(*   state types num, the form required by                                   *)
(*   tr_tensor_diagonal_has_compression                                      *)
(*   (Tensor/tr_tensor_diagonal_grammar_spec.ml). In its value the condition *)
(*   that the label a has the bits x is agreement of lab a and x below b,    *)
(*   and the sum over the labels is the sum over                             *)
(*   tr_tensor_diagonal_codec_dom c.                                         *)
(* - The slab of a realization loom is built in the proof of the helper      *)
(*   TR_TENSOR_DIAGONAL_DSL_GRID_LOOM_SLAB (no new constants), over vertex   *)
(*   type num#num and state type bool#num, and moved to num, num by          *)
(*   TR_TENSOR_DIAGONAL_SLAB_TRANSPORT. A word is named there by its rank in *)
(*   the finite word set (numbers).                                          *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 28 of the 29 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_dsl.ml";;
needs "Tensor/tr_tensor_diagonal_dsl_realize.ml";;
needs "Tensor/tr_tensor_diagonal_disk_basic.ml";;
needs "Tensor/tr_tensor_diagonal_grammar_spec.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let tr_tensor_diagonal_loom_grid_v = new_definition
 `tr_tensor_diagonal_loom_grid_v n m = {(i,j) | i < n + 1 /\ j < m + 1}`;;

let tr_tensor_diagonal_loom_grid_turn = new_definition
 `tr_tensor_diagonal_loom_grid_turn n m (d:(num#num)#num) =
    if SND d = 0 then
      (if FST (FST d) = 0 then d else ((FST (FST d) - 1,SND (FST d)),2))
    else if SND d = 1 then
      (if SND (FST d) = m then d else ((FST (FST d),SND (FST d) + 1),3))
    else if SND d = 2 then
      (if FST (FST d) = n then d else ((FST (FST d) + 1,SND (FST d)),0))
    else
      (if SND (FST d) = 0 then d else ((FST (FST d),SND (FST d) - 1),1))`;;

let tr_tensor_diagonal_loom_grid_grid = new_definition
 `tr_tensor_diagonal_loom_grid_grid n m = tr_tensor_diagonal_loom_grid_turn n m`;;

let TR_TENSOR_DIAGONAL_DSL_GRID_TURN = prove
 (`!n m i j.
     tr_tensor_diagonal_loom_grid_turn n m ((i,j),0) =
       (if i = 0 then ((i,j),0) else ((i - 1,j),2)) /\
     tr_tensor_diagonal_loom_grid_turn n m ((i,j),1) =
       (if j = m then ((i,j),1) else ((i,j + 1),3)) /\
     tr_tensor_diagonal_loom_grid_turn n m ((i,j),2) =
       (if i = n then ((i,j),2) else ((i + 1,j),0)) /\
     tr_tensor_diagonal_loom_grid_turn n m ((i,j),3) =
       (if j = 0 then ((i,j),3) else ((i,j - 1),1))`,
  REWRITE_TAC[tr_tensor_diagonal_loom_grid_turn; ARITH_EQ]);;

let TR_TENSOR_DIAGONAL_DSL_GRID_IN_V = prove
 (`!n m i j. (i,j) IN tr_tensor_diagonal_loom_grid_v n m <=> i < n + 1 /\ j < m + 1`,
  REWRITE_TAC[tr_tensor_diagonal_loom_grid_v; IN_ELIM_PAIR_THM]);;

let TR_TENSOR_DIAGONAL_LOOM_GRID_GRID = prove
 (`!n m. tr_tensor_diagonal_map (tr_tensor_diagonal_loom_grid_v n m) (tr_tensor_diagonal_loom_grid_grid n m)`,
  REWRITE_TAC[tr_tensor_diagonal_map; TR_TENSOR_DIAGONAL_MAP_IN_DART; FORALL_PAIR_THM; tr_tensor_diagonal_loom_grid_grid] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `m:num`; `i:num`; `j:num`; `p:num`] THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_GRID_IN_V] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p = 0 \/ p = 1 \/ p = 2 \/ p = 3` MP_TAC THENL
   [ASM_ARITH_TAC; DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC)] THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_GRID_TURN] THEN
  REPEAT(COND_CASES_TAC THEN
         ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_GRID_TURN; TR_TENSOR_DIAGONAL_DSL_GRID_IN_V;
           PAIR_EQ;
                         ARITH_EQ; ARITH_RULE `0 < 4 /\ 1 < 4 /\ 2 < 4 /\ 3 < 4`]) THEN
  ASM_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_LOOM_GRID_CONNECTED = prove
 (`!n m. tr_tensor_diagonal_map_preconn (tr_tensor_diagonal_loom_grid_v n m) (tr_tensor_diagonal_loom_grid_grid n m)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!i j. i < n + 1 /\ j < m + 1
          ==> tr_tensor_diagonal_map_reach (tr_tensor_diagonal_loom_grid_grid n m) (0,0) (i,j)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [INDUCT_TAC THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_REACH_REFL] THEN STRIP_TAC THEN
      TRANS_TAC TR_TENSOR_DIAGONAL_MAP_REACH_TRANS `(0,j):num#num` THEN
      CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`tr_tensor_diagonal_loom_grid_grid n m`; `((0,j),1):(num#num)#num`]
                    TR_TENSOR_DIAGONAL_MAP_REACH_FLIP) THEN
      REWRITE_TAC[tr_tensor_diagonal_loom_grid_grid; TR_TENSOR_DIAGONAL_DSL_GRID_TURN; ARITH] THEN
      COND_CASES_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[ADD1]];
      GEN_TAC THEN STRIP_TAC THEN
      TRANS_TAC TR_TENSOR_DIAGONAL_MAP_REACH_TRANS `(i,j):num#num` THEN
      CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`tr_tensor_diagonal_loom_grid_grid n m`; `((i,j),2):(num#num)#num`]
                    TR_TENSOR_DIAGONAL_MAP_REACH_FLIP) THEN
      REWRITE_TAC[tr_tensor_diagonal_loom_grid_grid; TR_TENSOR_DIAGONAL_DSL_GRID_TURN; ARITH] THEN
      COND_CASES_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[ADD1]]];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_map_preconn; FORALL_PAIR_THM; TR_TENSOR_DIAGONAL_DSL_GRID_IN_V] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `i':num`; `j':num`] THEN STRIP_TAC THEN
  TRANS_TAC TR_TENSOR_DIAGONAL_MAP_REACH_TRANS `(0,0):num#num` THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_REACH_SYMM; TR_TENSOR_DIAGONAL_LOOM_GRID_GRID;
    TR_TENSOR_DIAGONAL_DSL_GRID_IN_V]);;

let tr_tensor_diagonal_loom_grid_start = new_definition
 `tr_tensor_diagonal_loom_grid_start (k:num) = (0,k)`;;

let TR_TENSOR_DIAGONAL_DSL_GRID_CELL_GLUE = prove
 (`!(u:real^2) r d l X.
     u + r + d + l = vec 0 /\ tr_tensor_diagonal_map_list_sum X = r
     ==> tr_tensor_diagonal_map_list_sum (CONS u (APPEND X [d])) + l = vec 0 /\
         tr_tensor_diagonal_map_area [u; r; d; l] + tr_tensor_diagonal_map_area X =
         tr_tensor_diagonal_map_area (CONS u (APPEND X [d]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES; TR_TENSOR_DIAGONAL_MAP_LIST_SUM_APPEND; TR_TENSOR_DIAGONAL_MAP_AREA_CONS;
                  TR_TENSOR_DIAGONAL_MAP_AREA_APPEND; TR_TENSOR_DIAGONAL_MAP_AREA_NIL; VECTOR_ADD_RID] THEN
  SUBGOAL_THEN `l = --(u + r + d):real^2` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `u + r + d + l = vec 0:real^2` THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_map_wedge; VECTOR_ADD_COMPONENT; VECTOR_NEG_COMPONENT; VEC_COMPONENT] THEN
  REAL_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_DSL_GRID_ROW_SWEEP = prove
 (`!m (u:num->real^2) r d l.
     (!j. j <= m ==> u j + r j + d j + l j = vec 0) /\
     (!j. j < m ==> l (j + 1) = --(r j)) /\
     r m = vec 0
     ==> tr_tensor_diagonal_map_list_sum (APPEND (list_of_seq u (m + 1))
                                 (REVERSE (list_of_seq d (m + 1)))) + l 0 = vec 0 /\
         sum (0..m) (\j. tr_tensor_diagonal_map_area [u j; r j; d j; l j]) =
         tr_tensor_diagonal_map_area (APPEND (list_of_seq u (m + 1)) (REVERSE (list_of_seq d (m + 1))))`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[ARITH_RULE `0 + 1 = SUC 0`; LIST_OF_SEQ; REVERSE; APPEND;
                SUM_SING_NUMSEG] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_GRID_CELL_GLUE; TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES;
      TR_TENSOR_DIAGONAL_MAP_AREA_NIL; APPEND];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cl") (CONJUNCTS_THEN2 (LABEL_TAC "adj")
    (LABEL_TAC "rt"))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(u:num->real^2) o SUC`; `(r:num->real^2) o SUC`;
                                `(d:num->real^2) o SUC`; `(l:num->real^2) o SUC`]) THEN
  REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `X = APPEND (list_of_seq ((u:num->real^2) o SUC) (m + 1))
                         (REVERSE (list_of_seq ((d:num->real^2) o SUC) (m + 1)))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih")) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map_list_sum (X:(real^2)list) = r 0` ASSUME_TAC THENL
   [USE_THEN "adj" (MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[ARITH_RULE `0 < SUC m`; ARITH_RULE `0 + 1 = SUC 0`] THEN
    UNDISCH_TAC `tr_tensor_diagonal_map_list_sum (X:(real^2)list) + (l:num->real^2) (SUC 0) = vec 0` THEN
    VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ARITH_RULE `SUC m + 1 = SUC (m + 1)`; LIST_OF_SEQ; REVERSE; APPEND;
    APPEND_ASSOC] THEN
  MP_TAC(ISPECL [`(u:num->real^2) 0`; `(r:num->real^2) 0`; `(d:num->real^2) 0`;
                 `(l:num->real^2) 0`; `X:(real^2)list`] TR_TENSOR_DIAGONAL_DSL_GRID_CELL_GLUE) THEN
  ASM_SIMP_TAC[LE_0] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  SIMP_TAC[SUM_CLAUSES_LEFT; LE_0; ADD1; ARITH_RULE `0 + 1 = 1`; REAL_EQ_ADD_LCANCEL] THEN
  REWRITE_TAC[REWRITE_RULE[ADD_CLAUSES] (ISPECL
    [`1`; `\j. tr_tensor_diagonal_map_area [(u:num->real^2) j; r j; d j; l j]`; `0`; `m:num`]
    SUM_OFFSET)] THEN
  REWRITE_TAC[GSYM ADD1] THEN USE_THEN "ih" (fun th -> REWRITE_TAC[th]));;

let TR_TENSOR_DIAGONAL_DSL_GRID_ZERO_LIST = prove
 (`!l:(real^2)list. (!x. MEM x l ==> x = vec 0)
                    ==> tr_tensor_diagonal_map_area l = &0 /\ tr_tensor_diagonal_map_list_sum l = vec 0`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[MEM; TR_TENSOR_DIAGONAL_MAP_AREA_NIL; TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES; TR_TENSOR_DIAGONAL_MAP_AREA_CONS] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_ZERO_WEDGE; VECTOR_ADD_LID]);;

let TR_TENSOR_DIAGONAL_DSL_GRID_LIST_OF_SEQ_ADD = prove
 (`!(f:num->A) p t. list_of_seq f (p + t) =
                    APPEND (list_of_seq f p) (list_of_seq (\j. f (p + j)) t)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; list_of_seq; APPEND_NIL; GSYM APPEND_ASSOC]);;

let TR_TENSOR_DIAGONAL_DSL_GRID_TELESCOPE = prove
 (`!n (f:num->real) g. (!i. i < n ==> f (i + 1) = g i)
                       ==> sum (0..n) (\i. f i - g i) = f 0 - g n`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SUM_CLAUSES_NUMSEG] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`f:num->real`; `g:num->real`]) THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_DSL_GRID_VSUM_PORT = prove
 (`!(f:num->real^N). vsum tr_tensor_diagonal_port f = f 0 + f 1 + f 2 + f 3`,
  GEN_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_port = {0,1,2,3}` SUBST1_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_port; EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ; VECTOR_ADD_RID]);;

let TR_TENSOR_DIAGONAL_DSL_GRID_SUM_V = prove
 (`!n m (f:num#num->real).
     sum (tr_tensor_diagonal_loom_grid_v n m) f = sum (0..n) (\i. sum (0..m) (\j. f (i,j)))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_loom_grid_v n m = {i,j | i IN 0..n /\ j IN 0..m}` SUBST1_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_loom_grid_v; IN_NUMSEG; LE_0; EXTENSION; FORALL_PAIR_THM;
                IN_ELIM_PAIR_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[SUM_SUM_PRODUCT; FINITE_NUMSEG] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

let TR_TENSOR_DIAGONAL_LOOM_GRID_DISK = prove
 (`!n m b.
     b <= m + 1
     ==> tr_tensor_diagonal_map_disk (tr_tensor_diagonal_loom_grid_v n m) (tr_tensor_diagonal_loom_grid_grid n m)
           (list_of_seq (\k. (tr_tensor_diagonal_loom_grid_start k,0)) b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_map_disk; tr_tensor_diagonal_map_flow] THEN
  X_GEN_TAC `u:(num#num)#num->real^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "vtx") (LABEL_TAC "edge")) THEN
  SUBGOAL_THEN `!i j p. MEM ((i,j),p) (list_of_seq (\k. (tr_tensor_diagonal_loom_grid_start k,0)) b) <=>
                        i = 0 /\ j < b /\ p = 0` (LABEL_TAC "mem") THENL
   [REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_MEM_LIST_OF_SEQ; tr_tensor_diagonal_loom_grid_start; PAIR_EQ] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!d. d IN tr_tensor_diagonal_dart (tr_tensor_diagonal_loom_grid_v n m) /\
                    ~MEM d (list_of_seq (\k. (tr_tensor_diagonal_loom_grid_start k,0)) b) /\
                    tr_tensor_diagonal_loom_grid_grid n m d = d ==> (u:(num#num)#num->real^2) d = vec 0` (LABEL_TAC "stub") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_FLOW_ZERO THEN
    MAP_EVERY EXISTS_TAC [`tr_tensor_diagonal_loom_grid_v n m`; `tr_tensor_diagonal_loom_grid_grid n m`;
                          `list_of_seq (\k. (tr_tensor_diagonal_loom_grid_start k,0)) b`] THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_map_flow]; ALL_TAC] THEN
  ABBREV_TAC `A = \i p. tr_tensor_diagonal_map_area (list_of_seq (\j. (u:(num#num)#num->real^2) ((i,j),p)) (m + 1))` THEN
  SUBGOAL_THEN `!i. i <= n ==> sum (0..m) (\j. tr_tensor_diagonal_map_vertex_area (u:(num#num)#num->real^2) (i,j)) = (A:num->num->real) i 0 - A i 2` (LABEL_TAC "row") THENL
 [REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `\j. (u:(num#num)#num->real^2) ((i,j),0)`; `\j. (u:(num#num)#num->real^2) ((i,j),1)`;
                 `\j. (u:(num#num)#num->real^2) ((i,j),2)`; `\j. (u:(num#num)#num->real^2) ((i,j),3)`] TR_TENSOR_DIAGONAL_DSL_GRID_ROW_SWEEP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
 [REPEAT CONJ_TAC THENL
 [X_GEN_TAC `j:num` THEN DISCH_TAC THEN USE_THEN "vtx" (MP_TAC o SPEC `(i,j):num#num`) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_GRID_IN_V; TR_TENSOR_DIAGONAL_DSL_GRID_VSUM_PORT] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
 X_GEN_TAC `j:num` THEN DISCH_TAC THEN USE_THEN "edge" (MP_TAC o SPEC `((i,j),1):(num#num)#num`) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; TR_TENSOR_DIAGONAL_DSL_GRID_IN_V;
              tr_tensor_diagonal_loom_grid_grid; TR_TENSOR_DIAGONAL_DSL_GRID_TURN] THEN
  USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN ASM_SMT_TAC[];
 USE_THEN "stub" MATCH_MP_TAC THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; TR_TENSOR_DIAGONAL_DSL_GRID_IN_V;
              tr_tensor_diagonal_loom_grid_grid; TR_TENSOR_DIAGONAL_DSL_GRID_TURN] THEN
  USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[ARITH_EQ] THEN ASM_ARITH_TAC];
 ALL_TAC] THEN
  SUBGOAL_THEN `(u:(num#num)#num->real^2) ((i,0),3) = vec 0` SUBST1_TAC THENL
   [USE_THEN "stub" MATCH_MP_TAC THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; TR_TENSOR_DIAGONAL_DSL_GRID_IN_V;
                tr_tensor_diagonal_loom_grid_grid; TR_TENSOR_DIAGONAL_DSL_GRID_TURN] THEN
    USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[ARITH_EQ] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[VECTOR_ADD_RID; TR_TENSOR_DIAGONAL_MAP_LIST_SUM_APPEND] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MAP_AREA_APPEND_CLOSED) MP_TAC) THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_AREA_REVERSE; tr_tensor_diagonal_map_vertex_area] THEN
  EXPAND_TAC "A" THEN ASM_SMT_TAC[];
 ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < n ==> (A:num->num->real) (i + 1) 0 = A i 2` (LABEL_TAC "step") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "A" THEN
    SUBGOAL_THEN `list_of_seq (\j. (u:(num#num)#num->real^2) ((i + 1,j),0)) (m + 1) =
                  MAP (\x. --x) (list_of_seq (\j. u ((i,j),2)) (m + 1))` SUBST1_TAC THENL
     [REWRITE_TAC[MAP_LIST_OF_SEQ; o_DEF] THEN
      MATCH_MP_TAC LIST_OF_SEQ_EQ_ON THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "edge" (MP_TAC o SPEC `((i,j),2):(num#num)#num`) THEN
      REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; TR_TENSOR_DIAGONAL_DSL_GRID_IN_V;
                  tr_tensor_diagonal_loom_grid_grid; TR_TENSOR_DIAGONAL_DSL_GRID_TURN] THEN
      USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN ASM_SMT_TAC[];
      REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_AREA_MAP_NEG]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(A:num->num->real) n 2 = &0` (LABEL_TAC "last") THENL
   [EXPAND_TAC "A" THEN
    MP_TAC(ISPEC `list_of_seq (\j. (u:(num#num)#num->real^2) ((n,j),2)) (m + 1)`
                 TR_TENSOR_DIAGONAL_DSL_GRID_ZERO_LIST) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_MEM_LIST_OF_SEQ] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "stub" MATCH_MP_TAC THEN
      REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; TR_TENSOR_DIAGONAL_DSL_GRID_IN_V;
                  tr_tensor_diagonal_loom_grid_grid; TR_TENSOR_DIAGONAL_DSL_GRID_TURN] THEN
      USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[ARITH_EQ] THEN ASM_ARITH_TAC;
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(A:num->num->real) 0 0 =
     tr_tensor_diagonal_map_area (MAP (u:(num#num)#num->real^2)
       (list_of_seq (\k. (tr_tensor_diagonal_loom_grid_start k,0)) b))` (LABEL_TAC "top") THENL
   [EXPAND_TAC "A" THEN REWRITE_TAC[MAP_LIST_OF_SEQ; o_DEF; tr_tensor_diagonal_loom_grid_start] THEN
    SUBGOAL_THEN `m + 1 = b + ((m + 1) - b)` SUBST1_TAC THENL
     [UNDISCH_TAC `b <= m + 1` THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_GRID_LIST_OF_SEQ_ADD; TR_TENSOR_DIAGONAL_MAP_AREA_APPEND] THEN
    MP_TAC(ISPEC `list_of_seq (\j. (u:(num#num)#num->real^2) ((0,b + j),0)) ((m + 1) - b)`
                 TR_TENSOR_DIAGONAL_DSL_GRID_ZERO_LIST) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_MEM_LIST_OF_SEQ] THEN X_GEN_TAC `x:real^2` THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      USE_THEN "stub" MATCH_MP_TAC THEN
      REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; TR_TENSOR_DIAGONAL_DSL_GRID_IN_V;
                  tr_tensor_diagonal_loom_grid_grid; TR_TENSOR_DIAGONAL_DSL_GRID_TURN] THEN
      ASM_SMT_TAC[];
      SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_WEDGE_ZERO; REAL_ADD_RID]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_map_total_area; TR_TENSOR_DIAGONAL_DSL_GRID_SUM_V] THEN
  MP_TAC(ISPECL [`n:num`; `\i. (A:num->num->real) i 0`; `\i. (A:num->num->real) i 2`]
                TR_TENSOR_DIAGONAL_DSL_GRID_TELESCOPE) THEN
  ASM_SMT_TAC[]);;

let tr_tensor_diagonal_loom_grid_terminal = new_definition
 `tr_tensor_diagonal_loom_grid_terminal b (v:num#num) =
    if FST v = 0 /\ SND v < b then SOME (SND v) else NONE`;;

let TR_TENSOR_DIAGONAL_LOOM_GRID_TERMINAL_IFF = prove
 (`!n m b v k.
     b <= m + 1 /\ v IN tr_tensor_diagonal_loom_grid_v n m /\ k < b
     ==> (tr_tensor_diagonal_loom_grid_terminal b v = SOME k <=> v = tr_tensor_diagonal_loom_grid_start k)`,
  ASM_SMT_TAC[tr_tensor_diagonal_loom_grid_terminal; tr_tensor_diagonal_loom_grid_start]);;

let TR_TENSOR_DIAGONAL_LOOM_GRID_PANEL = prove
 (`!n m b.
     b <= m + 1
     ==> tr_tensor_diagonal_map_panel b (tr_tensor_diagonal_loom_grid_v n m) (tr_tensor_diagonal_loom_grid_grid n m)
                      (tr_tensor_diagonal_loom_grid_terminal b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_map_panel; TR_TENSOR_DIAGONAL_LOOM_GRID_GRID; TR_TENSOR_DIAGONAL_LOOM_GRID_CONNECTED] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_loom_grid_terminal];
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `(0,k):num#num` THEN
      ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_GRID_IN_V; tr_tensor_diagonal_loom_grid_terminal] THEN
      ASM_ARITH_TAC;
      ASM_MESON_TAC[TR_TENSOR_DIAGONAL_LOOM_GRID_TERMINAL_IFF]];
    REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_loom_grid_terminal;
      tr_tensor_diagonal_loom_grid_grid;
                TR_TENSOR_DIAGONAL_DSL_GRID_TURN] THEN
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `r:num->num#num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `list_of_seq (\i. ((r:num->num#num) i,0)) b =
                  list_of_seq (\k. (tr_tensor_diagonal_loom_grid_start k,0)) b` SUBST1_TAC THENL
     [ASM_SMT_TAC[LIST_OF_SEQ_EQ_ON; TR_TENSOR_DIAGONAL_LOOM_GRID_TERMINAL_IFF];
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_LOOM_GRID_DISK THEN ASM_REWRITE_TAC[]]]);;

let TR_TENSOR_DIAGONAL_DSL_GRID_RANK = prove
 (`!s:num->bool.
     FINITE s
     ==> (!x. x IN s ==> CARD {y | y IN s /\ y < x} < CARD s) /\
         (!x y. x IN s /\ y IN s /\
                CARD {z | z IN s /\ z < x} = CARD {z | z IN s /\ z < y}
                ==> x = y)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x y. x IN s /\ x < y
                      ==> CARD {z | z IN s /\ z < x} < CARD {z | z IN s /\ z < y}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CARD_PSUBSET THEN CONJ_TAC THENL
     [ASM_SMT_TAC[PSUBSET];
      ASM_SMT_TAC[FINITE_SUBSET]];
    ALL_TAC] THEN
  ASM_SMT_TAC[CARD_PSUBSET; PSUBSET]);;

let TR_TENSOR_DIAGONAL_DSL_GRID_V_CROSS = prove
 (`!n m. tr_tensor_diagonal_loom_grid_v n m = {i | i < n + 1} CROSS {j | j < m + 1}`,
  REWRITE_TAC[tr_tensor_diagonal_loom_grid_v; EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_PAIR_THM;
              IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_DSL_GRID_V_CARD = prove
 (`!n m. FINITE (tr_tensor_diagonal_loom_grid_v n m) /\
         CARD (tr_tensor_diagonal_loom_grid_v n m) = (n + 1) * (m + 1)`,
  SIMP_TAC[TR_TENSOR_DIAGONAL_DSL_GRID_V_CROSS; FINITE_CROSS; FINITE_NUMSEG_LT; CARD_CROSS;
    CARD_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_DSL_GRID_PROP = prove
 (`!n (h:num->A). (!i. i < n ==> h (i + 1) = h i) ==> !i. i <= n ==> h i = h 0`,
  GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_DSL_GRID_MATCH_IFF = prove
 (`!n m (f:S->num) (g:S->num) (u:num#num->S).
     tr_tensor_diagonal_map_match (tr_tensor_diagonal_loom_grid_v n m) (tr_tensor_diagonal_loom_grid_grid n m)
       (\d. if SND d = 0 \/ SND d = 2 then (f (u (FST d)),f (u (FST d)))
            else (g (u (FST d)),g (u (FST d)))) <=>
     (!i j. i < n /\ j <= m ==> f (u (i + 1,j)) = f (u (i,j))) /\
     (!i j. i <= n /\ j < m ==> g (u (i,j + 1)) = g (u (i,j)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_map_match; TR_TENSOR_DIAGONAL_MAP_IN_DART; FORALL_PAIR_THM;
    TR_TENSOR_DIAGONAL_DSL_GRID_IN_V; tr_tensor_diagonal_loom_grid_grid; tr_tensor_diagonal_swap]
      THEN
  EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
    STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`; `2`]) THEN
      SUBGOAL_THEN `~(i:num = n)` (fun th -> REWRITE_TAC[th; TR_TENSOR_DIAGONAL_DSL_GRID_TURN]) THENL
       [ASM_ARITH_TAC; ALL_TAC];
      FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`; `1`]) THEN
      SUBGOAL_THEN `~(j:num = m)` (fun th -> REWRITE_TAC[th; TR_TENSOR_DIAGONAL_DSL_GRID_TURN]) THENL
       [ASM_ARITH_TAC; ALL_TAC]] THEN
    REWRITE_TAC[ARITH_EQ; PAIR_EQ] THEN
    (ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]);
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hf") (LABEL_TAC "hg")) THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `p:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `p = 0 \/ p = 1 \/ p = 2 \/ p = 3` MP_TAC THENL
     [ASM_ARITH_TAC; DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC)] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_GRID_TURN]]);;

let TR_TENSOR_DIAGONAL_DSL_GRID_MESSAGES = prove
 (`!(r:A->(S)tr_tensor_diagonal_local_rule) u.
     tr_tensor_diagonal_local_rule_messages r u =
     \d. tr_tensor_diagonal_local_rule_msg (r (FST d)) (u (FST d)) (SND d)`,
  REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_local_rule_messages]);;

let TR_TENSOR_DIAGONAL_DSL_GRID_STATES = prove
 (`!(P:bool#num->bool) (ws:num->bool).
     FINITE ws
     ==> FINITE {q | P q /\ SND q IN ws} /\
         CARD {q | P q /\ SND q IN ws} <= 2 * CARD ws`,
  ASM_SMT_TAC[FINITE_CROSS; FINITE_BOOL; FINITE_SUBSET; CARD_SUBSET; CARD_CROSS; CARD_BOOL; LE_REFL;
    IN_CROSS]);;

let TR_TENSOR_DIAGONAL_DSL_GRID_LOOM_SLAB = prove
 (`!(X:A->bool) b lab wt n m (L:(A,num)tr_tensor_diagonal_realization_loom) wb.
     tr_tensor_diagonal_realization_loom X b lab wt n m L /\
     CARD (tr_tensor_diagonal_realization_loom_word L) <= 2 EXP wb
     ==> ?sl:(num#num,bool#num)tr_tensor_diagonal_slab.
           tr_tensor_diagonal_slab b sl /\
           tr_tensor_diagonal_slab_small sl ((n + 1) * (m + 1)) (wb + 1) /\
           !x. tr_tensor_diagonal_slab_value sl x =
               isum X (\a. if !j. j < b ==> (lab a j <=> x j) then wt a else &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_realization_loom] THEN
  ABBREV_TAC `ws = tr_tensor_diagonal_realization_loom_word (L:(A,num)tr_tensor_diagonal_realization_loom)` THEN
  ABBREV_TAC `ok = tr_tensor_diagonal_realization_loom_ok (L:(A,num)tr_tensor_diagonal_realization_loom)` THEN
  ABBREV_TAC `bt = tr_tensor_diagonal_realization_loom_bit (L:(A,num)tr_tensor_diagonal_realization_loom)` THEN
  ABBREV_TAC `sc = tr_tensor_diagonal_realization_loom_score (L:(A,num)tr_tensor_diagonal_realization_loom)` THEN
  ABBREV_TAC `rw = tr_tensor_diagonal_realization_loom_row (L:(A,num)tr_tensor_diagonal_realization_loom)` THEN
  ABBREV_TAC `cl = tr_tensor_diagonal_realization_loom_col (L:(A,num)tr_tensor_diagonal_realization_loom)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
    (zip ["bm";"fin";"scb";"ext";"inj";"valid";"onto";"score";"bit"] (CONJUNCTS th)))
    (LABEL_TAC "card")) THEN
  ABBREV_TAC `rk = \x:num. CARD {y | y IN ws /\ y < x}` THEN
  SUBGOAL_THEN `(!x. x IN ws ==> (rk:num->num) x < CARD (ws:num->bool)) /\
                (!x y. x IN ws /\ y IN ws /\ rk x = rk y ==> x = y)`
  (CONJUNCTS_THEN2 (LABEL_TAC "rklt") (LABEL_TAC "rkinj")) THENL
   [EXPAND_TAC "rk" THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_GRID_RANK]; ALL_TAC] THEN
  EXISTS_TAC
   `tr_tensor_diagonal_mk_slab (tr_tensor_diagonal_loom_grid_v n m) (tr_tensor_diagonal_loom_grid_grid n m) (tr_tensor_diagonal_loom_grid_terminal b)
      (\v. tr_tensor_diagonal_mk_local_rule
             {q:bool#num | ok (FST v) (SND v) (FST q) (SND q) /\ SND q IN ws}
             (\q p. if p = 0 \/ p = 2 then ((rk:num->num) (SND q), rk (SND q))
                    else ((if FST q then 1 else 0), (if FST q then 1 else 0)))
             (\q. if v = (0,0) then (sc:num->int) (SND q) else &1))
      (\v (q:bool#num). (bt:num->bool) (SND q))` THEN
  REWRITE_TAC[tr_tensor_diagonal_slab; tr_tensor_diagonal_slab_small; tr_tensor_diagonal_slab_value; tr_tensor_diagonal_slab_V; tr_tensor_diagonal_slab_G; tr_tensor_diagonal_slab_terminal;
              tr_tensor_diagonal_slab_rule; tr_tensor_diagonal_slab_bit; tr_tensor_diagonal_local_rule; tr_tensor_diagonal_local_rule_small; tr_tensor_diagonal_local_rule_state;
              tr_tensor_diagonal_local_rule_msg; tr_tensor_diagonal_local_rule_wt; tr_tensor_diagonal_local_rule_states; TR_TENSOR_DIAGONAL_DSL_GRID_MESSAGES] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_GRID_V_CARD];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_LOOM_GRID_PANEL THEN USE_THEN "bm" ACCEPT_TAC;
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSL_GRID_STATES];
    REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_GRID_V_CARD; LE_REFL];
    X_GEN_TAC `v:num#num` THEN DISCH_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`\q:bool#num. (ok:num->num->bool->num->bool) (FST v) (SND v) (FST q) (SND q)`;
                           `ws:num->bool`] TR_TENSOR_DIAGONAL_DSL_GRID_STATES)) THEN
  ASM_SMT_TAC[EXP_ADD];
    X_GEN_TAC `x:num->bool` THEN
  ABBREV_TAC `RUN = \a:A. RESTRICTION (tr_tensor_diagonal_loom_grid_v n m)
                     (\v:num#num. ((rw:A->num->bool) a (FST v), (cl:A->num->num) a (SND v)))` THEN
  SUBGOAL_THEN `!a i j. i < n + 1 /\ j < m + 1
                        ==> (RUN:A->num#num->bool#num) a (i,j) = (rw a i, cl a j)`
  (LABEL_TAC "runat") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "RUN" THEN
    ASM_REWRITE_TAC[RESTRICTION; TR_TENSOR_DIAGONAL_DSL_GRID_IN_V]; ALL_TAC] THEN
  MP_TAC(GEN `u:num#num->bool#num` (BETA_RULE(ISPECL
    [`n:num`; `m:num`; `\q:bool#num. (rk:num->num) (SND q)`;
     `\q:bool#num. if FST q then 1 else 0`; `u:num#num->bool#num`]
    TR_TENSOR_DIAGONAL_DSL_GRID_MATCH_IFF))) THEN
  DISCH_THEN(LABEL_TAC "mi") THEN
    SUBGOAL_THEN `!a. a IN X ==> (RUN:A->num#num->bool#num) a IN
                  cartesian_product (tr_tensor_diagonal_loom_grid_v n m)
                    (\v. {q | (ok:num->num->bool->num->bool) (FST v) (SND v) (FST q) (SND q) /\
                              SND q IN ws})`
  (LABEL_TAC "runin") THENL
   [ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; IN; RESTRICTION_IN_EXTENSIONAL;
     TR_TENSOR_DIAGONAL_DSL_GRID_IN_V];
    ALL_TAC] THEN
    SUBGOAL_THEN `!a. a IN X ==> tr_tensor_diagonal_map_match (tr_tensor_diagonal_loom_grid_v n m)
       (tr_tensor_diagonal_loom_grid_grid n m)
       (\d. if SND d = 0 \/ SND d = 2
            then (rk:num->num) (SND ((RUN:A->num#num->bool#num) a (FST d))),
                 rk (SND (RUN a (FST d)))
            else (if FST (RUN a (FST d)) then 1 else 0),
                 (if FST (RUN a (FST d)) then 1 else 0))`
  (LABEL_TAC "runmatch") THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN USE_THEN "mi" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
    SUBGOAL_THEN
   `!u. u IN cartesian_product (tr_tensor_diagonal_loom_grid_v n m)
          (\v. {q | (ok:num->num->bool->num->bool) (FST v) (SND v) (FST q) (SND q) /\
                    SND q IN ws}) /\
        tr_tensor_diagonal_map_match (tr_tensor_diagonal_loom_grid_v n m)
          (tr_tensor_diagonal_loom_grid_grid n m)
          (\d. if SND d = 0 \/ SND d = 2
               then (rk:num->num) (SND (u (FST d))), rk (SND (u (FST d)))
               else (if FST (u (FST d)) then 1 else 0), (if FST (u (FST d)) then 1 else 0))
        ==> ?a. a IN X /\ u = (RUN:A->num#num->bool#num) a`
  (LABEL_TAC "onto2") THENL
   [X_GEN_TAC `u:num#num->bool#num` THEN
    USE_THEN "mi" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; FORALL_PAIR_THM; TR_TENSOR_DIAGONAL_DSL_GRID_IN_V;
                IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "uext") (LABEL_TAC "ust"))
               (CONJUNCTS_THEN2 (LABEL_TAC "uf") (LABEL_TAC "ug"))) THEN
    SUBGOAL_THEN `!i j. i <= n /\ j <= m
                        ==> SND ((u:num#num->bool#num) (i,j)) = SND (u (0,j))`
    (LABEL_TAC "col") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`n:num`; `\i. SND ((u:num#num->bool#num) (i,j))`]
             TR_TENSOR_DIAGONAL_DSL_GRID_PROP) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i j. i <= n /\ j <= m
                        ==> FST ((u:num#num->bool#num) (i,j)) = FST (u (i,0))`
    (LABEL_TAC "row") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`m:num`; `\j. FST ((u:num#num->bool#num) (i,j))`]
             TR_TENSOR_DIAGONAL_DSL_GRID_PROP) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    USE_THEN "onto" (MP_TAC o SPECL
      [`RESTRICTION {i | i < n + 1} (\i. FST ((u:num#num->bool#num) (i,0)))`;
       `RESTRICTION {j | j < m + 1} (\j. SND ((u:num#num->bool#num) (0,j)))`]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION; IN_ELIM_THM] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[];
        REPEAT GEN_TAC THEN ASM_SMT_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "RUN" THEN
    USE_THEN "uext" (fun th -> REWRITE_TAC[th; RESTRICTION_UNIQUE_ALT; FORALL_PAIR_THM;
      TR_TENSOR_DIAGONAL_DSL_GRID_IN_V]) THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
    SUBGOAL_THEN `!a a'. a IN X /\ a' IN X /\ (RUN:A->num#num->bool#num) a = RUN a' ==> a = a'`
  (LABEL_TAC "runinj") THENL
   [INTRO_TAC "!a a'; a1 a2 eq" THEN USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IN] EXTENSIONAL_EQ) THEN EXISTS_TAC `{i:num | i < n + 1}` THEN
    HYP SIMP_TAC "ext a1 a2" [IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN
    DISCH_THEN(LABEL_TAC "i") THEN REMOVE_THEN "eq" (MP_TAC o C AP_THM `(i,0):num#num`) THEN
    HYP SIMP_TAC "runat i" [ARITH_RULE `0 < m + 1`; PAIR_EQ];
    ALL_TAC] THEN
    SUBGOAL_THEN
   `!a. a IN X
        ==> ((!v i. v IN tr_tensor_diagonal_loom_grid_v n m /\
                    tr_tensor_diagonal_loom_grid_terminal b v = SOME i
                    ==> ((bt:num->bool) (SND ((RUN:A->num#num->bool#num) a v)) <=> x i)) <=>
             (!j. j < b ==> ((lab:A->num->bool) a j <=> x j)))`
  (LABEL_TAC "term") THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    REWRITE_TAC[FORALL_PAIR_THM; TR_TENSOR_DIAGONAL_DSL_GRID_IN_V;
                tr_tensor_diagonal_loom_grid_terminal] THEN
    EQ_TAC THENL
     [DISCH_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `j:num`; `j:num`]) THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
    SUBGOAL_THEN
   `!a. a IN X
        ==> iproduct (tr_tensor_diagonal_loom_grid_v n m)
              (\v. if v = (0,0) then (sc:num->int) (SND ((RUN:A->num#num->bool#num) a v))
                   else &1) = (wt:A->int) a`
  (LABEL_TAC "weight") THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN TRANS_TAC EQ_TRANS `iproduct (tr_tensor_diagonal_loom_grid_v
      n m) (\v. if v = (0,0) then (sc:num->int) ((cl:A->num->num) a 0) else &1)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[IPRODUCT_EQ];
      REWRITE_TAC[IPRODUCT_DELTA; TR_TENSOR_DIAGONAL_DSL_GRID_IN_V; ARITH_RULE `0 < k + 1`] THEN
      USE_THEN "score" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ARITH_RULE `0 < m + 1`]];
    ALL_TAC] THEN
    W(fun (_,w) ->
    MP_TAC (ISPECL [rand (lhs w); `IMAGE (RUN:A->num#num->bool#num) X`; lhand (lhs w)]
                   ISUM_SUPERSET)) THEN
  ASM_SMT_TAC[IN_IMAGE; ISUM_IMAGE; ISUM_EQ; o_THM]]);;

let TR_TENSOR_DIAGONAL_CODEC_FAST_SLAB = prove
 (`!(c:diagonal_codec) w k b lab wt.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec_fast c w k /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_word {j:num | j < b}) w (tr_tensor_diagonal_codec_dom c)
                   (tr_tensor_diagonal_codec_src c) k lab /\
     tr_tensor_diagonal_digits w (tr_tensor_diagonal_codec_dom c) (tr_tensor_diagonal_codec_src c) k wt /\
     (!a. a IN tr_tensor_diagonal_codec_dom c ==> abs (wt a) <= &1)
     ==> ?sl:(num,num)tr_tensor_diagonal_slab.
           tr_tensor_diagonal_slab b sl /\
           tr_tensor_diagonal_slab_small sl ((b + k + 6) EXP 4) (w + 10) /\
           !x. tr_tensor_diagonal_slab_value sl x =
               isum (tr_tensor_diagonal_codec_dom c)
                    (\a. if !j. j < b ==> (lab a j <=> x j) then wt a else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:diagonal_codec`; `w:num`; `k:num`; `b:num`;
                 `(2 + b + 1) * (k + 1)`; `lab:A->num->bool`; `wt:A->int`]
                TR_TENSOR_DIAGONAL_CODEC_FAST_LOOM) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL [CONJ_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:(A,num)tr_tensor_diagonal_realization_loom`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_codec_dom (c:diagonal_codec)`; `b:num`;
                 `lab:A->num->bool`; `wt:A->int`;
                 `2 + tr_tensor_diagonal_codec_len (c:diagonal_codec) + (2 + b + 1) * (k + 1)`;
                 `(2 + b + 1) * (k + 1)`; `L:(A,num)tr_tensor_diagonal_realization_loom`;
                 `MAX 4 w + 5`] TR_TENSOR_DIAGONAL_DSL_GRID_LOOM_SLAB) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sl0:(num#num,bool#num)tr_tensor_diagonal_slab`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`b:num`; `sl0:(num#num,bool#num)tr_tensor_diagonal_slab`]
                TR_TENSOR_DIAGONAL_SLAB_TRANSPORT) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `sl:(num,num)tr_tensor_diagonal_slab` THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] TR_TENSOR_DIAGONAL_SLAB_SMALL_MONO)) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `(b + k + 6) EXP 4 = (b + k + 6) EXP 2 * (b + k + 6) EXP 2` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    ASM_SMT_TAC[LE_MULT2; tr_tensor_diagonal_codec_fast];
    ARITH_TAC]);;
