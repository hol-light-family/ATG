(* ------------------------------------------------------------------------- *)
(* Cable assemblies: induction along hypercube neighbours, the numbering of  *)
(* cable terminals, and the map obtained by gluing one panel per processor   *)
(* along the cables of the host architecture, with its flips, connectivity   *)
(* and genus bound (limited by one linear test per cable).                   *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_disk.ml and            *)
(* Tensor/tr_tensor_diagonal_soup.ml):                                       *)
(* - pids are the members of tr_tensor_diagonal_scale_pid s; the indices i   *)
(*   and j are numbers below L = tr_tensor_diagonal_scale_L s and            *)
(*   n = tr_tensor_diagonal_scale_n s; neighbour induction                   *)
(*   (TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_INDUCT) assumes the step only for    *)
(*   pids and directions below L.                                            *)
(* - tr_tensor_diagonal_scale_cable_term s a i j is the number a + i n + j;  *)
(*   TR_TENSOR_DIAGONAL_SCALE_CABLE_TERM_LT gives its bounds. The reversal   *)
(*   of j is n - 1 - j.                                                      *)
(* - The family of panels is given by V, G, terminal on the pids with the    *)
(*   hypothesis tr_tensor_diagonal_scale_cable_panels s a V G terminal;      *)
(*   tr_tensor_diagonal_scale_cable_stub and                                 *)
(*   tr_tensor_diagonal_scale_join_cables are defined without it             *)
(*   (tr_tensor_diagonal_map_panel_root is a choice). The stub set of every  *)
(*   pid is tr_tensor_diagonal_scale_cable_slots s, the joined vertex set    *)
(*   is tr_tensor_diagonal_sigma (tr_tensor_diagonal_scale_pid s) V.         *)
(* - The scale needs no validity hypothesis here (L and n are positive for   *)
(*   every s).                                                               *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_disk_basic.ml";;
needs "Tensor/tr_tensor_diagonal_soup.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Neighbour induction on the hypercube.                                     *)
(* ------------------------------------------------------------------------- *)

(* Proof tools for neighbour induction.                                      *)

let TR_TENSOR_DIAGONAL_DISK_CABLE_IN_PID = prove
 (`!s p. p IN tr_tensor_diagonal_scale_pid s <=> !i. ~(i < tr_tensor_diagonal_scale_L s) ==> p i = ARB`,
  ASM_SIMP_TAC[tr_tensor_diagonal_scale_pid; IN_ELIM_THM; TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL]);;

let TR_TENSOR_DIAGONAL_DISK_CABLE_DIFF_FINITE = prove
 (`!s (p:num->bool) q. FINITE {i | i < tr_tensor_diagonal_scale_L s /\ ~(q i = p i)}`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  ASM_SMT_TAC[FINITE_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_DISK_CABLE_DIFF_NEIGHBOR = prove
 (`!s (p:num->bool) q i.
     i < tr_tensor_diagonal_scale_L s /\ ~(q i = p i)
     ==> {j | j < tr_tensor_diagonal_scale_L s /\ ~(tr_tensor_diagonal_scale_neighbor s q i j = p j)} =
         {j | j < tr_tensor_diagonal_scale_L s /\ ~(q j = p j)} DELETE i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DELETE; tr_tensor_diagonal_scale_neighbor] THEN
  ASM_SMT_TAC[]);;


let TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_INDUCT = prove
 (`!s (P:(num->bool)->bool) p q.
     p IN tr_tensor_diagonal_scale_pid s /\ q IN tr_tensor_diagonal_scale_pid s /\ P p /\
     (!q i. q IN tr_tensor_diagonal_scale_pid s /\ i < tr_tensor_diagonal_scale_L s /\ P q
            ==> P (tr_tensor_diagonal_scale_neighbor s q i))
     ==> P q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n q. q IN tr_tensor_diagonal_scale_pid s /\
          CARD {i | i < tr_tensor_diagonal_scale_L s /\ ~(q i = (p:num->bool) i)} <= n
          ==> (P:(num->bool)->bool) q`
   (fun th -> ASM_MESON_TAC[th; LE_REFL]) THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `r:num->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `r:num->bool = p` (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[CARD_EQ_0; TR_TENSOR_DIAGONAL_DISK_CABLE_DIFF_FINITE;
      TR_TENSOR_DIAGONAL_DISK_CABLE_IN_PID;
      FUN_EQ_THM];
    X_GEN_TAC `r:num->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `CARD {i | i < tr_tensor_diagonal_scale_L s /\ ~((r:num->bool) i = (p:num->bool) i)} <= n` THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `?i. i < tr_tensor_diagonal_scale_L s /\ ~((r:num->bool) i = (p:num->bool) i)`
      STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(SET_RULE `~({i:num | P i} = {}) ==> ?i. P i`) THEN ASM_SMT_TAC[CARD_CLAUSES];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `tr_tensor_diagonal_scale_neighbor s r i`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_PID; TR_TENSOR_DIAGONAL_DISK_CABLE_DIFF_NEIGHBOR] THEN
      ASM_SIMP_TAC[CARD_DELETE; TR_TENSOR_DIAGONAL_DISK_CABLE_DIFF_FINITE; IN_ELIM_THM] THEN ASM_ARITH_TAC;
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_NEIGHBOR;
        TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_PID]]]);;

let TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_CONST = prove
 (`!s (f:(num->bool)->B) p q.
     p IN tr_tensor_diagonal_scale_pid s /\ q IN tr_tensor_diagonal_scale_pid s /\
     (!p i. p IN tr_tensor_diagonal_scale_pid s /\ i < tr_tensor_diagonal_scale_L s
            ==> f (tr_tensor_diagonal_scale_neighbor s p i) = f p)
     ==> f p = f q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `\q:num->bool. (f:(num->bool)->B) q = f p`;
                 `p:num->bool`; `q:num->bool`] TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_INDUCT) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Cable terminals and the cable wiring.                                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_scale_cable_term = new_definition
 `tr_tensor_diagonal_scale_cable_term s a i j = a + i * tr_tensor_diagonal_scale_n s + j`;;

let TR_TENSOR_DIAGONAL_SCALE_CABLE_TERM_LT = prove
 (`!s a i j.
     i < tr_tensor_diagonal_scale_L s /\ j < tr_tensor_diagonal_scale_n s
     ==> a <= tr_tensor_diagonal_scale_cable_term s a i j /\
         tr_tensor_diagonal_scale_cable_term s a i j < a + tr_tensor_diagonal_scale_L s * tr_tensor_diagonal_scale_n s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_scale_cable_term] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LT_ADD_LCANCEL] THEN MATCH_MP_TAC LTE_TRANS THEN
  EXISTS_TAC `(i + 1) * tr_tensor_diagonal_scale_n s` THEN ASM_SMT_TAC[LE_MULT_RCANCEL]);;

let TR_TENSOR_DIAGONAL_SCALE_CABLE_TERM_INJECTIVE = prove
 (`!s a i j i' j'.
     i < tr_tensor_diagonal_scale_L s /\ j < tr_tensor_diagonal_scale_n s /\
     i' < tr_tensor_diagonal_scale_L s /\ j' < tr_tensor_diagonal_scale_n s /\
     tr_tensor_diagonal_scale_cable_term s a i j = tr_tensor_diagonal_scale_cable_term s a i' j'
     ==> i = i' /\ j = j'`,
  SMT_TAC[tr_tensor_diagonal_scale_cable_term; DIVMOD_UNIQ]);;

let tr_tensor_diagonal_scale_cable_slots = new_definition
 `tr_tensor_diagonal_scale_cable_slots s =
    {(i,j) | i < tr_tensor_diagonal_scale_L s /\ j < tr_tensor_diagonal_scale_n s}`;;

let tr_tensor_diagonal_scale_cable_flip = new_definition
 `tr_tensor_diagonal_scale_cable_flip s (x:(num->bool)#num#num) =
    (tr_tensor_diagonal_scale_neighbor s (FST x) (FST (SND x)), FST (SND x),
     tr_tensor_diagonal_scale_n s - 1 - SND (SND x))`;;

let TR_TENSOR_DIAGONAL_SCALE_CABLE_FLIP_INVOLUTIVE = prove
 (`!s x.
     x IN tr_tensor_diagonal_sigma (tr_tensor_diagonal_scale_pid s) (\p. tr_tensor_diagonal_scale_cable_slots s)
     ==> tr_tensor_diagonal_scale_cable_flip s x IN
           tr_tensor_diagonal_sigma (tr_tensor_diagonal_scale_pid s) (\p. tr_tensor_diagonal_scale_cable_slots s) /\
         tr_tensor_diagonal_scale_cable_flip s (tr_tensor_diagonal_scale_cable_flip s x) = x`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:num->bool`; `i:num`; `j:num`] THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_IN_SIGMA; tr_tensor_diagonal_scale_cable_slots;
              tr_tensor_diagonal_scale_cable_flip; IN_ELIM_THM; PAIR_EQ] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_PID; TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_NEIGHBOR]);;

(* ------------------------------------------------------------------------- *)
(* Panels along the cables.                                                  *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_scale_cable_panels = new_definition
 `tr_tensor_diagonal_scale_cable_panels s a (V:(num->bool)->A->bool) (G:(num->bool)->A#num->A#num)
                     (terminal:(num->bool)->A->num option) <=>
    !p. p IN tr_tensor_diagonal_scale_pid s
        ==> tr_tensor_diagonal_map_panel (a + tr_tensor_diagonal_scale_L s * tr_tensor_diagonal_scale_n s)
              (V p) (G p) (terminal p)`;;

let tr_tensor_diagonal_scale_cable_stub = new_definition
 `tr_tensor_diagonal_scale_cable_stub s a (V:(num->bool)->A->bool) (terminal:(num->bool)->A->num option) p
                    (ij:num#num) =
    (tr_tensor_diagonal_map_panel_root (V p) (terminal p)
       (tr_tensor_diagonal_scale_cable_term s a (FST ij) (SND ij)),0)`;;

let TR_TENSOR_DIAGONAL_SCALE_CABLE_STUB_INJECTIVE = prove
 (`!s a (V:(num->bool)->A->bool) G terminal p i j i' j'.
     tr_tensor_diagonal_scale_cable_panels s a V G terminal /\ p IN tr_tensor_diagonal_scale_pid s /\
     i < tr_tensor_diagonal_scale_L s /\ j < tr_tensor_diagonal_scale_n s /\
     i' < tr_tensor_diagonal_scale_L s /\ j' < tr_tensor_diagonal_scale_n s /\
     tr_tensor_diagonal_scale_cable_stub s a V terminal p (i,j) =
     tr_tensor_diagonal_scale_cable_stub s a V terminal p (i',j')
     ==> i = i' /\ j = j'`,
  ASM_SMT_TAC[tr_tensor_diagonal_scale_cable_panels; tr_tensor_diagonal_scale_cable_stub;
    TR_TENSOR_DIAGONAL_SCALE_CABLE_TERM_INJECTIVE; TR_TENSOR_DIAGONAL_MAP_PANEL_ROOT_INJECTIVE;
    TR_TENSOR_DIAGONAL_SCALE_CABLE_TERM_LT]);;

(* The cable stubs and the join data of the cable assembly.                  *)

let TR_TENSOR_DIAGONAL_SCALE_CABLE_STUB_FACTS = prove
 (`!s a (V:(num->bool)->A->bool) G terminal p i j.
     tr_tensor_diagonal_scale_cable_panels s a V G terminal /\ p IN tr_tensor_diagonal_scale_pid s /\
     i < tr_tensor_diagonal_scale_L s /\ j < tr_tensor_diagonal_scale_n s
     ==> tr_tensor_diagonal_scale_cable_stub s a V terminal p (i,j) IN tr_tensor_diagonal_dart (V p) /\
         G p (tr_tensor_diagonal_scale_cable_stub s a V terminal p (i,j)) =
         tr_tensor_diagonal_scale_cable_stub s a V terminal p (i,j) /\
         SND (tr_tensor_diagonal_scale_cable_stub s a V terminal p (i,j)) = 0 /\
         terminal p (FST (tr_tensor_diagonal_scale_cable_stub s a V terminal p (i,j))) =
         SOME (tr_tensor_diagonal_scale_cable_term s a i j)`,
  SMT_TAC[tr_tensor_diagonal_scale_cable_panels; tr_tensor_diagonal_scale_cable_stub;
          TR_TENSOR_DIAGONAL_SCALE_CABLE_TERM_LT;
          TR_TENSOR_DIAGONAL_MAP_PANEL_TERMINAL_ROOT;
          TR_TENSOR_DIAGONAL_MAP_PANEL_FLIP_ROOT; TR_TENSOR_DIAGONAL_MAP_IN_DART]);;

let TR_TENSOR_DIAGONAL_SCALE_CABLE_JOIN_DATA = prove
 (`!s a (V:(num->bool)->A->bool) G terminal.
     tr_tensor_diagonal_scale_cable_panels s a V G terminal
     ==> tr_tensor_diagonal_map_join_data (tr_tensor_diagonal_scale_pid s) V G
           (\p. tr_tensor_diagonal_scale_cable_slots s) (tr_tensor_diagonal_scale_cable_stub s a V terminal)
           (tr_tensor_diagonal_scale_cable_flip s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_map_join_data] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_scale_cable_panels; tr_tensor_diagonal_map_panel];
    REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_scale_cable_slots; IN_ELIM_THM; PAIR_EQ] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SCALE_CABLE_STUB_FACTS];
    REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_scale_cable_slots; IN_ELIM_THM; PAIR_EQ] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SCALE_CABLE_STUB_INJECTIVE];
    REWRITE_TAC[TR_TENSOR_DIAGONAL_SCALE_CABLE_FLIP_INVOLUTIVE]]);;


let tr_tensor_diagonal_scale_join_cables = new_definition
 `tr_tensor_diagonal_scale_join_cables s a (V:(num->bool)->A->bool) (G:(num->bool)->A#num->A#num)
                     (terminal:(num->bool)->A->num option) =
    tr_tensor_diagonal_map_join G (tr_tensor_diagonal_scale_cable_stub s a V terminal)
      (\p. tr_tensor_diagonal_scale_cable_slots s) (tr_tensor_diagonal_scale_cable_flip s)`;;

(* The joined map is a map on the disjoint union of the panels.              *)

let TR_TENSOR_DIAGONAL_SCALE_JOIN_CABLES_MAP = prove
 (`!s a (V:(num->bool)->A->bool) G terminal.
     tr_tensor_diagonal_scale_cable_panels s a V G terminal
     ==> tr_tensor_diagonal_map (tr_tensor_diagonal_sigma (tr_tensor_diagonal_scale_pid s) V)
           (tr_tensor_diagonal_scale_join_cables s a V G terminal)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_scale_join_cables] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_JOIN THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SCALE_CABLE_JOIN_DATA]);;

let TR_TENSOR_DIAGONAL_SCALE_JOIN_CABLES_FLIP_STUB = prove
 (`!s a (V:(num->bool)->A->bool) G terminal p i j.
     tr_tensor_diagonal_scale_cable_panels s a V G terminal /\ p IN tr_tensor_diagonal_scale_pid s /\
     i < tr_tensor_diagonal_scale_L s /\ j < tr_tensor_diagonal_scale_n s
     ==> tr_tensor_diagonal_scale_join_cables s a V G terminal
           (tr_tensor_diagonal_map_embed_dart p (tr_tensor_diagonal_scale_cable_stub s a V terminal p (i,j))) =
         tr_tensor_diagonal_map_embed_dart (tr_tensor_diagonal_scale_neighbor s p i)
           (tr_tensor_diagonal_scale_cable_stub s a V terminal (tr_tensor_diagonal_scale_neighbor s p i)
              (i,tr_tensor_diagonal_scale_n s - 1 - j))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_scale_join_cables] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_scale_pid s`; `V:(num->bool)->A->bool`; `G:(num->bool)->A#num->A#num`;
                 `\p:num->bool. tr_tensor_diagonal_scale_cable_slots s`;
                 `tr_tensor_diagonal_scale_cable_stub s a (V:(num->bool)->A->bool) terminal`;
                 `tr_tensor_diagonal_scale_cable_flip s`; `(p:num->bool,(i:num,j:num))`]
    TR_TENSOR_DIAGONAL_MAP_JOIN_FLIP_STUB) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SCALE_CABLE_JOIN_DATA; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA;
               tr_tensor_diagonal_scale_cable_slots; IN_ELIM_THM] THEN
  ANTS_TAC THENL [MAP_EVERY EXISTS_TAC [`i:num`; `j:num`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_map_embed_stub; tr_tensor_diagonal_scale_cable_flip]);;

let TR_TENSOR_DIAGONAL_SCALE_JOIN_CABLES_FLIP_OTHER = prove
 (`!s a (V:(num->bool)->A->bool) G terminal p d.
     tr_tensor_diagonal_scale_cable_panels s a V G terminal /\ p IN tr_tensor_diagonal_scale_pid s /\
     d IN tr_tensor_diagonal_dart (V p) /\
     ~(?i j. i < tr_tensor_diagonal_scale_L s /\ j < tr_tensor_diagonal_scale_n s /\
             tr_tensor_diagonal_scale_cable_stub s a V terminal p (i,j) = d)
     ==> tr_tensor_diagonal_scale_join_cables s a V G terminal (tr_tensor_diagonal_map_embed_dart p d) =
         tr_tensor_diagonal_map_embed_dart p (G p d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_scale_join_cables] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_JOIN_FLIP_OTHER THEN
  MAP_EVERY EXISTS_TAC [`tr_tensor_diagonal_scale_pid s`; `V:(num->bool)->A->bool`] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SCALE_CABLE_JOIN_DATA; EXISTS_PAIR_THM;
    tr_tensor_diagonal_scale_cable_slots; IN_ELIM_THM; PAIR_EQ] THEN
  ASM_MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_SCALE_JOIN_CABLES_PRECONN = prove
 (`!s a (V:(num->bool)->A->bool) G terminal.
     tr_tensor_diagonal_scale_cable_panels s a V G terminal
     ==> tr_tensor_diagonal_map_preconn (tr_tensor_diagonal_sigma (tr_tensor_diagonal_scale_pid s) V)
           (tr_tensor_diagonal_scale_join_cables s a V G terminal)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_scale_join_cables] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_DIAGONAL_MAP_JOIN_PRECONN_IFF o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SCALE_CABLE_JOIN_DATA] THEN CONJ_TAC THEN X_GEN_TAC `p:num->bool` THEN DISCH_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SCALE_CABLE_STUB_FACTS;
                  TR_TENSOR_DIAGONAL_SCALE_L_POS; TR_TENSOR_DIAGONAL_SCALE_LOWER_N_POS;
                  TR_TENSOR_DIAGONAL_MAP_IN_DART];
      ASM_SMT_TAC[tr_tensor_diagonal_scale_cable_panels; tr_tensor_diagonal_map_panel]];
    DISCH_THEN SUBST1_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:num->bool`; `q:num->bool`] THEN STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_INDUCT THEN
  MAP_EVERY EXISTS_TAC [`s:tr_tensor_diagonal_scale`; `p:num->bool`] THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_WIRING_REACH_RULES] THEN
  MAP_EVERY X_GEN_TAC [`r:num->bool`; `i:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_scale_neighbor s r i =
                FST (tr_tensor_diagonal_scale_cable_flip s (r,(i,0)))` SUBST1_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_scale_cable_flip]; ALL_TAC] THEN
  MATCH_MP_TAC(CONJUNCT2 (SPEC_ALL TR_TENSOR_DIAGONAL_MAP_WIRING_REACH_RULES)) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_scale_cable_slots; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`i:num`; `0`] THEN ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_SCALE_LOWER_N_POS]);;

let TR_TENSOR_DIAGONAL_SCALE_NOT_MEM_CABLE_STUB_IFF = prove
 (`!s a (V:(num->bool)->A->bool) G terminal p d.
     tr_tensor_diagonal_scale_cable_panels s a V G terminal /\ p IN tr_tensor_diagonal_scale_pid s /\
     d IN tr_tensor_diagonal_dart (V p)
     ==> (~(?i j. i < tr_tensor_diagonal_scale_L s /\ j < tr_tensor_diagonal_scale_n s /\
                  tr_tensor_diagonal_scale_cable_stub s a V terminal p (i,j) = d) <=>
          (SND d = 0 ==> !t. terminal p (FST d) = SOME t ==> t < a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EQ_TAC THENL
   [REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_THEN(LABEL_TAC "ns") THEN DISCH_TAC THEN
    X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
    REMOVE_THEN "ns" (MP_TAC o SPECL [`(t - a) DIV tr_tensor_diagonal_scale_n s`;
                                      `(t - a) MOD tr_tensor_diagonal_scale_n s`]) THEN
    ASM_SMT_TAC[tr_tensor_diagonal_scale_cable_term; tr_tensor_diagonal_scale_cable_stub;
      RDIV_LT_EQ; TR_TENSOR_DIAGONAL_MAP_PANEL_EQ_ROOT;
        tr_tensor_diagonal_map_panel; tr_tensor_diagonal_scale_cable_panels;
          TR_TENSOR_DIAGONAL_MAP_IN_DART];
    DISCH_TAC THEN REWRITE_TAC[NOT_EXISTS_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SCALE_CABLE_STUB_FACTS) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SCALE_CABLE_TERM_LT]]);;

(* Counting pids, lists of sequences and areas of cable blocks.              *)

let TR_TENSOR_DIAGONAL_DISK_CABLE_PID_HAS_SIZE = prove
 (`!s. tr_tensor_diagonal_scale_pid s HAS_SIZE tr_tensor_diagonal_scale_N s`,
  GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_scale_pid; tr_tensor_diagonal_scale_N;
              TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL] THEN
  MP_TAC(ISPECL [`ARB:bool`; `2`; `(:bool)`; `tr_tensor_diagonal_scale_L s`;
                 `{i:num | i < tr_tensor_diagonal_scale_L s}`] HAS_SIZE_FUNSPACE) THEN
  REWRITE_TAC[HAS_SIZE_NUMSEG_LT; HAS_SIZE_BOOL; IN_UNIV]);;

let TR_TENSOR_DIAGONAL_DISK_CABLE_FINITE_DART_SIGMA = prove
 (`!(Ix:K->bool) (V:K->A->bool).
     FINITE Ix /\ (!i. i IN Ix ==> FINITE (V i))
     ==> FINITE (tr_tensor_diagonal_dart (tr_tensor_diagonal_sigma Ix V))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_dart; tr_tensor_diagonal_port; tr_tensor_diagonal_sigma] THEN
  ASM_SMT_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; FINITE_PRODUCT_DEPENDENT]);;

let TR_TENSOR_DIAGONAL_DISK_CABLE_LOS_ADD = prove
 (`!(f:num->A) k n. list_of_seq f (k + n) = APPEND (list_of_seq f k) (list_of_seq (\j. f (k + j)) n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; list_of_seq; APPEND_NIL; APPEND_ASSOC]);;

let TR_TENSOR_DIAGONAL_DISK_CABLE_LOS_SUM1 = prove
 (`!(g:num->real^N) n.
     (tr_tensor_diagonal_map_list_sum (list_of_seq g n))$1 = sum {j | j < n} (\j. (g j)$1)`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[list_of_seq; TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES; TR_TENSOR_DIAGONAL_MAP_LIST_SUM_APPEND;
               VECTOR_ADD_COMPONENT; VEC_COMPONENT; NUMSEG_CLAUSES_LT; SUM_CLAUSES; FINITE_NUMSEG_LT;
               IN_ELIM_THM; LT_REFL] THEN
  REAL_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_DISK_CABLE_LOS_ZERO = prove
 (`!(f:num->real^2) k.
     (!t. t < k ==> f t = vec 0)
     ==> tr_tensor_diagonal_map_list_sum (list_of_seq f k) = vec 0 /\
         tr_tensor_diagonal_map_area (list_of_seq f k) = &0`,
  GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[list_of_seq; TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES; tr_tensor_diagonal_map_area] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [X_GEN_TAC `t:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `(f:num->real^2) k = vec 0` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_LIST_SUM_APPEND; TR_TENSOR_DIAGONAL_MAP_AREA_APPEND;
              TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES; tr_tensor_diagonal_map_area;
              tr_tensor_diagonal_map_wedge; VECTOR_ADD_LID]);;

let TR_TENSOR_DIAGONAL_DISK_CABLE_BLOCKS = prove
 (`!(f:num->real^2) a n m.
     (!t. t < a ==> f t = vec 0) /\
     (!i. i < m ==> sum {j | j < n} (\j. (f (a + i * n + j))$1) = &0)
     ==> (tr_tensor_diagonal_map_list_sum (list_of_seq f (a + m * n)))$1 = &0 /\
         tr_tensor_diagonal_map_area (list_of_seq f (a + m * n)) =
         sum {i | i < m} (\i. tr_tensor_diagonal_map_area (list_of_seq (\j. f (a + i * n + j)) n))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[NUMSEG_CLAUSES_LT; SUM_CLAUSES;
     TR_TENSOR_DIAGONAL_DISK_CABLE_LOS_ZERO; VEC_COMPONENT];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "z") (LABEL_TAC "s")) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
     [ASM_SMT_TAC[];
      STRIP_TAC] THEN
    SUBGOAL_THEN `a + SUC m * n = (a + m * n) + n` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_CLAUSES; ADD_ASSOC]; ALL_TAC] THEN
    ASM_REWRITE_TAC[ISPECL [`f:num->real^2`; `a + m * n`;
      `n:num`] TR_TENSOR_DIAGONAL_DISK_CABLE_LOS_ADD; TR_TENSOR_DIAGONAL_MAP_LIST_SUM_APPEND;
      TR_TENSOR_DIAGONAL_MAP_AREA_APPEND; VECTOR_ADD_COMPONENT; tr_tensor_diagonal_map_wedge] THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_DISK_CABLE_LOS_SUM1] THEN
    REWRITE_TAC[GSYM ADD_ASSOC] THEN
    USE_THEN "s" (MP_TAC o SPEC `m:num`) THEN REWRITE_TAC[ARITH_RULE `m < SUC m`] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[NUMSEG_CLAUSES_LT; SUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
    REAL_ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_DISK_CABLE_LOS_REVERSE = prove
 (`!(h:num->A) n. REVERSE (list_of_seq h n) = list_of_seq (\k. h (n - 1 - k)) n`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[list_of_seq; REVERSE];
    GEN_REWRITE_TAC RAND_CONV [CONJUNCT2 LIST_OF_SEQ] THEN
    SUBGOAL_THEN `(\k. (h:num->A) (SUC n - 1 - k)) o SUC = (\k. h (n - 1 - k))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[list_of_seq; REVERSE_APPEND; REVERSE; APPEND; SUB_0; SUC_SUB1]]);;

let TR_TENSOR_DIAGONAL_DISK_CABLE_AREA_REV_NEG = prove
 (`!(f:num->real^2) g n.
     (!j. j < n ==> g (n - 1 - j) = --(f j))
     ==> tr_tensor_diagonal_map_area (list_of_seq g n) = --(tr_tensor_diagonal_map_area (list_of_seq f n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `list_of_seq (g:num->real^2) n` TR_TENSOR_DIAGONAL_MAP_AREA_REVERSE) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_DISK_CABLE_LOS_REVERSE] THEN
  SUBGOAL_THEN `list_of_seq (\k. (g:num->real^2) (n - 1 - k)) n = MAP (\x. --x) (list_of_seq (f:num->real^2) n)`
    SUBST1_TAC THENL
   [ASM_SMT_TAC[MAP_LIST_OF_SEQ; LIST_OF_SEQ_EQ_ON; o_THM];
    REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_AREA_MAP_NEG] THEN REAL_ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_DISK_CABLE_DELTA_MUL = prove
 (`!(d:B) e (u:B->real^2). (if d = e then &1 else &0) * (u d)$1 = (if d = e then (u e)$1 else &0)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_MUL_LID; REAL_MUL_LZERO]);;


let TR_TENSOR_DIAGONAL_SCALE_JOIN_CABLES_LIMITED = prove
 (`!s a (V:(num->bool)->A->bool) G terminal.
     tr_tensor_diagonal_scale_cable_panels s a V G terminal /\
     (!p. p IN tr_tensor_diagonal_scale_pid s ==> FINITE (V p))
     ==> tr_tensor_diagonal_map_limited (tr_tensor_diagonal_sigma (tr_tensor_diagonal_scale_pid s) V)
           (tr_tensor_diagonal_scale_join_cables s a V G terminal)
           (tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_L s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_scale_pid s)` (LABEL_TAC "fp") THENL
   [MESON_TAC[TR_TENSOR_DIAGONAL_DISK_CABLE_PID_HAS_SIZE; HAS_SIZE]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_dart (tr_tensor_diagonal_sigma (tr_tensor_diagonal_scale_pid s)
                  (V:(num->bool)->A->bool)))` (LABEL_TAC "fd") THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DISK_CABLE_FINITE_DART_SIGMA THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_scale_pid s CROSS {i:num | i < tr_tensor_diagonal_scale_L s}`;
                 `tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_L s`] HAS_SIZE_INDEX) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC HAS_SIZE_CROSS THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_DISK_CABLE_PID_HAS_SIZE; HAS_SIZE_NUMSEG_LT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `en:num->(num->bool)#num` (LABEL_TAC "en" o CONJUNCT2)) THEN
  REWRITE_TAC[tr_tensor_diagonal_map_limited] THEN
  EXISTS_TAC `\k d. sum {j | j < tr_tensor_diagonal_scale_n s}
      (\j. if d = tr_tensor_diagonal_map_embed_dart (FST ((en:num->(num->bool)#num) k))
                    (tr_tensor_diagonal_scale_cable_stub s a (V:(num->bool)->A->bool) terminal (FST (en k))
                       (SND (en k),j))
           then &1 else &0)` THEN
  X_GEN_TAC `u:((num->bool)#A)#num->real^2` THEN REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "flow") (LABEL_TAC "test")) THEN
  SUBGOAL_THEN `!p i. p IN tr_tensor_diagonal_scale_pid s /\ i < tr_tensor_diagonal_scale_L s
      ==> sum {j | j < tr_tensor_diagonal_scale_n s}
            (\j. ((u:((num->bool)#A)#num->real^2) (tr_tensor_diagonal_map_embed_dart p
                   (tr_tensor_diagonal_scale_cable_stub s a (V:(num->bool)->A->bool) terminal p (i,j))))$1) = &0`
   (LABEL_TAC "tested") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    REMOVE_THEN "en" (MP_TAC o SPEC `(p:num->bool,i:num)`) THEN
    ASM_REWRITE_TAC[IN_CROSS; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "test" (MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[GSYM SUM_RMUL] THEN
    USE_THEN "fd" (fun th -> REWRITE_TAC[MATCH_MP SUM_SWAP (CONJ th (SPEC `tr_tensor_diagonal_scale_n s` FINITE_NUMSEG_LT))]) THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DISK_CABLE_DELTA_MUL; SUM_DELTA;
      TR_TENSOR_DIAGONAL_MAP_EMBED_DART_IN;
                 TR_TENSOR_DIAGONAL_SCALE_CABLE_STUB_FACTS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. p IN tr_tensor_diagonal_scale_pid s
      ==> tr_tensor_diagonal_map_total_area ((V:(num->bool)->A->bool) p)
            ((u:((num->bool)#A)#num->real^2) o tr_tensor_diagonal_map_embed_dart p) =
          sum {i | i < tr_tensor_diagonal_scale_L s}
            (\i. tr_tensor_diagonal_map_area (list_of_seq (\j. u (tr_tensor_diagonal_map_embed_dart p
                   (tr_tensor_diagonal_scale_cable_stub s a V terminal p (i,j)))) (tr_tensor_diagonal_scale_n s)))`
   (LABEL_TAC "panel") THENL
   [X_GEN_TAC `p:num->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `tr_tensor_diagonal_map_panel (a + tr_tensor_diagonal_scale_L s * tr_tensor_diagonal_scale_n s)
                    ((V:(num->bool)->A->bool) p) (G p) (terminal p)` ASSUME_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_scale_cable_panels]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MAP_PANEL_DISK) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_map_disk] THEN
    DISCH_THEN(MP_TAC o SPEC `(u:((num->bool)#A)#num->real^2) o tr_tensor_diagonal_map_embed_dart p`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[tr_tensor_diagonal_map_flow; o_THM] THEN CONJ_TAC THENL
       [X_GEN_TAC `v:A` THEN DISCH_TAC THEN REWRITE_TAC[tr_tensor_diagonal_map_embed_dart] THEN
        ASM_SMT_TAC[tr_tensor_diagonal_map_flow; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA];
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_MEM_LIST_OF_SEQ;
          TR_TENSOR_DIAGONAL_SCALE_JOIN_CABLES_FLIP_OTHER; TR_TENSOR_DIAGONAL_SCALE_CABLE_TERM_LT;
            tr_tensor_diagonal_scale_cable_stub;
          tr_tensor_diagonal_map_flow; MEM; TR_TENSOR_DIAGONAL_MAP_EMBED_DART_IN]];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[MAP_LIST_OF_SEQ] THEN
    MP_TAC(ISPECL [`((u:((num->bool)#A)#num->real^2) o tr_tensor_diagonal_map_embed_dart p) o
                    (\t. tr_tensor_diagonal_map_panel_root ((V:(num->bool)->A->bool) p)
                           ((terminal:(num->bool)->A->num option) p) t,0)`;
                   `a:num`; `tr_tensor_diagonal_scale_n s`; `tr_tensor_diagonal_scale_L s`]
      TR_TENSOR_DIAGONAL_DISK_CABLE_BLOCKS) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `t:num` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
        FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
          (ONCE_REWRITE_RULE[IMP_CONJ] TR_TENSOR_DIAGONAL_MAP_FLOW_ZERO)) THEN
        USE_THEN "flow" (fun th -> REWRITE_TAC[MEM]) THEN
        MP_TAC(ISPECL [`a + tr_tensor_diagonal_scale_L s * tr_tensor_diagonal_scale_n s`;
          `(V:(num->bool)->A->bool) p`;
                       `(G:(num->bool)->A#num->A#num) p`; `(terminal:(num->bool)->A->num option) p`; `t:num`]
          TR_TENSOR_DIAGONAL_MAP_PANEL_TERMINAL_ROOT) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_EMBED_DART_IN; TR_TENSOR_DIAGONAL_MAP_IN_DART; ARITH]
          THEN
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SCALE_JOIN_CABLES_FLIP_OTHER;
          TR_TENSOR_DIAGONAL_SCALE_NOT_MEM_CABLE_STUB_IFF; TR_TENSOR_DIAGONAL_MAP_IN_DART;
          TR_TENSOR_DIAGONAL_MAP_PANEL_FLIP_ROOT];
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
        REMOVE_THEN "tested" (MP_TAC o SPECL [`p:num->bool`; `i:num`]) THEN
        ASM_REWRITE_TAC[tr_tensor_diagonal_scale_cable_stub; tr_tensor_diagonal_scale_cable_term]];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    REWRITE_TAC[o_THM; tr_tensor_diagonal_scale_cable_stub; tr_tensor_diagonal_scale_cable_term];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p i. p IN tr_tensor_diagonal_scale_pid s /\ i < tr_tensor_diagonal_scale_L s
      ==> tr_tensor_diagonal_map_area (list_of_seq (\j. (u:((num->bool)#A)#num->real^2)
             (tr_tensor_diagonal_map_embed_dart (tr_tensor_diagonal_scale_neighbor s p i)
               (tr_tensor_diagonal_scale_cable_stub s a (V:(num->bool)->A->bool) terminal
                  (tr_tensor_diagonal_scale_neighbor s p i) (i,j))))
             (tr_tensor_diagonal_scale_n s)) =
          --(tr_tensor_diagonal_map_area (list_of_seq (\j. u (tr_tensor_diagonal_map_embed_dart p
               (tr_tensor_diagonal_scale_cable_stub s a V terminal p (i,j)))) (tr_tensor_diagonal_scale_n s)))`
   (LABEL_TAC "cancel") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_DISK_CABLE_AREA_REV_NEG THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[GSYM
      TR_TENSOR_DIAGONAL_SCALE_JOIN_CABLES_FLIP_STUB] THEN
    USE_THEN "flow" (MATCH_MP_TAC o CONJUNCT2 o REWRITE_RULE[tr_tensor_diagonal_map_flow]) THEN
    ASM_SIMP_TAC[MEM; TR_TENSOR_DIAGONAL_MAP_EMBED_DART_IN;
      TR_TENSOR_DIAGONAL_SCALE_CABLE_STUB_FACTS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_TOTAL_AREA_SIGMA] THEN
    TRANS_TAC EQ_TRANS
     `sum (tr_tensor_diagonal_scale_pid s)
        (\p. sum {i | i < tr_tensor_diagonal_scale_L s}
            (\i. tr_tensor_diagonal_map_area (list_of_seq (\j. (u:((num->bool)#A)#num->real^2)
                   (tr_tensor_diagonal_map_embed_dart p
                   (tr_tensor_diagonal_scale_cable_stub s a (V:(num->bool)->A->bool) terminal p (i,j))))
                   (tr_tensor_diagonal_scale_n s))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN USE_THEN "panel" (fun th -> SIMP_TAC[]); ALL_TAC] THEN
    USE_THEN "fp" (fun th -> REWRITE_TAC[MATCH_MP SUM_SWAP
      (CONJ th (SPEC `tr_tensor_diagonal_scale_L s` FINITE_NUMSEG_LT))]) THEN
    MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `x = --x ==> x = &0`) THEN
    REWRITE_TAC[GSYM SUM_NEG] THEN
    MP_TAC(ISPECL [`\p. tr_tensor_diagonal_map_area (list_of_seq (\j. (u:((num->bool)#A)#num->real^2)
                   (tr_tensor_diagonal_map_embed_dart p
                   (tr_tensor_diagonal_scale_cable_stub s a (V:(num->bool)->A->bool) terminal p (i,j))))
                   (tr_tensor_diagonal_scale_n s))`;
                   `\q. tr_tensor_diagonal_scale_neighbor s q i`; `tr_tensor_diagonal_scale_pid s`] SUM_BIJECTION) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_PID; TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_NEIGHBOR;
      o_DEF; SUM_EQ]);;
