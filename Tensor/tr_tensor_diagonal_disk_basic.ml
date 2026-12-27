(* ------------------------------------------------------------------------- *)
(* Elementary disk calculus: signed area identities, flow identities (sum of *)
(* boundary values), disks are limited, renaming of disks, lifts and panels, *)
(* and joining a family of port maps along a wiring of marked stubs.         *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_disk.ml):              *)
(* - The general flow identities are stated for real^N valued flows.         *)
(* - Lemmas that need the members of a list b of darts to be darts of V      *)
(*   assume MEM d b ==> d IN tr_tensor_diagonal_dart V (or FST d IN V). A    *)
(*   list without repetitions is tr_tensor_diagonal_list_nodup (PAIRWISE     *)
(*   distinct).                                                              *)
(* - Renaming takes a bijection with its inverse (tr_tensor_diagonal_equiv). *)
(* - Join: the family has an index set Ix, vertex sets V i and stub sets     *)
(*   Bs i; the tagged unions are tr_tensor_diagonal_sigma Ix V. The          *)
(*   hypotheses on the data (maps, injective stubs fixed by their maps,      *)
(*   involutive wiring) are collected in tr_tensor_diagonal_map_join_data;   *)
(*   tr_tensor_diagonal_map_join is the flip of the joined map.              *)
(* - TR_TENSOR_DIAGONAL_MAP_OPEN_LIFT_RENAME assumes                         *)
(*   tr_tensor_diagonal_map V G (the statement is false without it).         *)
(* Arithmetic priority: prioritize_real.                                     *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 66 of the 70 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_disk.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Signed area.                                                              *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_MAP_WEDGE_ZERO = prove
 (`!x:real^2. tr_tensor_diagonal_map_wedge x (vec 0) = &0`,
  REWRITE_TAC[tr_tensor_diagonal_map_wedge; VEC_COMPONENT] THEN REAL_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_MAP_ZERO_WEDGE = prove
 (`!x:real^2. tr_tensor_diagonal_map_wedge (vec 0) x = &0`,
  REWRITE_TAC[tr_tensor_diagonal_map_wedge; VEC_COMPONENT] THEN REAL_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_MAP_WEDGE_SELF = prove
 (`!x:real^2. tr_tensor_diagonal_map_wedge x x = &0`,
  REWRITE_TAC[tr_tensor_diagonal_map_wedge] THEN REAL_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_MAP_WEDGE_NEG = prove
 (`!x y:real^2. tr_tensor_diagonal_map_wedge x (--y) = --(tr_tensor_diagonal_map_wedge x y)`,
  REWRITE_TAC[tr_tensor_diagonal_map_wedge; VECTOR_NEG_COMPONENT] THEN REAL_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_MAP_NEG_WEDGE = prove
 (`!x y:real^2. tr_tensor_diagonal_map_wedge (--x) y = --(tr_tensor_diagonal_map_wedge x y)`,
  REWRITE_TAC[tr_tensor_diagonal_map_wedge; VECTOR_NEG_COMPONENT] THEN REAL_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_MAP_WEDGE_FLIP = prove
 (`!x y:real^2. tr_tensor_diagonal_map_wedge y x = --(tr_tensor_diagonal_map_wedge x y)`,
  REWRITE_TAC[tr_tensor_diagonal_map_wedge] THEN REAL_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_MAP_WEDGE_ADD = prove
 (`!x y z:real^2. tr_tensor_diagonal_map_wedge x (y + z) = tr_tensor_diagonal_map_wedge x y + tr_tensor_diagonal_map_wedge x z`,
  REWRITE_TAC[tr_tensor_diagonal_map_wedge; VECTOR_ADD_COMPONENT] THEN REAL_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_MAP_ADD_WEDGE = prove
 (`!x y z:real^2. tr_tensor_diagonal_map_wedge (x + y) z = tr_tensor_diagonal_map_wedge x z + tr_tensor_diagonal_map_wedge y z`,
  REWRITE_TAC[tr_tensor_diagonal_map_wedge; VECTOR_ADD_COMPONENT] THEN REAL_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_MAP_AREA_NIL = prove
 (`tr_tensor_diagonal_map_area [] = &0`,
  REWRITE_TAC[tr_tensor_diagonal_map_area]);;

let TR_TENSOR_DIAGONAL_MAP_AREA_CONS = prove
 (`!(x:real^2) a. tr_tensor_diagonal_map_area (CONS x a) =
                  tr_tensor_diagonal_map_area a + tr_tensor_diagonal_map_wedge x (tr_tensor_diagonal_map_list_sum a)`,
  REWRITE_TAC[tr_tensor_diagonal_map_area]);;

let TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES = prove
 (`tr_tensor_diagonal_map_list_sum ([]:(real^N)list) = vec 0 /\
   (!(h:real^N) t. tr_tensor_diagonal_map_list_sum (CONS h t) = h + tr_tensor_diagonal_map_list_sum t)`,
  REWRITE_TAC[tr_tensor_diagonal_map_list_sum; ITLIST]);;

let TR_TENSOR_DIAGONAL_MAP_LIST_SUM_APPEND = prove
 (`!(a:(real^N)list) b. tr_tensor_diagonal_map_list_sum (APPEND a b) =
         tr_tensor_diagonal_map_list_sum a + tr_tensor_diagonal_map_list_sum b`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES] THEN VECTOR_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_MAP_LIST_SUM_REVERSE = prove
 (`!(a:(real^N)list). tr_tensor_diagonal_map_list_sum (REVERSE a) = tr_tensor_diagonal_map_list_sum a`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[REVERSE; TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES;
                  TR_TENSOR_DIAGONAL_MAP_LIST_SUM_APPEND] THEN VECTOR_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_MAP_AREA_SINGLETON = prove
 (`!x:real^2. tr_tensor_diagonal_map_area [x] = &0`,
  REWRITE_TAC[tr_tensor_diagonal_map_area; TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES;
              TR_TENSOR_DIAGONAL_MAP_WEDGE_ZERO] THEN REAL_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_MAP_AREA_APPEND = prove
 (`!a b. tr_tensor_diagonal_map_area (APPEND a b) =
         tr_tensor_diagonal_map_area a + tr_tensor_diagonal_map_area b +
         tr_tensor_diagonal_map_wedge (tr_tensor_diagonal_map_list_sum a) (tr_tensor_diagonal_map_list_sum b)`,
  LIST_INDUCT_TAC THEN
  ASM_SMT_TAC[APPEND; tr_tensor_diagonal_map_area; TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES;
    TR_TENSOR_DIAGONAL_MAP_LIST_SUM_APPEND; TR_TENSOR_DIAGONAL_MAP_ZERO_WEDGE;
    TR_TENSOR_DIAGONAL_MAP_WEDGE_ADD; TR_TENSOR_DIAGONAL_MAP_ADD_WEDGE]);;

let TR_TENSOR_DIAGONAL_MAP_AREA_APPEND_CLOSED = prove
 (`!a b. tr_tensor_diagonal_map_list_sum a + tr_tensor_diagonal_map_list_sum b = vec 0:real^2
         ==> tr_tensor_diagonal_map_area (APPEND a b) = tr_tensor_diagonal_map_area a + tr_tensor_diagonal_map_area b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_AREA_APPEND] THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (VECTOR_ARITH `x + y = vec 0 ==> y = --x:real^2`)) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_WEDGE_NEG; TR_TENSOR_DIAGONAL_MAP_WEDGE_SELF]);;

let TR_TENSOR_DIAGONAL_MAP_AREA_CYCLE = prove
 (`!a b. tr_tensor_diagonal_map_list_sum a + tr_tensor_diagonal_map_list_sum b = vec 0:real^2
         ==> tr_tensor_diagonal_map_area (APPEND a b) = tr_tensor_diagonal_map_area (APPEND b a)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_AREA_APPEND_CLOSED] THEN
  MP_TAC(ISPECL [`b:(real^2)list`; `a:(real^2)list`] TR_TENSOR_DIAGONAL_MAP_AREA_APPEND_CLOSED) THEN
  ANTS_TAC THENL [POP_ASSUM MP_TAC THEN VECTOR_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REAL_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_MAP_AREA_CONS_CLOSED = prove
 (`!(x:real^2) a. x + tr_tensor_diagonal_map_list_sum a = vec 0
                  ==> tr_tensor_diagonal_map_area (CONS x a) = tr_tensor_diagonal_map_area a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_map_area] THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (VECTOR_ARITH `x + y = vec 0 ==> y = --x:real^2`)) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_WEDGE_NEG; TR_TENSOR_DIAGONAL_MAP_WEDGE_SELF]);;

let TR_TENSOR_DIAGONAL_MAP_AREA_REVERSE = prove
 (`!a. tr_tensor_diagonal_map_area (REVERSE a) = --(tr_tensor_diagonal_map_area a)`,
  LIST_INDUCT_TAC THEN
  ASM_SMT_TAC[REVERSE; tr_tensor_diagonal_map_area; TR_TENSOR_DIAGONAL_MAP_AREA_APPEND;
    TR_TENSOR_DIAGONAL_MAP_AREA_SINGLETON; TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES;
    TR_TENSOR_DIAGONAL_MAP_LIST_SUM_REVERSE; VECTOR_ADD_RID; TR_TENSOR_DIAGONAL_MAP_WEDGE_FLIP]);;

let TR_TENSOR_DIAGONAL_MAP_SUM_MAP_NEG = prove
 (`!a:(real^N)list.
     tr_tensor_diagonal_map_list_sum (MAP (\x. --x) a) = --(tr_tensor_diagonal_map_list_sum a)`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP; TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES] THEN VECTOR_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_MAP_AREA_MAP_NEG = prove
 (`!a. tr_tensor_diagonal_map_area (MAP (\x:real^2. --x) a) = tr_tensor_diagonal_map_area a`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP; tr_tensor_diagonal_map_area; TR_TENSOR_DIAGONAL_MAP_SUM_MAP_NEG;
                  TR_TENSOR_DIAGONAL_MAP_WEDGE_NEG; TR_TENSOR_DIAGONAL_MAP_NEG_WEDGE;
                  REAL_NEG_NEG]);;

(* ------------------------------------------------------------------------- *)
(* Flow identities.                                                          *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_list_nodup = new_definition
 `tr_tensor_diagonal_list_nodup (l:A list) <=> PAIRWISE (\x y. ~(x = y)) l`;;

let TR_TENSOR_DIAGONAL_MAP_FLOW_MONO = prove
 (`!(V:A->bool) G b b' (u:A#num->real^N).
     tr_tensor_diagonal_map_flow V G b u /\ (!d. MEM d b ==> MEM d b')
     ==> tr_tensor_diagonal_map_flow V G b' u`,
  REWRITE_TAC[tr_tensor_diagonal_map_flow] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_MAP_FLOW_ZERO = prove
 (`!(V:A->bool) G b (u:A#num->real^N) d.
     tr_tensor_diagonal_map_flow V G b u /\ d IN tr_tensor_diagonal_dart V /\ ~MEM d b /\ G d = d
     ==> u d = vec 0`,
  REWRITE_TAC[tr_tensor_diagonal_map_flow] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:A#num`) THEN ASM_REWRITE_TAC[] THEN VECTOR_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_MAP_SUM_INTERNAL_ZERO = prove
 (`!(V:A->bool) G b (u:A#num->real^N).
     FINITE V /\ tr_tensor_diagonal_map V G /\ (!d. MEM d b ==> G d = d) /\
     (!d. d IN tr_tensor_diagonal_dart V /\ ~MEM d b ==> u (G d) = --(u d))
     ==> vsum {d | d IN tr_tensor_diagonal_dart V /\ ~MEM d b} u = vec 0`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Si = {d | d IN tr_tensor_diagonal_dart (V:A->bool) /\ ~MEM d b}` THEN
  SUBGOAL_THEN `vsum Si (u:A#num->real^N) = vsum Si (u o G)` MP_TAC THENL
   [ASM_SMT_TAC[VSUM_BIJECTION; tr_tensor_diagonal_map];
    ALL_TAC] THEN
  SUBGOAL_THEN `vsum Si ((u:A#num->real^N) o G) = vsum Si (\d. --(u d))` SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN EXPAND_TAC "Si" THEN ASM_SIMP_TAC[IN_ELIM_THM; o_THM];
    REWRITE_TAC[VSUM_NEG] THEN VECTOR_ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_MAP_LIST_SUM_NODUP = prove
 (`!(u:A->real^N) l. tr_tensor_diagonal_list_nodup l
       ==> tr_tensor_diagonal_map_list_sum (MAP u l) = vsum (set_of_list l) u`,
  REWRITE_TAC[tr_tensor_diagonal_list_nodup] THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_SMT_TAC[MAP; set_of_list; TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES; VSUM_CLAUSES; PAIRWISE;
    FINITE_SET_OF_LIST; IN_SET_OF_LIST; ALL_MEM]);;

let TR_TENSOR_DIAGONAL_MAP_SUM_BOUNDARY_EQ = prove
 (`!(V:A->bool) G b (u:A#num->real^N).
     FINITE V /\ tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_list_nodup b /\
     (!d. MEM d b ==> d IN tr_tensor_diagonal_dart V /\ G d = d) /\
     (!d. d IN tr_tensor_diagonal_dart V /\ ~MEM d b ==> u (G d) = --(u d))
     ==> tr_tensor_diagonal_map_list_sum (MAP u b) = vsum V (\v. vsum tr_tensor_diagonal_port (\p. u (v,p)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_dart (V:A->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[tr_tensor_diagonal_dart; FINITE_CROSS; tr_tensor_diagonal_port; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `vsum V (\v. vsum tr_tensor_diagonal_port (\p. (u:A#num->real^N) (v,p))) =
                vsum (tr_tensor_diagonal_dart V) u` SUBST1_TAC THENL
   [ASM_SIMP_TAC[VSUM_VSUM_PRODUCT; tr_tensor_diagonal_port; FINITE_NUMSEG_LT;
      tr_tensor_diagonal_dart; CROSS] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_dart (V:A->bool) =
                set_of_list b UNION {d | d IN tr_tensor_diagonal_dart V /\ ~MEM d b}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_SET_OF_LIST; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) VSUM_UNION (rand w))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_SET_OF_LIST; FINITE_RESTRICT; DISJOINT; EXTENSION; IN_INTER; IN_SET_OF_LIST;
      IN_ELIM_THM; NOT_IN_EMPTY] THEN
    MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_SUM_INTERNAL_ZERO; TR_TENSOR_DIAGONAL_MAP_LIST_SUM_NODUP;
    VECTOR_ADD_RID]);;

let TR_TENSOR_DIAGONAL_MAP_FLOW_BOUNDARY_SUM = prove
 (`!(V:A->bool) G b (u:A#num->real^N).
     FINITE V /\ tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_map_flow V G b u /\ tr_tensor_diagonal_list_nodup b /\
     (!d. MEM d b ==> d IN tr_tensor_diagonal_dart V /\ G d = d)
     ==> tr_tensor_diagonal_map_list_sum (MAP u b) = vec 0`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_SUM_BOUNDARY_EQ; tr_tensor_diagonal_map_flow; VSUM_EQ;
    VSUM_0]);;

let TR_TENSOR_DIAGONAL_MAP_AREA_MAP_ZERO = prove
 (`!(u:A->real^2) l. (!d. MEM d l ==> u d = vec 0) ==> tr_tensor_diagonal_map_area (MAP u l) = &0`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_SMT_TAC[MAP; MEM; tr_tensor_diagonal_map_area; TR_TENSOR_DIAGONAL_MAP_ZERO_WEDGE]);;

let TR_TENSOR_DIAGONAL_MAP_DISK_CLOSED = prove
 (`!(V:A->bool) G b.
     tr_tensor_diagonal_map_disk V G b /\ (!d. MEM d b ==> d IN tr_tensor_diagonal_dart V /\ G d = d)
     ==> tr_tensor_diagonal_map_disk V G []`,
  ASM_SMT_TAC[tr_tensor_diagonal_map_disk; TR_TENSOR_DIAGONAL_MAP_FLOW_MONO; MEM;
    TR_TENSOR_DIAGONAL_MAP_AREA_MAP_ZERO;
    TR_TENSOR_DIAGONAL_MAP_FLOW_ZERO]);;

let TR_TENSOR_DIAGONAL_MAP_DISK_LIMITED = prove
 (`!(V:A->bool) G b k.
     tr_tensor_diagonal_map_disk V G b /\ (!d. MEM d b ==> d IN tr_tensor_diagonal_dart V /\ G d = d)
     ==> tr_tensor_diagonal_map_limited V G k`,
  ASM_SMT_TAC[tr_tensor_diagonal_map_limited; TR_TENSOR_DIAGONAL_MAP_DISK_CLOSED;
    tr_tensor_diagonal_map_disk; MAP; tr_tensor_diagonal_map_area]);;

let TR_TENSOR_DIAGONAL_MAP_MEM_LIST_OF_SEQ = prove
 (`!(f:num->A) n x. MEM x (list_of_seq f n) <=> ?i. i < n /\ x = f i`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[list_of_seq; MEM; MEM_APPEND; LT] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_MAP_PANEL_LIMITED = prove
 (`!n (V:A->bool) G terminal.
     tr_tensor_diagonal_map_panel n V G terminal ==> tr_tensor_diagonal_map_limited V G 0`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_DISK_LIMITED; TR_TENSOR_DIAGONAL_MAP_PANEL_DISK;
    TR_TENSOR_DIAGONAL_MAP_MEM_LIST_OF_SEQ; TR_TENSOR_DIAGONAL_MAP_IN_DART;
    TR_TENSOR_DIAGONAL_MAP_PANEL_TERMINAL_ROOT; TR_TENSOR_DIAGONAL_MAP_PANEL_FLIP_ROOT]);;

(* ------------------------------------------------------------------------- *)
(* Change of names.                                                          *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_MAP_EQUIV_IMAGE = prove
 (`!(V:A->bool) (W:B->bool) e e'.
     tr_tensor_diagonal_equiv V W e e'
     ==> W = IMAGE e V /\ (!x y. x IN V /\ y IN V /\ e x = e y ==> x = y)`,
  SMT_TAC[tr_tensor_diagonal_equiv; IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_MAP_TOTAL_AREA_COMP = prove
 (`!(V:A->bool) (W:B->bool) e e' (u:B#num->real^2).
     tr_tensor_diagonal_equiv V W e e'
     ==> tr_tensor_diagonal_map_total_area V (u o tr_tensor_diagonal_on_dart e) = tr_tensor_diagonal_map_total_area W u`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_EQUIV_IMAGE; tr_tensor_diagonal_map_total_area; SUM_IMAGE;
    SUM_EQ; o_THM; tr_tensor_diagonal_map_vertex_area; tr_tensor_diagonal_on_dart]);;

let TR_TENSOR_DIAGONAL_MAP_MEM_MAP_ON_DART = prove
 (`!(V:A->bool) (W:B->bool) e e' b d.
     tr_tensor_diagonal_equiv V W e e' /\ (!x. MEM x b ==> FST x IN V) /\ FST d IN V
     ==> (MEM (tr_tensor_diagonal_on_dart e d) (MAP (tr_tensor_diagonal_on_dart e) b) <=> MEM d b)`,
  ASM_SMT_TAC[MEM_MAP; tr_tensor_diagonal_on_dart; tr_tensor_diagonal_equiv]);;

let TR_TENSOR_DIAGONAL_MAP_FLOW_RENAME_IFF = prove
 (`!(V:A->bool) (W:B->bool) G e e' b (u:B#num->real^N).
     tr_tensor_diagonal_equiv V W e e' /\ (!d. MEM d b ==> FST d IN V)
     ==> (tr_tensor_diagonal_map_flow W (tr_tensor_diagonal_map_rename G e e') (MAP (tr_tensor_diagonal_on_dart e) b) u <=>
          tr_tensor_diagonal_map_flow V G b (u o tr_tensor_diagonal_on_dart e))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_map_flow] THEN
  MATCH_MP_TAC(TAUT `(a <=> c) /\ (b <=> d) ==> (a /\ b <=> c /\ d)`) THEN CONJ_TAC THENL
   [REWRITE_TAC[o_THM; tr_tensor_diagonal_on_dart] THEN EQ_TAC THEN DISCH_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_equiv];
      X_GEN_TAC `w:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(e':B->A) w`) THEN
      SUBGOAL_THEN `(e':B->A) w IN V /\ (e:A->B) (e' w) = w` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[tr_tensor_diagonal_equiv]; ASM_REWRITE_TAC[]]];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; o_THM; tr_tensor_diagonal_equiv;
      TR_TENSOR_DIAGONAL_MAP_MEM_MAP_ON_DART; tr_tensor_diagonal_on_dart;
      tr_tensor_diagonal_map_rename]]);;

let TR_TENSOR_DIAGONAL_MAP_DISK_RENAME = prove
 (`!(V:A->bool) (W:B->bool) G e e' b.
     tr_tensor_diagonal_equiv V W e e' /\ (!d. MEM d b ==> FST d IN V) /\ tr_tensor_diagonal_map_disk V G b
     ==> tr_tensor_diagonal_map_disk W (tr_tensor_diagonal_map_rename G e e') (MAP (tr_tensor_diagonal_on_dart e) b)`,
  ASM_SMT_TAC[tr_tensor_diagonal_map_disk; TR_TENSOR_DIAGONAL_MAP_FLOW_RENAME_IFF;
    TR_TENSOR_DIAGONAL_MAP_TOTAL_AREA_COMP; MAP_o]);;

let TR_TENSOR_DIAGONAL_MAP_FLOW_CONG = prove
 (`!(V:A->bool) G b (u:A#num->real^N) u'.
     tr_tensor_diagonal_map V G /\ (!d. d IN tr_tensor_diagonal_dart V ==> u' d = u d)
     ==> (tr_tensor_diagonal_map_flow V G b u' <=> tr_tensor_diagonal_map_flow V G b u)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!v. v IN V ==> vsum tr_tensor_diagonal_port (\p. (u':A#num->real^N) (v,p)) =
                               vsum tr_tensor_diagonal_port (\p. u (v,p))` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_port; IN_ELIM_THM; TR_TENSOR_DIAGONAL_MAP_IN_DART];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_map; tr_tensor_diagonal_map_flow]);;

let TR_TENSOR_DIAGONAL_MAP_OPEN_LIFT_RENAME = prove
 (`!(V:A->bool) (W:B->bool) G e e' b.
     tr_tensor_diagonal_map V G /\
     tr_tensor_diagonal_equiv V W e e' /\ (!d. MEM d b ==> FST d IN V) /\ tr_tensor_diagonal_map_open_lift V G b
     ==> tr_tensor_diagonal_map_open_lift W (tr_tensor_diagonal_map_rename G e e') (MAP (tr_tensor_diagonal_on_dart e) b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_map_open_lift; LENGTH_MAP] THEN STRIP_TAC THEN
  X_GEN_TAC `l:(real^2)list` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:(real^2)list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A#num->real^2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(u:A#num->real^2) o tr_tensor_diagonal_on_dart (e':B->A)` THEN
  SUBGOAL_THEN `!d. FST d IN V
                    ==> (((u:A#num->real^2) o tr_tensor_diagonal_on_dart (e':B->A)) o
                         tr_tensor_diagonal_on_dart (e:A->B)) d = u d` ASSUME_TAC THENL
   [ASM_SMT_TAC[o_THM; tr_tensor_diagonal_on_dart; tr_tensor_diagonal_equiv];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_FLOW_RENAME_IFF; TR_TENSOR_DIAGONAL_MAP_FLOW_CONG;
     TR_TENSOR_DIAGONAL_MAP_IN_DART];
    ASM_SMT_TAC[MAP_o; MAP_EQ; ALL_MEM];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_TOTAL_AREA_COMP; tr_tensor_diagonal_map_total_area;
                SUM_EQ; tr_tensor_diagonal_map_vertex_area]]);;

let TR_TENSOR_DIAGONAL_MAP_PANEL_RENAME = prove
 (`!n (V:A->bool) (W:B->bool) G e e' terminal.
     tr_tensor_diagonal_equiv V W e e' /\ tr_tensor_diagonal_map_panel n V G terminal
     ==> tr_tensor_diagonal_map_panel n W (tr_tensor_diagonal_map_rename G e e') (terminal o e')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_map_panel] o
    check (fun th -> fst(strip_comb(concl th)) = `tr_tensor_diagonal_map_panel:num->(A->bool)->(A#num->A#num)->(A->num option)->bool`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_equiv] o
    check (fun th -> fst(strip_comb(concl th)) = `tr_tensor_diagonal_equiv:(A->bool)->(B->bool)->(A->B)->(B->A)->bool`)) THEN
  REWRITE_TAC[tr_tensor_diagonal_map_panel; o_THM] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_RENAME];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_PRECONN_RENAME];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[tr_tensor_diagonal_map_rename; tr_tensor_diagonal_on_dart];
    X_GEN_TAC `r:num->B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\i:num. (e':B->A) ((r:num->B) i)`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`V:A->bool`; `W:B->bool`; `G:A#num->A#num`; `e:A->B`; `e':B->A`;
                   `list_of_seq (\i:num. (e':B->A) ((r:num->B) i),0) n`] TR_TENSOR_DIAGONAL_MAP_DISK_RENAME) THEN
    ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_MEM_LIST_OF_SEQ] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[MAP_LIST_OF_SEQ; LIST_OF_SEQ_EQ_ON; o_THM; tr_tensor_diagonal_on_dart]]);;

(* ------------------------------------------------------------------------- *)
(* Join.                                                                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_map_embed_dart = new_definition
 `tr_tensor_diagonal_map_embed_dart (i:K) (d:A#num) = ((i,FST d),SND d)`;;

let tr_tensor_diagonal_map_embed_stub = new_definition
 `tr_tensor_diagonal_map_embed_stub (stub:K->S->A#num) (x:K#S) =
    tr_tensor_diagonal_map_embed_dart (FST x) (stub (FST x) (SND x))`;;

let tr_tensor_diagonal_map_join_flip = new_definition
 `tr_tensor_diagonal_map_join_flip (G:K->A#num->A#num) (stub:K->S->A#num) (Bs:K->S->bool)
                   (wir:K#S->K#S) (d:(K#A)#num) =
    if ?s. s IN Bs (FST (FST d)) /\ stub (FST (FST d)) s = (SND (FST d),SND d)
    then tr_tensor_diagonal_map_embed_stub stub
           (wir (FST (FST d),
                 @s. s IN Bs (FST (FST d)) /\
                     stub (FST (FST d)) s = (SND (FST d),SND d)))
    else tr_tensor_diagonal_map_embed_dart (FST (FST d))
           (G (FST (FST d)) (SND (FST d),SND d))`;;

let tr_tensor_diagonal_map_join = new_definition
 `tr_tensor_diagonal_map_join (G:K->A#num->A#num) (stub:K->S->A#num) (Bs:K->S->bool)
              (wir:K#S->K#S) = tr_tensor_diagonal_map_join_flip G stub Bs wir`;;

let tr_tensor_diagonal_map_join_data = new_definition
 `tr_tensor_diagonal_map_join_data (Ix:K->bool) (V:K->A->bool) (G:K->A#num->A#num)
                   (Bs:K->S->bool) (stub:K->S->A#num) (wir:K#S->K#S) <=>
    (!i. i IN Ix ==> tr_tensor_diagonal_map (V i) (G i)) /\
    (!i s. i IN Ix /\ s IN Bs i
           ==> stub i s IN tr_tensor_diagonal_dart (V i) /\ G i (stub i s) = stub i s) /\
    (!i s t. i IN Ix /\ s IN Bs i /\ t IN Bs i /\ stub i s = stub i t ==> s = t) /\
    (!x. x IN tr_tensor_diagonal_sigma Ix Bs ==> wir x IN tr_tensor_diagonal_sigma Ix Bs /\ wir (wir x) = x)`;;

let TR_TENSOR_DIAGONAL_MAP_IN_SIGMA = prove
 (`!(Ix:K->bool) (V:K->A->bool) x. x IN tr_tensor_diagonal_sigma Ix V <=> FST x IN Ix /\ SND x IN V (FST x)`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_sigma; IN_ELIM_THM; PAIR_EQ] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_MAP_EMBED_DART_IN = prove
 (`!(Ix:K->bool) (V:K->A->bool) i d.
     tr_tensor_diagonal_map_embed_dart i d IN tr_tensor_diagonal_dart (tr_tensor_diagonal_sigma Ix V) <=>
     i IN Ix /\ d IN tr_tensor_diagonal_dart (V i)`,
  REWRITE_TAC[tr_tensor_diagonal_map_embed_dart; TR_TENSOR_DIAGONAL_MAP_IN_DART;
              TR_TENSOR_DIAGONAL_MAP_IN_SIGMA] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_MAP_DART_CASES = prove
 (`!(Ix:K->bool) (V:K->A->bool) P.
     (!i d. i IN Ix /\ d IN tr_tensor_diagonal_dart (V i) ==> P (tr_tensor_diagonal_map_embed_dart i d))
     ==> !d. d IN tr_tensor_diagonal_dart (tr_tensor_diagonal_sigma Ix V) ==> P d`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`FST(FST(d:(K#A)#num))`; `(SND(FST(d:(K#A)#num)),SND d)`]) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA;
              tr_tensor_diagonal_map_embed_dart]);;

let TR_TENSOR_DIAGONAL_MAP_STUB_CASES = prove
 (`!(Ix:K->bool) (V:K->A->bool) (Bs:K->S->bool) stub P.
     (!x. x IN tr_tensor_diagonal_sigma Ix Bs ==> P (tr_tensor_diagonal_map_embed_stub stub x)) /\
     (!i d. i IN Ix /\ d IN tr_tensor_diagonal_dart (V i) /\ ~(?s. s IN Bs i /\ stub i s = d)
            ==> P (tr_tensor_diagonal_map_embed_dart i d))
     ==> !d. d IN tr_tensor_diagonal_dart (tr_tensor_diagonal_sigma Ix V) ==> P d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_DART_CASES THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `?s. s IN (Bs:K->S->bool) i /\ stub i s = (d:A#num)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `s:S` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(i:K,s:S)`) THEN
    ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_IN_SIGMA; tr_tensor_diagonal_map_embed_stub];
    ASM_SIMP_TAC[]]);;

let TR_TENSOR_DIAGONAL_MAP_JOIN_FLIP_STUB = prove
 (`!(Ix:K->bool) (V:K->A->bool) G (Bs:K->S->bool) stub wir x.
     tr_tensor_diagonal_map_join_data Ix V G Bs stub wir /\ x IN tr_tensor_diagonal_sigma Ix Bs
     ==> tr_tensor_diagonal_map_join G stub Bs wir (tr_tensor_diagonal_map_embed_stub stub x) =
         tr_tensor_diagonal_map_embed_stub stub (wir x)`,
  REWRITE_TAC[FORALL_PAIR_THM; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA] THEN
  MAP_EVERY X_GEN_TAC [`Ix:K->bool`; `V:K->A->bool`; `G:K->A#num->A#num`; `Bs:K->S->bool`;
                       `stub:K->S->A#num`; `wir:K#S->K#S`; `i:K`; `s:S`] THEN
  REWRITE_TAC[tr_tensor_diagonal_map_join_data] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_map_join; tr_tensor_diagonal_map_join_flip;
              tr_tensor_diagonal_map_embed_stub; tr_tensor_diagonal_map_embed_dart] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_MAP_JOIN_FLIP_OTHER = prove
 (`!(Ix:K->bool) (V:K->A->bool) G (Bs:K->S->bool) stub wir i d.
     tr_tensor_diagonal_map_join_data Ix V G Bs stub wir /\ i IN Ix /\ d IN tr_tensor_diagonal_dart (V i) /\
     ~(?s. s IN Bs i /\ stub i s = d)
     ==> tr_tensor_diagonal_map_join G stub Bs wir (tr_tensor_diagonal_map_embed_dart i d) =
         tr_tensor_diagonal_map_embed_dart i (G i d)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_map_join; tr_tensor_diagonal_map_join_flip;
               tr_tensor_diagonal_map_embed_dart]);;

let TR_TENSOR_DIAGONAL_MAP_JOIN_DATA_FACTS = prove
 (`!(Ix:K->bool) (V:K->A->bool) G (Bs:K->S->bool) stub wir.
     tr_tensor_diagonal_map_join_data Ix V G Bs stub wir
     ==> (!i. i IN Ix ==> tr_tensor_diagonal_map (V i) (G i)) /\
         (!i s. i IN Ix /\ s IN Bs i
                ==> stub i s IN tr_tensor_diagonal_dart (V i) /\ G i (stub i s) = stub i s) /\
         (!x. x IN tr_tensor_diagonal_sigma Ix Bs
              ==> wir x IN tr_tensor_diagonal_sigma Ix Bs /\ wir (wir x) = x)`,
  SIMP_TAC[tr_tensor_diagonal_map_join_data]);;

let TR_TENSOR_DIAGONAL_MAP_JOIN = prove
 (`!(Ix:K->bool) (V:K->A->bool) G (Bs:K->S->bool) stub wir.
     tr_tensor_diagonal_map_join_data Ix V G Bs stub wir
     ==> tr_tensor_diagonal_map (tr_tensor_diagonal_sigma Ix V) (tr_tensor_diagonal_map_join G stub Bs wir)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MAP_JOIN_DATA_FACTS) THEN
  REWRITE_TAC[tr_tensor_diagonal_map] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_STUB_CASES THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_JOIN_FLIP_STUB; tr_tensor_diagonal_map_embed_stub;
    TR_TENSOR_DIAGONAL_MAP_EMBED_DART_IN; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA; tr_tensor_diagonal_map;
    TR_TENSOR_DIAGONAL_MAP_JOIN_FLIP_OTHER]);;

let TR_TENSOR_DIAGONAL_MAP_WIRING_REACH_RULES,TR_TENSOR_DIAGONAL_MAP_WIRING_REACH_INDUCT,TR_TENSOR_DIAGONAL_MAP_WIRING_REACH_CASES =
  new_inductive_definition
 `(!i. tr_tensor_diagonal_map_wiring_reach (Bs:K->S->bool) (wir:K#S->K#S) i i) /\
  (!i j s. tr_tensor_diagonal_map_wiring_reach Bs wir i j /\ s IN Bs j
           ==> tr_tensor_diagonal_map_wiring_reach Bs wir i (FST (wir (j,s))))`;;

let TR_TENSOR_DIAGONAL_MAP_JOIN_INNER = prove
 (`!(Ix:K->bool) (V:K->A->bool) G (Bs:K->S->bool) stub wir i x y.
     tr_tensor_diagonal_map_join_data Ix V G Bs stub wir /\ i IN Ix /\ x IN V i /\
     tr_tensor_diagonal_map_reach (G i) x y
     ==> tr_tensor_diagonal_map_reach (tr_tensor_diagonal_map_join G stub Bs wir) (i,x) (i,y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MAP_JOIN_DATA_FACTS) THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_REACH_MAP THEN MAP_EVERY EXISTS_TAC [`(V:K->A->bool) i`;
    `(G:K->A#num->A#num) i`] THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `d:A#num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `?s. s IN (Bs:K->S->bool) i /\ (stub:K->S->A#num) i s = d` THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_REACH_REFL];
    MP_TAC(ISPECL [`tr_tensor_diagonal_map_join (G:K->A#num->A#num) (stub:K->S->A#num) Bs wir`;
                   `tr_tensor_diagonal_map_embed_dart (i:K) (d:A#num)`] TR_TENSOR_DIAGONAL_MAP_REACH_FLIP) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_map_embed_dart;
                TR_TENSOR_DIAGONAL_MAP_JOIN_FLIP_OTHER]]);;

let TR_TENSOR_DIAGONAL_MAP_JOIN_STEP = prove
 (`!(Ix:K->bool) (V:K->A->bool) G (Bs:K->S->bool) stub wir.
     tr_tensor_diagonal_map_join_data Ix V G Bs stub wir
     ==> !d. d IN tr_tensor_diagonal_dart (tr_tensor_diagonal_sigma Ix V)
             ==> !k. tr_tensor_diagonal_map_wiring_reach Bs wir k (FST (FST d))
                     ==> tr_tensor_diagonal_map_wiring_reach Bs wir k
                           (FST (FST (tr_tensor_diagonal_map_join G stub Bs wir d)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_STUB_CASES THEN
  MAP_EVERY EXISTS_TAC [`Bs:K->S->bool`; `stub:K->S->A#num`] THEN ASM_SIMP_TAC[FORALL_PAIR_THM;
    TR_TENSOR_DIAGONAL_MAP_JOIN_FLIP_STUB; tr_tensor_diagonal_map_embed_stub;
    tr_tensor_diagonal_map_embed_dart; TR_TENSOR_DIAGONAL_MAP_WIRING_REACH_RULES;
    TR_TENSOR_DIAGONAL_MAP_IN_SIGMA; TR_TENSOR_DIAGONAL_MAP_JOIN_FLIP_OTHER]);;

let TR_TENSOR_DIAGONAL_MAP_JOIN_REACH_WIRING = prove
 (`!(Ix:K->bool) (V:K->A->bool) G (Bs:K->S->bool) stub wir x y.
     tr_tensor_diagonal_map_join_data Ix V G Bs stub wir /\ x IN tr_tensor_diagonal_sigma Ix V /\
     tr_tensor_diagonal_map_reach (tr_tensor_diagonal_map_join G stub Bs wir) x y
     ==> tr_tensor_diagonal_map_wiring_reach Bs wir (FST x) (FST y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_map_join (G:K->A#num->A#num) (stub:K->S->A#num) Bs wir`;
                 `x:K#A`; `y:K#A`;
                 `\z:K#A. z IN tr_tensor_diagonal_sigma Ix V /\
                          tr_tensor_diagonal_map_wiring_reach (Bs:K->S->bool) wir (FST (x:K#A)) (FST z)`]
                TR_TENSOR_DIAGONAL_MAP_REACH_INDUCT) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_WIRING_REACH_RULES; TR_TENSOR_DIAGONAL_MAP_JOIN;
    TR_TENSOR_DIAGONAL_MAP_FLIP_IN; TR_TENSOR_DIAGONAL_MAP_JOIN_STEP;
    TR_TENSOR_DIAGONAL_MAP_IN_DART]);;

let TR_TENSOR_DIAGONAL_MAP_WIRING_REACH_JOIN = prove
 (`!(Ix:K->bool) (V:K->A->bool) G (Bs:K->S->bool) stub wir.
     tr_tensor_diagonal_map_join_data Ix V G Bs stub wir /\
     (!i. i IN Ix ==> tr_tensor_diagonal_map_preconn (V i) (G i))
     ==> !i j. tr_tensor_diagonal_map_wiring_reach Bs wir i j
               ==> i IN Ix
                   ==> j IN Ix /\
                       !x y. x IN V i /\ y IN V j
                             ==> tr_tensor_diagonal_map_reach
                                   (tr_tensor_diagonal_map_join G stub Bs wir) (i,x) (j,y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MAP_JOIN_DATA_FACTS) THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_WIRING_REACH_INDUCT THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_JOIN_INNER; tr_tensor_diagonal_map_preconn];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(j:K,s:S) IN tr_tensor_diagonal_sigma Ix Bs` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_IN_SIGMA]; ALL_TAC] THEN
  SUBGOAL_THEN `FST((wir:K#S->K#S) (j,s)) IN Ix /\ SND(wir (j,s)) IN (Bs:K->S->bool) (FST (wir (j,s)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_SIGMA]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `k = FST((wir:K#S->K#S) (j,s))` THEN
  ABBREV_TAC `t = SND((wir:K#S->K#S) (j,s))` THEN
  SUBGOAL_THEN `(stub:K->S->A#num) j s IN tr_tensor_diagonal_dart (V j) /\
                stub k t IN tr_tensor_diagonal_dart (V k)` MP_TAC THENL
   [ASM_SMT_TAC[]; REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART] THEN STRIP_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_REACH_TRANS THEN
  EXISTS_TAC `(j:K, FST((stub:K->S->A#num) j s))` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_REACH_TRANS THEN
  EXISTS_TAC `(k:K, FST((stub:K->S->A#num) k t))` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`tr_tensor_diagonal_map_join (G:K->A#num->A#num) (stub:K->S->A#num) Bs wir`;
                   `tr_tensor_diagonal_map_embed_stub (stub:K->S->A#num) (j:K,s:S)`]
                  TR_TENSOR_DIAGONAL_MAP_REACH_FLIP) THEN
    ASM_SMT_TAC[tr_tensor_diagonal_map_embed_stub; tr_tensor_diagonal_map_embed_dart;
                TR_TENSOR_DIAGONAL_MAP_JOIN_FLIP_STUB];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_JOIN_INNER; tr_tensor_diagonal_map_preconn]]);;

let TR_TENSOR_DIAGONAL_MAP_JOIN_PRECONN_IFF = prove
 (`!(Ix:K->bool) (V:K->A->bool) G (Bs:K->S->bool) stub wir.
     tr_tensor_diagonal_map_join_data Ix V G Bs stub wir /\
     (!i. i IN Ix ==> ~(V i = {})) /\
     (!i. i IN Ix ==> tr_tensor_diagonal_map_preconn (V i) (G i))
     ==> (tr_tensor_diagonal_map_preconn (tr_tensor_diagonal_sigma Ix V) (tr_tensor_diagonal_map_join G stub Bs wir) <=>
          !i j. i IN Ix /\ j IN Ix ==> tr_tensor_diagonal_map_wiring_reach Bs wir i j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_map_preconn] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `?x:A. x IN V (i:K)` (X_CHOOSE_TAC `x:A`) THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `?y:A. y IN V (j:K)` (X_CHOOSE_TAC `y:A`) THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`Ix:K->bool`; `V:K->A->bool`; `G:K->A#num->A#num`; `Bs:K->S->bool`;
                   `stub:K->S->A#num`; `wir:K#S->K#S`; `(i:K,x:A)`; `(j:K,y:A)`]
                  TR_TENSOR_DIAGONAL_MAP_JOIN_REACH_WIRING) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_SIGMA];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_SIGMA;
      TR_TENSOR_DIAGONAL_MAP_WIRING_REACH_JOIN]]);;

let TR_TENSOR_DIAGONAL_MAP_TOTAL_AREA_SIGMA = prove
 (`!(Ix:K->bool) (V:K->A->bool) (u:(K#A)#num->real^2).
     FINITE Ix /\ (!i. i IN Ix ==> FINITE (V i))
     ==> tr_tensor_diagonal_map_total_area (tr_tensor_diagonal_sigma Ix V) u =
         sum Ix (\i. tr_tensor_diagonal_map_total_area (V i) (u o tr_tensor_diagonal_map_embed_dart i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_map_total_area] THEN
  ASM_SIMP_TAC[SUM_SUM_PRODUCT] THEN REWRITE_TAC[tr_tensor_diagonal_sigma] THEN
  MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_map_vertex_area; o_THM;
    tr_tensor_diagonal_map_embed_dart]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_NODUP = prove
 (`!(f:num->A) n. (!i j. i < n /\ j < n /\ f i = f j ==> i = j)
                  ==> tr_tensor_diagonal_list_nodup (list_of_seq f n)`,
  GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_list_nodup] THEN INDUCT_TAC THEN
  REWRITE_TAC[list_of_seq; PAIRWISE] THEN DISCH_TAC THEN
  REWRITE_TAC[PAIRWISE_APPEND; PAIRWISE; ALL; MEM; TR_TENSOR_DIAGONAL_MAP_MEM_LIST_OF_SEQ] THEN
  ASM_SMT_TAC[]);;

(* The ports of a vertex.                                                    *)

let TR_TENSOR_DIAGONAL_DISK_EULER_PORT = prove
 (`tr_tensor_diagonal_port = {0,1,2,3}`,
  REWRITE_TAC[tr_tensor_diagonal_port; EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    ARITH_TAC);;

let TR_TENSOR_DIAGONAL_DISK_EULER_PORT_SUM = prove
 (`!f. sum tr_tensor_diagonal_port f = f 0 + f 1 + f 2 + f 3`,
  GEN_TAC THEN SIMP_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_PORT; SUM_CLAUSES; FINITE_INSERT;
    FINITE_EMPTY] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN REAL_ARITH_TAC);;
