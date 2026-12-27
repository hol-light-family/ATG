(* ------------------------------------------------------------------------- *)
(* Substitution in panels: windows are connected pieces of a panel with      *)
(* numbered cut darts (stubs) and terminals; a substitution replaces a       *)
(* terminal free window that has the open lift property by a disk with the   *)
(* same stubs; gluing a family of windows along a fixed wiring of the stubs, *)
(* simultaneous substitution preserves the panel condition                   *)
(* (TR_TENSOR_DIAGONAL_WINDOW_GLUE_SUBS).                                    *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_disk.ml and            *)
(* Tensor/tr_tensor_diagonal_disk_basic.ml):                                 *)
(* - A window is a record (V, G, stub, terminal) over a vertex type A (type  *)
(*   (A)tr_tensor_diagonal_window; the components                            *)
(*   tr_tensor_diagonal_window_V and tr_tensor_diagonal_window_G have a      *)
(*   capital letter); the validity tr_tensor_diagonal_window b k W collects  *)
(*   the conditions (finite and nonempty V, map, connected, injective fixed  *)
(*   stubs on the numbers below k, terminal values below b, fixed and        *)
(*   separated terminal darts).                                              *)
(* - Windows that are compared or substituted have the same vertex type A:   *)
(*   windows with other vertex types are first embedded in a common type     *)
(*   (TR_TENSOR_DIAGONAL_WINDOW_RENAME transports a window, its open lift    *)
(*   and disk properties along a bijection).                                 *)
(*   tr_tensor_diagonal_window_subs is the disjunction of equality and the   *)
(*   replacement condition.                                                  *)
(* - A family of windows is W : I->(A)tr_tensor_diagonal_window on an index  *)
(*   set Ix with arities k : I->num; the stubs are                           *)
(*   tr_tensor_diagonal_window_stubs Ix k, the vertex set is                 *)
(*   tr_tensor_diagonal_window_vert Ix W (tagged unions), the wiring is a    *)
(*   function wir with tr_tensor_diagonal_window_wiring Ix k wir (an         *)
(*   involution of the stubs). tr_tensor_diagonal_window_glue takes the      *)
(*   arities k.                                                              *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_disk_basic.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Windows and substitutions.                                                *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_window_INDUCT,tr_tensor_diagonal_window_RECURSION = define_type
 "tr_tensor_diagonal_window =
    tr_tensor_diagonal_mk_window (A->bool) (A#num->A#num) (num->A#num) (A->num option)";;

let tr_tensor_diagonal_window_V = define
 `tr_tensor_diagonal_window_V (tr_tensor_diagonal_mk_window (V:A->bool) G st tm) = V`;;

let tr_tensor_diagonal_window_G = define
 `tr_tensor_diagonal_window_G (tr_tensor_diagonal_mk_window (V:A->bool) G st tm) = G`;;

let tr_tensor_diagonal_window_stub = define
 `tr_tensor_diagonal_window_stub (tr_tensor_diagonal_mk_window (V:A->bool) G st tm) = st`;;

let tr_tensor_diagonal_window_terminal = define
 `tr_tensor_diagonal_window_terminal (tr_tensor_diagonal_mk_window (V:A->bool) G st tm) = tm`;;

let tr_tensor_diagonal_window = new_definition
 `tr_tensor_diagonal_window b k (W:(A)tr_tensor_diagonal_window) <=>
    FINITE (tr_tensor_diagonal_window_V W) /\ ~(tr_tensor_diagonal_window_V W = {}) /\
    tr_tensor_diagonal_map (tr_tensor_diagonal_window_V W) (tr_tensor_diagonal_window_G W) /\
    tr_tensor_diagonal_map_preconn (tr_tensor_diagonal_window_V W) (tr_tensor_diagonal_window_G W) /\
    (!s. s < k ==> tr_tensor_diagonal_window_stub W s IN tr_tensor_diagonal_dart (tr_tensor_diagonal_window_V W)) /\
    (!s s'. s < k /\ s' < k /\ tr_tensor_diagonal_window_stub W s = tr_tensor_diagonal_window_stub W s' ==> s = s') /\
    (!s. s < k ==> tr_tensor_diagonal_window_G W (tr_tensor_diagonal_window_stub W s) = tr_tensor_diagonal_window_stub W s) /\
    (!v t. v IN tr_tensor_diagonal_window_V W /\ tr_tensor_diagonal_window_terminal W v = SOME t ==> t < b) /\
    (!v. v IN tr_tensor_diagonal_window_V W /\ ~(tr_tensor_diagonal_window_terminal W v = NONE)
         ==> tr_tensor_diagonal_window_G W (v,0) = (v,0)) /\
    (!v. v IN tr_tensor_diagonal_window_V W /\ ~(tr_tensor_diagonal_window_terminal W v = NONE)
         ==> !s. s < k ==> ~(tr_tensor_diagonal_window_stub W s = (v,0)))`;;

let tr_tensor_diagonal_window_subs = new_definition
 `tr_tensor_diagonal_window_subs k (old:(A)tr_tensor_diagonal_window) nw <=>
    nw = old \/
    ((!v. v IN tr_tensor_diagonal_window_V old ==> tr_tensor_diagonal_window_terminal old v = NONE) /\
     (!v. v IN tr_tensor_diagonal_window_V nw ==> tr_tensor_diagonal_window_terminal nw v = NONE) /\
     tr_tensor_diagonal_map_open_lift (tr_tensor_diagonal_window_V old) (tr_tensor_diagonal_window_G old)
       (list_of_seq (tr_tensor_diagonal_window_stub old) k) /\
     tr_tensor_diagonal_map_disk (tr_tensor_diagonal_window_V nw) (tr_tensor_diagonal_window_G nw)
       (list_of_seq (tr_tensor_diagonal_window_stub nw) k))`;;

let TR_TENSOR_DIAGONAL_WINDOW_SUBS_EXISTS_IFF = prove
 (`!k (old:(A)tr_tensor_diagonal_window) nw t.
     tr_tensor_diagonal_window_subs k old nw
     ==> ((?v. v IN tr_tensor_diagonal_window_V nw /\ tr_tensor_diagonal_window_terminal nw v = SOME t) <=>
          (?v. v IN tr_tensor_diagonal_window_V old /\ tr_tensor_diagonal_window_terminal old v = SOME t))`,
  SMT_TAC[tr_tensor_diagonal_window_subs]);;

let TR_TENSOR_DIAGONAL_WINDOW_SUBS_UNIQUE = prove
 (`!k (old:(A)tr_tensor_diagonal_window) nw t.
     tr_tensor_diagonal_window_subs k old nw /\
     (!v w. v IN tr_tensor_diagonal_window_V old /\ w IN tr_tensor_diagonal_window_V old /\
            tr_tensor_diagonal_window_terminal old v = SOME t /\ tr_tensor_diagonal_window_terminal old w = SOME t
            ==> v = w)
     ==> !v w. v IN tr_tensor_diagonal_window_V nw /\ w IN tr_tensor_diagonal_window_V nw /\
               tr_tensor_diagonal_window_terminal nw v = SOME t /\ tr_tensor_diagonal_window_terminal nw w = SOME t
               ==> v = w`,
  SMT_TAC[tr_tensor_diagonal_window_subs]);;

(* Renaming a window along a bijection of its vertex set (to put windows of  *)
(* different vertex types into a common type).                               *)

let tr_tensor_diagonal_window_rename = new_definition
 `tr_tensor_diagonal_window_rename (W:(A)tr_tensor_diagonal_window) (X:B->bool) (e:A->B) (e':B->A) =
    tr_tensor_diagonal_mk_window X (tr_tensor_diagonal_map_rename (tr_tensor_diagonal_window_G W) e e')
      (\s. tr_tensor_diagonal_on_dart e (tr_tensor_diagonal_window_stub W s))
      (\x. tr_tensor_diagonal_window_terminal W (e' x))`;;

let TR_TENSOR_DIAGONAL_WINDOW_RENAME = prove
 (`!b k (W:(A)tr_tensor_diagonal_window) (X:B->bool) e e'.
     tr_tensor_diagonal_window b k W /\ tr_tensor_diagonal_equiv (tr_tensor_diagonal_window_V W) X e e'
     ==> tr_tensor_diagonal_window b k (tr_tensor_diagonal_window_rename W X e e') /\
         (tr_tensor_diagonal_map_open_lift (tr_tensor_diagonal_window_V W) (tr_tensor_diagonal_window_G W)
            (list_of_seq (tr_tensor_diagonal_window_stub W) k)
          ==> tr_tensor_diagonal_map_open_lift X
                (tr_tensor_diagonal_window_G (tr_tensor_diagonal_window_rename W X e e'))
                (list_of_seq (tr_tensor_diagonal_window_stub (tr_tensor_diagonal_window_rename W X e e')) k)) /\
         (tr_tensor_diagonal_map_disk (tr_tensor_diagonal_window_V W) (tr_tensor_diagonal_window_G W)
            (list_of_seq (tr_tensor_diagonal_window_stub W) k)
          ==> tr_tensor_diagonal_map_disk X
                (tr_tensor_diagonal_window_G (tr_tensor_diagonal_window_rename W X e e'))
                (list_of_seq (tr_tensor_diagonal_window_stub (tr_tensor_diagonal_window_rename W X e e')) k))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[tr_tensor_diagonal_window; tr_tensor_diagonal_equiv] th)) THEN
  REWRITE_TAC[tr_tensor_diagonal_window_rename; tr_tensor_diagonal_window_G;
              tr_tensor_diagonal_window_stub] THEN
  SUBGOAL_THEN `list_of_seq (\s. tr_tensor_diagonal_on_dart (e:A->B)
                   (tr_tensor_diagonal_window_stub (W:(A)tr_tensor_diagonal_window) s)) k =
                MAP (tr_tensor_diagonal_on_dart e) (list_of_seq (tr_tensor_diagonal_window_stub W) k)`
    SUBST1_TAC THENL
   [REWRITE_TAC[MAP_LIST_OF_SEQ; o_DEF]; ALL_TAC] THEN
  SUBGOAL_THEN `!d. MEM d (list_of_seq (tr_tensor_diagonal_window_stub (W:(A)tr_tensor_diagonal_window)) k)
                    ==> FST d IN tr_tensor_diagonal_window_V W` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_MEM_LIST_OF_SEQ; TR_TENSOR_DIAGONAL_MAP_IN_DART];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_window; tr_tensor_diagonal_window_V; tr_tensor_diagonal_window_G;
              tr_tensor_diagonal_window_stub; tr_tensor_diagonal_window_terminal] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_EQUIV_IMAGE; FINITE_IMAGE];
    ASM_SMT_TAC[];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_RENAME];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_PRECONN_RENAME];
    ASM_SMT_TAC[tr_tensor_diagonal_on_dart; TR_TENSOR_DIAGONAL_MAP_IN_DART];
    ASM_SMT_TAC[tr_tensor_diagonal_on_dart; TR_TENSOR_DIAGONAL_MAP_IN_DART];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_RENAME_FLIP_APPLY; TR_TENSOR_DIAGONAL_MAP_IN_DART;
                tr_tensor_diagonal_on_dart];
    ASM_MESON_TAC[];
    ASM_SMT_TAC[tr_tensor_diagonal_map_rename; tr_tensor_diagonal_on_dart];
    ASM_SMT_TAC[tr_tensor_diagonal_on_dart; TR_TENSOR_DIAGONAL_MAP_IN_DART];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_OPEN_LIFT_RENAME];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_DISK_RENAME]]);;

(* ------------------------------------------------------------------------- *)
(* Gluing a family of windows.                                               *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_window_stubs = new_definition
 `tr_tensor_diagonal_window_stubs (Ix:I->bool) (k:I->num) =
    tr_tensor_diagonal_sigma Ix (\i. {s:num | s < k i})`;;

let tr_tensor_diagonal_window_wiring = new_definition
 `tr_tensor_diagonal_window_wiring (Ix:I->bool) (k:I->num) (wir:I#num->I#num) <=>
    !x. x IN tr_tensor_diagonal_window_stubs Ix k
        ==> wir x IN tr_tensor_diagonal_window_stubs Ix k /\ wir (wir x) = x`;;

let tr_tensor_diagonal_window_vert = new_definition
 `tr_tensor_diagonal_window_vert (Ix:I->bool) (W:I->(A)tr_tensor_diagonal_window) =
    tr_tensor_diagonal_sigma Ix (\i. tr_tensor_diagonal_window_V (W i))`;;

let tr_tensor_diagonal_window_glue = new_definition
 `tr_tensor_diagonal_window_glue (k:I->num) (W:I->(A)tr_tensor_diagonal_window) (wir:I#num->I#num) =
    tr_tensor_diagonal_map_join (\i. tr_tensor_diagonal_window_G (W i)) (\i. tr_tensor_diagonal_window_stub (W i))
      (\i. {s:num | s < k i}) wir`;;

let tr_tensor_diagonal_window_terminals = new_definition
 `tr_tensor_diagonal_window_terminals (W:I->(A)tr_tensor_diagonal_window) (v:I#A) =
    tr_tensor_diagonal_window_terminal (W (FST v)) (SND v)`;;

let tr_tensor_diagonal_window_embed_stub = new_definition
 `tr_tensor_diagonal_window_embed_stub (W:I->(A)tr_tensor_diagonal_window) =
    tr_tensor_diagonal_map_embed_stub (\i. tr_tensor_diagonal_window_stub (W i))`;;

(* The join data of a glued family of windows.                               *)

let TR_TENSOR_DIAGONAL_DISK_WINDOW_JOIN_DATA = prove
 (`!b (Ix:I->bool) k (W:I->(A)tr_tensor_diagonal_window) wir.
     (!i. i IN Ix ==> tr_tensor_diagonal_window b (k i) (W i)) /\ tr_tensor_diagonal_window_wiring Ix k wir
     ==> tr_tensor_diagonal_map_join_data Ix (\i. tr_tensor_diagonal_window_V (W i))
           (\i. tr_tensor_diagonal_window_G (W i)) (\i. {s:num | s < k i})
           (\i. tr_tensor_diagonal_window_stub (W i)) wir`,
  SMT_TAC[tr_tensor_diagonal_map_join_data; tr_tensor_diagonal_window;
          tr_tensor_diagonal_window_wiring; tr_tensor_diagonal_window_stubs]);;

let TR_TENSOR_DIAGONAL_DISK_WINDOW_JD_TAC =
  MP_TAC(ISPECL [`b:num`; `Ix:I->bool`; `k:I->num`; `W:I->(A)tr_tensor_diagonal_window`; `wir:I#num->I#num`]
    TR_TENSOR_DIAGONAL_DISK_WINDOW_JOIN_DATA) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC;;


(* The glued map is a map on the disjoint union of the windows.              *)

let TR_TENSOR_DIAGONAL_WINDOW_GLUE_MAP = prove
 (`!b (Ix:I->bool) k (W:I->(A)tr_tensor_diagonal_window) wir.
     (!i. i IN Ix ==> tr_tensor_diagonal_window b (k i) (W i)) /\ tr_tensor_diagonal_window_wiring Ix k wir
     ==> tr_tensor_diagonal_map (tr_tensor_diagonal_window_vert Ix W) (tr_tensor_diagonal_window_glue k W wir)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN TR_TENSOR_DIAGONAL_DISK_WINDOW_JD_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_window_vert; tr_tensor_diagonal_window_glue] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_JOIN THEN ASM_REWRITE_TAC[]);;

let TR_TENSOR_DIAGONAL_WINDOW_FLIP_STUB = prove
 (`!b (Ix:I->bool) k (W:I->(A)tr_tensor_diagonal_window) wir x.
     (!i. i IN Ix ==> tr_tensor_diagonal_window b (k i) (W i)) /\ tr_tensor_diagonal_window_wiring Ix k wir /\
     x IN tr_tensor_diagonal_window_stubs Ix k
     ==> tr_tensor_diagonal_window_glue k W wir (tr_tensor_diagonal_window_embed_stub W x) =
         tr_tensor_diagonal_window_embed_stub W (wir x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN TR_TENSOR_DIAGONAL_DISK_WINDOW_JD_TAC THEN
  ASM_SMT_TAC[tr_tensor_diagonal_window_glue; tr_tensor_diagonal_window_embed_stub;
              TR_TENSOR_DIAGONAL_MAP_JOIN_FLIP_STUB; tr_tensor_diagonal_window_stubs]);;

let TR_TENSOR_DIAGONAL_WINDOW_FLIP_OTHER = prove
 (`!b (Ix:I->bool) k (W:I->(A)tr_tensor_diagonal_window) wir i d.
     (!i. i IN Ix ==> tr_tensor_diagonal_window b (k i) (W i)) /\ tr_tensor_diagonal_window_wiring Ix k wir /\
     i IN Ix /\ d IN tr_tensor_diagonal_dart (tr_tensor_diagonal_window_V (W i)) /\
     ~(?s. s < k i /\ tr_tensor_diagonal_window_stub (W i) s = d)
     ==> tr_tensor_diagonal_window_glue k W wir (tr_tensor_diagonal_map_embed_dart i d) =
         tr_tensor_diagonal_map_embed_dart i (tr_tensor_diagonal_window_G (W i) d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN TR_TENSOR_DIAGONAL_DISK_WINDOW_JD_TAC THEN
  ASM_SMT_TAC[tr_tensor_diagonal_window_glue; TR_TENSOR_DIAGONAL_MAP_JOIN_FLIP_OTHER]);;

let TR_TENSOR_DIAGONAL_WINDOW_FLIP_TERM = prove
 (`!b (Ix:I->bool) k (W:I->(A)tr_tensor_diagonal_window) wir v.
     (!i. i IN Ix ==> tr_tensor_diagonal_window b (k i) (W i)) /\ tr_tensor_diagonal_window_wiring Ix k wir /\
     v IN tr_tensor_diagonal_window_vert Ix W /\ ~(tr_tensor_diagonal_window_terminals W v = NONE)
     ==> tr_tensor_diagonal_window_glue k W wir (v,0) = (v,0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_window_vert; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA; tr_tensor_diagonal_window_terminals] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_window b (k (FST v)) ((W:I->(A)tr_tensor_diagonal_window) (FST(v:I#A)))` MP_TAC THENL
   [ASM_MESON_TAC[]; REWRITE_TAC[tr_tensor_diagonal_window] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `(v:I#A,0) = tr_tensor_diagonal_map_embed_dart (FST v) (SND v,0)` SUBST1_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_map_embed_dart]; ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_WINDOW_FLIP_OTHER; TR_TENSOR_DIAGONAL_MAP_IN_DART]);;

let TR_TENSOR_DIAGONAL_WINDOW_GLUE_PRECONN_IFF = prove
 (`!b (Ix:I->bool) k (W:I->(A)tr_tensor_diagonal_window) wir.
     (!i. i IN Ix ==> tr_tensor_diagonal_window b (k i) (W i)) /\ tr_tensor_diagonal_window_wiring Ix k wir
     ==> (tr_tensor_diagonal_map_preconn (tr_tensor_diagonal_window_vert Ix W) (tr_tensor_diagonal_window_glue k W wir) <=>
          !i j. i IN Ix /\ j IN Ix ==> tr_tensor_diagonal_map_wiring_reach (\i. {s:num | s < k i}) wir i j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN TR_TENSOR_DIAGONAL_DISK_WINDOW_JD_TAC THEN
  ASM_SMT_TAC[tr_tensor_diagonal_window_vert; tr_tensor_diagonal_window_glue;
    TR_TENSOR_DIAGONAL_MAP_JOIN_PRECONN_IFF; tr_tensor_diagonal_window]);;

(* Proof tools for simultaneous substitution                                 *)
(* (TR_TENSOR_DIAGONAL_DISK_WINDOW_PULL, _FLOW_LOCAL, _FLOW_GLOBAL and the   *)
(* uniqueness of terminals).                                                 *)

let TR_TENSOR_DIAGONAL_DISK_WINDOW_NODUP = prove
 (`!(f:num->A) n. (!i j. i < n /\ j < n /\ f i = f j ==> i = j)
                  ==> tr_tensor_diagonal_list_nodup (list_of_seq f n)`,
  MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_DISK_EULER_NODUP);;

let TR_TENSOR_DIAGONAL_DISK_WINDOW_PULL = prove
 (`!b k (old:(A)tr_tensor_diagonal_window) nw (x:num->real^2) (u:A#num->real^2).
     tr_tensor_diagonal_window b k old /\ tr_tensor_diagonal_window b k nw /\
     tr_tensor_diagonal_window_subs k old nw /\
     (!v. v IN tr_tensor_diagonal_window_V nw ==> vsum tr_tensor_diagonal_port (\p. u (v,p)) = vec 0) /\
     (!d. d IN tr_tensor_diagonal_dart (tr_tensor_diagonal_window_V nw) /\
          ~(?s. s < k /\ tr_tensor_diagonal_window_stub nw s = d) /\
          (SND d = 0 ==> tr_tensor_diagonal_window_terminal nw (FST d) = NONE)
          ==> u (tr_tensor_diagonal_window_G nw d) = --(u d)) /\
     (!v t. v IN tr_tensor_diagonal_window_V nw /\ tr_tensor_diagonal_window_terminal nw v = SOME t
            ==> u (v,0) = x t)
     ==> ?u'. (!v. v IN tr_tensor_diagonal_window_V old ==> vsum tr_tensor_diagonal_port (\p. u' (v,p)) = vec 0) /\
              (!d. d IN tr_tensor_diagonal_dart (tr_tensor_diagonal_window_V old) /\
                   ~(?s. s < k /\ tr_tensor_diagonal_window_stub old s = d) /\
                   (SND d = 0 ==> tr_tensor_diagonal_window_terminal old (FST d) = NONE)
                   ==> u' (tr_tensor_diagonal_window_G old d) = --(u' d)) /\
              (!v t. v IN tr_tensor_diagonal_window_V old /\ tr_tensor_diagonal_window_terminal old v = SOME t
                     ==> u' (v,0) = x t) /\
              (!s. s < k ==> u' (tr_tensor_diagonal_window_stub old s) = u (tr_tensor_diagonal_window_stub nw s)) /\
              tr_tensor_diagonal_map_total_area (tr_tensor_diagonal_window_V old) u' =
              tr_tensor_diagonal_map_total_area (tr_tensor_diagonal_window_V nw) u`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wo") (CONJUNCTS_THEN2 (LABEL_TAC "wn")
    (CONJUNCTS_THEN2 (LABEL_TAC "subs") (CONJUNCTS_THEN2 (LABEL_TAC "sum")
    (CONJUNCTS_THEN2 (LABEL_TAC "neg") (LABEL_TAC "val")))))) THEN
  REMOVE_THEN "subs" (DISJ_CASES_THEN STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_window_subs]) THENL
   [EXISTS_TAC `u:A#num->real^2` THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map_flow (tr_tensor_diagonal_window_V nw) (tr_tensor_diagonal_window_G nw)
                  (list_of_seq (tr_tensor_diagonal_window_stub nw) k) (u:A#num->real^2)` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_map_flow; TR_TENSOR_DIAGONAL_MAP_MEM_LIST_OF_SEQ;
                TR_TENSOR_DIAGONAL_MAP_IN_DART];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map_total_area (tr_tensor_diagonal_window_V nw) u =
                tr_tensor_diagonal_map_area (MAP (u:A#num->real^2) (list_of_seq (tr_tensor_diagonal_window_stub nw) k))`
    ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_map_disk]; ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map_list_sum (MAP (u:A#num->real^2)
                  (list_of_seq (tr_tensor_diagonal_window_stub nw) k)) = vec 0` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_FLOW_BOUNDARY_SUM; tr_tensor_diagonal_window;
      TR_TENSOR_DIAGONAL_MAP_MEM_LIST_OF_SEQ; TR_TENSOR_DIAGONAL_DISK_WINDOW_NODUP];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `MAP (u:A#num->real^2) (list_of_seq (tr_tensor_diagonal_window_stub nw) k)` o
    REWRITE_RULE[tr_tensor_diagonal_map_open_lift]) THEN
  ASM_REWRITE_TAC[LENGTH_MAP; LENGTH_LIST_OF_SEQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A#num->real^2` (CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_map_flow; TR_TENSOR_DIAGONAL_MAP_MEM_LIST_OF_SEQ])
    (CONJUNCTS_THEN2 (LABEL_TAC "map") (LABEL_TAC "area")))) THEN
  EXISTS_TAC `w:A#num->real^2` THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    X_GEN_TAC `s:num` THEN DISCH_TAC THEN
    REMOVE_THEN "map" (MP_TAC o AP_TERM `EL (s:num):(real^2)list->real^2`) THEN
    ASM_SIMP_TAC[MAP_LIST_OF_SEQ; EL_LIST_OF_SEQ; o_THM];
    USE_THEN "area" SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

let TR_TENSOR_DIAGONAL_DISK_WINDOW_NOT_MEM = prove
 (`!b (Ix:I->bool) k (W:I->(A)tr_tensor_diagonal_window) r i d.
     (!i. i IN Ix ==> tr_tensor_diagonal_window b (k i) (W i)) /\
     (!t v. t < b /\ v IN tr_tensor_diagonal_window_vert Ix W /\ tr_tensor_diagonal_window_terminals W v = SOME t
            ==> v = r t) /\
     (!t. t < b ==> r t IN tr_tensor_diagonal_window_vert Ix W /\
                    tr_tensor_diagonal_window_terminals W (r t) = SOME t) /\
     i IN Ix /\ d IN tr_tensor_diagonal_dart (tr_tensor_diagonal_window_V (W i))
     ==> (MEM (tr_tensor_diagonal_map_embed_dart i d) (list_of_seq (\t. (r t,0)) b) <=>
          SND d = 0 /\ ~(tr_tensor_diagonal_window_terminal (W i) (FST d) = NONE))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "win") (CONJUNCTS_THEN2 (LABEL_TAC "uniq")
    (CONJUNCTS_THEN2 (LABEL_TAC "root") STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_MEM_LIST_OF_SEQ; tr_tensor_diagonal_map_embed_dart] THEN
  EQ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_window_terminals];
    STRIP_TAC THEN
    MP_TAC(ISPEC `tr_tensor_diagonal_window_terminal ((W:I->(A)tr_tensor_diagonal_window) i) (FST(d:A#num))`
      (cases "option")) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t:num`) THEN
    EXISTS_TAC `t:num` THEN ASM_SMT_TAC[PAIR_EQ; tr_tensor_diagonal_window_vert;
      TR_TENSOR_DIAGONAL_MAP_IN_SIGMA; tr_tensor_diagonal_window_terminals;
      TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_window]]);;

let TR_TENSOR_DIAGONAL_DISK_WINDOW_FLOW_LOCAL = prove
 (`!b (Ix:I->bool) k (W:I->(A)tr_tensor_diagonal_window) wir r (u:(I#A)#num->real^2).
     (!i. i IN Ix ==> tr_tensor_diagonal_window b (k i) (W i)) /\ tr_tensor_diagonal_window_wiring Ix k wir /\
     (!t v. t < b /\ v IN tr_tensor_diagonal_window_vert Ix W /\ tr_tensor_diagonal_window_terminals W v = SOME t
            ==> v = r t) /\
     (!t. t < b ==> r t IN tr_tensor_diagonal_window_vert Ix W /\
                    tr_tensor_diagonal_window_terminals W (r t) = SOME t) /\
     tr_tensor_diagonal_map_flow (tr_tensor_diagonal_window_vert Ix W) (tr_tensor_diagonal_window_glue k W wir)
       (list_of_seq (\t. (r t,0)) b) u
     ==> (!i. i IN Ix ==>
           (!v. v IN tr_tensor_diagonal_window_V (W i)
                ==> vsum tr_tensor_diagonal_port (\p. u (tr_tensor_diagonal_map_embed_dart i (v,p))) = vec 0) /\
           (!d. d IN tr_tensor_diagonal_dart (tr_tensor_diagonal_window_V (W i)) /\
                ~(?s. s < k i /\ tr_tensor_diagonal_window_stub (W i) s = d) /\
                (SND d = 0 ==> tr_tensor_diagonal_window_terminal (W i) (FST d) = NONE)
                ==> u (tr_tensor_diagonal_map_embed_dart i (tr_tensor_diagonal_window_G (W i) d)) =
                    --(u (tr_tensor_diagonal_map_embed_dart i d))) /\
           (!v t. v IN tr_tensor_diagonal_window_V (W i) /\ tr_tensor_diagonal_window_terminal (W i) v = SOME t
                  ==> u (tr_tensor_diagonal_map_embed_dart i (v,0)) = u (r t,0))) /\
         (!x. x IN tr_tensor_diagonal_window_stubs Ix k
              ==> u (tr_tensor_diagonal_window_embed_stub W (wir x)) =
                  --(u (tr_tensor_diagonal_window_embed_stub W x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "win") (CONJUNCTS_THEN2 (LABEL_TAC "wir")
    (CONJUNCTS_THEN2 (LABEL_TAC "uniq") (CONJUNCTS_THEN2 (LABEL_TAC "root") (LABEL_TAC "flow"))))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `v:A` THEN DISCH_TAC THEN REWRITE_TAC[tr_tensor_diagonal_map_embed_dart] THEN
      USE_THEN "flow" (MATCH_MP_TAC o CONJUNCT1 o REWRITE_RULE[tr_tensor_diagonal_map_flow]) THEN
      ASM_REWRITE_TAC[tr_tensor_diagonal_window_vert; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA];
      X_GEN_TAC `d:A#num` THEN STRIP_TAC THEN
      MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_WINDOW_FLIP_OTHER) THEN
      ASM_SMT_TAC[tr_tensor_diagonal_map_flow; tr_tensor_diagonal_window_vert;
                  TR_TENSOR_DIAGONAL_MAP_EMBED_DART_IN; TR_TENSOR_DIAGONAL_DISK_WINDOW_NOT_MEM];
      ASM_SMT_TAC[tr_tensor_diagonal_map_embed_dart; SND; tr_tensor_diagonal_window_vert;
        TR_TENSOR_DIAGONAL_MAP_IN_SIGMA; tr_tensor_diagonal_window_terminals;
          tr_tensor_diagonal_window]];
    X_GEN_TAC `x:I#num` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_WINDOW_FLIP_STUB) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "flow" (MATCH_MP_TAC o CONJUNCT2 o REWRITE_RULE[tr_tensor_diagonal_map_flow]) THEN
    SUBGOAL_THEN `FST(x:I#num) IN Ix /\ SND x < k (FST x)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_window_stubs; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA];
      ALL_TAC] THEN
    USE_THEN "win" (MP_TAC o SPEC `FST(x:I#num)`) THEN REWRITE_TAC[tr_tensor_diagonal_window] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_window_embed_stub; tr_tensor_diagonal_map_embed_stub;
                tr_tensor_diagonal_window_vert; TR_TENSOR_DIAGONAL_MAP_EMBED_DART_IN] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DISK_WINDOW_NOT_MEM; TR_TENSOR_DIAGONAL_MAP_IN_DART]]);;

let TR_TENSOR_DIAGONAL_DISK_WINDOW_FLOW_GLOBAL = prove
 (`!b (Ix:I->bool) k (W:I->(A)tr_tensor_diagonal_window) wir r (u:(I#A)#num->real^2) (x:num->real^2).
     (!i. i IN Ix ==> tr_tensor_diagonal_window b (k i) (W i)) /\ tr_tensor_diagonal_window_wiring Ix k wir /\
     (!t v. t < b /\ v IN tr_tensor_diagonal_window_vert Ix W /\ tr_tensor_diagonal_window_terminals W v = SOME t
            ==> v = r t) /\
     (!t. t < b ==> r t IN tr_tensor_diagonal_window_vert Ix W /\
                    tr_tensor_diagonal_window_terminals W (r t) = SOME t) /\
     (!i. i IN Ix ==>
           (!v. v IN tr_tensor_diagonal_window_V (W i)
                ==> vsum tr_tensor_diagonal_port (\p. u (tr_tensor_diagonal_map_embed_dart i (v,p))) = vec 0) /\
           (!d. d IN tr_tensor_diagonal_dart (tr_tensor_diagonal_window_V (W i)) /\
                ~(?s. s < k i /\ tr_tensor_diagonal_window_stub (W i) s = d) /\
                (SND d = 0 ==> tr_tensor_diagonal_window_terminal (W i) (FST d) = NONE)
                ==> u (tr_tensor_diagonal_map_embed_dart i (tr_tensor_diagonal_window_G (W i) d)) =
                    --(u (tr_tensor_diagonal_map_embed_dart i d))) /\
           (!v t. v IN tr_tensor_diagonal_window_V (W i) /\ tr_tensor_diagonal_window_terminal (W i) v = SOME t
                  ==> u (tr_tensor_diagonal_map_embed_dart i (v,0)) = x t)) /\
     (!s. s IN tr_tensor_diagonal_window_stubs Ix k
          ==> u (tr_tensor_diagonal_window_embed_stub W (wir s)) =
              --(u (tr_tensor_diagonal_window_embed_stub W s)))
     ==> tr_tensor_diagonal_map_flow (tr_tensor_diagonal_window_vert Ix W) (tr_tensor_diagonal_window_glue k W wir)
           (list_of_seq (\t. (r t,0)) b) u /\
         (!t. t < b ==> u (r t,0) = x t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "win") (CONJUNCTS_THEN2 (LABEL_TAC "wir")
    (CONJUNCTS_THEN2 (LABEL_TAC "uniq") (CONJUNCTS_THEN2 (LABEL_TAC "root")
    (CONJUNCTS_THEN2 (LABEL_TAC "loc") (LABEL_TAC "wire")))))) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_map_flow] THEN CONJ_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_window_vert; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA]
       THEN
      MAP_EVERY X_GEN_TAC [`i:I`; `v:A`] THEN STRIP_TAC THEN
      USE_THEN "loc" (fun th -> MP_TAC(MP (SPEC `i:I` th) (ASSUME `(i:I) IN Ix`))) THEN
      REWRITE_TAC[tr_tensor_diagonal_map_embed_dart] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`Ix:I->bool`; `\i. tr_tensor_diagonal_window_V ((W:I->(A)tr_tensor_diagonal_window) i)`;
                   `\i. {s:num | s < (k:I->num) i}`;
                   `\i. tr_tensor_diagonal_window_stub ((W:I->(A)tr_tensor_diagonal_window) i)`;
                   `\d. ~MEM d (list_of_seq (\t. ((r:num->I#A) t,0)) b)
                        ==> (u:(I#A)#num->real^2) (tr_tensor_diagonal_window_glue k W wir d) = --(u d)`]
      TR_TENSOR_DIAGONAL_MAP_STUB_CASES) THEN
    REWRITE_TAC[IN_ELIM_THM; tr_tensor_diagonal_window_vert] THEN
    ANTS_TAC THENL [CONJ_TAC; MESON_TAC[]] THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_window_embed_stub; TR_TENSOR_DIAGONAL_WINDOW_FLIP_STUB;
                  tr_tensor_diagonal_window_stubs];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_WINDOW_FLIP_OTHER; TR_TENSOR_DIAGONAL_DISK_WINDOW_NOT_MEM]];
    ASM_SMT_TAC[tr_tensor_diagonal_window_vert; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA;
                tr_tensor_diagonal_window_terminals; tr_tensor_diagonal_map_embed_dart]]);;

let TR_TENSOR_DIAGONAL_DISK_WINDOW_EACH_SUBS = prove
 (`!b (Ix:I->bool) k (W:I->(A)tr_tensor_diagonal_window) W'.
     (!i. i IN Ix ==> tr_tensor_diagonal_window_subs (k i) (W i) (W' i)) /\
     (!t. t < b ==> ?!v. v IN tr_tensor_diagonal_window_vert Ix W /\ tr_tensor_diagonal_window_terminals W v = SOME t)
     ==> (!t. t < b ==> ?!v. v IN tr_tensor_diagonal_window_vert Ix W' /\
                             tr_tensor_diagonal_window_terminals W' v = SOME t)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM; tr_tensor_diagonal_window_vert; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA;
              tr_tensor_diagonal_window_terminals; FORALL_PAIR_THM; EXISTS_PAIR_THM; PAIR_EQ] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_WINDOW_SUBS_EXISTS_IFF; TR_TENSOR_DIAGONAL_WINDOW_SUBS_UNIQUE]);;


let TR_TENSOR_DIAGONAL_WINDOW_GLUE_SUBS = prove
 (`!b (Ix:I->bool) k (W:I->(A)tr_tensor_diagonal_window) W' wir.
     FINITE Ix /\
     (!i. i IN Ix ==> tr_tensor_diagonal_window b (k i) (W i) /\ tr_tensor_diagonal_window b (k i) (W' i) /\
                      tr_tensor_diagonal_window_subs (k i) (W i) (W' i)) /\
     tr_tensor_diagonal_window_wiring Ix k wir /\
     tr_tensor_diagonal_map_panel b (tr_tensor_diagonal_window_vert Ix W) (tr_tensor_diagonal_window_glue k W wir)
       (tr_tensor_diagonal_window_terminals W)
     ==> tr_tensor_diagonal_map_panel b (tr_tensor_diagonal_window_vert Ix W') (tr_tensor_diagonal_window_glue k W' wir)
           (tr_tensor_diagonal_window_terminals W')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fin") (CONJUNCTS_THEN2 (LABEL_TAC "fam")
    (CONJUNCTS_THEN2 (LABEL_TAC "wir") (LABEL_TAC "panel")))) THEN
  SUBGOAL_THEN `!i. i IN Ix ==> tr_tensor_diagonal_window b (k i) ((W:I->(A)tr_tensor_diagonal_window) i)`
    (LABEL_TAC "win") THENL [USE_THEN "fam" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN Ix ==> tr_tensor_diagonal_window b (k i) ((W':I->(A)tr_tensor_diagonal_window) i)`
    (LABEL_TAC "win'") THENL [USE_THEN "fam" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN Ix ==> tr_tensor_diagonal_window_subs (k i) ((W:I->(A)tr_tensor_diagonal_window) i) (W' i)`
    (LABEL_TAC "subs") THENL [USE_THEN "fam" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN Ix ==> FINITE (tr_tensor_diagonal_window_V ((W:I->(A)tr_tensor_diagonal_window) i)) /\
                                FINITE (tr_tensor_diagonal_window_V ((W':I->(A)tr_tensor_diagonal_window) i))`
    (LABEL_TAC "finV") THENL
   [USE_THEN "fam" (fun th -> SMT_TAC[th; tr_tensor_diagonal_window]); ALL_TAC] THEN
  USE_THEN "panel" (fun th -> MP_TAC th THEN REWRITE_TAC[tr_tensor_diagonal_map_panel] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pmap") (CONJUNCTS_THEN2 (LABEL_TAC "ppre")
      (CONJUNCTS_THEN2 (LABEL_TAC "pbd") (CONJUNCTS_THEN2 (LABEL_TAC "peach")
      (CONJUNCTS_THEN2 (LABEL_TAC "pfix") (LABEL_TAC "pdisk"))))))) THEN
  SUBGOAL_THEN `!t. t < b ==> ?!v. v IN tr_tensor_diagonal_window_vert Ix (W':I->(A)tr_tensor_diagonal_window) /\
                                  tr_tensor_diagonal_window_terminals W' v = SOME t` (LABEL_TAC "each'") THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DISK_WINDOW_EACH_SUBS];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_WINDOW_GLUE_MAP THEN EXISTS_TAC `b:num` THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_WINDOW_GLUE_PRECONN_IFF];
    ASM_SMT_TAC[tr_tensor_diagonal_window_vert; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA;
                tr_tensor_diagonal_window_terminals; tr_tensor_diagonal_window];
    USE_THEN "each'" ACCEPT_TAC;
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_WINDOW_FLIP_TERM];
    ALL_TAC] THEN
  X_GEN_TAC `r:num->I#A` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_map_disk] THEN X_GEN_TAC `u:(I#A)#num->real^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!t v. t < b /\ v IN tr_tensor_diagonal_window_vert Ix (W':I->(A)tr_tensor_diagonal_window) /\
                      tr_tensor_diagonal_window_terminals W' v = SOME t ==> v = (r:num->I#A) t`
    (LABEL_TAC "uniq'") THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`b:num`; `Ix:I->bool`; `k:I->num`; `W':I->(A)tr_tensor_diagonal_window`; `wir:I#num->I#num`;
                 `r:num->I#A`; `u:(I#A)#num->real^2`] TR_TENSOR_DIAGONAL_DISK_WINDOW_FLOW_LOCAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "loc") (LABEL_TAC "wire"))] THEN
  SUBGOAL_THEN `!i. i IN Ix ==> ?vi:A#num->real^2.
        (!a. a IN tr_tensor_diagonal_window_V ((W:I->(A)tr_tensor_diagonal_window) i)
             ==> vsum tr_tensor_diagonal_port (\p. vi (a,p)) = vec 0) /\
        (!d. d IN tr_tensor_diagonal_dart (tr_tensor_diagonal_window_V (W i)) /\
             ~(?s. s < k i /\ tr_tensor_diagonal_window_stub (W i) s = d) /\
             (SND d = 0 ==> tr_tensor_diagonal_window_terminal (W i) (FST d) = NONE)
             ==> vi (tr_tensor_diagonal_window_G (W i) d) = --(vi d)) /\
        (!a t. a IN tr_tensor_diagonal_window_V (W i) /\ tr_tensor_diagonal_window_terminal (W i) a = SOME t
               ==> vi (a,0) = (u:(I#A)#num->real^2) ((r:num->I#A) t,0)) /\
        (!s. s < k i ==> vi (tr_tensor_diagonal_window_stub (W i) s) =
                         u (tr_tensor_diagonal_map_embed_dart i
                              (tr_tensor_diagonal_window_stub ((W':I->(A)tr_tensor_diagonal_window) i) s))) /\
        tr_tensor_diagonal_map_total_area (tr_tensor_diagonal_window_V (W i)) vi =
        tr_tensor_diagonal_map_total_area (tr_tensor_diagonal_window_V (W' i)) (u o tr_tensor_diagonal_map_embed_dart i)`
    MP_TAC THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`b:num`; `(k:I->num) i`; `(W:I->(A)tr_tensor_diagonal_window) i`;
                   `(W':I->(A)tr_tensor_diagonal_window) i`;
                   `\t. (u:(I#A)#num->real^2) ((r:num->I#A) t,0)`;
                   `(u:(I#A)#num->real^2) o tr_tensor_diagonal_map_embed_dart (i:I)`]
      TR_TENSOR_DIAGONAL_DISK_WINDOW_PULL) THEN
    REWRITE_TAC[o_THM] THEN ASM_SMT_TAC[];
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:I->A#num->real^2` (LABEL_TAC "pull"))] THEN
  MP_TAC(ISPECL [`b:num`; `Ix:I->bool`; `k:I->num`; `W:I->(A)tr_tensor_diagonal_window`; `wir:I#num->I#num`;
                 `tr_tensor_diagonal_map_panel_root (tr_tensor_diagonal_window_vert Ix (W:I->(A)tr_tensor_diagonal_window))
                    (tr_tensor_diagonal_window_terminals W)`;
                 `\d:(I#A)#num. (v:I->A#num->real^2) (FST (FST d)) (SND (FST d),SND d)`;
                 `\t. (u:(I#A)#num->real^2) ((r:num->I#A) t,0)`] TR_TENSOR_DIAGONAL_DISK_WINDOW_FLOW_GLOBAL) THEN
  REWRITE_TAC[tr_tensor_diagonal_map_embed_dart; tr_tensor_diagonal_window_embed_stub;
              tr_tensor_diagonal_map_embed_stub] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "win" ACCEPT_TAC;
      USE_THEN "wir" ACCEPT_TAC;
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_PANEL_EQ_ROOT];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_PANEL_TERMINAL_ROOT];
      ASM_SMT_TAC[];
      X_GEN_TAC `s:I#num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(wir:I#num->I#num) s IN tr_tensor_diagonal_window_stubs Ix k` ASSUME_TAC THENL
       [ASM_SMT_TAC[tr_tensor_diagonal_window_wiring]; ALL_TAC] THEN
      SUBGOAL_THEN `!y. y IN tr_tensor_diagonal_window_stubs Ix k
                        ==> (v:I->A#num->real^2) (FST y) (tr_tensor_diagonal_window_stub ((W:I->(A)tr_tensor_diagonal_window) (FST y)) (SND y)) =
                            (u:(I#A)#num->real^2) (tr_tensor_diagonal_window_embed_stub W' y)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[tr_tensor_diagonal_window_stubs; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA;
                     IN_ELIM_THM; tr_tensor_diagonal_window_embed_stub;
                     tr_tensor_diagonal_map_embed_stub];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN USE_THEN "wire" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "flow0") (LABEL_TAC "val0"))] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map_total_area (tr_tensor_diagonal_window_vert Ix (W':I->(A)tr_tensor_diagonal_window)) u =
                tr_tensor_diagonal_map_total_area (tr_tensor_diagonal_window_vert Ix (W:I->(A)tr_tensor_diagonal_window))
                  (\d:(I#A)#num. (v:I->A#num->real^2) (FST (FST d)) (SND (FST d),SND d))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[tr_tensor_diagonal_window_vert; TR_TENSOR_DIAGONAL_MAP_TOTAL_AREA_SIGMA] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\d:(I#A)#num. (v:I->A#num->real^2) (FST (FST d)) (SND (FST d),SND d)) o
                  tr_tensor_diagonal_map_embed_dart i = v i` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; tr_tensor_diagonal_map_embed_dart]; ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MAP_PANEL_DISK) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_map_disk] THEN
  DISCH_THEN(MP_TAC o SPEC `\d:(I#A)#num. (v:I->A#num->real^2) (FST (FST d)) (SND (FST d),SND d)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MAP_LIST_OF_SEQ; o_DEF] THEN
  ASM_SMT_TAC[LIST_OF_SEQ_EQ_ON]);;
