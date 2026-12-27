(* ------------------------------------------------------------------------- *)
(* Grafting open networks: a network is a port map with a local rule at each *)
(* vertex, evaluated on an ordered list of boundary darts (legs); grafting   *)
(* joins two good networks (disk, connected, fixed distinct legs) along one  *)
(* leg each, keeps the disk and connectivity properties, and evaluates as a  *)
(* sum over the signal on the joined edge. Renaming, the partition function  *)
(* form of the evaluation, and the conversion of a small good network into a *)
(* replacement piece.                                                        *)
(*                                                                           *)
(*   TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_GOOD        the graft is good    *)
(*   TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_EVAL_GRAFT  its evaluation       *)
(*   TR_TENSOR_DIAGONAL_PATCH_NETWORK_EVAL_RENAME       renaming             *)
(*   TR_TENSOR_DIAGONAL_PATCH_NETWORK_EVAL_OF_FN        partition function   *)
(*   TR_TENSOR_DIAGONAL_PATCH_NETWORK_TO_PIECE          becoming a piece     *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_patch_local.ml and     *)
(* Tensor/tr_tensor_diagonal_patch_spec.ml):                                 *)
(* - A network (graph tr_tensor_diagonal_patch_network_graph N, rules        *)
(*   tr_tensor_diagonal_patch_network_rule N) is a record over the vertex    *)
(*   type A and the state type S (type                                       *)
(*   (A,S)tr_tensor_diagonal_patch_network); the vertex set V is an explicit *)
(*   argument; validity is tr_tensor_diagonal_patch_network V N (the graph   *)
(*   is a map on V, the rules have finitely many states). All rules of a     *)
(*   network, and the two networks of a joint, share the state type S;       *)
(*   TR_TENSOR_DIAGONAL_PATCH_NETWORK_RESTATE moves a network to states in   *)
(*   num; tr_tensor_diagonal_patch_network_rename moves it to another vertex *)
(*   type.                                                                   *)
(* - A signal is a pair num#num (no constant). The states of a network       *)
(*   (tr_tensor_diagonal_patch_network_states) are the families of states    *)
(*   of its rules (cartesian_product);                                       *)
(*   tr_tensor_diagonal_patch_network_weight and                             *)
(*   tr_tensor_diagonal_patch_network_eval take V.                           *)
(* - The legs are lists of darts: tr_tensor_diagonal_patch_network_good      *)
(*   requires the legs to be darts of V;                                     *)
(*   TR_TENSOR_DIAGONAL_PATCH_NETWORK_EVAL_RENAME assumes that the legs have *)
(*   vertices in V.                                                          *)
(* - The disjoint union of V and W is                                        *)
(*   tr_tensor_diagonal_patch_network_sum_set V W (IMAGE INL V UNION IMAGE   *)
(*   INR W); the case distinction on a sum is tr_tensor_diagonal_sum_elim    *)
(*   (Tensor/tr_tensor_diagonal_dsl.ml, loaded for it).                      *)
(*   tr_tensor_diagonal_patch_network_joint takes the vertex sets and both   *)
(*   networks; theorems on joints assume both networks valid where they need *)
(*   it. The graft tr_tensor_diagonal_patch_network_joint_graft depends only *)
(*   on the networks and the two joined legs p, q; the legs                  *)
(*   tr_tensor_diagonal_patch_network_joint_legs only on the lists l, r, t.  *)
(* - TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_EVAL_GRAFT sums over a finite    *)
(*   index set Ix of labels.                                                 *)
(* - Renaming takes the bijection with its inverse                           *)
(*   (tr_tensor_diagonal_equiv).                                             *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_dsl.ml";;
needs "Tensor/tr_tensor_diagonal_disk_basic.ml";;
needs "Tensor/tr_tensor_diagonal_patch_spec.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Networks and their evaluation.                                            *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_patch_network_INDUCT,tr_tensor_diagonal_patch_network_RECURSION = define_type
 "tr_tensor_diagonal_patch_network =
    tr_tensor_diagonal_patch_mk_network (A#num->A#num) (A->(B)tr_tensor_diagonal_local_rule)";;

let tr_tensor_diagonal_patch_network_graph = define
 `tr_tensor_diagonal_patch_network_graph
    (tr_tensor_diagonal_patch_mk_network (G:A#num->A#num) (r:A->(S)tr_tensor_diagonal_local_rule)) = G`;;

let tr_tensor_diagonal_patch_network_rule = define
 `tr_tensor_diagonal_patch_network_rule
    (tr_tensor_diagonal_patch_mk_network (G:A#num->A#num) (r:A->(S)tr_tensor_diagonal_local_rule)) = r`;;

let tr_tensor_diagonal_patch_network = new_definition
 `tr_tensor_diagonal_patch_network (V:A->bool) (N:(A,S)tr_tensor_diagonal_patch_network) <=>
    tr_tensor_diagonal_map V (tr_tensor_diagonal_patch_network_graph N) /\
    (!v. v IN V ==> tr_tensor_diagonal_local_rule (tr_tensor_diagonal_patch_network_rule N v))`;;

let tr_tensor_diagonal_patch_network_states = new_definition
 `tr_tensor_diagonal_patch_network_states (V:A->bool) (N:(A,S)tr_tensor_diagonal_patch_network) =
    tr_tensor_diagonal_local_rule_states V (tr_tensor_diagonal_patch_network_rule N)`;;

let tr_tensor_diagonal_patch_network_msg = new_definition
 `tr_tensor_diagonal_patch_network_msg (N:(A,S)tr_tensor_diagonal_patch_network) (s:A->S) d =
    tr_tensor_diagonal_local_rule_messages (tr_tensor_diagonal_patch_network_rule N) s d`;;

let tr_tensor_diagonal_patch_network_weight = new_definition
 `tr_tensor_diagonal_patch_network_weight (V:A->bool) (N:(A,S)tr_tensor_diagonal_patch_network) (s:A->S) =
    iproduct V (\v. tr_tensor_diagonal_local_rule_wt (tr_tensor_diagonal_patch_network_rule N v) (s v))`;;

let tr_tensor_diagonal_patch_network_legal = new_definition
 `tr_tensor_diagonal_patch_network_legal (V:A->bool) (N:(A,S)tr_tensor_diagonal_patch_network) l (s:A->S)
                 (x:(num#num)list) <=>
    (!d. d IN tr_tensor_diagonal_dart V /\ ~MEM d l
         ==> tr_tensor_diagonal_patch_network_msg N s (tr_tensor_diagonal_patch_network_graph N d) =
             tr_tensor_diagonal_swap (tr_tensor_diagonal_patch_network_msg N s d)) /\
    MAP (tr_tensor_diagonal_patch_network_msg N s) l = x`;;

let tr_tensor_diagonal_patch_network_eval = new_definition
 `tr_tensor_diagonal_patch_network_eval (V:A->bool) (N:(A,S)tr_tensor_diagonal_patch_network) l x =
    isum (tr_tensor_diagonal_patch_network_states V N)
      (\s. if tr_tensor_diagonal_patch_network_legal V N l s x
           then tr_tensor_diagonal_patch_network_weight V N s else &0)`;;

let tr_tensor_diagonal_patch_network_good = new_definition
 `tr_tensor_diagonal_patch_network_good (V:A->bool) (N:(A,S)tr_tensor_diagonal_patch_network) l <=>
    tr_tensor_diagonal_list_nodup l /\
    (!d. MEM d l ==> d IN tr_tensor_diagonal_dart V /\ tr_tensor_diagonal_patch_network_graph N d = d) /\
    tr_tensor_diagonal_map_disk V (tr_tensor_diagonal_patch_network_graph N) l /\
    tr_tensor_diagonal_map_preconn V (tr_tensor_diagonal_patch_network_graph N)`;;

(* ------------------------------------------------------------------------- *)
(* Grafting.                                                                 *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_patch_network_sum_set = new_definition
 `tr_tensor_diagonal_patch_network_sum_set (V:A->bool) (W:B->bool) = IMAGE INL V UNION IMAGE INR W`;;

let tr_tensor_diagonal_patch_network_left = new_definition
 `tr_tensor_diagonal_patch_network_left (d:A#num) = tr_tensor_diagonal_on_dart (INL:A->A+B) d`;;

let tr_tensor_diagonal_patch_network_right = new_definition
 `tr_tensor_diagonal_patch_network_right (d:B#num) = tr_tensor_diagonal_on_dart (INR:B->A+B) d`;;

let tr_tensor_diagonal_patch_network_joint = new_definition
 `tr_tensor_diagonal_patch_network_joint (V:A->bool) (N:(A,S)tr_tensor_diagonal_patch_network)
                 (W:B->bool) (N':(B,S)tr_tensor_diagonal_patch_network) l p r q t <=>
    tr_tensor_diagonal_patch_network_good V N (APPEND l (CONS p r)) /\
    tr_tensor_diagonal_patch_network_good W N' (CONS q t)`;;

let tr_tensor_diagonal_patch_network_joint_legs = new_definition
 `tr_tensor_diagonal_patch_network_joint_legs (l:(A#num)list) (r:(A#num)list) (t:(B#num)list) =
    APPEND (APPEND (MAP tr_tensor_diagonal_patch_network_left l) (MAP tr_tensor_diagonal_patch_network_right t))
           (MAP tr_tensor_diagonal_patch_network_left r)`;;

let tr_tensor_diagonal_patch_network_joint_swap = new_definition
 `tr_tensor_diagonal_patch_network_joint_swap (G:A#num->A#num) (H:B#num->B#num) (p:A#num) (q:B#num)
                 (d:(A+B)#num) =
    tr_tensor_diagonal_sum_elim
      (\v. if (v,SND d) = p then tr_tensor_diagonal_patch_network_right q
           else tr_tensor_diagonal_patch_network_left (G (v,SND d)))
      (\w. if (w,SND d) = q then tr_tensor_diagonal_patch_network_left p
           else tr_tensor_diagonal_patch_network_right (H (w,SND d)))
      (FST d)`;;

let tr_tensor_diagonal_patch_network_joint_graft = new_definition
 `tr_tensor_diagonal_patch_network_joint_graft (N:(A,S)tr_tensor_diagonal_patch_network)
                 (N':(B,S)tr_tensor_diagonal_patch_network) p q =
    tr_tensor_diagonal_patch_mk_network
      (tr_tensor_diagonal_patch_network_joint_swap (tr_tensor_diagonal_patch_network_graph N)
         (tr_tensor_diagonal_patch_network_graph N') p q)
      (tr_tensor_diagonal_sum_elim (tr_tensor_diagonal_patch_network_rule N) (tr_tensor_diagonal_patch_network_rule N'))`;;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_FLIP_LEFT = prove
 (`!(N:(A,S)tr_tensor_diagonal_patch_network) (N':(B,S)tr_tensor_diagonal_patch_network) p q d.
     tr_tensor_diagonal_patch_network_graph (tr_tensor_diagonal_patch_network_joint_graft N N' p q)
       (tr_tensor_diagonal_patch_network_left d) =
     if d = p then tr_tensor_diagonal_patch_network_right q
     else tr_tensor_diagonal_patch_network_left (tr_tensor_diagonal_patch_network_graph N d)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_patch_network_joint_graft; tr_tensor_diagonal_patch_network_graph;
    tr_tensor_diagonal_patch_network_joint_swap; tr_tensor_diagonal_patch_network_left;
    tr_tensor_diagonal_on_dart; tr_tensor_diagonal_sum_elim]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_FLIP_RIGHT = prove
 (`!(N:(A,S)tr_tensor_diagonal_patch_network) (N':(B,S)tr_tensor_diagonal_patch_network) p q d.
     tr_tensor_diagonal_patch_network_graph (tr_tensor_diagonal_patch_network_joint_graft N N' p q)
       (tr_tensor_diagonal_patch_network_right d) =
     if d = q then tr_tensor_diagonal_patch_network_left p
     else tr_tensor_diagonal_patch_network_right (tr_tensor_diagonal_patch_network_graph N' d)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_patch_network_joint_graft; tr_tensor_diagonal_patch_network_graph;
    tr_tensor_diagonal_patch_network_joint_swap; tr_tensor_diagonal_patch_network_right;
    tr_tensor_diagonal_on_dart; tr_tensor_diagonal_sum_elim]);;

(* Proof tools on the darts of a disjoint union.                             *)

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_LEFT_INJ = prove
 (`!(d:A#num) d'. (tr_tensor_diagonal_patch_network_left d :(A+B)#num) = tr_tensor_diagonal_patch_network_left d' <=>
                  d = d'`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_patch_network_left; tr_tensor_diagonal_on_dart; PAIR_EQ;
              injectivity "sum"]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_RIGHT_INJ = prove
 (`!(d:B#num) d'. (tr_tensor_diagonal_patch_network_right d :(A+B)#num) = tr_tensor_diagonal_patch_network_right d' <=>
                  d = d'`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_patch_network_right; tr_tensor_diagonal_on_dart; PAIR_EQ;
              injectivity "sum"]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_LEFT_NE_RIGHT = prove
 (`!(d:A#num) (e:B#num). ~(tr_tensor_diagonal_patch_network_left d = tr_tensor_diagonal_patch_network_right e) /\
                         ~(tr_tensor_diagonal_patch_network_right e = tr_tensor_diagonal_patch_network_left d)`,
  REWRITE_TAC[tr_tensor_diagonal_patch_network_left; tr_tensor_diagonal_patch_network_right;
              tr_tensor_diagonal_on_dart; PAIR_EQ; distinctness "sum"]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_LEFT_IN = prove
 (`!(V:A->bool) (W:B->bool) d.
     tr_tensor_diagonal_patch_network_left d IN tr_tensor_diagonal_dart (tr_tensor_diagonal_patch_network_sum_set V W) <=>
     d IN tr_tensor_diagonal_dart V`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_network_left; tr_tensor_diagonal_on_dart;
    TR_TENSOR_DIAGONAL_MAP_IN_DART;
    tr_tensor_diagonal_patch_network_sum_set; IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_RIGHT_IN = prove
 (`!(V:A->bool) (W:B->bool) d.
     tr_tensor_diagonal_patch_network_right d IN tr_tensor_diagonal_dart (tr_tensor_diagonal_patch_network_sum_set V W) <=>
     d IN tr_tensor_diagonal_dart W`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_network_right; tr_tensor_diagonal_on_dart;
    TR_TENSOR_DIAGONAL_MAP_IN_DART;
    tr_tensor_diagonal_patch_network_sum_set; IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_DARTS = prove
 (`!P:(A+B)#num->bool.
     (!d. P (tr_tensor_diagonal_patch_network_left d)) /\ (!d. P (tr_tensor_diagonal_patch_network_right d))
     ==> !d. P d`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN MATCH_MP_TAC sum_INDUCT THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:A`; `i:num`] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(a:A,i:num)`) THEN
    REWRITE_TAC[tr_tensor_diagonal_patch_network_left; tr_tensor_diagonal_on_dart];
    MAP_EVERY X_GEN_TAC [`a:B`; `i:num`] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(a:B,i:num)`) THEN
    REWRITE_TAC[tr_tensor_diagonal_patch_network_right; tr_tensor_diagonal_on_dart]]);;


(* The graft of a joint is a network on the disjoint union.                  *)

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_GRAFT = prove
 (`!(V:A->bool) (N:(A,S)tr_tensor_diagonal_patch_network) (W:B->bool) N' l p r q t.
     tr_tensor_diagonal_patch_network V N /\ tr_tensor_diagonal_patch_network W N' /\
     tr_tensor_diagonal_patch_network_joint V N W N' l p r q t
     ==> tr_tensor_diagonal_patch_network (tr_tensor_diagonal_patch_network_sum_set V W)
           (tr_tensor_diagonal_patch_network_joint_graft N N' p q)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_network_joint; tr_tensor_diagonal_patch_network_good] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nV") (CONJUNCTS_THEN2 (LABEL_TAC "nW") STRIP_ASSUME_TAC)) THEN
  USE_THEN "nV" (STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_patch_network; tr_tensor_diagonal_map]) THEN
  USE_THEN "nW" (STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_patch_network; tr_tensor_diagonal_map]) THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_network] THEN CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_map] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_NETWORK_DARTS THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_NETWORK_LEFT_IN; TR_TENSOR_DIAGONAL_PATCH_NETWORK_RIGHT_IN;
      TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_FLIP_LEFT;
        TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_FLIP_RIGHT; MEM; MEM_APPEND];
    REWRITE_TAC[tr_tensor_diagonal_patch_network_joint_graft; tr_tensor_diagonal_patch_network_rule;
                tr_tensor_diagonal_patch_network_sum_set; IN_UNION; IN_IMAGE] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_sum_elim]]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_LEFT_MEM = prove
 (`!(V:A->bool) (N:(A,S)tr_tensor_diagonal_patch_network) (W:B->bool) N' l p r q t d.
     tr_tensor_diagonal_patch_network_joint V N W N' l p r q t
     ==> (MEM (tr_tensor_diagonal_patch_network_left d) (tr_tensor_diagonal_patch_network_joint_legs l r t) <=>
          MEM d (APPEND l (CONS p r)) /\ ~(d = p))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_network_joint; tr_tensor_diagonal_patch_network_good;
              tr_tensor_diagonal_list_nodup] THEN
  ASM_SMT_TAC[PAIRWISE_APPEND; PAIRWISE; ALL_MEM; MEM; tr_tensor_diagonal_patch_network_joint_legs;
    MEM_APPEND; MEM_MAP; TR_TENSOR_DIAGONAL_PATCH_NETWORK_LEFT_INJ;
    TR_TENSOR_DIAGONAL_PATCH_NETWORK_LEFT_NE_RIGHT]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_RIGHT_MEM = prove
 (`!(V:A->bool) (N:(A,S)tr_tensor_diagonal_patch_network) (W:B->bool) N' l p r q t d.
     tr_tensor_diagonal_patch_network_joint V N W N' l p r q t
     ==> (MEM (tr_tensor_diagonal_patch_network_right d) (tr_tensor_diagonal_patch_network_joint_legs l r t) <=>
          MEM d (CONS q t) /\ ~(d = q))`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_network_joint; tr_tensor_diagonal_patch_network_good;
    tr_tensor_diagonal_list_nodup; PAIRWISE; ALL_MEM; tr_tensor_diagonal_patch_network_joint_legs;
      MEM_APPEND;
    MEM_MAP; MEM; TR_TENSOR_DIAGONAL_PATCH_NETWORK_RIGHT_INJ;
      TR_TENSOR_DIAGONAL_PATCH_NETWORK_LEFT_NE_RIGHT]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_PRECONN = prove
 (`!(V:A->bool) (N:(A,S)tr_tensor_diagonal_patch_network) (W:B->bool) N' l p r q t.
     tr_tensor_diagonal_patch_network V N /\ tr_tensor_diagonal_patch_network W N' /\
     tr_tensor_diagonal_patch_network_joint V N W N' l p r q t
     ==> tr_tensor_diagonal_map_preconn (tr_tensor_diagonal_patch_network_sum_set V W)
           (tr_tensor_diagonal_patch_network_graph (tr_tensor_diagonal_patch_network_joint_graft N N' p q))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_GRAFT) THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_network] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mapG") (K ALL_TAC)) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "nV") (CONJUNCTS_THEN2 (LABEL_TAC "nW") MP_TAC)) THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_network_joint; tr_tensor_diagonal_patch_network_good] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN tr_tensor_diagonal_patch_network_sum_set (V:A->bool) (W:B->bool)
                    ==> tr_tensor_diagonal_map_reach
                          (tr_tensor_diagonal_patch_network_graph (tr_tensor_diagonal_patch_network_joint_graft
                             (N:(A,S)tr_tensor_diagonal_patch_network) (N':(B,S)tr_tensor_diagonal_patch_network) p q))
                          (INL (FST (p:A#num))) x` ASSUME_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_patch_network_sum_set; IN_UNION; IN_IMAGE] THEN
    X_GEN_TAC `x:A+B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_REACH_MAP THEN
      MAP_EVERY EXISTS_TAC [`V:A->bool`; `tr_tensor_diagonal_patch_network_graph (N:(A,S)tr_tensor_diagonal_patch_network)`] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[tr_tensor_diagonal_patch_network];
        ASM_SMT_TAC[MEM; MEM_APPEND; TR_TENSOR_DIAGONAL_MAP_IN_DART];
        ASM_SMT_TAC[tr_tensor_diagonal_map_preconn; MEM; MEM_APPEND; TR_TENSOR_DIAGONAL_MAP_IN_DART];
        X_GEN_TAC `d:A#num` THEN DISCH_TAC THEN ASM_CASES_TAC `d:A#num = p` THENL
         [ASM_SIMP_TAC[MEM; MEM_APPEND; TR_TENSOR_DIAGONAL_MAP_REACH_REFL];
          MP_TAC(ISPECL [`tr_tensor_diagonal_patch_network_graph (tr_tensor_diagonal_patch_network_joint_graft
                             (N:(A,S)tr_tensor_diagonal_patch_network) (N':(B,S)tr_tensor_diagonal_patch_network) p q)`;
                         `tr_tensor_diagonal_patch_network_left (d:A#num):(A+B)#num`] TR_TENSOR_DIAGONAL_MAP_REACH_FLIP) THEN
          ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_FLIP_LEFT;
            tr_tensor_diagonal_patch_network_left; tr_tensor_diagonal_on_dart] THEN
          ANTS_TAC THENL [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART]; REWRITE_TAC[]]]];
      TRANS_TAC TR_TENSOR_DIAGONAL_MAP_REACH_TRANS `INR (FST (q:B#num)):A+B` THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`tr_tensor_diagonal_patch_network_graph (tr_tensor_diagonal_patch_network_joint_graft
                           (N:(A,S)tr_tensor_diagonal_patch_network) (N':(B,S)tr_tensor_diagonal_patch_network) p q)`;
                       `tr_tensor_diagonal_patch_network_left (p:A#num):(A+B)#num`] TR_TENSOR_DIAGONAL_MAP_REACH_FLIP) THEN
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_FLIP_LEFT;
          tr_tensor_diagonal_patch_network_left; tr_tensor_diagonal_patch_network_right;
          tr_tensor_diagonal_on_dart; MEM; MEM_APPEND; TR_TENSOR_DIAGONAL_MAP_IN_DART];
        MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_REACH_MAP THEN
        MAP_EVERY EXISTS_TAC [`W:B->bool`; `tr_tensor_diagonal_patch_network_graph (N':(B,S)tr_tensor_diagonal_patch_network)`] THEN
        REPEAT CONJ_TAC THENL
         [ASM_SMT_TAC[tr_tensor_diagonal_patch_network];
          ASM_SMT_TAC[MEM; TR_TENSOR_DIAGONAL_MAP_IN_DART];
          ASM_SMT_TAC[tr_tensor_diagonal_map_preconn; MEM; TR_TENSOR_DIAGONAL_MAP_IN_DART];
          X_GEN_TAC `d:B#num` THEN DISCH_TAC THEN ASM_CASES_TAC `d:B#num = q` THENL
           [ASM_SIMP_TAC[MEM; TR_TENSOR_DIAGONAL_MAP_REACH_REFL];
            MP_TAC(ISPECL [`tr_tensor_diagonal_patch_network_graph (tr_tensor_diagonal_patch_network_joint_graft
                               (N:(A,S)tr_tensor_diagonal_patch_network) (N':(B,S)tr_tensor_diagonal_patch_network) p q)`;
                           `tr_tensor_diagonal_patch_network_right (d:B#num):(A+B)#num`] TR_TENSOR_DIAGONAL_MAP_REACH_FLIP) THEN
            ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_FLIP_RIGHT;
              tr_tensor_diagonal_patch_network_right; tr_tensor_diagonal_on_dart] THEN
            ANTS_TAC THENL [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART]; REWRITE_TAC[]]]]]];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_map_preconn] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRANS_TAC TR_TENSOR_DIAGONAL_MAP_REACH_TRANS `INL (FST (p:A#num)):A+B` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_REACH_SYMM THEN
    EXISTS_TAC `tr_tensor_diagonal_patch_network_sum_set (V:A->bool) (W:B->bool)` THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_patch_network_sum_set; IN_UNION; IN_IMAGE; injectivity "sum";
      distinctness "sum"] THEN
    ASM_SMT_TAC[MEM; MEM_APPEND; TR_TENSOR_DIAGONAL_MAP_IN_DART];
    ASM_SIMP_TAC[]]);;

(* Area of a substituted boundary.                                           *)

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_AREA_SUBST = prove
 (`!a b c (x:real^2) y.
     x = --y /\ tr_tensor_diagonal_map_list_sum (CONS y c) = vec 0
     ==> tr_tensor_diagonal_map_area (APPEND a (CONS x b)) + tr_tensor_diagonal_map_area (CONS y c) =
         tr_tensor_diagonal_map_area (APPEND (APPEND a c) b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map_list_sum (c:(real^2)list) = x` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_AREA_APPEND; tr_tensor_diagonal_map_area;
    TR_TENSOR_DIAGONAL_MAP_LIST_SUM_APPEND; TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES;
    tr_tensor_diagonal_map_wedge; VECTOR_ADD_COMPONENT; VECTOR_NEG_COMPONENT] THEN REAL_ARITH_TAC);;


let TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_DISK = prove
 (`!(V:A->bool) (N:(A,S)tr_tensor_diagonal_patch_network) (W:B->bool) N' l p r q t.
     FINITE V /\ FINITE W /\
     tr_tensor_diagonal_patch_network V N /\ tr_tensor_diagonal_patch_network W N' /\
     tr_tensor_diagonal_patch_network_joint V N W N' l p r q t
     ==> tr_tensor_diagonal_map_disk (tr_tensor_diagonal_patch_network_sum_set V W)
           (tr_tensor_diagonal_patch_network_graph (tr_tensor_diagonal_patch_network_joint_graft N N' p q))
           (tr_tensor_diagonal_patch_network_joint_legs l r t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fV") (CONJUNCTS_THEN2 (LABEL_TAC "fW")
    (CONJUNCTS_THEN2 (LABEL_TAC "nV") (CONJUNCTS_THEN2 (LABEL_TAC "nW") (LABEL_TAC "J"))))) THEN
  USE_THEN "J" (MP_TAC o REWRITE_RULE[tr_tensor_diagonal_patch_network_joint; tr_tensor_diagonal_patch_network_good]) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "nd1") (CONJUNCTS_THEN2 (LABEL_TAC "st1")
      (CONJUNCTS_THEN2 (LABEL_TAC "dk1") (LABEL_TAC "pc1"))))
    (CONJUNCTS_THEN2 (LABEL_TAC "nd2") (CONJUNCTS_THEN2 (LABEL_TAC "st2")
      (CONJUNCTS_THEN2 (LABEL_TAC "dk2") (LABEL_TAC "pc2"))))) THEN
  REWRITE_TAC[tr_tensor_diagonal_map_disk] THEN X_GEN_TAC `u:(A+B)#num->real^2` THEN
  REWRITE_TAC[tr_tensor_diagonal_map_flow] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sum") (LABEL_TAC "neg")) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map_flow V (tr_tensor_diagonal_patch_network_graph (N:(A,S)tr_tensor_diagonal_patch_network))
                  (APPEND l (CONS p r)) ((u:(A+B)#num->real^2) o tr_tensor_diagonal_patch_network_left)` (LABEL_TAC "f1") THENL
   [REWRITE_TAC[tr_tensor_diagonal_map_flow; o_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `v:A` THEN DISCH_TAC THEN
      REWRITE_TAC[tr_tensor_diagonal_patch_network_left; tr_tensor_diagonal_on_dart] THEN
      ASM_SMT_TAC[tr_tensor_diagonal_patch_network_sum_set; IN_IMAGE];
      ASM_SMT_TAC[MEM; MEM_APPEND; TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_FLIP_LEFT;
        TR_TENSOR_DIAGONAL_PATCH_NETWORK_LEFT_IN; TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_LEFT_MEM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map_flow W (tr_tensor_diagonal_patch_network_graph (N':(B,S)tr_tensor_diagonal_patch_network))
                  (CONS q t) ((u:(A+B)#num->real^2) o tr_tensor_diagonal_patch_network_right)` (LABEL_TAC "f2") THENL
   [REWRITE_TAC[tr_tensor_diagonal_map_flow; o_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `v:B` THEN DISCH_TAC THEN
      REWRITE_TAC[tr_tensor_diagonal_patch_network_right; tr_tensor_diagonal_on_dart] THEN
      ASM_SMT_TAC[tr_tensor_diagonal_patch_network_sum_set; IN_IMAGE];
      ASM_SMT_TAC[MEM; TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_FLIP_RIGHT;
        TR_TENSOR_DIAGONAL_PATCH_NETWORK_RIGHT_IN;
        TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_RIGHT_MEM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:(A+B)#num->real^2) (tr_tensor_diagonal_patch_network_left p) =
                --(u (tr_tensor_diagonal_patch_network_right q))` (LABEL_TAC "pq") THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_FLIP_RIGHT;
     TR_TENSOR_DIAGONAL_PATCH_NETWORK_RIGHT_IN; MEM;
     TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_RIGHT_MEM];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map_total_area (tr_tensor_diagonal_patch_network_sum_set V W) (u:(A+B)#num->real^2) =
                tr_tensor_diagonal_map_total_area V (u o tr_tensor_diagonal_patch_network_left) +
                tr_tensor_diagonal_map_total_area W (u o tr_tensor_diagonal_patch_network_right)` SUBST1_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_map_total_area; tr_tensor_diagonal_patch_network_sum_set] THEN
    SUBGOAL_THEN `DISJOINT (IMAGE (INL:A->A+B) V) (IMAGE (INR:B->A+B) W)` ASSUME_TAC THENL
     [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN MESON_TAC[distinctness "sum"];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_UNION; FINITE_IMAGE; SUM_IMAGE; injectivity "sum"; o_DEF;
      tr_tensor_diagonal_map_vertex_area; tr_tensor_diagonal_patch_network_left;
      tr_tensor_diagonal_patch_network_right; tr_tensor_diagonal_on_dart];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_map_disk; tr_tensor_diagonal_patch_network_joint_legs; MAP_APPEND;
    MAP; MAP_o;
    TR_TENSOR_DIAGONAL_PATCH_NETWORK_AREA_SUBST; TR_TENSOR_DIAGONAL_MAP_FLOW_BOUNDARY_SUM;
    tr_tensor_diagonal_patch_network]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_NODUP_MAP = prove
 (`!(f:A->B) l. (!x y. MEM x l /\ MEM y l /\ f x = f y ==> x = y) /\ tr_tensor_diagonal_list_nodup l
                ==> tr_tensor_diagonal_list_nodup (MAP f l)`,
  ASM_SMT_TAC[tr_tensor_diagonal_list_nodup; PAIRWISE_MAP; PAIRWISE_IMPLIES]);;


let TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_GOOD = prove
 (`!(V:A->bool) (N:(A,S)tr_tensor_diagonal_patch_network) (W:B->bool) N' l p r q t.
     FINITE V /\ FINITE W /\
     tr_tensor_diagonal_patch_network V N /\ tr_tensor_diagonal_patch_network W N' /\
     tr_tensor_diagonal_patch_network_joint V N W N' l p r q t
     ==> tr_tensor_diagonal_patch_network_good (tr_tensor_diagonal_patch_network_sum_set V W)
           (tr_tensor_diagonal_patch_network_joint_graft N N' p q)
           (tr_tensor_diagonal_patch_network_joint_legs l r t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_network_good] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[tr_tensor_diagonal_patch_network_joint; tr_tensor_diagonal_patch_network_good;
      tr_tensor_diagonal_list_nodup] o check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
      "tr_tensor_diagonal_patch_network_joint" with Failure _ -> false)) THEN
    REWRITE_TAC[PAIRWISE_APPEND; PAIRWISE; GSYM ALL_MEM; MEM] THEN STRIP_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_list_nodup; tr_tensor_diagonal_patch_network_joint_legs; PAIRWISE_APPEND;
                PAIRWISE_MAP; TR_TENSOR_DIAGONAL_PATCH_NETWORK_LEFT_INJ; TR_TENSOR_DIAGONAL_PATCH_NETWORK_RIGHT_INJ;
                MEM_APPEND; MEM_MAP] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_NETWORK_LEFT_NE_RIGHT;
      TR_TENSOR_DIAGONAL_PATCH_NETWORK_LEFT_INJ];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_NETWORK_DARTS THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_LEFT_MEM;
      TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_FLIP_LEFT;
      TR_TENSOR_DIAGONAL_PATCH_NETWORK_LEFT_IN; tr_tensor_diagonal_patch_network_joint;
        tr_tensor_diagonal_patch_network_good;
      TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_RIGHT_MEM;
        TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_FLIP_RIGHT;
      TR_TENSOR_DIAGONAL_PATCH_NETWORK_RIGHT_IN];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_DISK THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_PRECONN]]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_SMALL = prove
 (`!(V:A->bool) (N:(A,S)tr_tensor_diagonal_patch_network) (W:B->bool) N' p q w.
     (!v. v IN V ==> tr_tensor_diagonal_local_rule_small (tr_tensor_diagonal_patch_network_rule N v) w) /\
     (!v. v IN W ==> tr_tensor_diagonal_local_rule_small (tr_tensor_diagonal_patch_network_rule N' v) w)
     ==> !v. v IN tr_tensor_diagonal_patch_network_sum_set V W
             ==> tr_tensor_diagonal_local_rule_small
                   (tr_tensor_diagonal_patch_network_rule (tr_tensor_diagonal_patch_network_joint_graft N N' p q) v) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_network_joint_graft; tr_tensor_diagonal_patch_network_rule;
              tr_tensor_diagonal_patch_network_sum_set; IN_UNION; IN_IMAGE] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[tr_tensor_diagonal_sum_elim] THEN ASM_MESON_TAC[]);;

(* Proof tools for the evaluation of a graft.                                *)

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_EXTENSIONAL = prove
 (`!s (f:A->B). EXTENSIONAL s f <=> !x. ~(x IN s) ==> f x = ARB`,
  REWRITE_TAC[GSYM IN_EXTENSIONAL] THEN REWRITE_TAC[IN]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_SWAP_SWAP = prove
 (`!k:A#B. tr_tensor_diagonal_swap (tr_tensor_diagonal_swap k) = k`,
  REWRITE_TAC[tr_tensor_diagonal_swap; FST; SND; PAIR]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_ISUM_JOIN = prove
 (`!(S1:X->bool) (S2:Y->bool) (SG:Z->bool) j p1 p2 (f:Z->int).
     FINITE SG /\
     (!a b. a IN S1 /\ b IN S2 ==> j a b IN SG /\ p1 (j a b) = a /\ p2 (j a b) = b) /\
     (!c. c IN SG ==> p1 c IN S1 /\ p2 c IN S2 /\ j (p1 c) (p2 c) = c)
     ==> isum SG f = isum S1 (\a. isum S2 (\b. f (j a b)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p1:Z->X`; `f:Z->int`; `SG:Z->bool`; `S1:X->bool`] ISUM_GROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `a:X` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `{c | c IN SG /\ (p1:Z->X) c = a} = IMAGE ((j:X->Y->Z) a) S2` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(j:X->Y->Z) a`; `f:Z->int`; `S2:Y->bool`] ISUM_IMAGE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_APPEND_EQ = prove
 (`!(a:X list) b c d. LENGTH a = LENGTH c ==> (APPEND a b = APPEND c d <=> a = c /\ b = d)`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[LENGTH; APPEND; GSYM NOT_SUC; SUC_INJ; CONS_11] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_MSG_LEFT = prove
 (`!(N:(A,S)tr_tensor_diagonal_patch_network) (N':(B,S)tr_tensor_diagonal_patch_network) p q s d.
     tr_tensor_diagonal_patch_network_msg (tr_tensor_diagonal_patch_network_joint_graft N N' p q) s
       (tr_tensor_diagonal_patch_network_left d) =
     tr_tensor_diagonal_patch_network_msg N (s o INL) d`,
  REWRITE_TAC[tr_tensor_diagonal_patch_network_msg; tr_tensor_diagonal_local_rule_messages;
              tr_tensor_diagonal_patch_network_joint_graft; tr_tensor_diagonal_patch_network_rule;
              tr_tensor_diagonal_patch_network_left; tr_tensor_diagonal_on_dart;
                tr_tensor_diagonal_sum_elim; o_THM]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_MSG_RIGHT = prove
 (`!(N:(A,S)tr_tensor_diagonal_patch_network) (N':(B,S)tr_tensor_diagonal_patch_network) p q s d.
     tr_tensor_diagonal_patch_network_msg (tr_tensor_diagonal_patch_network_joint_graft N N' p q) s
       (tr_tensor_diagonal_patch_network_right d) =
     tr_tensor_diagonal_patch_network_msg N' (s o INR) d`,
  REWRITE_TAC[tr_tensor_diagonal_patch_network_msg; tr_tensor_diagonal_local_rule_messages;
              tr_tensor_diagonal_patch_network_joint_graft; tr_tensor_diagonal_patch_network_rule;
              tr_tensor_diagonal_patch_network_right; tr_tensor_diagonal_on_dart;
                tr_tensor_diagonal_sum_elim; o_THM]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_MSG_LEFT_O = prove
 (`!(N:(A,S)tr_tensor_diagonal_patch_network) (N':(B,S)tr_tensor_diagonal_patch_network) p q s.
     tr_tensor_diagonal_patch_network_msg (tr_tensor_diagonal_patch_network_joint_graft N N' p q) s o
       tr_tensor_diagonal_patch_network_left =
     tr_tensor_diagonal_patch_network_msg N (s o INL)`,
  REWRITE_TAC[FUN_EQ_THM; o_THM; TR_TENSOR_DIAGONAL_PATCH_NETWORK_MSG_LEFT]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_MSG_RIGHT_O = prove
 (`!(N:(A,S)tr_tensor_diagonal_patch_network) (N':(B,S)tr_tensor_diagonal_patch_network) p q s.
     tr_tensor_diagonal_patch_network_msg (tr_tensor_diagonal_patch_network_joint_graft N N' p q) s o
       tr_tensor_diagonal_patch_network_right =
     tr_tensor_diagonal_patch_network_msg N' (s o INR)`,
  REWRITE_TAC[FUN_EQ_THM; o_THM; TR_TENSOR_DIAGONAL_PATCH_NETWORK_MSG_RIGHT]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_WEIGHT_SPLIT = prove
 (`!(V:A->bool) (W:B->bool) (N:(A,S)tr_tensor_diagonal_patch_network) N' p q s.
     FINITE V /\ FINITE W
     ==> tr_tensor_diagonal_patch_network_weight (tr_tensor_diagonal_patch_network_sum_set V W)
           (tr_tensor_diagonal_patch_network_joint_graft N N' p q) s =
         tr_tensor_diagonal_patch_network_weight V N (s o INL) *
         tr_tensor_diagonal_patch_network_weight W N' (s o INR)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_network_weight; tr_tensor_diagonal_patch_network_sum_set;
              tr_tensor_diagonal_patch_network_joint_graft; tr_tensor_diagonal_patch_network_rule] THEN
  SUBGOAL_THEN `DISJOINT (IMAGE (INL:A->A+B) V) (IMAGE (INR:B->A+B) W)` ASSUME_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN MESON_TAC[distinctness "sum"];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IPRODUCT_UNION; FINITE_IMAGE] THEN
  SUBGOAL_THEN `(!x y. x IN V /\ y IN V /\ (INL:A->A+B) x = INL y ==> x = y) /\
                (!x y. x IN W /\ y IN W /\ (INR:B->A+B) x = INR y ==> x = y)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[injectivity "sum"] THEN MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[MATCH_MP IPRODUCT_IMAGE th]) THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[MATCH_MP IPRODUCT_IMAGE th]) THEN
  REWRITE_TAC[o_DEF; tr_tensor_diagonal_sum_elim]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_STATES_JOIN = prove
 (`!(V:A->bool) (W:B->bool) (N:(A,S)tr_tensor_diagonal_patch_network) N' p q s1 s2.
     s1 IN tr_tensor_diagonal_patch_network_states V N /\ s2 IN tr_tensor_diagonal_patch_network_states W N'
     ==> tr_tensor_diagonal_sum_elim s1 s2 IN
           tr_tensor_diagonal_patch_network_states (tr_tensor_diagonal_patch_network_sum_set V W)
             (tr_tensor_diagonal_patch_network_joint_graft N N' p q) /\
         tr_tensor_diagonal_sum_elim s1 s2 o INL = s1 /\ tr_tensor_diagonal_sum_elim s1 s2 o INR = s2`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_network_states; tr_tensor_diagonal_local_rule_states;
              IN_CARTESIAN_PRODUCT; TR_TENSOR_DIAGONAL_PATCH_NETWORK_EXTENSIONAL;
              tr_tensor_diagonal_patch_network_joint_graft; tr_tensor_diagonal_patch_network_rule;
              tr_tensor_diagonal_patch_network_sum_set; IN_UNION; IN_IMAGE] THEN
  STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM; tr_tensor_diagonal_sum_elim] THEN
  ASM_SMT_TAC[sum_INDUCT; tr_tensor_diagonal_sum_elim]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_STATES_SPLIT = prove
 (`!(V:A->bool) (W:B->bool) (N:(A,S)tr_tensor_diagonal_patch_network) N' p q s.
     s IN tr_tensor_diagonal_patch_network_states (tr_tensor_diagonal_patch_network_sum_set V W)
            (tr_tensor_diagonal_patch_network_joint_graft N N' p q)
     ==> s o INL IN tr_tensor_diagonal_patch_network_states V N /\
         s o INR IN tr_tensor_diagonal_patch_network_states W N' /\
         tr_tensor_diagonal_sum_elim (s o INL) (s o INR) = s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_network_states; tr_tensor_diagonal_local_rule_states;
              IN_CARTESIAN_PRODUCT; TR_TENSOR_DIAGONAL_PATCH_NETWORK_EXTENSIONAL;
              tr_tensor_diagonal_patch_network_joint_graft; tr_tensor_diagonal_patch_network_rule;
              tr_tensor_diagonal_patch_network_sum_set; IN_UNION; IN_IMAGE] THEN
  STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[tr_tensor_diagonal_sum_elim];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[tr_tensor_diagonal_sum_elim];
    MATCH_MP_TAC sum_INDUCT THEN REWRITE_TAC[tr_tensor_diagonal_sum_elim; o_THM]]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_FLIP_IFF = prove
 (`!(V:A->bool) (N:(A,S)tr_tensor_diagonal_patch_network) (W:B->bool) N' l p r q t s.
     tr_tensor_diagonal_patch_network_joint V N W N' l p r q t
     ==> ((!d. d IN tr_tensor_diagonal_dart (tr_tensor_diagonal_patch_network_sum_set V W) /\
               ~MEM d (tr_tensor_diagonal_patch_network_joint_legs l r t)
               ==> tr_tensor_diagonal_patch_network_msg (tr_tensor_diagonal_patch_network_joint_graft N N' p q) s
                     (tr_tensor_diagonal_patch_network_graph (tr_tensor_diagonal_patch_network_joint_graft N N' p q) d) =
                   tr_tensor_diagonal_swap
                     (tr_tensor_diagonal_patch_network_msg (tr_tensor_diagonal_patch_network_joint_graft N N' p q) s d)) <=>
          (!d. d IN tr_tensor_diagonal_dart V /\ ~MEM d (APPEND l (CONS p r))
               ==> tr_tensor_diagonal_patch_network_msg N (s o INL) (tr_tensor_diagonal_patch_network_graph N d) =
                   tr_tensor_diagonal_swap (tr_tensor_diagonal_patch_network_msg N (s o INL) d)) /\
          (!d. d IN tr_tensor_diagonal_dart W /\ ~MEM d (CONS q t)
               ==> tr_tensor_diagonal_patch_network_msg N' (s o INR) (tr_tensor_diagonal_patch_network_graph N' d) =
                   tr_tensor_diagonal_swap (tr_tensor_diagonal_patch_network_msg N' (s o INR) d)) /\
          tr_tensor_diagonal_patch_network_msg N (s o INL) p =
          tr_tensor_diagonal_swap (tr_tensor_diagonal_patch_network_msg N' (s o INR) q))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_patch_network_joint;
    tr_tensor_diagonal_patch_network_good]) THEN
  EQ_TAC THENL
   [ASM_SMT_TAC[MEM; MEM_APPEND; TR_TENSOR_DIAGONAL_PATCH_NETWORK_LEFT_IN;
     TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_FLIP_LEFT; TR_TENSOR_DIAGONAL_PATCH_NETWORK_MSG_LEFT;
     TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_LEFT_MEM; TR_TENSOR_DIAGONAL_PATCH_NETWORK_RIGHT_IN;
     TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_FLIP_RIGHT; TR_TENSOR_DIAGONAL_PATCH_NETWORK_MSG_RIGHT;
     TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_RIGHT_MEM];
    STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_NETWORK_DARTS THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_NETWORK_LEFT_IN; TR_TENSOR_DIAGONAL_PATCH_NETWORK_RIGHT_IN;
      TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_FLIP_LEFT; TR_TENSOR_DIAGONAL_PATCH_NETWORK_MSG_LEFT;
      TR_TENSOR_DIAGONAL_PATCH_NETWORK_MSG_RIGHT; TR_TENSOR_DIAGONAL_PATCH_NETWORK_SWAP_SWAP;
      TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_LEFT_MEM;
        TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_FLIP_RIGHT;
      TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_RIGHT_MEM]]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_LEGAL_IFF = prove
 (`!(V:A->bool) (N:(A,S)tr_tensor_diagonal_patch_network) (W:B->bool) N' l p r q t s x y z.
     tr_tensor_diagonal_patch_network_joint V N W N' l p r q t /\ LENGTH x = LENGTH l /\ LENGTH y = LENGTH t
     ==> (tr_tensor_diagonal_patch_network_legal (tr_tensor_diagonal_patch_network_sum_set V W)
            (tr_tensor_diagonal_patch_network_joint_graft N N' p q) (tr_tensor_diagonal_patch_network_joint_legs l r t) s
            (APPEND (APPEND x y) z) <=>
          tr_tensor_diagonal_patch_network_legal V N (APPEND l (CONS p r)) (s o INL)
            (APPEND x (CONS (tr_tensor_diagonal_swap (tr_tensor_diagonal_patch_network_msg N' (s o INR) q)) z)) /\
          tr_tensor_diagonal_patch_network_legal W N' (CONS q t) (s o INR)
            (CONS (tr_tensor_diagonal_patch_network_msg N' (s o INR) q) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_patch_network_legal;
    TR_TENSOR_DIAGONAL_PATCH_NETWORK_FLIP_IFF] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_patch_network_joint_legs; MAP_APPEND; MAP; MAP_o;
    TR_TENSOR_DIAGONAL_PATCH_NETWORK_MSG_LEFT_O;
    TR_TENSOR_DIAGONAL_PATCH_NETWORK_MSG_RIGHT_O; LENGTH_APPEND; LENGTH_MAP;
      TR_TENSOR_DIAGONAL_PATCH_NETWORK_APPEND_EQ]);;


let TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_EVAL_GRAFT = prove
 (`!(V:A->bool) (N:(A,S)tr_tensor_diagonal_patch_network) (W:B->bool) N' l p r q t
    (Ix:I->bool) label x y z.
     FINITE V /\ FINITE W /\
     tr_tensor_diagonal_patch_network V N /\ tr_tensor_diagonal_patch_network W N' /\
     tr_tensor_diagonal_patch_network_joint V N W N' l p r q t /\
     FINITE Ix /\ (!i j. i IN Ix /\ j IN Ix /\ label i = label j ==> i = j) /\
     (!s. s IN tr_tensor_diagonal_patch_network_states W N'
          ==> ?i. i IN Ix /\ tr_tensor_diagonal_patch_network_msg N' s q = label i) /\
     LENGTH x = LENGTH l /\ LENGTH y = LENGTH t
     ==> tr_tensor_diagonal_patch_network_eval (tr_tensor_diagonal_patch_network_sum_set V W)
           (tr_tensor_diagonal_patch_network_joint_graft N N' p q) (tr_tensor_diagonal_patch_network_joint_legs l r t)
           (APPEND (APPEND x y) z) =
         isum Ix (\i. tr_tensor_diagonal_patch_network_eval V N (APPEND l (CONS p r))
                        (APPEND x (CONS (tr_tensor_diagonal_swap (label i)) z)) *
                      tr_tensor_diagonal_patch_network_eval W N' (CONS q t) (CONS (label i) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_GRAFT o
    (fun th -> CONJ (ASSUME `tr_tensor_diagonal_patch_network (V:A->bool) (N:(A,S)tr_tensor_diagonal_patch_network)`)
                 (CONJ (ASSUME `tr_tensor_diagonal_patch_network (W:B->bool)
                    (N':(B,S)tr_tensor_diagonal_patch_network)`) th))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_patch_network_states V (N:(A,S)tr_tensor_diagonal_patch_network)) /\
                FINITE (tr_tensor_diagonal_patch_network_states W (N':(B,S)tr_tensor_diagonal_patch_network)) /\
                FINITE (tr_tensor_diagonal_patch_network_states (tr_tensor_diagonal_patch_network_sum_set V W)
                          (tr_tensor_diagonal_patch_network_joint_graft N N' p q))` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_patch_network_states; tr_tensor_diagonal_local_rule_states;
     FINITE_CARTESIAN_PRODUCT_FINITE; tr_tensor_diagonal_patch_network;
       tr_tensor_diagonal_local_rule;
     tr_tensor_diagonal_patch_network_sum_set; FINITE_UNION; FINITE_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_network_eval] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_patch_network_states V (N:(A,S)tr_tensor_diagonal_patch_network)`;
                 `tr_tensor_diagonal_patch_network_states W (N':(B,S)tr_tensor_diagonal_patch_network)`;
                 `tr_tensor_diagonal_patch_network_states (tr_tensor_diagonal_patch_network_sum_set V W)
                    (tr_tensor_diagonal_patch_network_joint_graft (N:(A,S)tr_tensor_diagonal_patch_network)
                       (N':(B,S)tr_tensor_diagonal_patch_network) p q)`;
                 `\s1:A->S s2:B->S. tr_tensor_diagonal_sum_elim s1 s2`;
                 `\s:A+B->S. s o INL`; `\s:A+B->S. s o INR`;
                 `\s:A+B->S. if tr_tensor_diagonal_patch_network_legal (tr_tensor_diagonal_patch_network_sum_set V W)
                                  (tr_tensor_diagonal_patch_network_joint_graft (N:(A,S)tr_tensor_diagonal_patch_network)
                                     (N':(B,S)tr_tensor_diagonal_patch_network) p q)
                                  (tr_tensor_diagonal_patch_network_joint_legs l r t) s (APPEND (APPEND x y) z)
                             then tr_tensor_diagonal_patch_network_weight (tr_tensor_diagonal_patch_network_sum_set V W)
                                    (tr_tensor_diagonal_patch_network_joint_graft N N' p q) s
                             else &0`] TR_TENSOR_DIAGONAL_PATCH_NETWORK_ISUM_JOIN) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_NETWORK_STATES_JOIN; TR_TENSOR_DIAGONAL_PATCH_NETWORK_STATES_SPLIT];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM ISUM_RMUL; GSYM ISUM_LMUL; MATCH_MP ISUM_SWAP (CONJ (ASSUME `FINITE
    (Ix:I->bool)`) (ASSUME `FINITE (tr_tensor_diagonal_patch_network_states V
    (N:(A,S)tr_tensor_diagonal_patch_network))`));
    MATCH_MP ISUM_SWAP (CONJ (ASSUME `FINITE (Ix:I->bool)`) (ASSUME `FINITE
    (tr_tensor_diagonal_patch_network_states W (N':(B,S)tr_tensor_diagonal_patch_network))`))] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `a:A->S` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `b:B->S` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_NETWORK_WEIGHT_SPLIT;
    TR_TENSOR_DIAGONAL_PATCH_NETWORK_LEGAL_IFF; TR_TENSOR_DIAGONAL_PATCH_NETWORK_STATES_JOIN] THEN
  SUBGOAL_THEN `?i0:I. i0 IN Ix /\ tr_tensor_diagonal_patch_network_msg (N':(B,S)tr_tensor_diagonal_patch_network) b q =
                       label i0` (X_CHOOSE_THEN `i0:I` STRIP_ASSUME_TAC) THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [rand(rand w); `{i0:I}`; `Ix:I->bool`] ISUM_SUPERSET)) THEN
  ASM_SMT_TAC[tr_tensor_diagonal_patch_network_legal; MAP; ISUM_SING]);;

(* ------------------------------------------------------------------------- *)
(* Becoming a piece.                                                         *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_patch_network_rename = new_definition
 `tr_tensor_diagonal_patch_network_rename (N:(A,S)tr_tensor_diagonal_patch_network) (e:A->B) (e':B->A) =
    tr_tensor_diagonal_patch_mk_network (tr_tensor_diagonal_map_rename (tr_tensor_diagonal_patch_network_graph N) e e')
      (\w. tr_tensor_diagonal_patch_network_rule N (e' w))`;;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_RENAME = prove
 (`!(V:A->bool) (W:B->bool) (N:(A,S)tr_tensor_diagonal_patch_network) e e'.
     tr_tensor_diagonal_patch_network V N /\ tr_tensor_diagonal_equiv V W e e'
     ==> tr_tensor_diagonal_patch_network W (tr_tensor_diagonal_patch_network_rename N e e')`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_network; tr_tensor_diagonal_patch_network_rename;
    tr_tensor_diagonal_patch_network_graph; tr_tensor_diagonal_patch_network_rule;
    TR_TENSOR_DIAGONAL_MAP_RENAME; tr_tensor_diagonal_equiv]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_GOOD_RENAME = prove
 (`!(V:A->bool) (W:B->bool) (N:(A,S)tr_tensor_diagonal_patch_network) e e' l.
     tr_tensor_diagonal_patch_network V N /\ tr_tensor_diagonal_equiv V W e e' /\
     tr_tensor_diagonal_patch_network_good V N l
     ==> tr_tensor_diagonal_patch_network_good W (tr_tensor_diagonal_patch_network_rename N e e')
           (MAP (tr_tensor_diagonal_on_dart e) l)`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_network_good; tr_tensor_diagonal_patch_network_rename;
    tr_tensor_diagonal_patch_network_graph; TR_TENSOR_DIAGONAL_MAP_IN_DART;
    TR_TENSOR_DIAGONAL_PATCH_NETWORK_NODUP_MAP; tr_tensor_diagonal_on_dart;
    tr_tensor_diagonal_equiv; MEM_MAP; TR_TENSOR_DIAGONAL_MAP_RENAME_FLIP_APPLY;
    TR_TENSOR_DIAGONAL_MAP_DISK_RENAME; TR_TENSOR_DIAGONAL_MAP_PRECONN_RENAME;
    tr_tensor_diagonal_patch_network]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_RENAME_PARTS = prove
 (`!(N:(A,S)tr_tensor_diagonal_patch_network) (e:A->B) e'.
     tr_tensor_diagonal_patch_network_graph (tr_tensor_diagonal_patch_network_rename N e e') =
     tr_tensor_diagonal_map_rename (tr_tensor_diagonal_patch_network_graph N) e e' /\
     tr_tensor_diagonal_patch_network_rule (tr_tensor_diagonal_patch_network_rename N e e') =
     (\w. tr_tensor_diagonal_patch_network_rule N (e' w))`,
  REWRITE_TAC[tr_tensor_diagonal_patch_network_rename; tr_tensor_diagonal_patch_network_graph;
              tr_tensor_diagonal_patch_network_rule]);;


let TR_TENSOR_DIAGONAL_PATCH_NETWORK_EVAL_RENAME = prove
 (`!(V:A->bool) (W:B->bool) (N:(A,S)tr_tensor_diagonal_patch_network) e e' l x.
     FINITE V /\ tr_tensor_diagonal_patch_network V N /\ tr_tensor_diagonal_equiv V W e e' /\
     (!d. MEM d l ==> FST d IN V)
     ==> tr_tensor_diagonal_patch_network_eval W (tr_tensor_diagonal_patch_network_rename N e e')
           (MAP (tr_tensor_diagonal_on_dart e) l) x =
         tr_tensor_diagonal_patch_network_eval V N l x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fin") (CONJUNCTS_THEN2 (LABEL_TAC "net")
    (CONJUNCTS_THEN2 (LABEL_TAC "eq") (LABEL_TAC "lV")))) THEN
  USE_THEN "eq" (STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_equiv]) THEN
  SUBGOAL_THEN `!s:A->S d. FST d IN V
      ==> tr_tensor_diagonal_patch_network_msg (tr_tensor_diagonal_patch_network_rename N e e')
            (\w:B. if w IN W then s ((e':B->A) w) else ARB) (tr_tensor_diagonal_on_dart (e:A->B) d) =
          tr_tensor_diagonal_patch_network_msg N s d` (LABEL_TAC "msg") THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_patch_network_msg; tr_tensor_diagonal_local_rule_messages;
     TR_TENSOR_DIAGONAL_PATCH_NETWORK_RENAME_PARTS; tr_tensor_diagonal_on_dart];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d. FST d IN V
      ==> tr_tensor_diagonal_map_rename (tr_tensor_diagonal_patch_network_graph (N:(A,S)tr_tensor_diagonal_patch_network))
            e e' (tr_tensor_diagonal_on_dart (e:A->B) d) =
          tr_tensor_diagonal_on_dart e (tr_tensor_diagonal_patch_network_graph N d)` (LABEL_TAC "flip") THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_on_dart; TR_TENSOR_DIAGONAL_MAP_RENAME_FLIP_APPLY];
    ALL_TAC] THEN
  SUBGOAL_THEN `!st:A->S. tr_tensor_diagonal_patch_network_weight W (tr_tensor_diagonal_patch_network_rename N e e')
                  (\w:B. if w IN W then st ((e':B->A) w) else ARB) =
                tr_tensor_diagonal_patch_network_weight V N st` (LABEL_TAC "wt") THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_patch_network_weight;
     TR_TENSOR_DIAGONAL_PATCH_NETWORK_RENAME_PARTS;
     TR_TENSOR_DIAGONAL_MAP_EQUIV_IMAGE; IPRODUCT_IMAGE; IPRODUCT_EQ; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!st:A->S. tr_tensor_diagonal_patch_network_legal W (tr_tensor_diagonal_patch_network_rename N e e')
                  (MAP (tr_tensor_diagonal_on_dart e) l) (\w:B. if w IN W then st ((e':B->A) w) else ARB) x <=>
                tr_tensor_diagonal_patch_network_legal V N l st x` (LABEL_TAC "legal") THENL
   [GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_patch_network_legal; TR_TENSOR_DIAGONAL_PATCH_NETWORK_RENAME_PARTS] THEN
    BINOP_TAC THENL
     [EQ_TAC THEN DISCH_TAC THENL
       [ASM_SMT_TAC[tr_tensor_diagonal_patch_network; tr_tensor_diagonal_map;
         TR_TENSOR_DIAGONAL_MAP_IN_DART;
         tr_tensor_diagonal_on_dart; TR_TENSOR_DIAGONAL_MAP_MEM_MAP_ON_DART];
        X_GEN_TAC `d':B#num` THEN STRIP_TAC THEN
        SUBGOAL_THEN `?d:A#num. d IN tr_tensor_diagonal_dart V /\ d' = tr_tensor_diagonal_on_dart (e:A->B) d`
          (X_CHOOSE_THEN `d:A#num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THENL
         [EXISTS_TAC `((e':B->A) (FST(d':B#num)),SND d')` THEN
          ASM_SMT_TAC[tr_tensor_diagonal_on_dart; TR_TENSOR_DIAGONAL_MAP_IN_DART];
          ALL_TAC] THEN
        ASM_SMT_TAC[tr_tensor_diagonal_patch_network; tr_tensor_diagonal_map;
          TR_TENSOR_DIAGONAL_MAP_IN_DART;
          TR_TENSOR_DIAGONAL_MAP_MEM_MAP_ON_DART]];
      AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[GSYM MAP_o] THEN MATCH_MP_TAC MAP_EQ THEN
      ASM_SIMP_TAC[GSYM ALL_MEM; o_THM]];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_network_eval] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC ISUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC `\s:A->S w:B. if w IN W then s ((e':B->A) w) else ARB` THEN
  EXISTS_TAC `\s:B->S v:A. if v IN V then s ((e:A->B) v) else ARB` THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_network_states; tr_tensor_diagonal_local_rule_states;
    IN_CARTESIAN_PRODUCT; TR_TENSOR_DIAGONAL_PATCH_NETWORK_EXTENSIONAL;
    TR_TENSOR_DIAGONAL_PATCH_NETWORK_RENAME_PARTS] THEN
  ASM_SMT_TAC[]);;

(* Any network on a finite vertex set has a copy with states in num (same    *)
(* graph, evaluation, width bounds and messages), so that networks with      *)
(* different state types can be put into a common one before grafting.       *)

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_RESTATE = prove
 (`!(V:A->bool) (N:(A,S)tr_tensor_diagonal_patch_network).
     FINITE V /\ tr_tensor_diagonal_patch_network V N
     ==> ?N':(A,num)tr_tensor_diagonal_patch_network.
           tr_tensor_diagonal_patch_network V N' /\
           tr_tensor_diagonal_patch_network_graph N' = tr_tensor_diagonal_patch_network_graph N /\
           (!l x. (!d. MEM d l ==> FST d IN V)
                  ==> tr_tensor_diagonal_patch_network_eval V N' l x = tr_tensor_diagonal_patch_network_eval V N l x) /\
           (!w v. v IN V /\ tr_tensor_diagonal_local_rule_small (tr_tensor_diagonal_patch_network_rule N v) w
                  ==> tr_tensor_diagonal_local_rule_small (tr_tensor_diagonal_patch_network_rule N' v) w) /\
           (!s'. s' IN tr_tensor_diagonal_patch_network_states V N'
                 ==> ?s. s IN tr_tensor_diagonal_patch_network_states V N /\
                         !d. FST d IN V
                             ==> tr_tensor_diagonal_patch_network_msg N' s' d = tr_tensor_diagonal_patch_network_msg N s d)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fin") (LABEL_TAC "net")) THEN
  SUBGOAL_THEN `!v:A. ?f:num->S. v IN (V:A->bool) ==>
        (!m. m < CARD (tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_patch_network_rule (N:(A,S)tr_tensor_diagonal_patch_network) v))
             ==> f m IN tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_patch_network_rule N v)) /\
        (!y. y IN tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_patch_network_rule N v)
             ==> ?!m. m < CARD (tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_patch_network_rule N v)) /\
                      f m = y)`
    MP_TAC THENL
   [ASM_SMT_TAC[HAS_SIZE_INDEX; HAS_SIZE; tr_tensor_diagonal_patch_network;
     tr_tensor_diagonal_local_rule];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_THEN `f:A->num->S` (LABEL_TAC "f"))] THEN
  ABBREV_TAC `N2 = tr_tensor_diagonal_patch_mk_network (tr_tensor_diagonal_patch_network_graph N)
     (\v:A. tr_tensor_diagonal_mk_local_rule
             {m:num | m < CARD (tr_tensor_diagonal_local_rule_state
                                  (tr_tensor_diagonal_patch_network_rule (N:(A,S)tr_tensor_diagonal_patch_network) v))}
             (\m p. tr_tensor_diagonal_local_rule_msg (tr_tensor_diagonal_patch_network_rule N v) ((f:A->num->S) v m) p)
             (\m. tr_tensor_diagonal_local_rule_wt (tr_tensor_diagonal_patch_network_rule N v) (f v m)))` THEN
  EXISTS_TAC `N2:(A,num)tr_tensor_diagonal_patch_network` THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_patch_network_graph N2 = tr_tensor_diagonal_patch_network_graph (N:(A,S)tr_tensor_diagonal_patch_network) /\
    (!v:A. tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_patch_network_rule N2 v) =
           {m:num | m < CARD (tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_patch_network_rule N v))}) /\
    (!v:A m p. tr_tensor_diagonal_local_rule_msg (tr_tensor_diagonal_patch_network_rule N2 v) m p =
               tr_tensor_diagonal_local_rule_msg (tr_tensor_diagonal_patch_network_rule N v) ((f:A->num->S) v m) p) /\
    (!v:A m. tr_tensor_diagonal_local_rule_wt (tr_tensor_diagonal_patch_network_rule N2 v) m =
             tr_tensor_diagonal_local_rule_wt (tr_tensor_diagonal_patch_network_rule N v) (f v m))`
    STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_patch_network_graph; tr_tensor_diagonal_patch_network_rule;
     tr_tensor_diagonal_local_rule_state; tr_tensor_diagonal_local_rule_msg;
       tr_tensor_diagonal_local_rule_wt];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s':A->num d. FST d IN V
      ==> tr_tensor_diagonal_patch_network_msg N2 s' d =
          tr_tensor_diagonal_patch_network_msg N (\v. if v IN V then (f:A->num->S) v (s' v) else ARB) d`
    (LABEL_TAC "msg") THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_patch_network_msg; tr_tensor_diagonal_local_rule_messages];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v:A m. v IN V /\ m < CARD (tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_patch_network_rule (N:(A,S)tr_tensor_diagonal_patch_network) v))
                  ==> (@m'. m' < CARD (tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_patch_network_rule N v)) /\
                            (f:A->num->S) v m' = f v m) = m` (LABEL_TAC "sel") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "net" (MP_TAC o REWRITE_RULE[tr_tensor_diagonal_patch_network]) THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_patch_network; tr_tensor_diagonal_local_rule; FINITE_NUMSEG_LT];
    ASM_REWRITE_TAC[];
    ALL_TAC;
    REPEAT GEN_TAC THEN ASM_REWRITE_TAC[tr_tensor_diagonal_local_rule_small; FINITE_NUMSEG_LT;
      CARD_NUMSEG_LT; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    X_GEN_TAC `s':A->num` THEN DISCH_TAC THEN
    EXISTS_TAC `\v:A. if v IN V then (f:A->num->S) v (s' v) else ARB` THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `(s':A->num) IN tr_tensor_diagonal_patch_network_states V N2` THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_patch_network_states; tr_tensor_diagonal_local_rule_states;
      IN_CARTESIAN_PRODUCT; TR_TENSOR_DIAGONAL_PATCH_NETWORK_EXTENSIONAL; IN_ELIM_THM]] THEN
  MAP_EVERY X_GEN_TAC [`l:(A#num)list`; `X:(num#num)list`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x':A->num. tr_tensor_diagonal_patch_network_weight V N2 x' =
                tr_tensor_diagonal_patch_network_weight V (N:(A,S)tr_tensor_diagonal_patch_network)
                  (\v. if v IN V then (f:A->num->S) v (x' v) else ARB)` (LABEL_TAC "wt") THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_patch_network_weight; IPRODUCT_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x':A->num. tr_tensor_diagonal_patch_network_legal V N2 l x' X <=>
                tr_tensor_diagonal_patch_network_legal V (N:(A,S)tr_tensor_diagonal_patch_network) l
                  (\v. if v IN V then (f:A->num->S) v (x' v) else ARB) X` (LABEL_TAC "legal") THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[tr_tensor_diagonal_patch_network_legal] THEN BINOP_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_patch_network; tr_tensor_diagonal_map;
       TR_TENSOR_DIAGONAL_MAP_IN_DART];
      AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MAP_EQ THEN ASM_SIMP_TAC[GSYM ALL_MEM]];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_network_eval] THEN
  MATCH_MP_TAC ISUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC `\s':A->num v:A. if v IN V then (f:A->num->S) v (s' v) else ARB` THEN
  EXISTS_TAC `\s:A->S v:A. if v IN V
                           then (@m. m < CARD (tr_tensor_diagonal_local_rule_state
                                         (tr_tensor_diagonal_patch_network_rule (N:(A,S)tr_tensor_diagonal_patch_network) v)) /\
                                     (f:A->num->S) v m = s v)
                           else ARB` THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_patch_network_states; tr_tensor_diagonal_local_rule_states;
    IN_CARTESIAN_PRODUCT; TR_TENSOR_DIAGONAL_PATCH_NETWORK_EXTENSIONAL; IN_ELIM_THM] THEN
  CONJ_TAC THEN ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_LOS_EQ_IFF = prove
 (`!(f:num->A) g n. list_of_seq f n = list_of_seq g n <=> !i. i < n ==> f i = g i`,
  ASM_SMT_TAC[EL_LIST_OF_SEQ; LIST_OF_SEQ_EQ_ON]);;


let TR_TENSOR_DIAGONAL_PATCH_NETWORK_EVAL_OF_FN = prove
 (`!(V:A->bool) (N:(A,S)tr_tensor_diagonal_patch_network) s legs x.
     tr_tensor_diagonal_patch_network_eval V N (list_of_seq legs s) (list_of_seq x s) =
     tr_tensor_diagonal_map_partition V (tr_tensor_diagonal_patch_network_graph N)
       (tr_tensor_diagonal_patch_network_rule N) {i:num | i < s} legs x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_network_eval; tr_tensor_diagonal_map_partition;
              tr_tensor_diagonal_patch_network_states; tr_tensor_diagonal_patch_network_weight] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `st:A->S` THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_network_legal; tr_tensor_diagonal_map_matched;
              tr_tensor_diagonal_patch_network_msg; TR_TENSOR_DIAGONAL_MAP_MEM_LIST_OF_SEQ; IN_ELIM_THM;
              MAP_LIST_OF_SEQ; TR_TENSOR_DIAGONAL_PATCH_NETWORK_LOS_EQ_IFF; o_THM] THEN
  SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_NODUP_LOS_INJ = prove
 (`!(f:num->A) n. tr_tensor_diagonal_list_nodup (list_of_seq f n)
                  ==> !i j. i < n /\ j < n /\ f i = f j ==> i = j`,
  GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_list_nodup] THEN INDUCT_TAC THEN
  ASM_SMT_TAC[list_of_seq; PAIRWISE_APPEND; MEM; TR_TENSOR_DIAGONAL_MAP_MEM_LIST_OF_SEQ]);;

let TR_TENSOR_DIAGONAL_PATCH_NETWORK_FINITE_EQUIV = prove
 (`!V:A->bool. FINITE V ==> ?e e'. tr_tensor_diagonal_equiv V {i:num | i < CARD V} e e'`,
  ASM_SIMP_TAC[tr_tensor_diagonal_equiv; CARD_EQ_BIJECTIONS; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]);;


let TR_TENSOR_DIAGONAL_PATCH_NETWORK_TO_PIECE = prove
 (`!(V:A->bool) (N:(A,S)tr_tensor_diagonal_patch_network) l s w z.
     FINITE V /\ tr_tensor_diagonal_patch_network V N /\ tr_tensor_diagonal_patch_network_good V N l /\
     LENGTH l = s /\ (!v. v IN V ==> tr_tensor_diagonal_local_rule_small (tr_tensor_diagonal_patch_network_rule N v) w) /\
     CARD V <= 3 * s
     ==> ?t:(S)tr_tensor_diagonal_patch_piece.
           tr_tensor_diagonal_patch_piece s t /\ tr_tensor_diagonal_patch_piece_e t = z /\
           (!v. v < tr_tensor_diagonal_patch_piece_n t
                ==> tr_tensor_diagonal_local_rule_small (tr_tensor_diagonal_patch_piece_rule t v) w) /\
           !x. tr_tensor_diagonal_patch_piece_eval s t x = tr_tensor_diagonal_patch_network_eval V N l (list_of_seq x s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `e:A->num` (X_CHOOSE_TAC `e':num->A`) o
    MATCH_MP TR_TENSOR_DIAGONAL_PATCH_NETWORK_FINITE_EQUIV) THEN
  MP_TAC(ISPECL [`V:A->bool`; `{i:num | i < CARD(V:A->bool)}`;
    `N:(A,S)tr_tensor_diagonal_patch_network`;
                 `e:A->num`; `e':num->A`; `l:(A#num)list`] TR_TENSOR_DIAGONAL_PATCH_NETWORK_EVAL_RENAME) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `LENGTH (MAP (tr_tensor_diagonal_on_dart (e:A->num)) l) = s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LENGTH_MAP]; ALL_TAC] THEN
  SUBGOAL_THEN `list_of_seq (\i. EL i (MAP (tr_tensor_diagonal_on_dart (e:A->num)) l)) s =
                MAP (tr_tensor_diagonal_on_dart e) l` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[LIST_OF_SEQ_EQ_SELF];
    ALL_TAC] THEN
  EXISTS_TAC `tr_tensor_diagonal_patch_mk_piece (CARD(V:A->bool))
                (tr_tensor_diagonal_patch_network_graph (tr_tensor_diagonal_patch_network_rename (N:(A,S)tr_tensor_diagonal_patch_network) (e:A->num) e'))
                (tr_tensor_diagonal_patch_network_rule (tr_tensor_diagonal_patch_network_rename N e e'))
                (\i. EL i (MAP (tr_tensor_diagonal_on_dart e) l)) z` THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_piece; tr_tensor_diagonal_patch_piece_n; tr_tensor_diagonal_patch_piece_G;
              tr_tensor_diagonal_patch_piece_rule; tr_tensor_diagonal_patch_piece_leg; tr_tensor_diagonal_patch_piece_e;
              tr_tensor_diagonal_patch_piece_eval] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_patch_network; tr_tensor_diagonal_patch_network_good; MEM_EL;
    TR_TENSOR_DIAGONAL_PATCH_NETWORK_NODUP_LOS_INJ;
    TR_TENSOR_DIAGONAL_PATCH_NETWORK_RENAME_PARTS; tr_tensor_diagonal_equiv;
      TR_TENSOR_DIAGONAL_PATCH_NETWORK_EVAL_OF_FN; TR_TENSOR_DIAGONAL_PATCH_NETWORK_GOOD_RENAME;
        TR_TENSOR_DIAGONAL_PATCH_NETWORK_RENAME; TR_TENSOR_DIAGONAL_MAP_IN_DART]);;
