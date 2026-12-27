(* ------------------------------------------------------------------------- *)
(* Decoder trees on boundary signals of bounded size: a decoder is realized  *)
(* by a disk network using a list of the boundary inputs and computing a     *)
(* table indexed by a summary label; leaf and fork operations on decoders,   *)
(* and compression along cuts with sparse signed span                        *)
(* (tr_tensor_diagonal_patch_spanned, tr_tensor_diagonal_patch_thin), with   *)
(* the expansion of a thin table into small pieces.                          *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_patch_spec.ml and      *)
(* Tensor/tr_tensor_diagonal_patch_network.ml):                              *)
(* - The labels of width w are tr_tensor_diagonal_crossing_label w (the      *)
(*   numbers below 2 EXP w); tr_tensor_diagonal_patch_msg w is the set of    *)
(*   pairs of labels; tr_tensor_diagonal_patch_bdy w s is the set of         *)
(*   boundary inputs (cartesian_product over the numbers below s, so         *)
(*   EXTENSIONAL). Signals are pairs num#num. Tables on the boundary inputs  *)
(*   are functions (num->num#num)->int, named tf (tau is a constant); every  *)
(*   statement quantifies over boundary inputs in the set, and               *)
(*   tr_tensor_diagonal_patch_spanned, tr_tensor_diagonal_patch_thin,        *)
(*   tr_tensor_diagonal_patch_decoder take w and s explicitly.               *)
(* - tr_tensor_diagonal_patch_send is the identity on number pairs and       *)
(*   tr_tensor_diagonal_patch_encode applies it at every index (kept as      *)
(*   constants, for the files that use them).                                *)
(* - Functions on the labels of width d (representatives, coefficients,      *)
(*   tables) are functions on the numbers below 2 EXP d; sums over these     *)
(*   labels are isum over them. Lists of indices below s are lists of        *)
(*   numbers (that the elements are below s is a hypothesis where it is      *)
(*   used); disjointness of lists is stated with MEM; the list of all        *)
(*   indices is list_of_seq (\i. i) s.                                       *)
(* - tr_tensor_diagonal_patch_decoder asks for a finite vertex set of        *)
(*   numbers and a valid network with states in num (any network transports  *)
(*   to this form by TR_TENSOR_DIAGONAL_PATCH_NETWORK_RENAME and _RESTATE).  *)
(* - tr_tensor_diagonal_patch_node_box (one vertex) is a network on the      *)
(*   vertex set (:1) with identity graph and states the finite set X;        *)
(*   tr_tensor_diagonal_patch_node_legs k is list_of_seq of the ports up to  *)
(*   MIN k 4.                                                                *)
(* - TR_TENSOR_DIAGONAL_PATCH_THIN_EXPAND produces pieces with states in     *)
(*   num; a power of 2 with an integer exponent e is &2 zpow e.              *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 66 of the 67 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_disk_basic.ml";;
needs "Tensor/tr_tensor_diagonal_patch_network.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Bounded signals and boundary inputs.                                      *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_patch_msg = new_definition
 `tr_tensor_diagonal_patch_msg w =
    tr_tensor_diagonal_crossing_label w CROSS tr_tensor_diagonal_crossing_label w`;;

let tr_tensor_diagonal_patch_bdy = new_definition
 `tr_tensor_diagonal_patch_bdy w s =
    cartesian_product {i:num | i < s} (\i. tr_tensor_diagonal_patch_msg w)`;;

let tr_tensor_diagonal_patch_send = new_definition
 `tr_tensor_diagonal_patch_send (a:num#num) = a`;;

let tr_tensor_diagonal_patch_encode = new_definition
 `tr_tensor_diagonal_patch_encode (x:num->num#num) = \i. tr_tensor_diagonal_patch_send (x i)`;;

let tr_tensor_diagonal_patch_diag = new_definition
 `tr_tensor_diagonal_patch_diag (i:num) = (i,i)`;;

let TR_TENSOR_DIAGONAL_PATCH_DIAG_INJ = prove
 (`!i j. tr_tensor_diagonal_patch_diag i = tr_tensor_diagonal_patch_diag j ==> i = j`,
  REWRITE_TAC[tr_tensor_diagonal_patch_diag; PAIR_EQ] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_PATCH_DIAG_SWAP = prove
 (`!i. tr_tensor_diagonal_swap (tr_tensor_diagonal_patch_diag i) = tr_tensor_diagonal_patch_diag i`,
  REWRITE_TAC[tr_tensor_diagonal_swap; tr_tensor_diagonal_patch_diag]);;

let tr_tensor_diagonal_patch_fits = new_definition
 `tr_tensor_diagonal_patch_fits w (x:num#num) <=> FST x < 2 EXP w /\ SND x < 2 EXP w`;;

let TR_TENSOR_DIAGONAL_PATCH_FITS_MONO = prove
 (`!d w x. tr_tensor_diagonal_patch_fits d x /\ d <= w ==> tr_tensor_diagonal_patch_fits w x`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_fits; LTE_TRANS; LE_EXP]);;

let TR_TENSOR_DIAGONAL_PATCH_FITS_DIAG = prove
 (`!w i. i IN tr_tensor_diagonal_crossing_label w
         ==> tr_tensor_diagonal_patch_fits w (tr_tensor_diagonal_patch_diag i)`,
  SIMP_TAC[tr_tensor_diagonal_crossing_label; IN_ELIM_THM; tr_tensor_diagonal_patch_fits;
    tr_tensor_diagonal_patch_diag]);;

let TR_TENSOR_DIAGONAL_PATCH_FITS_SEND = prove
 (`!w a. a IN tr_tensor_diagonal_patch_msg w
         ==> tr_tensor_diagonal_patch_fits w (tr_tensor_diagonal_patch_send a)`,
  ASM_SIMP_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_patch_msg; tr_tensor_diagonal_patch_send;
    tr_tensor_diagonal_patch_fits; IN_CROSS; tr_tensor_diagonal_crossing_label; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* One-vertex networks.                                                      *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_patch_node_port = new_definition
 `tr_tensor_diagonal_patch_node_port (p:num) = (one,p)`;;

let tr_tensor_diagonal_patch_node_legs = new_definition
 `tr_tensor_diagonal_patch_node_legs k = list_of_seq tr_tensor_diagonal_patch_node_port (MIN k 4)`;;

let TR_TENSOR_DIAGONAL_PATCH_NODE_MEM_LEGS = prove
 (`!k p. p < 4
         ==> (MEM (tr_tensor_diagonal_patch_node_port p) (tr_tensor_diagonal_patch_node_legs k) <=> p < k)`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_node_legs; TR_TENSOR_DIAGONAL_MAP_MEM_LIST_OF_SEQ;
    tr_tensor_diagonal_patch_node_port]);;

let tr_tensor_diagonal_patch_node_box = new_definition
 `tr_tensor_diagonal_patch_node_box (X:A->bool) (f:A->(num#num)list) (g:A->int) =
    tr_tensor_diagonal_patch_mk_network (\d:1#num. d)
      (\v:1. tr_tensor_diagonal_mk_local_rule X
               (\a p. if p < LENGTH (f a) then EL p (f a) else (0,0)) g)`;;

let TR_TENSOR_DIAGONAL_PATCH_NODE_NETWORK = prove
 (`!(X:A->bool) f g.
     FINITE X ==> tr_tensor_diagonal_patch_network (:1) (tr_tensor_diagonal_patch_node_box X f g)`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_network; tr_tensor_diagonal_patch_node_box;
    tr_tensor_diagonal_patch_network_graph; tr_tensor_diagonal_patch_network_rule;
      tr_tensor_diagonal_map;
    tr_tensor_diagonal_local_rule; tr_tensor_diagonal_local_rule_state]);;

let TR_TENSOR_DIAGONAL_PATCH_DEC_LIST4 = prove
 (`!(f:num->A). list_of_seq f 0 = [] /\ list_of_seq f 1 = [f 0] /\ list_of_seq f 2 = [f 0; f 1] /\
                list_of_seq f 3 = [f 0; f 1; f 2] /\ list_of_seq f 4 = [f 0; f 1; f 2; f 3]`,
  GEN_TAC THEN REWRITE_TAC[num_CONV `4`; num_CONV `3`; num_CONV `2`; num_CONV `1`; list_of_seq; APPEND]);;

let TR_TENSOR_DIAGONAL_PATCH_DEC_UNIV_ONE = prove
 (`(:1) = {one}`,
  REWRITE_TAC[UNIV_1]);;

let TR_TENSOR_DIAGONAL_PATCH_NODE_GOOD = prove
 (`!(X:A->bool) f g k.
     k <= 4
     ==> tr_tensor_diagonal_patch_network_good (:1) (tr_tensor_diagonal_patch_node_box X f g)
           (tr_tensor_diagonal_patch_node_legs k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `MIN k 4 = k` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_network_good; tr_tensor_diagonal_patch_node_box;
              tr_tensor_diagonal_patch_network_graph] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[tr_tensor_diagonal_patch_node_legs] THEN
    SUBGOAL_THEN `k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_DEC_LIST4; tr_tensor_diagonal_list_nodup;
                PAIRWISE; ALL; tr_tensor_diagonal_patch_node_port; PAIR_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ASM_SMT_TAC[tr_tensor_diagonal_patch_node_legs; TR_TENSOR_DIAGONAL_MAP_MEM_LIST_OF_SEQ;
      tr_tensor_diagonal_patch_node_port; TR_TENSOR_DIAGONAL_MAP_IN_DART];
    REWRITE_TAC[tr_tensor_diagonal_map_disk; tr_tensor_diagonal_map_flow] THEN
    X_GEN_TAC `u:1#num->real^2` THEN STRIP_TAC THEN
    SUBGOAL_THEN `!p. k <= p /\ p < 4 ==> u (one,p) = vec 0:real^2` ASSUME_TAC THENL
     [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `tr_tensor_diagonal_patch_node_port p`) THEN
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_NODE_MEM_LEGS; NOT_LT;
        tr_tensor_diagonal_patch_node_port; TR_TENSOR_DIAGONAL_MAP_IN_DART; IN_UNIV] THEN
      VECTOR_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_map_total_area; TR_TENSOR_DIAGONAL_PATCH_DEC_UNIV_ONE;
      SUM_SING; tr_tensor_diagonal_map_vertex_area; MAP_LIST_OF_SEQ;
      tr_tensor_diagonal_patch_node_legs] THEN
    SUBGOAL_THEN `k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_DEC_LIST4; o_THM; tr_tensor_diagonal_patch_node_port;
      ARITH; tr_tensor_diagonal_map_area; TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES; VECTOR_ADD_RID;
      TR_TENSOR_DIAGONAL_MAP_WEDGE_ZERO] THEN
    REAL_ARITH_TAC;
    ASM_SMT_TAC[tr_tensor_diagonal_map_preconn; one; TR_TENSOR_DIAGONAL_MAP_REACH_REFL]]);;

let TR_TENSOR_DIAGONAL_PATCH_NODE_SMALL = prove
 (`!(X:A->bool) f g b.
     FINITE X /\ CARD X <= 2 EXP b /\
     (!a x. a IN X /\ MEM x (f a) ==> tr_tensor_diagonal_patch_fits b x) /\
     (!a. a IN X ==> abs (g a) <= &1)
     ==> !v. tr_tensor_diagonal_local_rule_small
               (tr_tensor_diagonal_patch_network_rule (tr_tensor_diagonal_patch_node_box X f g) v) b`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_node_box; tr_tensor_diagonal_patch_network_rule;
    tr_tensor_diagonal_local_rule_small; tr_tensor_diagonal_local_rule_state;
    tr_tensor_diagonal_local_rule_msg; tr_tensor_diagonal_local_rule_wt; MEM_EL;
    tr_tensor_diagonal_patch_fits; EXP_LT_0]);;

let TR_TENSOR_DIAGONAL_PATCH_DEC_NODE_MSG = prove
 (`!(X:A->bool) f g (s:1->A) d.
     tr_tensor_diagonal_patch_network_msg (tr_tensor_diagonal_patch_node_box X f g) s d =
     (if SND d < LENGTH (f (s (FST d))) then EL (SND d) (f (s (FST d))) else (0,0))`,
  REWRITE_TAC[tr_tensor_diagonal_patch_network_msg; tr_tensor_diagonal_local_rule_messages;
              tr_tensor_diagonal_patch_node_box; tr_tensor_diagonal_patch_network_rule;
              tr_tensor_diagonal_local_rule_msg]);;

let TR_TENSOR_DIAGONAL_PATCH_DEC_NODE_BOUNDARY = prove
 (`!(X:A->bool) f g k b.
     k <= 4 /\ LENGTH (f b) = k
     ==> MAP (tr_tensor_diagonal_patch_network_msg (tr_tensor_diagonal_patch_node_box X f g) (\v:1. b))
             (tr_tensor_diagonal_patch_node_legs k) = f b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `MIN k 4 = k` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_patch_node_legs; MAP_LIST_OF_SEQ; LIST_OF_SEQ_EQ_SELF;
    LIST_OF_SEQ_EQ_ON; o_THM; TR_TENSOR_DIAGONAL_PATCH_DEC_NODE_MSG;
    tr_tensor_diagonal_patch_node_port]);;

let TR_TENSOR_DIAGONAL_PATCH_DEC_NOT_MEM_LEGS = prove
 (`!k d. k <= 4 /\ d IN tr_tensor_diagonal_dart (:1) /\ ~MEM d (tr_tensor_diagonal_patch_node_legs k)
         ==> k <= SND d`,
  ASM_SMT_TAC[one;
    tr_tensor_diagonal_patch_node_port; TR_TENSOR_DIAGONAL_PATCH_NODE_MEM_LEGS]);;

let TR_TENSOR_DIAGONAL_PATCH_NODE_EVAL = prove
 (`!(X:A->bool) f g k a.
     FINITE X /\ k <= 4 /\ (!a. a IN X ==> LENGTH (f a) = k) /\
     (!a a'. a IN X /\ a' IN X /\ f a = f a' ==> a = a') /\ a IN X
     ==> tr_tensor_diagonal_patch_network_eval (:1) (tr_tensor_diagonal_patch_node_box X f g)
           (tr_tensor_diagonal_patch_node_legs k) (f a) = g a`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_network_eval; tr_tensor_diagonal_patch_network_states;
              tr_tensor_diagonal_local_rule_states] THEN
  SUBGOAL_THEN
   `cartesian_product (:1)
      (\v. tr_tensor_diagonal_local_rule_state
             (tr_tensor_diagonal_patch_network_rule (tr_tensor_diagonal_patch_node_box X f g) v)) =
    IMAGE (\b:A v:1. b) X`
  SUBST1_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_patch_node_box; tr_tensor_diagonal_patch_network_rule;
                tr_tensor_diagonal_local_rule_state; EXTENSION; IN_CARTESIAN_PRODUCT; IN_IMAGE;
                EXTENSIONAL_UNIV; IN_UNIV] THEN
    ASM_SMT_TAC[one];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ISUM_IMAGE; FUN_EQ_THM] THEN
  TRANS_TAC EQ_TRANS `isum X (\b:A. if b = a then (g:A->int) b else &0)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_patch_network_legal; TR_TENSOR_DIAGONAL_PATCH_DEC_NODE_BOUNDARY;
      TR_TENSOR_DIAGONAL_PATCH_DEC_NODE_MSG; tr_tensor_diagonal_patch_node_box;
      tr_tensor_diagonal_patch_network_graph; tr_tensor_diagonal_swap;
      TR_TENSOR_DIAGONAL_PATCH_DEC_NOT_MEM_LEGS; tr_tensor_diagonal_patch_network_weight;
      tr_tensor_diagonal_patch_network_rule; tr_tensor_diagonal_local_rule_wt;
      TR_TENSOR_DIAGONAL_PATCH_DEC_UNIV_ONE; IPRODUCT_SING];
    ASM_REWRITE_TAC[ISUM_DELTA_GEN]]);;

(* ------------------------------------------------------------------------- *)
(* Decoders.                                                                 *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_patch_decoder = new_definition
 `tr_tensor_diagonal_patch_decoder w s d (l:num list) (M:(num->num#num)->num->int) <=>
    ?(V:num->bool) (A:(num,num)tr_tensor_diagonal_patch_network) p t.
      FINITE V /\ tr_tensor_diagonal_patch_network V A /\
      tr_tensor_diagonal_patch_network_good V A (CONS p t) /\
      (!v. v IN V ==> tr_tensor_diagonal_local_rule_small (tr_tensor_diagonal_patch_network_rule A v) (3 * d + 2 * w)) /\
      (!a. a IN tr_tensor_diagonal_patch_network_states V A
           ==> ?i. i < 2 EXP d /\ tr_tensor_diagonal_patch_network_msg A a p = tr_tensor_diagonal_patch_diag i) /\
      LENGTH t = LENGTH l /\
      CARD V + 1 <= 2 * LENGTH l /\
      (!x i. x IN tr_tensor_diagonal_patch_bdy w s /\ i < 2 EXP d
             ==> tr_tensor_diagonal_patch_network_eval V A (CONS p t)
                   (CONS (tr_tensor_diagonal_patch_diag i) (MAP (tr_tensor_diagonal_patch_encode x) l)) =
                 M x i)`;;

let TR_TENSOR_DIAGONAL_PATCH_DEC_LEGS = prove
 (`tr_tensor_diagonal_patch_node_legs 1 = [tr_tensor_diagonal_patch_node_port 0] /\
   tr_tensor_diagonal_patch_node_legs 2 =
     [tr_tensor_diagonal_patch_node_port 0; tr_tensor_diagonal_patch_node_port 1] /\
   tr_tensor_diagonal_patch_node_legs 3 =
     [tr_tensor_diagonal_patch_node_port 0; tr_tensor_diagonal_patch_node_port 1;
      tr_tensor_diagonal_patch_node_port 2]`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_node_legs; TR_TENSOR_DIAGONAL_PATCH_DEC_LIST4]);;

let TR_TENSOR_DIAGONAL_PATCH_DEC_MSG_FINITE = prove
 (`!w. FINITE (tr_tensor_diagonal_patch_msg w) /\ CARD (tr_tensor_diagonal_patch_msg w) = 2 EXP (2 * w)`,
  GEN_TAC THEN SIMP_TAC[tr_tensor_diagonal_patch_msg; tr_tensor_diagonal_crossing_label;
    FINITE_CROSS; FINITE_NUMSEG_LT; CARD_CROSS; CARD_NUMSEG_LT; GSYM EXP_ADD] THEN AP_TERM_TAC THEN
  ARITH_TAC);;

let TR_TENSOR_DIAGONAL_PATCH_DEC_GOOD_GRAPH = prove
 (`!(V:A->bool) (N:(A,S)tr_tensor_diagonal_patch_network) (N':(A,T)tr_tensor_diagonal_patch_network) l.
     tr_tensor_diagonal_patch_network_graph N' = tr_tensor_diagonal_patch_network_graph N
     ==> (tr_tensor_diagonal_patch_network_good V N' l <=> tr_tensor_diagonal_patch_network_good V N l)`,
  SIMP_TAC[tr_tensor_diagonal_patch_network_good]);;

let TR_TENSOR_DIAGONAL_PATCH_DEC_MSG_RESTRICTION = prove
 (`!(N:(A,S)tr_tensor_diagonal_patch_network) V s d.
     FST d IN V
     ==> tr_tensor_diagonal_patch_network_msg N (RESTRICTION V s) d = tr_tensor_diagonal_patch_network_msg N s d`,
  SIMP_TAC[tr_tensor_diagonal_patch_network_msg; tr_tensor_diagonal_local_rule_messages; RESTRICTION]);;

let TR_TENSOR_DIAGONAL_PATCH_DEC_TO_NUM = prove
 (`!(V:A->bool) (N:(A,S)tr_tensor_diagonal_patch_network) p t.
     FINITE V /\ tr_tensor_diagonal_patch_network V N /\
     tr_tensor_diagonal_patch_network_good V N (CONS p t)
     ==> ?(V':num->bool) (N':(num,num)tr_tensor_diagonal_patch_network) p' t'.
           FINITE V' /\ CARD V' = CARD V /\ tr_tensor_diagonal_patch_network V' N' /\
           tr_tensor_diagonal_patch_network_good V' N' (CONS p' t') /\ LENGTH t' = LENGTH t /\
           (!w. (!v. v IN V ==> tr_tensor_diagonal_local_rule_small (tr_tensor_diagonal_patch_network_rule N v) w)
                ==> !v. v IN V' ==> tr_tensor_diagonal_local_rule_small (tr_tensor_diagonal_patch_network_rule N' v) w) /\
           (!x. tr_tensor_diagonal_patch_network_eval V' N' (CONS p' t') x =
                tr_tensor_diagonal_patch_network_eval V N (CONS p t) x) /\
           (!a'. a' IN tr_tensor_diagonal_patch_network_states V' N'
                 ==> ?a. a IN tr_tensor_diagonal_patch_network_states V N /\
                         tr_tensor_diagonal_patch_network_msg N' a' p' = tr_tensor_diagonal_patch_network_msg N a p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PATCH_NETWORK_RESTATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:(A,num)tr_tensor_diagonal_patch_network`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "eval")
     (CONJUNCTS_THEN2 (LABEL_TAC "small") (LABEL_TAC "msg")))))) THEN
  MP_TAC(ISPECL [`V:A->bool`; `{i:num | i < CARD(V:A->bool)}`] CARD_EQ_BIJECTIONS) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->num` (X_CHOOSE_THEN `e':num->A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_equiv (V:A->bool) {i:num | i < CARD V} e e'` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[tr_tensor_diagonal_equiv]; ALL_TAC] THEN
  SUBGOAL_THEN `!d. MEM d (CONS p t) ==> FST (d:A#num) IN V` ASSUME_TAC THENL
   [UNDISCH_TAC `tr_tensor_diagonal_patch_network_good (V:A->bool) (N:(A,S)tr_tensor_diagonal_patch_network) (CONS (p:A#num) t)` THEN
    SIMP_TAC[tr_tensor_diagonal_patch_network_good; TR_TENSOR_DIAGONAL_MAP_IN_DART]; ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_patch_network_good (V:A->bool) (N1:(A,num)tr_tensor_diagonal_patch_network) (CONS (p:A#num) t)` ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_TENSOR_DIAGONAL_PATCH_DEC_GOOD_GRAPH]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`{i:num | i < CARD(V:A->bool)}`;
    `tr_tensor_diagonal_patch_network_rename (N1:(A,num)tr_tensor_diagonal_patch_network) (e:A->num) (e':num->A)`;
    `tr_tensor_diagonal_on_dart (e:A->num) p`;
    `MAP (tr_tensor_diagonal_on_dart (e:A->num)) t`] THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; LENGTH_MAP] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_NETWORK_RENAME];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_NETWORK_GOOD_RENAME; MAP];
    ASM_SMT_TAC[tr_tensor_diagonal_patch_network_rename; tr_tensor_diagonal_patch_network_rule];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_NETWORK_EVAL_RENAME; MAP];
    X_GEN_TAC `a':num->num` THEN DISCH_TAC THEN
    REMOVE_THEN "msg" (MP_TAC o SPEC `RESTRICTION (V:A->bool) (\v. (a':num->num) (e v))`) THEN
    ASM_SMT_TAC[tr_tensor_diagonal_patch_network_states; tr_tensor_diagonal_local_rule_states;
      RESTRICTION_IN_CARTESIAN_PRODUCT; IN_CARTESIAN_PRODUCT;
        tr_tensor_diagonal_patch_network_rename;
      tr_tensor_diagonal_patch_network_rule; MEM;
      TR_TENSOR_DIAGONAL_PATCH_DEC_MSG_RESTRICTION; tr_tensor_diagonal_patch_network_msg;
      tr_tensor_diagonal_local_rule_messages; tr_tensor_diagonal_on_dart]]);;

let TR_TENSOR_DIAGONAL_PATCH_DEC_FITS = prove
 (`!w d i a.
     (i < 2 EXP d
      ==> tr_tensor_diagonal_patch_fits (3 * d + 2 * w) (tr_tensor_diagonal_patch_diag i)) /\
     (a IN tr_tensor_diagonal_patch_msg w
      ==> tr_tensor_diagonal_patch_fits (3 * d + 2 * w) (tr_tensor_diagonal_patch_send a))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_FITS_MONO THENL
   [EXISTS_TAC `d:num`; EXISTS_TAC `w:num`] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_FITS_DIAG; TR_TENSOR_DIAGONAL_PATCH_FITS_SEND;
               tr_tensor_diagonal_crossing_label; IN_ELIM_THM] THEN ARITH_TAC);;

let TR_TENSOR_DIAGONAL_PATCH_DECODER_LEAF = prove
 (`!w s d k (g:num#num->num->int).
     k < s /\
     (!a i. a IN tr_tensor_diagonal_patch_msg w /\ i < 2 EXP d ==> abs (g a i) <= &1)
     ==> tr_tensor_diagonal_patch_decoder w s d [k] (\x i. g (x k) i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(:1)`;
    `tr_tensor_diagonal_patch_node_box (tr_tensor_diagonal_patch_msg w CROSS {i:num | i < 2 EXP d})
       (\z:(num#num)#num. [tr_tensor_diagonal_patch_diag (SND z); tr_tensor_diagonal_patch_send (FST z)])
       (\z:(num#num)#num. (g:num#num->num->int) (FST z) (SND z))`;
    `tr_tensor_diagonal_patch_node_port 0`; `[tr_tensor_diagonal_patch_node_port 1]`]
   TR_TENSOR_DIAGONAL_PATCH_DEC_TO_NUM) THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_patch_msg w CROSS {i:num | i < 2 EXP d})` ASSUME_TAC THENL
   [SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; TR_TENSOR_DIAGONAL_PATCH_DEC_MSG_FINITE]; ALL_TAC] THEN
  ASSUME_TAC FINITE_1 THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_NODE_NETWORK] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_DEC_LEGS; TR_TENSOR_DIAGONAL_PATCH_NODE_GOOD];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_decoder] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `V':num->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N':(num,num)tr_tensor_diagonal_patch_network` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p':num#num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t':(num#num)list` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH] THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_UNIV] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_NODE_SMALL THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[CARD_CROSS; FINITE_NUMSEG_LT; TR_TENSOR_DIAGONAL_PATCH_DEC_MSG_FINITE; CARD_NUMSEG_LT] THEN
      REWRITE_TAC[GSYM EXP_ADD; LE_EXP] THEN ARITH_TAC;
      REWRITE_TAC[MEM; IN_CROSS_FST_SND; IN_ELIM_THM] THEN
      MESON_TAC[TR_TENSOR_DIAGONAL_PATCH_DEC_FITS];
      ASM_SMT_TAC[IN_CROSS]];
    X_GEN_TAC `a:num->num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:num->num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a0:1->(num#num)#num` (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THEN
    REWRITE_TAC[tr_tensor_diagonal_patch_network_states; tr_tensor_diagonal_local_rule_states;
                IN_CARTESIAN_PRODUCT; tr_tensor_diagonal_patch_node_box; tr_tensor_diagonal_patch_network_rule;
                tr_tensor_diagonal_local_rule_state; IN_UNIV] THEN
    DISCH_THEN(MP_TAC o SPEC `one` o CONJUNCT2) THEN
    REWRITE_TAC[IN_CROSS_FST_SND; IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM tr_tensor_diagonal_patch_node_box; TR_TENSOR_DIAGONAL_PATCH_DEC_NODE_MSG;
      tr_tensor_diagonal_patch_node_port; LENGTH; EL; HD; ARITH] THEN
    EXISTS_TAC `SND ((a0:1->(num#num)#num) one)` THEN ASM_REWRITE_TAC[];
    SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_DEC_UNIV_ONE; CARD_SING] THEN ARITH_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[MAP; tr_tensor_diagonal_patch_encode;
      GSYM(CONJUNCT1(CONJUNCT2 TR_TENSOR_DIAGONAL_PATCH_DEC_LEGS))] THEN
    MP_TAC(ISPECL
     [`tr_tensor_diagonal_patch_msg w CROSS {i:num | i < 2 EXP d}`;
      `\z:(num#num)#num. [tr_tensor_diagonal_patch_diag (SND z); tr_tensor_diagonal_patch_send (FST z)]`;
      `\z:(num#num)#num. (g:num#num->num->int) (FST z) (SND z)`; `2`;
      `((x:num->num#num) k,(i:num))`] TR_TENSOR_DIAGONAL_PATCH_NODE_EVAL) THEN
    ASM_REWRITE_TAC[LENGTH; ARITH; IN_CROSS; IN_ELIM_THM] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_patch_send; tr_tensor_diagonal_patch_diag;
      tr_tensor_diagonal_patch_bdy; IN_CARTESIAN_PRODUCT]]);;

let TR_TENSOR_DIAGONAL_PATCH_DEC_CARD_SUM_SET = prove
 (`!(V:A->bool) (W:B->bool).
     FINITE V /\ FINITE W
     ==> FINITE (tr_tensor_diagonal_patch_network_sum_set V W) /\
         CARD (tr_tensor_diagonal_patch_network_sum_set V W) = CARD V + CARD W`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_network_sum_set; FINITE_UNION; FINITE_IMAGE; CARD_UNION;
    IN_IMAGE; CARD_IMAGE_INJ]);;

let TR_TENSOR_DIAGONAL_PATCH_DEC_FINITE_ONE = prove
 (`FINITE (:1) /\ CARD (:1) = 1`,
  REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_DEC_UNIV_ONE; FINITE_SING; CARD_SING]);;

let TR_TENSOR_DIAGONAL_PATCH_DEC_GRAFT_MSG_LEFT = prove
 (`!(N:(A,S)tr_tensor_diagonal_patch_network) (N':(B,S)tr_tensor_diagonal_patch_network) p q a d.
     tr_tensor_diagonal_patch_network_msg (tr_tensor_diagonal_patch_network_joint_graft N N' p q) a
       (tr_tensor_diagonal_patch_network_left d) =
     tr_tensor_diagonal_patch_network_msg N (\v. a (INL v)) d`,
  REWRITE_TAC[tr_tensor_diagonal_patch_network_msg; tr_tensor_diagonal_local_rule_messages;
              tr_tensor_diagonal_patch_network_joint_graft; tr_tensor_diagonal_patch_network_rule;
              tr_tensor_diagonal_patch_network_left; tr_tensor_diagonal_on_dart;
              tr_tensor_diagonal_sum_elim]);;

let TR_TENSOR_DIAGONAL_PATCH_DEC_GRAFT_STATE_INL = prove
 (`!(V:A->bool) (W:B->bool) (N:(A,S)tr_tensor_diagonal_patch_network) N' p q a v.
     a IN tr_tensor_diagonal_patch_network_states (tr_tensor_diagonal_patch_network_sum_set V W)
            (tr_tensor_diagonal_patch_network_joint_graft N N' p q) /\ v IN V
     ==> a (INL v) IN tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_patch_network_rule N v)`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_network_states; tr_tensor_diagonal_local_rule_states;
    IN_CARTESIAN_PRODUCT; tr_tensor_diagonal_patch_network_joint_graft;
    tr_tensor_diagonal_patch_network_rule; tr_tensor_diagonal_patch_network_sum_set;
    tr_tensor_diagonal_sum_elim; IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_PATCH_DEC_GRAFT_RULE_INL = prove
 (`!(N:(A,S)tr_tensor_diagonal_patch_network) (N':(B,S)tr_tensor_diagonal_patch_network) p q v.
     tr_tensor_diagonal_patch_network_rule (tr_tensor_diagonal_patch_network_joint_graft N N' p q) (INL v) =
     tr_tensor_diagonal_patch_network_rule N v`,
  REWRITE_TAC[tr_tensor_diagonal_patch_network_joint_graft; tr_tensor_diagonal_patch_network_rule;
              tr_tensor_diagonal_sum_elim]);;

let TR_TENSOR_DIAGONAL_PATCH_DEC_IN_SUM_SET_INL = prove
 (`!(V:A->bool) (W:B->bool) v. INL v IN tr_tensor_diagonal_patch_network_sum_set V W <=> v IN V`,
  REWRITE_TAC[tr_tensor_diagonal_patch_network_sum_set; IN_UNION; IN_IMAGE; sum_DISTINCT; sum_INJECTIVE] THEN
  MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_PATCH_DECODER_FORK = prove
 (`!w s d l r L R (g:num->num->num->int).
     tr_tensor_diagonal_patch_decoder w s d l L /\ tr_tensor_diagonal_patch_decoder w s d r R /\
     (!i j k. i < 2 EXP d /\ j < 2 EXP d /\ k < 2 EXP d ==> abs (g i j k) <= &1)
     ==> tr_tensor_diagonal_patch_decoder w s d (APPEND l r)
           (\x k. isum {i | i < 2 EXP d}
                    (\i. isum {j | j < 2 EXP d} (\j. g i j k * R x j) * L x i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_patch_decoder] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `V:num->bool` (X_CHOOSE_THEN `A:(num,num)tr_tensor_diagonal_patch_network`
      (X_CHOOSE_THEN `p:num#num` (X_CHOOSE_THEN `t:(num#num)list`
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "smallA") (CONJUNCTS_THEN2 (LABEL_TAC "msgA")
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "evalA"))))))))))))
   (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `W:num->bool` (X_CHOOSE_THEN `B:(num,num)tr_tensor_diagonal_patch_network`
      (X_CHOOSE_THEN `q:num#num` (X_CHOOSE_THEN `u:(num#num)list`
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "smallB") (CONJUNCTS_THEN2 (LABEL_TAC "msgB")
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "evalB"))))))))))))
    (LABEL_TAC "gbound"))) THEN
  SUBGOAL_THEN
   `FINITE ({i:num | i < 2 EXP d} CROSS ({i:num | i < 2 EXP d} CROSS {i:num | i < 2 EXP d}))`
  ASSUME_TAC THENL [SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(:1)`;
    `tr_tensor_diagonal_patch_node_box
       ({i:num | i < 2 EXP d} CROSS ({i:num | i < 2 EXP d} CROSS {i:num | i < 2 EXP d}))
       (\z:num#num#num. [tr_tensor_diagonal_patch_diag (FST z); tr_tensor_diagonal_patch_diag (FST (SND z));
                         tr_tensor_diagonal_patch_diag (SND (SND z))])
       (\z:num#num#num. (g:num->num->num->int) (FST (SND z)) (SND (SND z)) (FST z))`]
   TR_TENSOR_DIAGONAL_PATCH_NETWORK_RESTATE) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_DEC_FINITE_ONE; TR_TENSOR_DIAGONAL_PATCH_NODE_NETWORK] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:(1,num)tr_tensor_diagonal_patch_network`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "graphC") (CONJUNCTS_THEN2 (LABEL_TAC "evalC")
     (CONJUNCTS_THEN2 (LABEL_TAC "smallC") (LABEL_TAC "msgC")))))) THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_patch_network_joint (:1) (C1:(1,num)tr_tensor_diagonal_patch_network)
      (W:num->bool) (B:(num,num)tr_tensor_diagonal_patch_network)
      [tr_tensor_diagonal_patch_node_port 0; tr_tensor_diagonal_patch_node_port 1]
      (tr_tensor_diagonal_patch_node_port 2) [] (q:num#num) (u:(num#num)list)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[tr_tensor_diagonal_patch_network_joint; APPEND] THEN
    USE_THEN "graphC" (fun th -> REWRITE_TAC[MATCH_MP TR_TENSOR_DIAGONAL_PATCH_DEC_GOOD_GRAPH th]) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_DEC_LEGS; TR_TENSOR_DIAGONAL_PATCH_NODE_GOOD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_patch_network (tr_tensor_diagonal_patch_network_sum_set (:1) (W:num->bool))
      (tr_tensor_diagonal_patch_network_joint_graft (C1:(1,num)tr_tensor_diagonal_patch_network)
         (B:(num,num)tr_tensor_diagonal_patch_network) (tr_tensor_diagonal_patch_node_port 2) (q:num#num))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_GRAFT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (tr_tensor_diagonal_patch_network_sum_set (:1) (W:num->bool)) /\
    CARD (tr_tensor_diagonal_patch_network_sum_set (:1) (W:num->bool)) = 1 + CARD W`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_DEC_CARD_SUM_SET; TR_TENSOR_DIAGONAL_PATCH_DEC_FINITE_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_patch_network_joint (tr_tensor_diagonal_patch_network_sum_set (:1) (W:num->bool))
      (tr_tensor_diagonal_patch_network_joint_graft (C1:(1,num)tr_tensor_diagonal_patch_network)
         (B:(num,num)tr_tensor_diagonal_patch_network) (tr_tensor_diagonal_patch_node_port 2) (q:num#num))
      (V:num->bool) (A:(num,num)tr_tensor_diagonal_patch_network)
      [tr_tensor_diagonal_patch_network_left (tr_tensor_diagonal_patch_node_port 0)]
      (tr_tensor_diagonal_patch_network_left (tr_tensor_diagonal_patch_node_port 1))
      (MAP tr_tensor_diagonal_patch_network_right (u:(num#num)list)) (p:num#num) (t:(num#num)list)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_patch_network_joint; TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_GOOD;
     TR_TENSOR_DIAGONAL_PATCH_DEC_FINITE_ONE; tr_tensor_diagonal_patch_network_joint_legs; MAP;
       APPEND;
     APPEND_NIL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`tr_tensor_diagonal_patch_network_sum_set (tr_tensor_diagonal_patch_network_sum_set (:1) (W:num->bool))
       (V:num->bool)`;
    `tr_tensor_diagonal_patch_network_joint_graft
       (tr_tensor_diagonal_patch_network_joint_graft (C1:(1,num)tr_tensor_diagonal_patch_network)
          (B:(num,num)tr_tensor_diagonal_patch_network) (tr_tensor_diagonal_patch_node_port 2) (q:num#num))
       (A:(num,num)tr_tensor_diagonal_patch_network)
       ((tr_tensor_diagonal_patch_network_left:1#num->(1+num)#num) (tr_tensor_diagonal_patch_node_port 1)) (p:num#num)`;
    `(tr_tensor_diagonal_patch_network_left:(1+num)#num->((1+num)+num)#num) ((tr_tensor_diagonal_patch_network_left:1#num->(1+num)#num) (tr_tensor_diagonal_patch_node_port 0))`;
    `APPEND (MAP (tr_tensor_diagonal_patch_network_right:num#num->((1+num)+num)#num) (t:(num#num)list)) (MAP (tr_tensor_diagonal_patch_network_left:(1+num)#num->((1+num)+num)#num) (MAP (tr_tensor_diagonal_patch_network_right:num#num->(1+num)#num) (u:(num#num)list)))`]
   TR_TENSOR_DIAGONAL_PATCH_DEC_TO_NUM) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_DEC_CARD_SUM_SET;
     TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_GRAFT;
     TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_GOOD; tr_tensor_diagonal_patch_network_joint_legs; MAP;
       APPEND];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `V':num->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N':(num,num)tr_tensor_diagonal_patch_network` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p':num#num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t':(num#num)list` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "smallN")
      (CONJUNCTS_THEN2 (LABEL_TAC "evalN") (LABEL_TAC "msgN")))))))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "smallN" MATCH_MP_TAC THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_SMALL THEN
    USE_THEN "smallA" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_SMALL THEN
    USE_THEN "smallB" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `v:1` THEN DISCH_TAC THEN USE_THEN "smallC" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`{i:num | i < 2 EXP d} CROSS ({i:num | i < 2 EXP d} CROSS {i:num | i < 2 EXP d})`; `\z:num#num#num. [tr_tensor_diagonal_patch_diag (FST z); tr_tensor_diagonal_patch_diag (FST (SND z)); tr_tensor_diagonal_patch_diag (SND (SND z))]`; `\z:num#num#num. (g:num->num->num->int) (FST (SND z)) (SND (SND z)) (FST z)`; `3 * d + 2 * w`] TR_TENSOR_DIAGONAL_PATCH_NODE_SMALL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [SIMP_TAC[CARD_CROSS; FINITE_CROSS; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
        REWRITE_TAC[GSYM EXP_ADD; LE_EXP] THEN ARITH_TAC;
        REWRITE_TAC[MEM; IN_CROSS_FST_SND; IN_ELIM_THM] THEN
        MESON_TAC[TR_TENSOR_DIAGONAL_PATCH_DEC_FITS];
        ASM_SMT_TAC[IN_CROSS_FST_SND]];
      DISCH_THEN(fun th -> REWRITE_TAC[th])];
    X_GEN_TAC `a':num->num` THEN
    DISCH_THEN(fun th -> USE_THEN "msgN" (MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:(1+num)+num->num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_DEC_GRAFT_MSG_LEFT] THEN
    USE_THEN "msgC" (MP_TAC o SPEC `\v:1. (a:(1+num)+num->num) (INL (INL v))`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[tr_tensor_diagonal_patch_network_states; tr_tensor_diagonal_local_rule_states;
                  IN_CARTESIAN_PRODUCT; EXTENSIONAL_UNIV; IN_UNIV] THEN
      X_GEN_TAC `v:1` THEN
      MP_TAC(ISPECL [`tr_tensor_diagonal_patch_network_sum_set (:1) (W:num->bool)`; `V:num->bool`; `tr_tensor_diagonal_patch_network_joint_graft (C1:(1,num)tr_tensor_diagonal_patch_network) (B:(num,num)tr_tensor_diagonal_patch_network) (tr_tensor_diagonal_patch_node_port 2) (q:num#num)`; `A:(num,num)tr_tensor_diagonal_patch_network`;
                     `(tr_tensor_diagonal_patch_network_left:1#num->(1+num)#num) (tr_tensor_diagonal_patch_node_port 1)`; `p:num#num`;
                     `a:(1+num)+num->num`; `INL (v:1):1+num`] TR_TENSOR_DIAGONAL_PATCH_DEC_GRAFT_STATE_INL) THEN
      ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_DEC_IN_SUM_SET_INL; IN_UNIV;
                      TR_TENSOR_DIAGONAL_PATCH_DEC_GRAFT_RULE_INL];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s0:1->num#num#num`
      (CONJUNCTS_THEN2 MP_TAC (MP_TAC o SPEC `tr_tensor_diagonal_patch_node_port 0`))) THEN
    REWRITE_TAC[IN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_patch_network_states; tr_tensor_diagonal_local_rule_states;
                IN_CARTESIAN_PRODUCT; tr_tensor_diagonal_patch_node_box; tr_tensor_diagonal_patch_network_rule;
                tr_tensor_diagonal_local_rule_state; IN_UNIV] THEN
    DISCH_THEN(MP_TAC o SPEC `one` o CONJUNCT2) THEN
    REWRITE_TAC[IN_CROSS_FST_SND; IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM tr_tensor_diagonal_patch_node_box; TR_TENSOR_DIAGONAL_PATCH_DEC_NODE_MSG;
      tr_tensor_diagonal_patch_node_port; LENGTH; EL; HD; ARITH] THEN
    EXISTS_TAC `FST ((s0:1->num#num#num) one)` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_MAP];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_DEC_CARD_SUM_SET; LENGTH_APPEND] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:num->num#num`; `k:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`tr_tensor_diagonal_patch_network_sum_set (:1) (W:num->bool)`; `tr_tensor_diagonal_patch_network_joint_graft (C1:(1,num)tr_tensor_diagonal_patch_network) (B:(num,num)tr_tensor_diagonal_patch_network) (tr_tensor_diagonal_patch_node_port 2) (q:num#num)`; `V:num->bool`; `A:(num,num)tr_tensor_diagonal_patch_network`;
    `[(tr_tensor_diagonal_patch_network_left:1#num->(1+num)#num) (tr_tensor_diagonal_patch_node_port 0)]`; `(tr_tensor_diagonal_patch_network_left:1#num->(1+num)#num) (tr_tensor_diagonal_patch_node_port 1)`;
    `MAP (tr_tensor_diagonal_patch_network_right:num#num->(1+num)#num) (u:(num#num)list)`; `p:num#num`; `t:(num#num)list`;
    `{i:num | i < 2 EXP d}`; `tr_tensor_diagonal_patch_diag`;
    `[tr_tensor_diagonal_patch_diag k]`; `MAP (tr_tensor_diagonal_patch_encode x) (l:num list)`;
    `MAP (tr_tensor_diagonal_patch_encode x) (r:num list)`]
   TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_EVAL_GRAFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; LENGTH; LENGTH_MAP; IN_ELIM_THM] THEN
    MESON_TAC[TR_TENSOR_DIAGONAL_PATCH_DIAG_INJ];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_network_joint_legs; MAP; APPEND; MAP_APPEND] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  BINOP_TAC THENL
   [ALL_TAC; USE_THEN "evalA" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL
   [`(:1)`; `C1:(1,num)tr_tensor_diagonal_patch_network`; `W:num->bool`;
    `B:(num,num)tr_tensor_diagonal_patch_network`;
    `[tr_tensor_diagonal_patch_node_port 0; tr_tensor_diagonal_patch_node_port 1]`;
    `tr_tensor_diagonal_patch_node_port 2`; `[]:(1#num)list`; `q:num#num`; `u:(num#num)list`;
    `{i:num | i < 2 EXP d}`; `tr_tensor_diagonal_patch_diag`;
    `[tr_tensor_diagonal_patch_diag k; tr_tensor_diagonal_patch_diag i]`;
    `MAP (tr_tensor_diagonal_patch_encode x) (r:num list)`; `[]:(num#num)list`]
   TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_EVAL_GRAFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; LENGTH; LENGTH_MAP; IN_ELIM_THM;
                    TR_TENSOR_DIAGONAL_PATCH_DEC_FINITE_ONE] THEN
    MESON_TAC[TR_TENSOR_DIAGONAL_PATCH_DIAG_INJ];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_network_joint_legs; MAP; APPEND; APPEND_NIL;
              TR_TENSOR_DIAGONAL_PATCH_DIAG_SWAP] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  BINOP_TAC THENL
   [ALL_TAC; USE_THEN "evalB" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  USE_THEN "evalC" (fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o lhand o snd)) THEN
  ANTS_TAC THENL [REWRITE_TAC[IN_UNIV]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2 TR_TENSOR_DIAGONAL_PATCH_DEC_LEGS))] THEN
  MP_TAC(ISPECL [`{i:num | i < 2 EXP d} CROSS ({i:num | i < 2 EXP d} CROSS {i:num | i < 2 EXP d})`; `\z:num#num#num. [tr_tensor_diagonal_patch_diag (FST z); tr_tensor_diagonal_patch_diag (FST (SND z)); tr_tensor_diagonal_patch_diag (SND (SND z))]`; `\z:num#num#num. (g:num->num->num->int) (FST (SND z)) (SND (SND z)) (FST z)`; `3`; `(k:num),(i:num),(j:num)`]
    TR_TENSOR_DIAGONAL_PATCH_NODE_EVAL) THEN
  ASM_REWRITE_TAC[LENGTH; ARITH; IN_CROSS_FST_SND; IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_DIAG_INJ]);;

let TR_TENSOR_DIAGONAL_PATCH_DEC_SEQ_ENCODE = prove
 (`!x s. list_of_seq (tr_tensor_diagonal_patch_encode x) s =
         MAP (tr_tensor_diagonal_patch_encode x) (list_of_seq (\i. i) s)`,
  REWRITE_TAC[MAP_LIST_OF_SEQ; o_DEF; ETA_AX]);;

let TR_TENSOR_DIAGONAL_PATCH_DECODER_FINISH = prove
 (`!w s d L (g:num->int) z.
     tr_tensor_diagonal_patch_decoder w s d (list_of_seq (\i. i) s) L /\
     (!i. i < 2 EXP d ==> abs (g i) <= &1)
     ==> ?t:(num)tr_tensor_diagonal_patch_piece.
           tr_tensor_diagonal_patch_piece s t /\ tr_tensor_diagonal_patch_piece_e t = z /\
           (!v. v < tr_tensor_diagonal_patch_piece_n t
                ==> tr_tensor_diagonal_local_rule_small (tr_tensor_diagonal_patch_piece_rule t v) (3 * d + 2 * w)) /\
           !x. x IN tr_tensor_diagonal_patch_bdy w s
               ==> tr_tensor_diagonal_patch_piece_eval s t (tr_tensor_diagonal_patch_encode x) =
                   isum {i | i < 2 EXP d} (\i. g i * L x i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_patch_decoder] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `V:num->bool` (X_CHOOSE_THEN `A:(num,num)tr_tensor_diagonal_patch_network`
      (X_CHOOSE_THEN `p:num#num` (X_CHOOSE_THEN `t:(num#num)list`
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "smallA") (CONJUNCTS_THEN2 (LABEL_TAC "msgA")
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "evalA"))))))))))))
    ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LENGTH_LIST_OF_SEQ]) THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_patch_network (:1)
      (tr_tensor_diagonal_patch_node_box {i:num | i < 2 EXP d} (\i:num. [tr_tensor_diagonal_patch_diag i])
         (g:num->int))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_NODE_NETWORK THEN REWRITE_TAC[FINITE_NUMSEG_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_patch_network_joint (:1)
      (tr_tensor_diagonal_patch_node_box {i:num | i < 2 EXP d} (\i:num. [tr_tensor_diagonal_patch_diag i])
         (g:num->int))
      (V:num->bool) (A:(num,num)tr_tensor_diagonal_patch_network) [] (tr_tensor_diagonal_patch_node_port 0) [] (p:num#num) (t:(num#num)list)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_patch_network_joint; APPEND; TR_TENSOR_DIAGONAL_PATCH_DEC_LEGS;
     TR_TENSOR_DIAGONAL_PATCH_NODE_GOOD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`tr_tensor_diagonal_patch_network_sum_set (:1) (V:num->bool)`;
    `tr_tensor_diagonal_patch_network_joint_graft
       (tr_tensor_diagonal_patch_node_box {i:num | i < 2 EXP d} (\i:num. [tr_tensor_diagonal_patch_diag i])
          (g:num->int))
       (A:(num,num)tr_tensor_diagonal_patch_network) (tr_tensor_diagonal_patch_node_port 0) (p:num#num)`;
    `tr_tensor_diagonal_patch_network_joint_legs ([]:(1#num)list) ([]:(1#num)list) (t:(num#num)list)`;
    `s:num`; `3 * d + 2 * w`; `z:int`] TR_TENSOR_DIAGONAL_PATCH_NETWORK_TO_PIECE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_DEC_CARD_SUM_SET; TR_TENSOR_DIAGONAL_PATCH_DEC_FINITE_ONE] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_GRAFT];
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_GOOD THEN
      ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_DEC_FINITE_ONE];
      ASM_REWRITE_TAC[tr_tensor_diagonal_patch_network_joint_legs; MAP; APPEND; APPEND_NIL; LENGTH_MAP];
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_SMALL THEN
      ASM_REWRITE_TAC[IN_UNIV] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_NODE_SMALL THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM; MEM] THEN CONJ_TAC THENL
       [REWRITE_TAC[LE_EXP] THEN ARITH_TAC; MESON_TAC[TR_TENSOR_DIAGONAL_PATCH_DEC_FITS]];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t0:(num)tr_tensor_diagonal_patch_piece` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:num->num#num` THEN DISCH_TAC THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_DEC_SEQ_ENCODE] THEN
  MP_TAC(ISPECL
   [`(:1)`;
    `tr_tensor_diagonal_patch_node_box {i:num | i < 2 EXP d} (\i:num. [tr_tensor_diagonal_patch_diag i])
       (g:num->int)`;
    `V:num->bool`; `A:(num,num)tr_tensor_diagonal_patch_network`; `[]:(1#num)list`;
    `tr_tensor_diagonal_patch_node_port 0`; `[]:(1#num)list`; `p:num#num`; `t:(num#num)list`;
    `{i:num | i < 2 EXP d}`; `tr_tensor_diagonal_patch_diag`; `[]:(num#num)list`;
    `MAP (tr_tensor_diagonal_patch_encode x) (list_of_seq (\i. i) s)`; `[]:(num#num)list`]
   TR_TENSOR_DIAGONAL_PATCH_NETWORK_JOINT_EVAL_GRAFT) THEN
  REWRITE_TAC[APPEND; APPEND_NIL] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_DEC_FINITE_ONE; FINITE_NUMSEG_LT; LENGTH; LENGTH_MAP;
                    LENGTH_LIST_OF_SEQ] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_DIAG_INJ];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  BINOP_TAC THENL
   [REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_DIAG_SWAP;
      GSYM(CONJUNCT1 TR_TENSOR_DIAGONAL_PATCH_DEC_LEGS)] THEN
    MP_TAC(ISPECL [`{i:num | i < 2 EXP d}`; `\i:num. [tr_tensor_diagonal_patch_diag i]`; `g:num->int`;
                   `1`; `i:num`] TR_TENSOR_DIAGONAL_PATCH_NODE_EVAL) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; LENGTH; ARITH; CONS_11] THEN
    ANTS_TAC THENL [MESON_TAC[TR_TENSOR_DIAGONAL_PATCH_DIAG_INJ]; REWRITE_TAC[]];
    REMOVE_THEN "evalA" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Cut compression.                                                          *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_patch_splice = new_definition
 `tr_tensor_diagonal_patch_splice (l:num list) (x:num->num#num) y = \i. if MEM i l then x i else y i`;;

let TR_TENSOR_DIAGONAL_PATCH_SPLICE_APPEND = prove
 (`!l r (x:num->num#num) y z.
     tr_tensor_diagonal_patch_splice l x (tr_tensor_diagonal_patch_splice r y z) =
     tr_tensor_diagonal_patch_splice (APPEND l r) (tr_tensor_diagonal_patch_splice l x y) z`,
  ASM_SMT_TAC[FUN_EQ_THM; tr_tensor_diagonal_patch_splice; MEM_APPEND]);;

let TR_TENSOR_DIAGONAL_PATCH_SPLICE_COMM = prove
 (`!l r (x:num->num#num) y z.
     (!i. MEM i l ==> ~MEM i r)
     ==> tr_tensor_diagonal_patch_splice l x (tr_tensor_diagonal_patch_splice r y z) =
         tr_tensor_diagonal_patch_splice r y (tr_tensor_diagonal_patch_splice l x z)`,
  ASM_SMT_TAC[FUN_EQ_THM; tr_tensor_diagonal_patch_splice]);;

let TR_TENSOR_DIAGONAL_PATCH_SPLICE_BDY = prove
 (`!w s l x y.
     x IN tr_tensor_diagonal_patch_bdy w s /\ y IN tr_tensor_diagonal_patch_bdy w s
     ==> tr_tensor_diagonal_patch_splice l x y IN tr_tensor_diagonal_patch_bdy w s`,
  REWRITE_TAC[tr_tensor_diagonal_patch_bdy; IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM;
              tr_tensor_diagonal_patch_splice] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

let tr_tensor_diagonal_patch_spanned = new_definition
 `tr_tensor_diagonal_patch_spanned w s (tf:(num->num#num)->int) d (l:num list) <=>
    ?rep. (!i. i < 2 EXP d ==> rep i IN tr_tensor_diagonal_patch_bdy w s) /\
          !x. x IN tr_tensor_diagonal_patch_bdy w s
              ==> ?c. (!i. i < 2 EXP d ==> abs (c i) <= &1) /\
                      !z. z IN tr_tensor_diagonal_patch_bdy w s
                          ==> tf (tr_tensor_diagonal_patch_splice l x z) =
                              isum {i | i < 2 EXP d}
                                (\i. tf (tr_tensor_diagonal_patch_splice l (rep i) z) * c i)`;;

let tr_tensor_diagonal_patch_thin = new_definition
 `tr_tensor_diagonal_patch_thin w s (tf:(num->num#num)->int) d (l:num list) <=>
    ?rep M. (!i. i < 2 EXP d ==> rep i IN tr_tensor_diagonal_patch_bdy w s) /\
            tr_tensor_diagonal_patch_decoder w s d l M /\
            !x z. x IN tr_tensor_diagonal_patch_bdy w s /\ z IN tr_tensor_diagonal_patch_bdy w s
                  ==> tf (tr_tensor_diagonal_patch_splice l x z) =
                      isum {i | i < 2 EXP d}
                        (\i. tf (tr_tensor_diagonal_patch_splice l (rep i) z) * M x i)`;;

let TR_TENSOR_DIAGONAL_PATCH_DEC_CST_BDY = prove
 (`!w s a. a IN tr_tensor_diagonal_patch_msg w
           ==> RESTRICTION {i:num | i < s} (\i:num. a) IN tr_tensor_diagonal_patch_bdy w s`,
  SIMP_TAC[tr_tensor_diagonal_patch_bdy; RESTRICTION_IN_CARTESIAN_PRODUCT]);;

let TR_TENSOR_DIAGONAL_PATCH_DEC_BDY_AT = prove
 (`!w s x i. x IN tr_tensor_diagonal_patch_bdy w s /\ i < s ==> x i IN tr_tensor_diagonal_patch_msg w`,
  SIMP_TAC[tr_tensor_diagonal_patch_bdy; IN_CARTESIAN_PRODUCT; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_PATCH_THIN_LEAF = prove
 (`!w s (tf:(num->num#num)->int) d k.
     k < s /\ tr_tensor_diagonal_patch_spanned w s tf d [k]
     ==> tr_tensor_diagonal_patch_thin w s tf d [k]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_patch_spanned; tr_tensor_diagonal_patch_thin] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `rep:num->num->num#num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "span")))) THEN
  SUBGOAL_THEN
   `?G:num#num->num->int.
      !a. a IN tr_tensor_diagonal_patch_msg w
          ==> (!i. i < 2 EXP d ==> abs (G a i) <= &1) /\
              !z. z IN tr_tensor_diagonal_patch_bdy w s
                  ==> tf (tr_tensor_diagonal_patch_splice [k] (RESTRICTION {i:num | i < s} (\i:num. a)) z) =
                      isum {i | i < 2 EXP d} (\i. tf (tr_tensor_diagonal_patch_splice [k] (rep i) z) * G a i)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN X_GEN_TAC `a:num#num` THEN DISCH_TAC THEN
    REMOVE_THEN "span" MATCH_MP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_DEC_CST_BDY];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`rep:num->num->num#num`; `\(x:num->num#num) i. (G:num#num->num->int) (x k) i`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_DECODER_LEAF THEN ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `tr_tensor_diagonal_patch_splice [k] x z =
      tr_tensor_diagonal_patch_splice [k] (RESTRICTION {i:num | i < s} (\i:num. (x:num->num#num) k)) z`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[tr_tensor_diagonal_patch_splice; MEM; RESTRICTION; IN_ELIM_THM];
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_DEC_BDY_AT]]]);;

let TR_TENSOR_DIAGONAL_PATCH_DEC_SUM3 = prove
 (`!(tt:num->int) (gg:num->num->num->int) (rr:num->int) (ll:num->int) (Ix:num->bool) Jx Kx.
     FINITE Ix /\ FINITE Jx /\ FINITE Kx
     ==> isum Ix (\i. isum Jx (\j. isum Kx (\k. tt k * gg i j k) * rr j) * ll i) =
         isum Kx (\k. tt k * isum Ix (\i. isum Jx (\j. gg i j k * rr j) * ll i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ISUM_RMUL; GSYM ISUM_LMUL] THEN
  TRANS_TAC EQ_TRANS `isum (Ix:num->bool) (\i. isum (Kx:num->bool) (\k. isum (Jx:num->bool) (\j. (((tt:num->int) k * (gg:num->num->num->int) i j k) * (rr:num->int) j) * (ll:num->int) i)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL [`\j k. (((tt:num->int) k * (gg:num->num->num->int) i j k) * (rr:num->int) j) * (ll:num->int) i`; `Jx:num->bool`; `Kx:num->bool`] ISUM_SWAP)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `isum (Kx:num->bool) (\k. isum (Ix:num->bool) (\i. isum (Jx:num->bool) (\j. (((tt:num->int) k * (gg:num->num->num->int) i j k) * (rr:num->int) j) * (ll:num->int) i)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL [`\i k. isum (Jx:num->bool) (\j. (((tt:num->int) k * (gg:num->num->num->int) i j k) * (rr:num->int) j) * (ll:num->int) i)`; `Ix:num->bool`; `Kx:num->bool`] ISUM_SWAP)) THEN
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[ISUM_EQ]]);;

let TR_TENSOR_DIAGONAL_PATCH_DEC_SPLICE_SELF = prove
 (`!l (x:num->num#num). tr_tensor_diagonal_patch_splice l x x = x`,
  REWRITE_TAC[tr_tensor_diagonal_patch_splice; COND_ID; ETA_AX]);;

let TR_TENSOR_DIAGONAL_PATCH_THIN_FORK = prove
 (`!w s (tf:(num->num#num)->int) d l r.
     (!i. MEM i l ==> i < s) /\ (!i. MEM i r ==> i < s) /\
     tr_tensor_diagonal_patch_thin w s tf d l /\ tr_tensor_diagonal_patch_thin w s tf d r /\
     (!i. MEM i l ==> ~MEM i r) /\ tr_tensor_diagonal_patch_spanned w s tf d (APPEND l r)
     ==> tr_tensor_diagonal_patch_thin w s tf d (APPEND l r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_patch_thin; tr_tensor_diagonal_patch_spanned] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a:num->num->num#num` (X_CHOOSE_THEN `L:(num->num#num)->num->int`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eL")))))
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `b:num->num->num#num` (X_CHOOSE_THEN `R:(num->num#num)->num->int`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eR")))))
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `rep:num->num->num#num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "span")))))))) THEN
  SUBGOAL_THEN
   `?G:num->num->num->int.
      !i j. i < 2 EXP d /\ j < 2 EXP d
            ==> (!k. k < 2 EXP d ==> abs (G i j k) <= &1) /\
                !z. z IN tr_tensor_diagonal_patch_bdy w s
                    ==> tf (tr_tensor_diagonal_patch_splice (APPEND l r)
                              (tr_tensor_diagonal_patch_splice l (a i) (b j)) z) =
                        isum {k | k < 2 EXP d}
                          (\k. tf (tr_tensor_diagonal_patch_splice (APPEND l r) (rep k) z) * G i j k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM; TR_TENSOR_DIAGONAL_PATCH_SPLICE_BDY];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`rep:num->num->num#num`;
    `\(x:num->num#num) k. isum {i | i < 2 EXP d}
        (\i. isum {j | j < 2 EXP d} (\j. (G:num->num->num->int) i j k * R x j) * L x i)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_DECODER_FORK THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_patch_splice (APPEND l r) x z =
    tr_tensor_diagonal_patch_splice l x (tr_tensor_diagonal_patch_splice r x z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_SPLICE_APPEND; TR_TENSOR_DIAGONAL_PATCH_DEC_SPLICE_SELF];
    ALL_TAC] THEN
  REMOVE_THEN "eL" (MP_TAC o SPECL [`x:num->num#num`; `tr_tensor_diagonal_patch_splice r x z`]) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_SPLICE_BDY] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `isum {i | i < 2 EXP d}
      (\i. isum {j | j < 2 EXP d}
             (\j. isum {k | k < 2 EXP d}
                    (\k. tf (tr_tensor_diagonal_patch_splice (APPEND l r) (rep k) z) *
                         (G:num->num->num->int) i j k) *
                  (R:(num->num#num)->num->int) x j) *
           (L:(num->num#num)->num->int) x i)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    W(fun (_,w) -> SUBGOAL_THEN
      `tr_tensor_diagonal_patch_splice l ((a:num->num->num#num) i) (tr_tensor_diagonal_patch_splice r x z) =
       tr_tensor_diagonal_patch_splice r x (tr_tensor_diagonal_patch_splice l (a i) z)` SUBST1_TAC) THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_SPLICE_COMM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "eR" (MP_TAC o SPECL [`x:num->num#num`;
      `tr_tensor_diagonal_patch_splice l ((a:num->num->num#num) i) z`]) THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_SPLICE_BDY] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `tr_tensor_diagonal_patch_splice r ((b:num->num->num#num) j)
        (tr_tensor_diagonal_patch_splice l ((a:num->num->num#num) i) z) =
      tr_tensor_diagonal_patch_splice (APPEND l r) (tr_tensor_diagonal_patch_splice l (a i) (b j)) z`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_SPLICE_APPEND; TR_TENSOR_DIAGONAL_PATCH_SPLICE_COMM];
      ASM_SIMP_TAC[]];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_DEC_SUM3 THEN REWRITE_TAC[FINITE_NUMSEG_LT]]);;

let TR_TENSOR_DIAGONAL_PATCH_DEC_UPTO = prove
 (`!m. {i:num | i < m + 1} = 0..m`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ARITH_TAC);;

let TR_TENSOR_DIAGONAL_PATCH_DEC_DIGIT_SUM = prove
 (`!n (r:int) (g:num->int).
     isum (0..n + 1) (\i. &2 pow i * (if i = 0 then r else g (i - 1))) =
     r + &2 * isum (0..n) (\i. &2 pow i * g i)`,
  REPEAT GEN_TAC THEN CONV_TAC(LAND_CONV(SIMP_CONV[ISUM_CLAUSES_LEFT; LE_0])) THEN
  SIMP_TAC[ISUM_OFFSET; INT_POW; INT_MUL_LID; GSYM ISUM_LMUL] THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[ISUM_EQ; INT_POW_ADD]);;

let TR_TENSOR_DIAGONAL_PATCH_EXISTS_DIGITS = prove
 (`!n (x:int).
     abs x <= &2 pow n
     ==> ?g. (!i. i < n + 1 ==> abs (g i) <= &1) /\
             x = isum {i | i < n + 1} (\i. &2 pow i * g i)`,
  REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_DEC_UPTO] THEN INDUCT_TAC THENL
   [X_GEN_TAC `x:int` THEN REWRITE_TAC[INT_POW] THEN DISCH_TAC THEN
    EXISTS_TAC `\i:num. (x:int)` THEN
    ASM_REWRITE_TAC[NUMSEG_SING; ISUM_SING; INT_POW; INT_MUL_LID];
    ALL_TAC] THEN
  X_GEN_TAC `x:int` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x div &2`) THEN ANTS_TAC THENL
   [UNDISCH_TAC `abs(x:int) <= &2 pow SUC n` THEN REWRITE_TAC[INT_POW] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num->int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\i. if i = 0 then x rem &2 else (g:num->int) (i - 1)` THEN
  REWRITE_TAC[ADD1; TR_TENSOR_DIAGONAL_PATCH_DEC_DIGIT_SUM] THEN ASM_SMT_TAC[]);;

let tr_tensor_diagonal_patch_piece_small = new_definition
 `tr_tensor_diagonal_patch_piece_small (t:(S)tr_tensor_diagonal_patch_piece) b <=>
    !v. v < tr_tensor_diagonal_patch_piece_n t
        ==> tr_tensor_diagonal_local_rule_small (tr_tensor_diagonal_patch_piece_rule t v) b`;;

let TR_TENSOR_DIAGONAL_PATCH_PIECE_SMALL_MONO = prove
 (`!(t:(S)tr_tensor_diagonal_patch_piece) b c.
     tr_tensor_diagonal_patch_piece_small t b /\ b <= c ==> tr_tensor_diagonal_patch_piece_small t c`,
  REWRITE_TAC[tr_tensor_diagonal_patch_piece_small] THEN
  MESON_TAC[TR_TENSOR_DIAGONAL_LOCAL_RULE_SMALL_MONO]);;

let tr_tensor_diagonal_patch_piece_term = new_definition
 `tr_tensor_diagonal_patch_piece_term s (t:(S)tr_tensor_diagonal_patch_piece) (x:num->num#num) =
    &2 zpow tr_tensor_diagonal_patch_piece_e t *
    real_of_int (tr_tensor_diagonal_patch_piece_eval s t (tr_tensor_diagonal_patch_encode x))`;;

let TR_TENSOR_DIAGONAL_PATCH_DEC_SUM2 = prove
 (`!(cc:num->int) (gg:num->num->int) (mm:num->int) (Ix:num->bool) Kx.
     FINITE Ix /\ FINITE Kx
     ==> isum Ix (\i. isum Kx (\k. cc k * gg i k) * mm i) =
         isum Kx (\k. cc k * isum Ix (\i. gg i k * mm i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ISUM_RMUL; GSYM ISUM_LMUL] THEN
  TRANS_TAC EQ_TRANS
   `isum (Kx:num->bool) (\k. isum (Ix:num->bool)
       (\i. ((cc:num->int) k * (gg:num->num->int) i k) * (mm:num->int) i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL
      [`\i k. ((cc:num->int) k * (gg:num->num->int) i k) * (mm:num->int) i`;
       `Ix:num->bool`; `Kx:num->bool`] ISUM_SWAP)) THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[ISUM_EQ]]);;

let TR_TENSOR_DIAGONAL_PATCH_DEC_SPLICE_FULL = prove
 (`!w s y x. y IN tr_tensor_diagonal_patch_bdy w s /\ x IN tr_tensor_diagonal_patch_bdy w s
             ==> tr_tensor_diagonal_patch_splice (list_of_seq (\i. i) s) y x = y`,
  REWRITE_TAC[tr_tensor_diagonal_patch_bdy; IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM;
              tr_tensor_diagonal_patch_splice; FUN_EQ_THM; TR_TENSOR_DIAGONAL_MAP_MEM_LIST_OF_SEQ] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_PATCH_THIN_EXPAND = prove
 (`!w s (tf:(num->num#num)->int) d e n.
     tr_tensor_diagonal_patch_thin w s tf d (list_of_seq (\i. i) s) /\
     (!x. x IN tr_tensor_diagonal_patch_bdy w s ==> abs (tf x) <= &2 pow n)
     ==> ?t:num->(num)tr_tensor_diagonal_patch_piece.
           (!k. k < n + 1
                ==> tr_tensor_diagonal_patch_piece s (t k) /\
                    tr_tensor_diagonal_patch_piece_small (t k) (3 * d + 2 * w) /\
                    tr_tensor_diagonal_patch_piece_e (t k) = e + &k) /\
           !x. x IN tr_tensor_diagonal_patch_bdy w s
               ==> &2 zpow e * real_of_int (tf x) =
                   sum {k | k < n + 1} (\k. tr_tensor_diagonal_patch_piece_term s (t k) x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_patch_thin] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `a:num->num->num#num` (X_CHOOSE_THEN `M:(num->num#num)->num->int`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq")))))
    ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?G:num->num->int. !i. i < 2 EXP d
        ==> (!k. k < n + 1 ==> abs (G i k) <= &1) /\
            tf ((a:num->num->num#num) i) = isum {k | k < n + 1} (\k. &2 pow k * G i k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_EXISTS_DIGITS THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?t:num->(num)tr_tensor_diagonal_patch_piece. !k. k < n + 1
        ==> tr_tensor_diagonal_patch_piece s (t k) /\ tr_tensor_diagonal_patch_piece_e (t k) = e + &k /\
            (!v. v < tr_tensor_diagonal_patch_piece_n (t k)
                 ==> tr_tensor_diagonal_local_rule_small (tr_tensor_diagonal_patch_piece_rule (t k) v)
                       (3 * d + 2 * w)) /\
            !x. x IN tr_tensor_diagonal_patch_bdy w s
                ==> tr_tensor_diagonal_patch_piece_eval s (t k) (tr_tensor_diagonal_patch_encode x) =
                    isum {i | i < 2 EXP d} (\i. (G:num->num->int) i k * M x i)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_DECODER_FINISH];
    ALL_TAC] THEN
  EXISTS_TAC `t:num->(num)tr_tensor_diagonal_patch_piece` THEN CONJ_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[tr_tensor_diagonal_patch_piece_small];
    ALL_TAC] THEN
  X_GEN_TAC `x:num->num#num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `tf (x:num->num#num) =
    isum {k | k < n + 1}
      (\k. &2 pow k * tr_tensor_diagonal_patch_piece_eval s ((t:num->(num)tr_tensor_diagonal_patch_piece) k)
                        (tr_tensor_diagonal_patch_encode x))`
  SUBST1_TAC THENL
   [REMOVE_THEN "eq" (MP_TAC o SPECL [`x:num->num#num`; `x:num->num#num`]) THEN
    ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_DEC_SPLICE_SELF] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `isum {i | i < 2 EXP d}
        (\i. isum {k | k < n + 1} (\k. &2 pow k * (G:num->num->int) i k) *
             (M:(num->num#num)->num->int) x i)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[ISUM_EQ; TR_TENSOR_DIAGONAL_PATCH_DEC_SPLICE_FULL];
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_DEC_SUM2; FINITE_NUMSEG_LT]];
    ALL_TAC] THEN
  ASM_SMT_TAC[int_isum; int_pow_th; SUM_LMUL; SUM_EQ;
    tr_tensor_diagonal_patch_piece_term; REAL_ZPOW_ADD; REAL_ZPOW_NUM]);;

let TR_TENSOR_DIAGONAL_PATCH_SPANNED_OF_SMALL_FAMILY = prove
 (`!w s (tf:(num->num#num)->int) d l (Ix:I->bool) a.
     FINITE Ix /\ CARD Ix <= 2 EXP d /\ (!i. i IN Ix ==> a i IN tr_tensor_diagonal_patch_bdy w s) /\
     (!x. x IN tr_tensor_diagonal_patch_bdy w s
          ==> ?c. (!i. i IN Ix ==> abs (c i) <= &1) /\
                  !z. z IN tr_tensor_diagonal_patch_bdy w s
                      ==> tf (tr_tensor_diagonal_patch_splice l x z) =
                          isum Ix (\i. tf (tr_tensor_diagonal_patch_splice l (a i) z) * c i))
     ==> tr_tensor_diagonal_patch_spanned w s tf d l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_patch_spanned] THEN
  MP_TAC(ISPECL [`Ix:I->bool`; `{j:num | j < 2 EXP d}`] CARD_LE_INJ) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:I->num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `RESTRICTION {i:num | i < s} (\i:num. (0,0)) IN tr_tensor_diagonal_patch_bdy w s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_DEC_CST_BDY THEN
    REWRITE_TAC[tr_tensor_diagonal_patch_msg; IN_CROSS; tr_tensor_diagonal_crossing_label;
                IN_ELIM_THM; EXP_LT_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `\j. if ?i. i IN Ix /\ (f:I->num) i = j then (a:I->num->num#num) (@i. i IN Ix /\ f i = j)
                  else RESTRICTION {i:num | i < s} (\i:num. (0,0))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:num->num#num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:num->num#num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:I->int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\j. if ?i. i IN Ix /\ (f:I->num) i = j then (c:I->int) (@i. i IN Ix /\ f i = j) else &0` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:num->num#num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `isum (IMAGE (f:I->num) Ix)
      (\j. tf (tr_tensor_diagonal_patch_splice l
                 (if ?i. i IN Ix /\ f i = j then (a:I->num->num#num) (@i. i IN Ix /\ f i = j)
                  else RESTRICTION {i:num | i < s} (\i:num. (0,0))) z) *
           (if ?i. i IN Ix /\ f i = j then (c:I->int) (@i. i IN Ix /\ f i = j) else &0))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ISUM_IMAGE; ISUM_EQ; o_THM];
    ASM_SMT_TAC[ISUM_SUPERSET; IN_IMAGE]]);;

let TR_TENSOR_DIAGONAL_PATCH_CARD_BDY = prove
 (`!w s. FINITE (tr_tensor_diagonal_patch_bdy w s) /\
         CARD (tr_tensor_diagonal_patch_bdy w s) = 2 EXP (2 * w * s)`,
  REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_patch_bdy; FINITE_CARTESIAN_PRODUCT_FINITE; FINITE_NUMSEG_LT;
    TR_TENSOR_DIAGONAL_MAP_CARD_CP; NPRODUCT_CONST; CARD_NUMSEG_LT; EXP_EXP;
      TR_TENSOR_DIAGONAL_PATCH_DEC_MSG_FINITE] THEN AP_TERM_TAC THEN
  ARITH_TAC);;

let TR_TENSOR_DIAGONAL_PATCH_DEC_SEQ_DISTINCT = prove
 (`!n. ALL (\i. i < n) (list_of_seq (\i:num. i) n) /\
       PAIRWISE (\x y. ~(x = y)) (list_of_seq (\i:num. i) n)`,
  INDUCT_TAC THEN ASM_SMT_TAC[list_of_seq; PAIRWISE; ALL_APPEND; PAIRWISE_APPEND; MEM;
    ALL_MEM]);;

let TR_TENSOR_DIAGONAL_PATCH_THIN_WIDE = prove
 (`!w s (tf:(num->num#num)->int).
     0 < s ==> tr_tensor_diagonal_patch_thin w s tf (2 * w * s) (list_of_seq (\i. i) s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!l. tr_tensor_diagonal_patch_spanned w s tf (2 * w * s) l` ASSUME_TAC THENL
   [GEN_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:num->num#num`,`:I`] TR_TENSOR_DIAGONAL_PATCH_SPANNED_OF_SMALL_FAMILY) THEN
    MAP_EVERY EXISTS_TAC [`tr_tensor_diagonal_patch_bdy w s`; `\y:num->num#num. y`] THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_CARD_BDY; LE_REFL] THEN
    X_GEN_TAC `x:num->num#num` THEN DISCH_TAC THEN
    EXISTS_TAC `\y:num->num#num. if y = x then &1 else &0:int` THEN CONJ_TAC THENL
     [GEN_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[INT_ABS_NUM; INT_LE_REFL; INT_POS];
      X_GEN_TAC `z:num->num#num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[COND_RAND; INT_MUL_RID; INT_MUL_RZERO; ISUM_DELTA_GEN]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. ALL (\i. i < s) l /\ PAIRWISE (\x y. ~(x = y)) l /\ ~(l = [])
        ==> tr_tensor_diagonal_patch_thin w s tf (2 * w * s) l`
  MATCH_MP_TAC THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL; ALL; PAIRWISE] THEN REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `t:num list = []` THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_THIN_LEAF];
      ALL_TAC] THEN
    SUBGOAL_THEN `CONS (h:num) t = APPEND [h] t` SUBST1_TAC THENL [REWRITE_TAC[APPEND]; ALL_TAC] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_THIN_FORK; MEM; ALL_MEM;
      TR_TENSOR_DIAGONAL_PATCH_THIN_LEAF];
    REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_DEC_SEQ_DISTINCT; LIST_OF_SEQ_EQ_NIL] THEN ASM_ARITH_TAC]);;
