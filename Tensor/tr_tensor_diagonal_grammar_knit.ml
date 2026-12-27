(* ------------------------------------------------------------------------- *)
(* Knits: languages of local records with sockets generating disk maps; any  *)
(* nonempty assembly of records with at most one root is a panel with        *)
(* injective sockets. Valid configurations at given terminal bits, kits      *)
(* (knits with sign weights), cost gates and the bundle value of a tuple of  *)
(* kits.                                                                     *)
(*                                                                           *)
(* Encoding:                                                                 *)
(* - A knit is a record over a record type R, a socket key type K and a      *)
(*   statistics type D (type (R,K,D)tr_tensor_diagonal_knit) with the        *)
(*   components tr_tensor_diagonal_knit_R (finite set of records),           *)
(*   _knit_terminal, _knit_bit, _knit_K (key set), _knit_sock, _knit_charge, *)
(*   _knit_heat. tr_tensor_diagonal_knit b L is validity: finiteness, 0 < b, *)
(*   terminals below b, sockets in K x K, and soundness.                     *)
(* - Soundness quantifies over finite nonempty vertex sets of numbers (any   *)
(*   finite type is equivalent to one). TR_TENSOR_DIAGONAL_KNIT_VALID_SOUND  *)
(*   holds for vertex sets of any type.                                      *)
(* - Multisets of records are count functions over tr_tensor_diagonal_knit_R *)
(*   L. tr_tensor_diagonal_knit_valid includes that the multiset is over the *)
(*   records. tr_tensor_diagonal_knit_cfg L x is the set of valid multisets. *)
(* - Bit vectors are functions num->bool;                                    *)
(*   TR_TENSOR_DIAGONAL_KNIT_EXISTS_UNIQUE_VALID is existence and uniqueness *)
(*   among the vectors EXTENSIONAL on the numbers below b.                   *)
(* - A kit is a record (knit, wt) of type (R,K,D)tr_tensor_diagonal_kit; a   *)
(*   cost gate is a record (D set, slope, limit, tau) of type                *)
(*   (D)tr_tensor_diagonal_cost_gate whose D set is the coordinate set of    *)
(*   tr_tensor_diagonal_cost_gate_accept; tr_tensor_diagonal_cost_gate C     *)
(*   requires tau in it.                                                     *)
(* - tr_tensor_diagonal_bundle_value takes the index set Ix of the tuple;    *)
(*   the tuple of configurations ranges over cartesian_product. The terminal *)
(*   counts b i only enter through validity.                                 *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 54 of the 55 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_disk.ml";;
needs "Tensor/tr_tensor_diagonal_grammar_socket.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let tr_tensor_diagonal_knit_INDUCT,tr_tensor_diagonal_knit_RECURSION = define_type
 "tr_tensor_diagonal_knit =
    tr_tensor_diagonal_mk_knit (A->bool) (A->(num)option) (A->bool) (B->bool)
                               (A->num->B#B) (A->C->int) (A->num)";;

let tr_tensor_diagonal_knit_R = define
 `tr_tensor_diagonal_knit_R (tr_tensor_diagonal_mk_knit (rs:R->bool) tm bt (ks:K->bool) sk (ch:R->D->int) ht) = rs`;;

let tr_tensor_diagonal_knit_terminal = define
 `tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_mk_knit (rs:R->bool) tm bt (ks:K->bool) sk (ch:R->D->int) ht) = tm`;;

let tr_tensor_diagonal_knit_bit = define
 `tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_mk_knit (rs:R->bool) tm bt (ks:K->bool) sk (ch:R->D->int) ht) = bt`;;

let tr_tensor_diagonal_knit_K = define
 `tr_tensor_diagonal_knit_K (tr_tensor_diagonal_mk_knit (rs:R->bool) tm bt (ks:K->bool) sk (ch:R->D->int) ht) = ks`;;

let tr_tensor_diagonal_knit_sock = define
 `tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_mk_knit (rs:R->bool) tm bt (ks:K->bool) sk (ch:R->D->int) ht) = sk`;;

let tr_tensor_diagonal_knit_charge = define
 `tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_mk_knit (rs:R->bool) tm bt (ks:K->bool) sk (ch:R->D->int) ht) = ch`;;

let tr_tensor_diagonal_knit_heat = define
 `tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_mk_knit (rs:R->bool) tm bt (ks:K->bool) sk (ch:R->D->int) ht) = ht`;;

let tr_tensor_diagonal_knit = new_definition
 `tr_tensor_diagonal_knit b (L:(R,K,D)tr_tensor_diagonal_knit) <=>
    FINITE (tr_tensor_diagonal_knit_R L) /\ 0 < b /\
    (!r i. r IN tr_tensor_diagonal_knit_R L /\ tr_tensor_diagonal_knit_terminal L r = SOME i ==> i < b) /\
    (!r p. r IN tr_tensor_diagonal_knit_R L /\ p < 4
           ==> FST (tr_tensor_diagonal_knit_sock L r p) IN tr_tensor_diagonal_knit_K L /\
               SND (tr_tensor_diagonal_knit_sock L r p) IN tr_tensor_diagonal_knit_K L) /\
    (!(V:num->bool) G f.
       FINITE V /\ ~(V = {}) /\ tr_tensor_diagonal_map V G /\
       (!v. v IN V ==> f v IN tr_tensor_diagonal_knit_R L) /\
       tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock L) f) /\
       tr_tensor_diagonal_multiset_tab V (tr_tensor_diagonal_knit_terminal L o f) (SOME 0) <= 1
       ==> (!d e. d IN tr_tensor_diagonal_dart V /\ e IN tr_tensor_diagonal_dart V /\
                  tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock L) f d =
                  tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock L) f e ==> d = e) /\
           tr_tensor_diagonal_map_panel b V G (tr_tensor_diagonal_knit_terminal L o f))`;;

let tr_tensor_diagonal_knit_roots = new_definition
 `tr_tensor_diagonal_knit_roots (L:(R,K,D)tr_tensor_diagonal_knit) m =
    tr_tensor_diagonal_mmap (tr_tensor_diagonal_knit_terminal L) m (SOME 0)`;;

let tr_tensor_diagonal_knit_exposes = new_definition
 `tr_tensor_diagonal_knit_exposes (L:(R,K,D)tr_tensor_diagonal_knit) (x:num->bool) m <=>
    !r i. r IN tr_tensor_diagonal_msupp m /\ tr_tensor_diagonal_knit_terminal L r = SOME i
          ==> (tr_tensor_diagonal_knit_bit L r <=> x i)`;;

let tr_tensor_diagonal_knit_valid = new_definition
 `tr_tensor_diagonal_knit_valid (L:(R,K,D)tr_tensor_diagonal_knit) x m <=>
    tr_tensor_diagonal_multiset (tr_tensor_diagonal_knit_R L) m /\ tr_tensor_diagonal_bal (tr_tensor_diagonal_knit_sock L) m /\
    tr_tensor_diagonal_knit_roots L m = 1 /\ tr_tensor_diagonal_knit_exposes L x m`;;

let tr_tensor_diagonal_knit_cfg = new_definition
 `tr_tensor_diagonal_knit_cfg (L:(R,K,D)tr_tensor_diagonal_knit) x = {m | tr_tensor_diagonal_knit_valid L x m}`;;

let tr_tensor_diagonal_knit_cost = new_definition
 `tr_tensor_diagonal_knit_cost (L:(R,K,D)tr_tensor_diagonal_knit) m =
    \d. tr_tensor_diagonal_misum m (\r. tr_tensor_diagonal_knit_charge L r d)`;;

let TR_TENSOR_DIAGONAL_GKNIT_MEM_LIST_OF_SEQ = prove
 (`!(s:num->A) n x. MEM x (list_of_seq s n) <=> ?i. i < n /\ x = s i`,
  REWRITE_TAC[MEM_EXISTS_EL; LENGTH_LIST_OF_SEQ] THEN
  MESON_TAC[EL_LIST_OF_SEQ]);;

let TR_TENSOR_DIAGONAL_GKNIT_PAIR_EXT = prove
 (`!(x:A#B) y. x = y <=> FST x = FST y /\ SND x = SND y`,
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ]);;

let TR_TENSOR_DIAGONAL_KNIT_EXPOSES_TAB = prove
 (`!(L:(R,K,D)tr_tensor_diagonal_knit) x (V:A->bool) f.
     FINITE V
     ==> (tr_tensor_diagonal_knit_exposes L x (tr_tensor_diagonal_multiset_tab V f) <=>
          !v i. v IN V /\ tr_tensor_diagonal_knit_terminal L (f v) = SOME i
                ==> (tr_tensor_diagonal_knit_bit L (f v) <=> x i))`,
  ASM_SMT_TAC[tr_tensor_diagonal_knit_exposes; TR_TENSOR_DIAGONAL_GSOCK_TAB_SUPP; IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_KNIT_VALID_NONEMPTY = prove
 (`!(L:(R,K,D)tr_tensor_diagonal_knit) x m (V:A->bool) f.
     tr_tensor_diagonal_knit_valid L x m /\ FINITE V /\ tr_tensor_diagonal_multiset_tab V f = m ==> ~(V = {})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_knit_valid; tr_tensor_diagonal_knit_roots;
               TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB] THEN
  ASM_CASES_TAC `V:A->bool = {}` THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_multiset_tab; NOT_IN_EMPTY; EMPTY_GSPEC; CARD_CLAUSES; ARITH_EQ]);;

let TR_TENSOR_DIAGONAL_GKNIT_PANEL_BACK = prove
 (`!b (V:A->bool) (W:B->bool) G e e' (t:A->num option).
     tr_tensor_diagonal_equiv V W e e' /\ tr_tensor_diagonal_map V G /\
     tr_tensor_diagonal_map_panel b W (tr_tensor_diagonal_map_rename G e e') (t o e')
     ==> tr_tensor_diagonal_map_panel b V G t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "eq") (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  USE_THEN "eq" (STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_equiv]) THEN
  REWRITE_TAC[tr_tensor_diagonal_map_panel; o_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "map'") (CONJUNCTS_THEN2 (LABEL_TAC "pc")
    (CONJUNCTS_THEN2 (LABEL_TAC "ty") (CONJUNCTS_THEN2 (LABEL_TAC "un")
    (CONJUNCTS_THEN2 (LABEL_TAC "st") (LABEL_TAC "dk")))))) THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_map_preconn] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_REACH_MAP; tr_tensor_diagonal_map_preconn;
      TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_map_rename; tr_tensor_diagonal_on_dart;
      TR_TENSOR_DIAGONAL_MAP_FLIP_IN; TR_TENSOR_DIAGONAL_MAP_REACH_FLIP];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_map_rename; tr_tensor_diagonal_on_dart;
     TR_TENSOR_DIAGONAL_MAP_FLIP_IN];
    ALL_TAC] THEN
  X_GEN_TAC `r:num->A` THEN DISCH_TAC THEN
  REMOVE_THEN "dk" (MP_TAC o SPEC `\i. (e:A->B) ((r:num->A) i)`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_map_disk] THEN
  DISCH_THEN(LABEL_TAC "d") THEN X_GEN_TAC `u:A#num->real^2` THEN DISCH_TAC THEN
  USE_THEN "d" (MP_TAC o SPEC `\d:B#num. (u:A#num->real^2) ((e':B->A) (FST d), SND d)`) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `tr_tensor_diagonal_map_flow (V:A->bool) G (list_of_seq (\i. (r:num->A) i,0) b) (u:A#num->real^2)` THEN
    REWRITE_TAC[tr_tensor_diagonal_map_flow; FORALL_PAIR_THM; TR_TENSOR_DIAGONAL_MAP_IN_DART;
                TR_TENSOR_DIAGONAL_GKNIT_MEM_LIST_OF_SEQ; tr_tensor_diagonal_map_rename;
                tr_tensor_diagonal_on_dart; PAIR_EQ] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_FLIP_IN];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[] `(a:real) = a' /\ (c:real) = c' ==> a = c ==> a' = c'`) THEN CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_map_total_area; tr_tensor_diagonal_map_vertex_area] THEN
    MATCH_MP_TAC SUM_EQ_GENERAL_INVERSES THEN
    MAP_EVERY EXISTS_TAC [`e':B->A`; `e:A->B`] THEN ASM_SIMP_TAC[];
    AP_TERM_TAC THEN ASM_SMT_TAC[MAP_LIST_OF_SEQ; LIST_OF_SEQ_EQ_ON; o_THM]]);;

let TR_TENSOR_DIAGONAL_GRSPEC_PANEL_CONG = prove
 (`!b (V:A->bool) G H (t:A->num option) t'.
     tr_tensor_diagonal_map_panel b V G t /\ (!d. d IN tr_tensor_diagonal_dart V ==> H d = G d) /\
     (!v. v IN V ==> t' v = t v)
     ==> tr_tensor_diagonal_map_panel b V H t'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_map_panel] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hg") (LABEL_TAC "ht"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mp") (CONJUNCTS_THEN2 (LABEL_TAC "pc")
    (CONJUNCTS_THEN2 (LABEL_TAC "ty") (CONJUNCTS_THEN2 (LABEL_TAC "un")
    (CONJUNCTS_THEN2 (LABEL_TAC "st") (LABEL_TAC "dk")))))) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map (V:A->bool) H` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_map]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_map_preconn] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`; `H:A#num->A#num`; `\v:A. v`; `x:A`; `y:A`]
      TR_TENSOR_DIAGONAL_MAP_REACH_MAP) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[tr_tensor_diagonal_map_preconn;
      TR_TENSOR_DIAGONAL_MAP_REACH_FLIP; TR_TENSOR_DIAGONAL_MAP_IN_DART];
    ASM_SMT_TAC[];
    ASM_MESON_TAC[EXISTS_UNIQUE];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART];
    ASM_SMT_TAC[tr_tensor_diagonal_map_disk; tr_tensor_diagonal_map_flow]]);;

let TR_TENSOR_DIAGONAL_KNIT_VALID_SOUND = prove
 (`!b (L:(R,K,D)tr_tensor_diagonal_knit) x m (V:A->bool) f G.
     tr_tensor_diagonal_knit b L /\ tr_tensor_diagonal_knit_valid L x m /\ FINITE V /\
     tr_tensor_diagonal_multiset_tab V f = m /\ tr_tensor_diagonal_map V G /\
     tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock L) f)
     ==> (!d e. d IN tr_tensor_diagonal_dart V /\ e IN tr_tensor_diagonal_dart V /\
                tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock L) f d =
                tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock L) f e ==> d = e) /\
         tr_tensor_diagonal_map_panel b V G (tr_tensor_diagonal_knit_terminal L o f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_KNIT_VALID_NONEMPTY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `tr_tensor_diagonal_multiset_tab (V:A->bool) (f:A->R) = m` THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `!v. v IN V ==> (f:A->R) v IN tr_tensor_diagonal_knit_R (L:(R,K,D)tr_tensor_diagonal_knit)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[tr_tensor_diagonal_knit_valid]) THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_multiset; TR_TENSOR_DIAGONAL_GSOCK_TAB_SUPP] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:A->bool`; `{i:num | i < CARD(V:A->bool)}`] CARD_EQ_BIJECTIONS) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; GSYM tr_tensor_diagonal_equiv] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->num` (X_CHOOSE_THEN `e':num->A` (LABEL_TAC "eq"))) THEN
  USE_THEN "eq" (STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_equiv]) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`{i:num | i < CARD(V:A->bool)}`;
      `tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->num) e'`; `(f:A->R) o (e':num->A)`] o
    CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE[tr_tensor_diagonal_knit]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN ASM_MESON_TAC[LT_NZ; CARD_EQ_0];
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_RENAME];
      ASM_SIMP_TAC[o_THM];
      SUBGOAL_THEN
       `tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (L:(R,K,D)tr_tensor_diagonal_knit))
          ((f:A->R) o (e':num->A)) =
        tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock L) f o tr_tensor_diagonal_on_dart e'`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_on_ports; tr_tensor_diagonal_on_dart; o_THM];
        ALL_TAC] THEN
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_MATCH_RENAME];
      MP_TAC(ISPECL [`{i:num | i < CARD(V:A->bool)}`; `V:A->bool`; `e':num->A`; `e:A->num`;
                     `tr_tensor_diagonal_knit_terminal (L:(R,K,D)tr_tensor_diagonal_knit) o (f:A->R)`]
        TR_TENSOR_DIAGONAL_MULTISET_TAB_REINDEX) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG_LT; tr_tensor_diagonal_equiv]; ALL_TAC] THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE[tr_tensor_diagonal_knit_valid]) THEN
      ASM_SIMP_TAC[tr_tensor_diagonal_knit_roots; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB; LE_REFL]];
    ALL_TAC] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`d:A#num`; `d':A#num`] THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_on_ports] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`((e:A->num) (FST(d:A#num)), SND d)`;
                                  `((e:A->num) (FST(d':A#num)), SND d')`]) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_on_ports; o_THM];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GKNIT_PANEL_BACK; o_ASSOC]]);;

let TR_TENSOR_DIAGONAL_KNIT_VALID_EXISTS_MATCH = prove
 (`!(L:(R,K,D)tr_tensor_diagonal_knit) x m (V:A->bool) f.
     tr_tensor_diagonal_knit_valid L x m /\ FINITE V /\ tr_tensor_diagonal_multiset_tab V f = m
     ==> ?G. tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock L) f)`,
  ASM_SMT_TAC[tr_tensor_diagonal_knit_valid; TR_TENSOR_DIAGONAL_BAL_TAB]);;

let TR_TENSOR_DIAGONAL_KNIT_VALID_SOCK_INJ = prove
 (`!b (L:(R,K,D)tr_tensor_diagonal_knit) x m (V:A->bool) f.
     tr_tensor_diagonal_knit b L /\ tr_tensor_diagonal_knit_valid L x m /\ FINITE V /\ tr_tensor_diagonal_multiset_tab V f = m
     ==> !d e. d IN tr_tensor_diagonal_dart V /\ e IN tr_tensor_diagonal_dart V /\
               tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock L) f d =
               tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock L) f e ==> d = e`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_KNIT_VALID_EXISTS_MATCH; TR_TENSOR_DIAGONAL_KNIT_VALID_SOUND]);;

let TR_TENSOR_DIAGONAL_KNIT_VALID_INJ = prove
 (`!b (L:(R,K,D)tr_tensor_diagonal_knit) x m (V:A->bool) f.
     tr_tensor_diagonal_knit b L /\ tr_tensor_diagonal_knit_valid L x m /\ FINITE V /\ tr_tensor_diagonal_multiset_tab V f = m
     ==> !v w. v IN V /\ w IN V /\ f v = f w ==> v = w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_KNIT_VALID_SOCK_INJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(v:A,0)`; `(w:A,0)`]) THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_on_ports; PAIR_EQ; ARITH]);;

let TR_TENSOR_DIAGONAL_KNIT_VALID_NODUP = prove
 (`!b (L:(R,K,D)tr_tensor_diagonal_knit) x m.
     tr_tensor_diagonal_knit b L /\ tr_tensor_diagonal_knit_valid L x m ==> tr_tensor_diagonal_mnodup m`,
  ASM_SMT_TAC[tr_tensor_diagonal_knit_valid; TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB;
    TR_TENSOR_DIAGONAL_MULTISET_NODUP_TAB; TR_TENSOR_DIAGONAL_KNIT_VALID_INJ]);;

let TR_TENSOR_DIAGONAL_KNIT_CFG_FINITE = prove
 (`!b (L:(R,K,D)tr_tensor_diagonal_knit) x.
     tr_tensor_diagonal_knit b L ==> FINITE (tr_tensor_diagonal_knit_cfg L x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (\s:R->bool. \r. if r IN s then 1 else 0)
                    {s | s SUBSET tr_tensor_diagonal_knit_R (L:(R,K,D)tr_tensor_diagonal_knit)}` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_IMAGE; FINITE_POWERSET; tr_tensor_diagonal_knit]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; tr_tensor_diagonal_knit_cfg; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `m:R->num` THEN DISCH_TAC THEN
  EXISTS_TAC `tr_tensor_diagonal_msupp (m:R->num)` THEN CONJ_TAC THENL
   [MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_KNIT_VALID_NODUP) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_mnodup; FUN_EQ_THM; tr_tensor_diagonal_msupp; IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    UNDISCH_TAC `tr_tensor_diagonal_knit_valid (L:(R,K,D)tr_tensor_diagonal_knit) x (m:R->num)` THEN
    SIMP_TAC[tr_tensor_diagonal_knit_valid; tr_tensor_diagonal_multiset; SUBSET]]);;

let TR_TENSOR_DIAGONAL_KNIT_ROOTS_EQ_OF_PANEL = prove
 (`!b (L:(R,K,D)tr_tensor_diagonal_knit) (V:A->bool) G f.
     FINITE V /\ 0 < b /\ tr_tensor_diagonal_map_panel b V G (tr_tensor_diagonal_knit_terminal L o f)
     ==> tr_tensor_diagonal_knit_roots L (tr_tensor_diagonal_multiset_tab V f) = 1`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_knit_roots; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB;
               tr_tensor_diagonal_multiset_tab] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `0` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[tr_tensor_diagonal_map_panel]) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE; o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `{i | i IN V /\ tr_tensor_diagonal_knit_terminal (L:(R,K,D)tr_tensor_diagonal_knit) ((f:A->R) i) = SOME 0} = {v:A}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ASM_MESON_TAC[];
    REWRITE_TAC[CARD_SING]]);;

let TR_TENSOR_DIAGONAL_KNIT_EXISTS_UNIQUE_VALID = prove
 (`!b (L:(R,K,D)tr_tensor_diagonal_knit) m.
     tr_tensor_diagonal_knit b L /\ tr_tensor_diagonal_multiset (tr_tensor_diagonal_knit_R L) m /\ tr_tensor_diagonal_bal (tr_tensor_diagonal_knit_sock L) m /\
     tr_tensor_diagonal_knit_roots L m <= 1 /\ ~(m = tr_tensor_diagonal_mempty)
     ==> ?x. EXTENSIONAL {i | i < b} x /\ tr_tensor_diagonal_knit_valid L x m /\
             !y. EXTENSIONAL {i | i < b} y /\ tr_tensor_diagonal_knit_valid L y m ==> y = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < b` ASSUME_TAC THENL [ASM_SMT_TAC[tr_tensor_diagonal_knit]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`V:num->bool`; `f:num->R`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`V:num->bool`; `tr_tensor_diagonal_knit_sock (L:(R,K,D)tr_tensor_diagonal_knit)`; `f:num->R`]
    TR_TENSOR_DIAGONAL_BAL_TAB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `G:num#num->num#num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(V:num->bool = {})` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(tr_tensor_diagonal_multiset_tab (V:num->bool) (f:num->R) = tr_tensor_diagonal_mempty)` THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_multiset_tab; tr_tensor_diagonal_mempty; NOT_IN_EMPTY;
                    EMPTY_GSPEC; CARD_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map_panel b (V:num->bool) G
                  (tr_tensor_diagonal_knit_terminal (L:(R,K,D)tr_tensor_diagonal_knit) o (f:num->R))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_knit; tr_tensor_diagonal_knit_roots;
     TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB; o_DEF];
    ALL_TAC] THEN
  EXISTS_TAC `\i. if i < b then tr_tensor_diagonal_knit_bit (L:(R,K,D)tr_tensor_diagonal_knit)
                     ((f:num->R) (tr_tensor_diagonal_map_panel_root (V:num->bool)
                                    (tr_tensor_diagonal_knit_terminal L o f) i))
                  else ARB` THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL; IN_ELIM_THM; tr_tensor_diagonal_knit_valid;
    TR_TENSOR_DIAGONAL_KNIT_EXPOSES_TAB] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_KNIT_ROOTS_EQ_OF_PANEL; tr_tensor_diagonal_map_panel; o_THM;
    TR_TENSOR_DIAGONAL_MAP_PANEL_EQ_ROOT]);;

(* ------------------------------------------------------------------------- *)
(* Kits, cost gates, bundle values.                                          *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_kit_INDUCT,tr_tensor_diagonal_kit_RECURSION = define_type
 "tr_tensor_diagonal_kit =
    tr_tensor_diagonal_mk_kit ((A,B,C)tr_tensor_diagonal_knit) (A->int)";;

let tr_tensor_diagonal_kit_knit = define
 `tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_mk_kit (L:(R,K,D)tr_tensor_diagonal_knit) wt) = L`;;

let tr_tensor_diagonal_kit_wt = define
 `tr_tensor_diagonal_kit_wt (tr_tensor_diagonal_mk_kit (L:(R,K,D)tr_tensor_diagonal_knit) wt) = wt`;;

let tr_tensor_diagonal_kit = new_definition
 `tr_tensor_diagonal_kit b (U:(R,K,D)tr_tensor_diagonal_kit) <=>
    tr_tensor_diagonal_knit b (tr_tensor_diagonal_kit_knit U) /\
    (!r. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U) ==> abs (tr_tensor_diagonal_kit_wt U r) <= &1)`;;

let tr_tensor_diagonal_kit_weight = new_definition
 `tr_tensor_diagonal_kit_weight (U:(R,K,D)tr_tensor_diagonal_kit) m =
    tr_tensor_diagonal_miproduct m (tr_tensor_diagonal_kit_wt U)`;;

let tr_tensor_diagonal_cost_gate_INDUCT,tr_tensor_diagonal_cost_gate_RECURSION = define_type
 "tr_tensor_diagonal_cost_gate =
    tr_tensor_diagonal_mk_cost_gate (A->bool) (A->int) (A->int) A";;

let tr_tensor_diagonal_cost_gate_D = define
 `tr_tensor_diagonal_cost_gate_D (tr_tensor_diagonal_mk_cost_gate (ds:D->bool) sl lm ta) = ds`;;

let tr_tensor_diagonal_cost_gate_slope = define
 `tr_tensor_diagonal_cost_gate_slope (tr_tensor_diagonal_mk_cost_gate (ds:D->bool) sl lm ta) = sl`;;

let tr_tensor_diagonal_cost_gate_limit = define
 `tr_tensor_diagonal_cost_gate_limit (tr_tensor_diagonal_mk_cost_gate (ds:D->bool) sl lm ta) = lm`;;

let tr_tensor_diagonal_cost_gate_tau = define
 `tr_tensor_diagonal_cost_gate_tau (tr_tensor_diagonal_mk_cost_gate (ds:D->bool) sl lm ta) = ta`;;

let tr_tensor_diagonal_cost_gate = new_definition
 `tr_tensor_diagonal_cost_gate (C:(D)tr_tensor_diagonal_cost_gate) <=>
    tr_tensor_diagonal_cost_gate_tau C IN tr_tensor_diagonal_cost_gate_D C`;;

let tr_tensor_diagonal_cost_gate_accept = new_definition
 `tr_tensor_diagonal_cost_gate_accept (C:(D)tr_tensor_diagonal_cost_gate) j (cost:D->int) <=>
    !d. d IN tr_tensor_diagonal_cost_gate_D C
        ==> cost d + tr_tensor_diagonal_cost_gate_slope C d * j <= tr_tensor_diagonal_cost_gate_limit C d`;;

let tr_tensor_diagonal_cost_gate_exponent = new_definition
 `tr_tensor_diagonal_cost_gate_exponent (C:(D)tr_tensor_diagonal_cost_gate) j (cost:D->int) =
    j + cost (tr_tensor_diagonal_cost_gate_tau C)`;;

let tr_tensor_diagonal_bundle_cost = new_definition
 `tr_tensor_diagonal_bundle_cost (Ix:I->bool) (bundle:I->(R,K,D)tr_tensor_diagonal_kit) c =
    \d. isum Ix (\i. tr_tensor_diagonal_knit_cost (tr_tensor_diagonal_kit_knit (bundle i)) (c i) d)`;;

let tr_tensor_diagonal_bundle_value = new_definition
 `tr_tensor_diagonal_bundle_value (Ix:I->bool) (bundle:I->(R,K,D)tr_tensor_diagonal_kit)
                  (C:(D)tr_tensor_diagonal_cost_gate) (x:I->num->bool) j =
    sum (cartesian_product Ix (\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_kit_knit (bundle i)) (x i)))
      (\c. if tr_tensor_diagonal_cost_gate_accept C j (tr_tensor_diagonal_bundle_cost Ix bundle c)
           then &2 zpow tr_tensor_diagonal_cost_gate_exponent C j (tr_tensor_diagonal_bundle_cost Ix bundle c) *
                real_of_int (iproduct Ix (\i. tr_tensor_diagonal_kit_weight (bundle i) (c i)))
           else &0)`;;

(* ------------------------------------------------------------------------- *)
(* Reindexing along a bijection: sums, products, bundle cost and value.      *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_PHASE_A_RX_BASIC = prove
 (`!(Ix:I->bool) (Jx:J->bool) (e:I->J).
     (!m. m IN Ix ==> e m IN Jx) /\ (!y. y IN Jx ==> ?!m. m IN Ix /\ e m = y)
     ==> IMAGE e Ix = Jx /\ (!m m'. m IN Ix /\ m' IN Ix /\ e m = e m' ==> m = m') /\
         ?e'. (!y. y IN Jx ==> e' y IN Ix /\ e (e' y) = y) /\ (!m. m IN Ix ==> e' (e m) = m)`,
  ASM_SMT_TAC[IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_PHASE_A_RX_NSUM = prove
 (`!(Ix:I->bool) (Jx:J->bool) (e:I->J) g.
     (!m. m IN Ix ==> e m IN Jx) /\ (!y. y IN Jx ==> ?!m. m IN Ix /\ e m = y)
     ==> nsum Ix (\i. g (e i)) = nsum Jx g`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_RX_BASIC; NSUM_IMAGE; o_DEF]);;

let TR_TENSOR_DIAGONAL_PHASE_A_RX_ISUM = prove
 (`!(Ix:I->bool) (Jx:J->bool) (e:I->J) g.
     (!m. m IN Ix ==> e m IN Jx) /\ (!y. y IN Jx ==> ?!m. m IN Ix /\ e m = y)
     ==> isum Ix (\i. g (e i)) = isum Jx g`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_RX_BASIC; ISUM_IMAGE; o_DEF]);;

let TR_TENSOR_DIAGONAL_PHASE_A_RX_COST = prove
 (`!(Ix:I->bool) (Jx:J->bool) (e:I->J) (U:J->(R,K,D)tr_tensor_diagonal_kit) c.
     (!m. m IN Ix ==> e m IN Jx) /\ (!y. y IN Jx ==> ?!m. m IN Ix /\ e m = y)
     ==> tr_tensor_diagonal_bundle_cost Ix (\i. U (e i)) (RESTRICTION Ix (\i. c (e i))) =
         tr_tensor_diagonal_bundle_cost Jx U c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[tr_tensor_diagonal_bundle_cost; FUN_EQ_THM] THEN
  X_GEN_TAC `d:D` THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `isum (Ix:I->bool) (\i. (\y. tr_tensor_diagonal_knit_cost (tr_tensor_diagonal_kit_knit
    ((U:J->(R,K,D)tr_tensor_diagonal_kit) y)) (c y) d) ((e:I->J) i))` THEN
  ASM_SMT_TAC[ISUM_EQ; RESTRICTION; TR_TENSOR_DIAGONAL_PHASE_A_RX_ISUM]);;

let TR_TENSOR_DIAGONAL_PHASE_A_RX_ENUM = prove
 (`!p:J->bool. FINITE p
     ==> ?e:num->J. (!m. m IN {i | i < CARD p} ==> e m IN p) /\
                    (!y. y IN p ==> ?!m. m IN {i | i < CARD p} /\ e m = y)`,
  ASM_SMT_TAC[HAS_SIZE_INDEX; HAS_SIZE]);;

let TR_TENSOR_DIAGONAL_PHASE_A_RX_IPRODUCT = prove
 (`!(Ix:I->bool) (Jx:J->bool) (e:I->J) g.
     (!m. m IN Ix ==> e m IN Jx) /\ (!y. y IN Jx ==> ?!m. m IN Ix /\ e m = y)
     ==> iproduct Ix (\i. g (e i)) = iproduct Jx g`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_RX_BASIC; IPRODUCT_IMAGE; o_DEF]);;

let TR_TENSOR_DIAGONAL_PHASE_A_RX_SUM_CP = prove
 (`!(Ix:I->bool) (Jx:J->bool) (e:I->J) (S:J->A->bool) (F:(I->A)->real) (G:(J->A)->real).
     (!m. m IN Ix ==> e m IN Jx) /\ (!y. y IN Jx ==> ?!m. m IN Ix /\ e m = y) /\
     (!c. c IN cartesian_product Jx S ==> F (RESTRICTION Ix (\i. c (e i))) = G c)
     ==> sum (cartesian_product Ix (\i. S (e i))) F = sum (cartesian_product Jx S) G`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
    "FG"))) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_A_RX_BASIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `e':J->I`
    STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `cartesian_product Ix (\i. (S:J->A->bool) ((e:I->J) i)) =
                IMAGE (\c. RESTRICTION Ix (\i. c (e i))) (cartesian_product Jx S)` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `d:I->A` THEN EQ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `RESTRICTION Jx (\y. (d:I->A) ((e':J->I) y))` THEN CONJ_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `i:I` THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
        UNDISCH_TAC `(d:I->A) IN cartesian_product Ix (\i. (S:J->A->bool) ((e:I->J) i))` THEN
        REWRITE_TAC[cartesian_product; EXTENSIONAL; IN_ELIM_THM] THEN ASM_SMT_TAC[];
        REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN X_GEN_TAC `y:J` THEN DISCH_TAC THEN
        UNDISCH_TAC `(d:I->A) IN cartesian_product Ix (\i. (S:J->A->bool) ((e:I->J) i))` THEN
        REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `c:J->A` STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
      X_GEN_TAC `i:I` THEN DISCH_TAC THEN
      UNDISCH_TAC `(c:J->A) IN cartesian_product Jx S` THEN
      REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) SUM_IMAGE o lhs o snd) THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`c:J->A`; `c':J->A`] THEN STRIP_TAC THEN
    MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
    MAP_EVERY EXISTS_TAC [`Jx:J->bool`; `S:J->A->bool`] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:J` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `(e':J->I) y`) THEN
    ASM_SIMP_TAC[RESTRICTION];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[SUM_EQ; o_THM]);;

let TR_TENSOR_DIAGONAL_PHASE_A_RX_BUNDLE = prove
 (`!(Ix:I->bool) (Jx:J->bool) (e:I->J) (U:J->(R,K,D)tr_tensor_diagonal_kit) C x j.
     (!m. m IN Ix ==> e m IN Jx) /\ (!y. y IN Jx ==> ?!m. m IN Ix /\ e m = y)
     ==> tr_tensor_diagonal_bundle_value Ix (\i. U (e i)) C (\i. x (e i)) j =
         tr_tensor_diagonal_bundle_value Jx U C x j`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[tr_tensor_diagonal_bundle_value] THEN
  MP_TAC(ISPECL [`Ix:I->bool`; `Jx:J->bool`; `e:I->J`;
                 `\y:J. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_kit_knit
                   ((U:J->(R,K,D)tr_tensor_diagonal_kit) y)) (x y)`;
                 `\c:I->R->num. if tr_tensor_diagonal_cost_gate_accept C j
                                     (tr_tensor_diagonal_bundle_cost Ix (\i.
                                       (U:J->(R,K,D)tr_tensor_diagonal_kit) ((e:I->J) i)) c)
                                then &2 zpow tr_tensor_diagonal_cost_gate_exponent C j
                                       (tr_tensor_diagonal_bundle_cost Ix (\i. U (e i)) c) *
                                     real_of_int (iproduct Ix (\i. tr_tensor_diagonal_kit_weight (U
                                       (e i)) (c i)))
                                else &0`;
                 `\c:J->R->num. if tr_tensor_diagonal_cost_gate_accept C j
                                     (tr_tensor_diagonal_bundle_cost Jx
                                       (U:J->(R,K,D)tr_tensor_diagonal_kit) c)
                                then &2 zpow tr_tensor_diagonal_cost_gate_exponent C j
                                       (tr_tensor_diagonal_bundle_cost Jx U c) *
                                     real_of_int (iproduct Jx (\i. tr_tensor_diagonal_kit_weight (U
                                       i) (c i)))
                                else &0`] TR_TENSOR_DIAGONAL_PHASE_A_RX_SUM_CP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:J->R->num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_A_RX_COST] THEN
    SUBGOAL_THEN `iproduct Ix (\i. tr_tensor_diagonal_kit_weight
      ((U:J->(R,K,D)tr_tensor_diagonal_kit) ((e:I->J) i))
                                    (RESTRICTION Ix (\i. (c:J->R->num) (e i)) i)) =
                  iproduct Jx (\i. tr_tensor_diagonal_kit_weight (U i) (c i))` (fun th ->
                    REWRITE_TAC[th]) THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `iproduct Ix (\i. (\y. tr_tensor_diagonal_kit_weight
      ((U:J->(R,K,D)tr_tensor_diagonal_kit) y) ((c:J->R->num) y)) ((e:I->J) i))` THEN
    ASM_SMT_TAC[IPRODUCT_EQ; RESTRICTION; TR_TENSOR_DIAGONAL_PHASE_A_RX_IPRODUCT];
    REWRITE_TAC[]]);;
