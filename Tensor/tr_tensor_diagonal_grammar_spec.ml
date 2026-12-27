(* ------------------------------------------------------------------------- *)
(* Disk compression for the crossing obstruction: slabs (signed sums on a    *)
(* fixed small disk map), the result of compressing a library of slabs into  *)
(* kits with a common cost gate (tr_tensor_diagonal_grammar_compression),    *)
(* and the statement tr_tensor_diagonal_has_compression. The implication     *)
(* from tr_tensor_diagonal_patch_rule                                        *)
(* (Tensor/tr_tensor_diagonal_patch_spec.ml) to                              *)
(* tr_tensor_diagonal_has_compression is the theorem                         *)
(* TR_TENSOR_DIAGONAL_PATCH_IMPLIES_COMPRESSION_ASSEMBLY_STEP in             *)
(* Tensor/tr_tensor_diagonal_grammar_step.ml.                                *)
(*                                                                           *)
(* Encoding:                                                                 *)
(* - A slab is a record (V, G, terminal, rule, bit) over a vertex type A and *)
(*   a state type S (type (A,S)tr_tensor_diagonal_slab, with the projections *)
(*   tr_tensor_diagonal_slab_V, _slab_G, _slab_terminal, _slab_rule,         *)
(*   _slab_bit); tr_tensor_diagonal_slab b sl is validity (finite vertex     *)
(*   set, panel, local rules).                                               *)
(* - tr_tensor_diagonal_slab_value sums over the families of states          *)
(*   (cartesian_product).                                                    *)
(* - tr_tensor_diagonal_grammar_tiny takes the statistics index set first.   *)
(* - A compression is the predicate                                          *)
(*   tr_tensor_diagonal_grammar_compression s z t Ax b Sl C kit on its data: *)
(*   the cost gate C carries the statistics index set (numbers) and the kits *)
(*   have records, keys and statistics in num; the slab library is indexed   *)
(*   by a set Ax of numbers with slabs of type (num,num). The last two       *)
(*   conjuncts (nearness and bounds) quantify over finite index sets of      *)
(*   numbers. tr_tensor_diagonal_has_compression asks for the existence of   *)
(*   such data.                                                              *)
(* - TR_TENSOR_DIAGONAL_SLAB_TRANSPORT moves a slab of any types to vertex   *)
(*   and state types num (same value and size bounds), for users of          *)
(*   tr_tensor_diagonal_has_compression.                                     *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_grammar_knit.ml";;
needs "Tensor/tr_tensor_diagonal_near.ml";;
needs "Tensor/tr_tensor_diagonal_patch_spec.ml";;
needs "Tensor/tr_tensor_diagonal_scale.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let tr_tensor_diagonal_slab_INDUCT,tr_tensor_diagonal_slab_RECURSION = define_type
 "tr_tensor_diagonal_slab =
    tr_tensor_diagonal_mk_slab (A->bool) (A#num->A#num) (A->(num)option)
      (A->(B)tr_tensor_diagonal_local_rule) (A->B->bool)";;

let tr_tensor_diagonal_slab_V = define
 `tr_tensor_diagonal_slab_V (tr_tensor_diagonal_mk_slab (vs:A->bool) G tm (rl:A->(S)tr_tensor_diagonal_local_rule) bt) =
    vs`;;

let tr_tensor_diagonal_slab_G = define
 `tr_tensor_diagonal_slab_G (tr_tensor_diagonal_mk_slab (vs:A->bool) G tm (rl:A->(S)tr_tensor_diagonal_local_rule) bt) =
    G`;;

let tr_tensor_diagonal_slab_terminal = define
 `tr_tensor_diagonal_slab_terminal (tr_tensor_diagonal_mk_slab (vs:A->bool) G tm
                     (rl:A->(S)tr_tensor_diagonal_local_rule) bt) = tm`;;

let tr_tensor_diagonal_slab_rule = define
 `tr_tensor_diagonal_slab_rule (tr_tensor_diagonal_mk_slab (vs:A->bool) G tm (rl:A->(S)tr_tensor_diagonal_local_rule) bt) =
    rl`;;

let tr_tensor_diagonal_slab_bit = define
 `tr_tensor_diagonal_slab_bit (tr_tensor_diagonal_mk_slab (vs:A->bool) G tm (rl:A->(S)tr_tensor_diagonal_local_rule) bt) =
    bt`;;

let tr_tensor_diagonal_slab = new_definition
 `tr_tensor_diagonal_slab b (sl:(A,S)tr_tensor_diagonal_slab) <=>
    FINITE (tr_tensor_diagonal_slab_V sl) /\
    tr_tensor_diagonal_map_panel b (tr_tensor_diagonal_slab_V sl) (tr_tensor_diagonal_slab_G sl) (tr_tensor_diagonal_slab_terminal sl) /\
    (!v. v IN tr_tensor_diagonal_slab_V sl ==> tr_tensor_diagonal_local_rule (tr_tensor_diagonal_slab_rule sl v))`;;

let tr_tensor_diagonal_slab_small = new_definition
 `tr_tensor_diagonal_slab_small (sl:(A,S)tr_tensor_diagonal_slab) n w <=>
    CARD (tr_tensor_diagonal_slab_V sl) <= n /\
    (!v. v IN tr_tensor_diagonal_slab_V sl ==> tr_tensor_diagonal_local_rule_small (tr_tensor_diagonal_slab_rule sl v) w)`;;

let TR_TENSOR_DIAGONAL_SLAB_SMALL_MONO = prove
 (`!(sl:(A,S)tr_tensor_diagonal_slab) n w n' w'.
     tr_tensor_diagonal_slab_small sl n w /\ n <= n' /\ w <= w' ==> tr_tensor_diagonal_slab_small sl n' w'`,
  REWRITE_TAC[tr_tensor_diagonal_slab_small] THEN
  MESON_TAC[LE_TRANS; TR_TENSOR_DIAGONAL_LOCAL_RULE_SMALL_MONO]);;

let tr_tensor_diagonal_slab_value = new_definition
 `tr_tensor_diagonal_slab_value (sl:(A,S)tr_tensor_diagonal_slab) (x:num->bool) =
    isum (tr_tensor_diagonal_local_rule_states (tr_tensor_diagonal_slab_V sl) (tr_tensor_diagonal_slab_rule sl))
      (\u. if tr_tensor_diagonal_map_match (tr_tensor_diagonal_slab_V sl) (tr_tensor_diagonal_slab_G sl)
                (tr_tensor_diagonal_local_rule_messages (tr_tensor_diagonal_slab_rule sl) u) /\
              (!v i. v IN tr_tensor_diagonal_slab_V sl /\ tr_tensor_diagonal_slab_terminal sl v = SOME i
                     ==> (tr_tensor_diagonal_slab_bit sl v (u v) <=> x i))
           then iproduct (tr_tensor_diagonal_slab_V sl) (\v. tr_tensor_diagonal_local_rule_wt (tr_tensor_diagonal_slab_rule sl v) (u v))
           else &0)`;;

let TR_TENSOR_DIAGONAL_GRSPEC_MATCH_CONG = prove
 (`!(V:A->bool) G (s:A#num->K#K) s'.
     tr_tensor_diagonal_map V G /\ (!d. d IN tr_tensor_diagonal_dart V ==> s d = s' d)
     ==> (tr_tensor_diagonal_map_match V G s <=> tr_tensor_diagonal_map_match V G s')`,
  REWRITE_TAC[tr_tensor_diagonal_map_match; tr_tensor_diagonal_map] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_GRSPEC_MATCH_CONG_G = prove
 (`!(V:A->bool) G H (s:A#num->K#K).
     (!d. d IN tr_tensor_diagonal_dart V ==> G d = H d)
     ==> (tr_tensor_diagonal_map_match V G s <=> tr_tensor_diagonal_map_match V H s)`,
  REWRITE_TAC[tr_tensor_diagonal_map_match] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_GRSPEC_RENAME_RENAME = prove
 (`!(V:A->bool) (W:B->bool) G e e'.
     tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_equiv V W e e'
     ==> !d. d IN tr_tensor_diagonal_dart V
             ==> tr_tensor_diagonal_map_rename (tr_tensor_diagonal_map_rename G e e') e' e d = G d`,
  ASM_SIMP_TAC[tr_tensor_diagonal_equiv; FORALL_PAIR_THM; TR_TENSOR_DIAGONAL_MAP_IN_DART;
    tr_tensor_diagonal_map_rename; tr_tensor_diagonal_on_dart; TR_TENSOR_DIAGONAL_MAP_FLIP_IN]);;

let TR_TENSOR_DIAGONAL_GRSPEC_PANEL_RENAME = prove
 (`!b (V:A->bool) (W:B->bool) G e e' (t:A->num option).
     tr_tensor_diagonal_equiv V W e e' /\ tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_map_panel b V G t
     ==> tr_tensor_diagonal_map_panel b W (tr_tensor_diagonal_map_rename G e e') (t o e')`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GKNIT_PANEL_BACK; tr_tensor_diagonal_equiv;
    TR_TENSOR_DIAGONAL_MAP_RENAME; TR_TENSOR_DIAGONAL_GRSPEC_PANEL_CONG;
    TR_TENSOR_DIAGONAL_GRSPEC_RENAME_RENAME; o_THM]);;

let TR_TENSOR_DIAGONAL_GRSPEC_MATCH_RENAME_IFF = prove
 (`!(V:A->bool) (W:B->bool) G e e' (s:A#num->K#K).
     tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_equiv V W e e'
     ==> (tr_tensor_diagonal_map_match W (tr_tensor_diagonal_map_rename G e e') (s o tr_tensor_diagonal_on_dart e') <=>
          tr_tensor_diagonal_map_match V G s)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`W:B->bool`; `V:A->bool`; `tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->B) e'`;
                   `e':B->A`; `e:A->B`; `(s:A#num->K#K) o tr_tensor_diagonal_on_dart (e':B->A)`]
      TR_TENSOR_DIAGONAL_MAP_MATCH_RENAME) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_RENAME; tr_tensor_diagonal_equiv]; ALL_TAC] THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRSPEC_RENAME_RENAME) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[REWRITE_RULE[ETA_AX] (MATCH_MP TR_TENSOR_DIAGONAL_GRSPEC_MATCH_CONG_G th)]) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRSPEC_MATCH_CONG; tr_tensor_diagonal_equiv;
      TR_TENSOR_DIAGONAL_MAP_IN_DART; o_THM; tr_tensor_diagonal_on_dart];
    DISCH_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_MATCH_RENAME]]);;

let TR_TENSOR_DIAGONAL_GRSPEC_IPRODUCT_REINDEX = prove
 (`!(V:A->bool) (W:B->bool) e e' (g:B->int).
     tr_tensor_diagonal_equiv V W e e' ==> iproduct W g = iproduct V (\v. g (e v))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_equiv] THEN STRIP_TAC THEN
  SUBGOAL_THEN `W = IMAGE (e:A->B) V` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `iproduct V ((g:B->int) o (e:A->B))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC IPRODUCT_IMAGE THEN ASM_MESON_TAC[]; REWRITE_TAC[o_DEF]]);;

let TR_TENSOR_DIAGONAL_SLAB_TRANSPORT = prove
 (`!b (sl:(A,S)tr_tensor_diagonal_slab).
     tr_tensor_diagonal_slab b sl
     ==> ?sl':(num,num)tr_tensor_diagonal_slab.
           tr_tensor_diagonal_slab b sl' /\
           (!n w. tr_tensor_diagonal_slab_small sl n w ==> tr_tensor_diagonal_slab_small sl' n w) /\
           (!x. tr_tensor_diagonal_slab_value sl' x = tr_tensor_diagonal_slab_value sl x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_slab; tr_tensor_diagonal_slab_small; tr_tensor_diagonal_slab_value;
              tr_tensor_diagonal_local_rule_states] THEN
  MAP_EVERY ABBREV_TAC
   [`V = tr_tensor_diagonal_slab_V (sl:(A,S)tr_tensor_diagonal_slab)`;
    `G = tr_tensor_diagonal_slab_G (sl:(A,S)tr_tensor_diagonal_slab)`;
    `tm = tr_tensor_diagonal_slab_terminal (sl:(A,S)tr_tensor_diagonal_slab)`;
    `rl = tr_tensor_diagonal_slab_rule (sl:(A,S)tr_tensor_diagonal_slab)`;
    `bt = tr_tensor_diagonal_slab_bit (sl:(A,S)tr_tensor_diagonal_slab)`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`V:A->bool`; `{i:num | i < CARD(V:A->bool)}`] CARD_EQ_BIJECTIONS) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; GSYM tr_tensor_diagonal_equiv] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->num` (X_CHOOSE_THEN `e':num->A` (LABEL_TAC "eq"))) THEN
  USE_THEN "eq" (STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_equiv]) THEN
  ABBREV_TAC `ST = UNIONS (IMAGE (\v. tr_tensor_diagonal_local_rule_state ((rl:A->(S)tr_tensor_diagonal_local_rule) v)) V)` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_local_rule]) THEN
  SUBGOAL_THEN `FINITE (ST:S->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "ST" THEN ASM_SIMP_TAC[FINITE_UNIONS; FORALL_IN_IMAGE; FINITE_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v s. v IN V /\ s IN tr_tensor_diagonal_local_rule_state ((rl:A->(S)tr_tensor_diagonal_local_rule) v) ==> s IN ST`
  ASSUME_TAC THENL
   [EXPAND_TAC "ST" THEN REWRITE_TAC[IN_UNIONS; IN_IMAGE] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ST:S->bool`; `{i:num | i < CARD(ST:S->bool)}`] CARD_EQ_BIJECTIONS) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:S->num` (X_CHOOSE_THEN `sg':num->S` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `tr_tensor_diagonal_mk_slab {i:num | i < CARD(V:A->bool)}
     (tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->num) e') ((tm:A->num option) o e')
     (\w. tr_tensor_diagonal_mk_local_rule
            (IMAGE (sg:S->num) (tr_tensor_diagonal_local_rule_state ((rl:A->(S)tr_tensor_diagonal_local_rule) (e' w))))
            (\s p. tr_tensor_diagonal_local_rule_msg (rl (e' w)) (sg' s) p)
            (\s. tr_tensor_diagonal_local_rule_wt (rl (e' w)) (sg' s)))
     (\w s. (bt:A->S->bool) (e' w) (sg' s))` THEN
  REWRITE_TAC[tr_tensor_diagonal_slab_V; tr_tensor_diagonal_slab_G; tr_tensor_diagonal_slab_terminal;
              tr_tensor_diagonal_slab_rule; tr_tensor_diagonal_slab_bit; tr_tensor_diagonal_local_rule_state;
              tr_tensor_diagonal_local_rule_wt] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT] THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRSPEC_PANEL_RENAME;
      tr_tensor_diagonal_map_panel; tr_tensor_diagonal_local_rule;
      tr_tensor_diagonal_local_rule_state; FINITE_IMAGE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[CARD_NUMSEG_LT] THEN
    X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(e':num->A) v IN V` ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(e':num->A) v IN V`) o check (fun th ->
      can (find_term (fun t -> try fst(dest_const t) = "tr_tensor_diagonal_local_rule_small" with _ -> false)) (concl th))) THEN
    REWRITE_TAC[tr_tensor_diagonal_local_rule_small; tr_tensor_diagonal_local_rule_state;
                tr_tensor_diagonal_local_rule_msg; tr_tensor_diagonal_local_rule_wt; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[FINITE_IMAGE; CARD_IMAGE_LE];
    ALL_TAC] THEN
  X_GEN_TAC `x:num->bool` THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC ISUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC `\u:A->S. RESTRICTION {i:num | i < CARD(V:A->bool)} (\w. (sg:S->num) (u ((e':num->A) w)))` THEN
  EXISTS_TAC `\u:num->num. RESTRICTION (V:A->bool) (\v. (sg':num->S) (u ((e:A->num) v)))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; IN_IMAGE; TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL; RESTRICTION;
     FUN_EQ_THM];
    ALL_TAC] THEN
  X_GEN_TAC `u:A->S` THEN REWRITE_TAC[IN_CARTESIAN_PRODUCT; TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!v. v IN V ==> (sg':num->S) ((sg:S->num) ((u:A->S) v)) = u v` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN {i:num | i < CARD(V:A->bool)}
                    ==> (sg':num->S) (RESTRICTION {i:num | i < CARD(V:A->bool)} (\w. (sg:S->num) ((u:A->S) ((e':num->A) w))) w) =
                        u (e' w)` ASSUME_TAC THENL
   [X_GEN_TAC `w:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[RESTRICTION];
    ASM_SMT_TAC[RESTRICTION; FUN_IN_IMAGE];
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `v:A` THEN ASM_CASES_TAC `(v:A) IN V` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC(MESON[] `(p <=> p') /\ (a:int) = a' ==> (if p then a else &0) = (if p' then a' else &0)`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(TAUT `(a <=> a') /\ (b <=> b') ==> (a /\ b <=> a' /\ b')`) THEN CONJ_TAC THENL
       [TRANS_TAC EQ_TRANS
         `tr_tensor_diagonal_map_match {i:num | i < CARD(V:A->bool)}
            (tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->num) e')
            (tr_tensor_diagonal_local_rule_messages (rl:A->(S)tr_tensor_diagonal_local_rule) (u:A->S) o
             tr_tensor_diagonal_on_dart e')` THEN
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRSPEC_MATCH_CONG; TR_TENSOR_DIAGONAL_MAP_RENAME;
          tr_tensor_diagonal_map_panel; TR_TENSOR_DIAGONAL_MAP_IN_DART;
          tr_tensor_diagonal_local_rule_messages; o_THM; tr_tensor_diagonal_on_dart;
          tr_tensor_diagonal_local_rule_msg; TR_TENSOR_DIAGONAL_GRSPEC_MATCH_RENAME_IFF];
        ASM_SMT_TAC[o_THM]];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRSPEC_IPRODUCT_REINDEX; IPRODUCT_EQ]]]);;

let tr_tensor_diagonal_grammar_tiny = new_definition
 `tr_tensor_diagonal_grammar_tiny (Dx:D->bool) (U:(R,K,D)tr_tensor_diagonal_kit) width height <=>
    CARD (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U)) <= 2 EXP width /\
    FINITE (tr_tensor_diagonal_knit_K (tr_tensor_diagonal_kit_knit U)) /\
    CARD (tr_tensor_diagonal_knit_K (tr_tensor_diagonal_kit_knit U)) <= 2 EXP width /\
    (!r d. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U) /\ d IN Dx
           ==> abs (tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_kit_knit U) r d) <= &2 pow height)`;;

let tr_tensor_diagonal_grammar_compression = new_definition
 `tr_tensor_diagonal_grammar_compression s z t (Ax:num->bool) (b:num->num)
    (Sl:num->(num,num)tr_tensor_diagonal_slab) (C:(num)tr_tensor_diagonal_cost_gate)
    (kit:num->(num,num,num)tr_tensor_diagonal_kit) <=>
    tr_tensor_diagonal_cost_gate C /\ FINITE (tr_tensor_diagonal_cost_gate_D C) /\
    CARD (tr_tensor_diagonal_cost_gate_D C) <= tr_tensor_diagonal_scale_B s 1 /\
    (!d. d IN tr_tensor_diagonal_cost_gate_D C ==> abs (tr_tensor_diagonal_cost_gate_slope C d) <= &1) /\
    (!d. d IN tr_tensor_diagonal_cost_gate_D C
         ==> abs (tr_tensor_diagonal_cost_gate_limit C d) <= &(tr_tensor_diagonal_scale_D s)) /\
    (!a. a IN Ax ==> tr_tensor_diagonal_kit (b a) (kit a)) /\
    (!a. a IN Ax ==> tr_tensor_diagonal_grammar_tiny (tr_tensor_diagonal_cost_gate_D C) (kit a)
                       (tr_tensor_diagonal_scale_B s (t + 100)) (tr_tensor_diagonal_scale_B s 1)) /\
    (!(Ix:num->bool) (a:num->num) (x:num->num->bool) j.
       FINITE Ix /\ (!i. i IN Ix ==> a i IN Ax) /\
       nsum Ix (\i. b (a i)) <= tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_B s z /\ j <= &0
       ==> tr_tensor_diagonal_near (tr_tensor_diagonal_err (tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_B s z * tr_tensor_diagonal_scale_B s 1))
             (&2 zpow j *
              real_of_int (iproduct Ix (\i. tr_tensor_diagonal_slab_value (Sl (a i)) (x i))))
             (tr_tensor_diagonal_bundle_value Ix (\i. kit (a i)) C x j)) /\
    (!(Ix:num->bool) (a:num->num) (x:num->num->bool) j c.
       FINITE Ix /\ (!i. i IN Ix ==> a i IN Ax) /\
       nsum Ix (\i. b (a i)) <= tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_B s z /\ j <= &0 /\
       c IN cartesian_product Ix (\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_kit_knit (kit (a i))) (x i)) /\
       tr_tensor_diagonal_cost_gate_accept C j (tr_tensor_diagonal_bundle_cost Ix (\i. kit (a i)) c)
       ==> nsum Ix (\i. tr_tensor_diagonal_mcard (c i)) <=
             tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_B s z * tr_tensor_diagonal_scale_B s 1 /\
           --(&(tr_tensor_diagonal_scale_D s)) <=
             tr_tensor_diagonal_cost_gate_exponent C j (tr_tensor_diagonal_bundle_cost Ix (\i. kit (a i)) c) /\
           tr_tensor_diagonal_cost_gate_exponent C j (tr_tensor_diagonal_bundle_cost Ix (\i. kit (a i)) c) <= &0)`;;

let tr_tensor_diagonal_has_compression = new_definition
 `tr_tensor_diagonal_has_compression <=>
    !p z t. 100 <= t
            ==> ?T0. !s. tr_tensor_diagonal_scale s /\ T0 <= tr_tensor_diagonal_scale_T s
                ==> !(Ax:num->bool) (b:num->num)
                     (Sl:num->(num,num)tr_tensor_diagonal_slab).
                      (!a. a IN Ax ==> tr_tensor_diagonal_slab (b a) (Sl a) /\ 0 < b a /\
                                       tr_tensor_diagonal_slab_small (Sl a) (tr_tensor_diagonal_scale_B s p)
                                                     (tr_tensor_diagonal_scale_B s t))
                      ==> ?C kit. tr_tensor_diagonal_grammar_compression s z t Ax b Sl C kit`;;
