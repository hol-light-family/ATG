(* ========================================================================= *)
(* Restrictions by wiring. Explicit couplings are restrictions               *)
(* (RH_TENSOR_RATE_WIRING_COUPLES_RES); the explicit kernels of wiring       *)
(* (equating the labels incident to each vertex of a spanning edge set, and  *)
(* moving an index along a wire) couple (RH_TENSOR_RATE_RESTRICTION_TREE,    *)
(* _CONTRACT), hence the restriction content of wiring holds                 *)
(* (RH_TENSOR_RATE_WIRING).                                                  *)
(*                                                                           *)
(* Encoding (RH/rh_tensor_rate_wiring.ml): raw tensors x y with values in    *)
(* the carrier (tr_schanuel_tensor_price_raw k). The lemmas                  *)
(* RH_TENSOR_RATE_RESTRICTION_... are internal.                              *)
(* RH_TENSOR_RATE_WIRING is the theorem                                      *)
(* field k ==> rh_tensor_rate_wiring k (:S), for all types A, S.             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 11 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_tensor_rate_wiring.ml";;
needs "Tensor/tr_schanuel_tensor_price_labels.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_TENSOR_RATE_WIRING_COUPLES_RES = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) y kk.
        tr_schanuel_tensor_price_raw k x /\ tr_schanuel_tensor_price_raw k y /\
        rh_tensor_rate_wiring_couples k x y kk
        ==> tr_schanuel_tensor_price_obj_res k (tr_schanuel_tensor_price_raw_obj k x)
              (tr_schanuel_tensor_price_raw_obj k y)`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ; tr_tensor_layout_res;
    rh_tensor_rate_wiring_couples]);;

let RH_TENSOR_RATE_RESTRICTION_BOOL_MUL2 = prove
 (`!(k:A ring) c P Q.
        c IN ring_carrier k
        ==> ring_mul k (ring_mul k c (if P then ring_1 k else ring_0 k))
                       (if Q then ring_1 k else ring_0 k) =
            if P /\ Q then c else ring_0 k`,
  ASM_SMT_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_0]);;

let RH_TENSOR_RATE_RESTRICTION_CONTRACT = prove
 (`!(k:A ring) (L:(S)layout) (Y:idx->bool) (t:idx->A) (a:S) (b:S).
        field k /\ FINITE Y /\
        (!x y. x IN tr_tensor_layout_fmt L /\ y IN Y ==> t (ixpair x y) IN ring_carrier k)
        ==> rh_tensor_rate_wiring_couples k
              (tr_schanuel_tensor_price_raw_prod k
                 (tr_tensor_layout_prod L (tr_tensor_layout_atom a Y),t)
                 (tr_schanuel_tensor_price_raw_edge k a b Y))
              (tr_tensor_layout_prod L (tr_tensor_layout_atom b Y),t)
              (\p. if ixfst (ixfst (ixfst p)) = ixfst (ixsnd p) /\
                      ixsnd (ixfst (ixfst p)) = ixfst (ixsnd (ixfst p)) /\
                      ixsnd (ixsnd (ixfst p)) = ixsnd (ixsnd p)
                   then ring_1 k else ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_tensor_rate_wiring_couples; tr_schanuel_tensor_price_raw_prod;
              tr_schanuel_tensor_price_raw_edge] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `!p. (ixfst (ixfst (ixfst p)) = ixfst (ixsnd p) /\
           ixsnd (ixfst (ixfst p)) = ixfst (ixsnd (ixfst p)) /\
           ixsnd (ixsnd (ixfst p)) = ixsnd (ixsnd p)) <=>
          (\p. ixpair (ixfst (ixfst (ixfst p)))
                      (ixpair (ixsnd (ixfst (ixfst p))) (ixsnd (ixsnd (ixfst p))))) p =
          (\p. ixpair (ixfst (ixsnd p))
                      (ixpair (ixfst (ixsnd (ixfst p))) (ixsnd (ixsnd p)))) p`
     (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[TR_BASIC_IXPAIR]; ALL_TAC] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_EQ THEN
    EXISTS_TAC `tr_tensor_layout_prod (L:(S)layout) (tr_tensor_layout_wire a b Y)` THEN
    ASM_SMT_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD_PAIR; tr_tensor_layout_wire;
      TR_TENSOR_LAYOUT_REL_PROD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
               TR_TENSOR_LAYOUT_REL_WIRE] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
  MAP_EVERY X_GEN_TAC [`x':idx`; `y':idx`] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `ring_sum k (ixprod (ixprod (tr_tensor_layout_fmt (L:(S)layout)) Y) (ixprod Y
    Y)) (\i. if i = ixpair (ixpair x' y') (ixpair y' y') then (t:idx->A) (ixpair x' y') else ring_0
    k)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_DELTA; TR_BASIC_IXPAIR_IN_IXPROD]; ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR; TR_TENSOR_TMUL_APPLY; TR_TENSOR_WIRE_APPLY;
    RH_TENSOR_RATE_RESTRICTION_BOOL_MUL2] THEN
  ASM_SMT_TAC[]);;

let RH_TENSOR_RATE_RESTRICTION_PURE_ALL = prove
 (`!(k:A ring) (L:(S)layout) (P:idx->S->bool).
        (!s x y. tr_tensor_layout_rel L s x y /\ P x s ==> P y s)
        ==> tr_tensor_layout_pure k L (\x. if !s. P x s then ring_1 k else ring_0 k)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `D = {x | x IN tr_tensor_layout_fmt (L:(S)layout) /\ ~(!s. (P:idx->S->bool) x s)}` THEN
  SUBGOAL_THEN `FINITE (D:idx->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN SIMP_TAC[FINITE_RESTRICT; TR_TENSOR_LAYOUT_FINITE]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_layout_pure] THEN
  MAP_EVERY EXISTS_TAC
   [`IMAGE (\x. @s. ~(P:idx->S->bool) x s) D`; `ring_1 k:A`;
    `\(i:S) (x:idx). if (P:idx->S->bool) x i then ring_1 k else ring_0 k:A`] THEN
  ASM_SIMP_TAC[FINITE_IMAGE; RING_1] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    ASM_SMT_TAC[tr_tensor_layout_at; TR_TENSOR_LAYOUT_SYMM];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RING_PRODUCT_BOOLE; FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    ASM_CASES_TAC `!s. (P:idx->S->bool) x s` THEN ASM_REWRITE_TAC[] THENL
     [SIMP_TAC[RING_MUL_LID; RING_1]; ALL_TAC] THEN
    SUBGOAL_THEN `~(!y. y IN D ==> (P:idx->S->bool) x (@s. ~P y s))`
     (fun th -> REWRITE_TAC[th]) THENL
     [FIRST_ASSUM(MP_TAC o SELECT_RULE o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
      DISCH_TAC THEN DISCH_THEN(MP_TAC o SPEC `x:idx`) THEN EXPAND_TAC "D" THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      SIMP_TAC[RING_MUL_LID; RING_0]]]);;

let RH_TENSOR_RATE_RESTRICTION_TREE_IFF = prove
 (`!(Is:idx->bool) (f:idx->S) (J:idx->bool) (a:idx->S) (b:idx->S) X d r o' e.
        FINITE Is /\ FINITE J /\ rh_tensor_rate_spans Is f J a b /\
        d IN X /\ r IN X /\
        ((!i j. i IN Is /\ j IN Is ==> ixapp Is o' i = ixapp Is o' j)
         ==> !i. i IN Is ==> ixapp Is o' i = r) /\
        e IN ixpi J (\j. ixprod X X)
        ==> ((!j. j IN J ==> ixfst (ixapp J e j) = ixsnd (ixapp J e j)) /\
             (!s. rh_tensor_rate_wiring_vertex Is f J a b X d (ixpair e o') s) <=>
             (!i j. i IN Is /\ j IN Is ==> ixapp Is o' i = ixapp Is o' j) /\
             e = ixfun J (\j. ixpair
                   (if rh_tensor_rate_wiring_linked Is f J a b (a j) then r else d)
                   (if rh_tensor_rate_wiring_linked Is f J a b (b j) then r else d)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_tensor_rate_wiring_vertex; TR_BASIC_IXPAIR] THEN
  ABBREV_TAC
   `v = \s:S. if rh_tensor_rate_wiring_linked (Is:idx->bool) (f:idx->S) (J:idx->bool) a b s
              then r else d:idx` THEN
  SUBGOAL_THEN
   `!s:S. (if rh_tensor_rate_wiring_linked (Is:idx->bool) (f:idx->S) (J:idx->bool) a b s
           then r else d:idx) = v s`
   (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "v" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!s:S. v s IN (X:idx->bool)) /\
    (!s. ~rh_tensor_rate_wiring_linked (Is:idx->bool) (f:idx->S) (J:idx->bool) a b s
         ==> v s = d) /\
    (!s. rh_tensor_rate_wiring_linked (Is:idx->bool) (f:idx->S) (J:idx->bool) a b s
         ==> v s = r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. i IN Is
         ==> rh_tensor_rate_wiring_linked (Is:idx->bool) (f:idx->S) (J:idx->bool) a b (f i)) /\
    (!j. j IN J ==> (rh_tensor_rate_wiring_linked Is f J a b (a j) <=>
                     rh_tensor_rate_wiring_linked Is f J a b (b j)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_tensor_rate_wiring_linked];
    ALL_TAC] THEN
  EQ_TAC THENL
 [DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "E") (MP_TAC o REWRITE_RULE[SKOLEM_THM])) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:S->idx` (LABEL_TAC "V")) THEN
  SUBGOAL_THEN
   `(!j. j IN (J:idx->bool) ==> ixfst (ixapp J e j) = (u:S->idx) (a j)) /\
    (!j. j IN J ==> ixsnd (ixapp J e j) = (u:S->idx) (b j)) /\
    (!i. i IN (Is:idx->bool) ==> ixapp Is o' i = (u:S->idx) (f i))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i i'. i IN (Is:idx->bool) /\ i' IN Is ==> ixapp Is o' i = ixapp Is o' i'`
   (LABEL_TAC "R") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC `{s:S | (u:S->idx) s = u ((f:idx->S) i')}` o
      GEN_REWRITE_RULE I [rh_tensor_rate_spans]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN (Is:idx->bool) ==> ixapp Is o' i = r` (LABEL_TAC "Rr") THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!s:S. (u:S->idx) s = v s` (LABEL_TAC "uq") THENL
   [X_GEN_TAC `s:S` THEN
    ASM_CASES_TAC
     `rh_tensor_rate_wiring_linked (Is:idx->bool) (f:idx->S) (J:idx->bool) a b s` THENL
     [FIRST_ASSUM(MP_TAC o SPEC `{s:S | (u:S->idx) s = r}` o
        REWRITE_RULE[rh_tensor_rate_wiring_linked]) THEN
      ASM_SMT_TAC[];
      USE_THEN "V" (MP_TAC o CONJUNCT1 o CONJUNCT2 o SPEC `s:S`) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "R" ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:idx`,`:B`] TR_BASIC_IXPI_EXT) THEN
  MAP_EVERY EXISTS_TAC [`J:idx->bool`; `\j:idx. ixprod X X`; `\j:idx. ixprod X X`] THEN
  ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXPAIR_IN_IXPROD] THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`J:idx->bool`; `\j:idx. ixprod X X`; `e:idx`; `j:idx`]
    TR_BASIC_IXAPP_IN_IXPI) THEN
  ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND];
  ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXPAIR]]);;

let RH_TENSOR_RATE_RESTRICTION_BOOL_MUL = prove
 (`!(k:A ring) P Q.
        ring_mul k (if P then ring_1 k else ring_0 k) (if Q then ring_1 k else ring_0 k) =
        if P /\ Q then ring_1 k else ring_0 k`,
  ASM_SMT_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_1; RING_0]);;

let RH_TENSOR_RATE_RESTRICTION_COND_AND = prove
 (`!P Q (x:A) y. (if P then (if Q then x else y) else y) = (if Q /\ P then x else y)`,
  REPEAT GEN_TAC THEN MAP_EVERY ASM_CASES_TAC [`P:bool`; `Q:bool`] THEN ASM_REWRITE_TAC[]);;

let RH_TENSOR_RATE_RESTRICTION_TREE = prove
 (`!(k:A ring) (Is:idx->bool) (f:idx->S) (J:idx->bool) (a:idx->S) (b:idx->S) X d.
        field k /\ FINITE Is /\ FINITE J /\ FINITE X /\
        rh_tensor_rate_spans Is f J a b /\ d IN X
        ==> rh_tensor_rate_wiring_couples k
              (tr_schanuel_tensor_price_raw_pi k J
                 (\j. tr_schanuel_tensor_price_raw_edge k (a j) (b j) X))
              (tr_schanuel_tensor_price_raw_label k Is f X)
              (\p. if !s. rh_tensor_rate_wiring_vertex Is f J a b X d p s
                   then ring_1 k else ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_tensor_rate_wiring_couples; tr_schanuel_tensor_price_raw_pi;
              tr_schanuel_tensor_price_raw_edge; tr_schanuel_tensor_price_raw_label] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_TENSOR_RATE_RESTRICTION_PURE_ALL THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_LAYOUT_REL_SHARED;
      tr_tensor_layout_wire; TR_TENSOR_LAYOUT_REL_ATOM; rh_tensor_rate_wiring_vertex];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_SHARED; TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_LAYOUT_REL_WIRE] THEN
  X_GEN_TAC `o':idx` THEN DISCH_TAC THEN
  ABBREV_TAC `r = if (Is:idx->bool) = {} then d else ixapp Is o' (CHOICE Is)` THEN
  SUBGOAL_THEN `(r:idx) IN X` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST; CHOICE_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. (if p then r else d:idx) IN X` ASSUME_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_sum k (ixpi J (\i. ixprod X X)) (\e. if e = ixfun J (\j. ixpair (if
    rh_tensor_rate_wiring_linked (Is:idx->bool) (f:idx->S) (J:idx->bool) (a:idx->S) (b:idx->S) (a j)
    then r else d) (if rh_tensor_rate_wiring_linked Is f J a b (b j) then r else d)) then (if (!i j.
    i IN Is /\ j IN Is ==> ixapp Is o' i = ixapp Is o' j) then ring_1 k else ring_0 k:A) else ring_0
    k)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_DELTA; TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXPAIR_IN_IXPROD;
      TR_TENSOR_SHARED_APPLY; TR_TENSOR_LAYOUT_COND_01];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_TPI_APPLY; TR_TENSOR_WIRE_APPLY; TR_SCHANUEL_TENSOR_PRICE_RING_PRODUCT_BOOLE;
               RH_TENSOR_RATE_RESTRICTION_BOOL_MUL] THEN
  SUBGOAL_THEN
   `(!i j. i IN (Is:idx->bool) /\ j IN Is
           ==> ixapp Is o' i = ixapp Is o' j)
    ==> !i. i IN Is ==> ixapp Is o' i = r`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CHOICE_DEF];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_RESTRICTION_TREE_IFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RH_TENSOR_RATE_RESTRICTION_COND_AND]);;

let RH_TENSOR_RATE_RESTRICTION_MOVE = prove
 (`!(k:A ring) (L:(S)layout) (Y:idx->bool) (t:idx->A) (a:S) b.
        field k /\ FINITE Y /\
        (!x y. x IN tr_tensor_layout_fmt L /\ y IN Y ==> t (ixpair x y) IN ring_carrier k)
        ==> tr_schanuel_tensor_price_obj_res k
              (tr_schanuel_tensor_price_obj_mul k
                 (tr_schanuel_tensor_price_raw_obj k
                    (tr_tensor_layout_prod L (tr_tensor_layout_atom a Y),t))
                 (tr_schanuel_tensor_price_raw_obj k
                    (tr_schanuel_tensor_price_raw_edge k a b Y)))
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_tensor_layout_prod L (tr_tensor_layout_atom b Y),t))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_raw k
      (tr_tensor_layout_prod (L:(S)layout) (tr_tensor_layout_atom a Y),(t:idx->A)) /\
    tr_schanuel_tensor_price_raw k (tr_tensor_layout_prod L (tr_tensor_layout_atom b Y),t)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[tr_schanuel_tensor_price_raw; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
      TR_BASIC_FORALL_IN_IXPROD];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_RAW;
    RH_TENSOR_RATE_WIRING_COUPLES_RES; TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_RAW;
    RH_TENSOR_RATE_RESTRICTION_CONTRACT]);;

let RH_TENSOR_RATE_WIRING = prove
 (`!k:A ring. field k ==> rh_tensor_rate_wiring k (:S)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[rh_tensor_rate_wiring] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_PI_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_RAW]
      THEN
    MATCH_MP_TAC RH_TENSOR_RATE_WIRING_COUPLES_RES THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PI_RAW; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW] THEN
    MP_TAC(ISPECL [`k:A ring`; `Is:idx->bool`; `f:idx->S`; `J:idx->bool`; `a:idx->S`; `b:idx->S`;
                   `X:idx->bool`; `CHOICE (X:idx->bool)`] RH_TENSOR_RATE_RESTRICTION_TREE) THEN
    ASM_SMT_TAC[CHOICE_DEF];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_LABEL; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_DROP;
      FINITE_BOOL; IN_IMAGE];
    ASM_SMT_TAC[RH_TENSOR_RATE_RESTRICTION_MOVE; tr_schanuel_tensor_price_raw_edge;
      tr_tensor_layout_wire; TR_TENSOR_WIRE_APPLY; RING_0; RING_1];
    ASM_SMT_TAC[RH_TENSOR_RATE_RESTRICTION_MOVE]]);;
