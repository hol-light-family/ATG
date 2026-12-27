(* ========================================================================= *)
(* The partial bonus by copying (sections 10 and 12.2 of the abc paper). A   *)
(* price lower bound for a partial direct sum if the width geometry has      *)
(* exactly a cap step: copy the block label to the new site                  *)
(* (ABC_COST_COPY_FILTER_BOUND of ABC/abc_cost_switch.ml) to obtain a full   *)
(* direct sum.                                                               *)
(*                                                                           *)
(*   ABC_COST_BONUS_INSERT    abc_cost_bonus (:A) (c INSERT s) s from a cap  *)
(*                            step at c                                      *)
(*   ABC_COST_SCENE_BONUS     abc_cost_bonus (:A) for the sites of a scene   *)
(*                            and its sites a, m, t                          *)
(*                                                                           *)
(* Encoding (ABC/abc_cost_bonus.ml, ABC/abc_cost_scene.ml).                  *)
(* - abc_cost_bonus (:A) has the phantom coefficient type: both theorems     *)
(*   hold for every type A.                                                  *)
(* - In ABC_COST_BONUS_INSERT s is a FINITE set; the cap step is the         *)
(*   hypothesis on tr_tensor_flat_width (c INSERT s), with a IN s, b IN s.   *)
(* - ABC_COST_COPY_DETECTOR_LEMMA gives a label function at a site of the    *)
(*   block from rh_is_block.                                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_geometry.ml";;
needs "ABC/abc_cost_bonus.ml";;
needs "ABC/abc_cost_switch.ml";;
needs "Tensor/rh_price_sum.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_COST_COPY_DETECTOR_LEMMA = prove
 (`!(k:A ring) (s:real^2->bool) (L:(real^2)layout) (J:num->bool)
    (t:num->idx->A) a.
        ~(J = {}) /\ rh_is_block k s L J t /\ a IN s
        ==> ?f. tr_tensor_layout_at L a f /\ (!x. f x IN J) /\
                (!i x. i IN J /\ x IN tr_tensor_layout_fmt L /\
                       ~(t i x = ring_0 k) ==> f x = i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. (\i. i IN J /\
             ((?i' y. i' IN J /\ tr_tensor_layout_rel (L:(real^2)layout) a x y /\
                      ~((t:num->idx->A) i' y = ring_0 k))
              ==> ?y. tr_tensor_layout_rel L a x y /\ ~(t i y = ring_0 k)))
        (@i. i IN J /\
             ((?i' y. i' IN J /\ tr_tensor_layout_rel L a x y /\
                      ~(t i' y = ring_0 k))
              ==> ?y. tr_tensor_layout_rel L a x y /\ ~(t i y = ring_0 k)))`
  MP_TAC THENL [ASM_SMT_TAC[]; REWRITE_TAC[] THEN DISCH_TAC] THEN
  EXISTS_TAC
   `\x. @i. i IN J /\
            ((?i' y. i' IN J /\ tr_tensor_layout_rel (L:(real^2)layout) a x y /\
                     ~((t:num->idx->A) i' y = ring_0 k))
             ==> ?y. tr_tensor_layout_rel L a x y /\ ~(t i y = ring_0 k))` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_layout_at] THEN
    MAP_EVERY X_GEN_TAC [`x:idx`; `x':idx`] THEN DISCH_TAC THEN
    AP_TERM_TAC THEN ABS_TAC THEN
    ASM_MESON_TAC[TR_TENSOR_LAYOUT_SYMM; TR_TENSOR_LAYOUT_TRANS];
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_REFL; rh_is_block]]);;

let ABC_COST_COPY_FMT_LEMMA = prove
 (`!(L:(real^2)layout) (c:real^2) X.
        FINITE X
        ==> tr_tensor_layout_fmt
              (tr_tensor_layout_prod L (tr_tensor_layout_atom c X)) =
            ixprod (tr_tensor_layout_fmt L) X`,
  SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM]);;

let ABC_COST_COPY_FINAL_LEMMA = prove
 (`!(x:real option) y y0 z w w' d g.
        rh_bot_le (SOME(z + w' * g)) y /\
        rh_bot_le y (rh_bot_add y0 (SOME(d * g))) /\
        rh_bot_le y0 x /\ w' = w + d
        ==> rh_bot_le (SOME(z + w * g)) x`,
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_LE; rh_bot_add] THEN
  ASM_SMT_TAC[]);;

let ABC_COST_BONUS_INSERT = prove
 (`!(s:real^2->bool) (a:real^2) (b:real^2) (c:real^2).
        FINITE s /\ a IN s /\ b IN s /\
        tr_tensor_flat_width (c INSERT s) =
        tr_tensor_flat_width s + (dist(a,c) + dist(b,c) - dist(a,b)) / &2
        ==> abc_cost_bonus (:A) (c INSERT s) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[abc_cost_bonus] THEN
  MAP_EVERY X_GEN_TAC [`k:A ring`; `v:A->real`; `P:plane_price`;
    `J:num->bool`; `L:(real^2)layout`; `t:num->idx->A`; `z:real`] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_COST_COPY_DETECTOR_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `fa:idx->num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:real^2->bool`; `L:(real^2)layout`;
                 `J:num->bool`; `t:num->idx->A`; `b:real^2`]
    ABC_COST_COPY_DETECTOR_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `fb:idx->num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `rh_flex_price (k:A ring) v (P:plane_price) /\ field k` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_plane_price; RH_PRICE_FLEX_PRICE; RH_FLEX_PRICE_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (IMAGE Ixn J)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`;
    `tr_tensor_layout_prod (L:(real^2)layout)
       (tr_tensor_layout_atom (c:real^2) (IMAGE Ixn (J:num->bool)))`;
    `a:real^2`; `b:real^2`; `c:real^2`; `J:num->bool`;
    `\w:idx. ring_sum (k:A ring) (J:num->bool) (\i. (t:num->idx->A) i (ixfst w))`;
    `\w:idx. ring_sum (k:A ring) (J:num->bool)
       (\i. tr_tensor_tmul k ((t:num->idx->A) i)
              (\q. if q = Ixn i then ring_1 k else ring_0 k) w)`;
    `\w:idx. (fa:idx->num) (ixfst w)`; `\w:idx. (fb:idx->num) (ixfst w)`;
    `\w:idx. @i:num. ixsnd w = Ixn i`]
   ABC_COST_COPY_FILTER_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [(ASM_SIMP_TAC[ABC_COST_COPY_FMT_LEMMA; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; IMP_CONJ;
         RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE; ABC_COST_SWITCH_DECODE_LEMMA]);
      (REWRITE_TAC[RING_SUM]);
      (MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PULL THEN EXISTS_TAC `L:(real^2)layout` THEN
   ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_FST]);
      (MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PULL THEN EXISTS_TAC `L:(real^2)layout` THEN
   ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_FST]);
      (MP_TAC(ISPECL
    [`tr_tensor_layout_prod (L:(real^2)layout)
        (tr_tensor_layout_atom (c:real^2) (IMAGE Ixn (J:num->bool)))`;
     `tr_tensor_layout_atom (c:real^2) (IMAGE Ixn (J:num->bool))`; `c:real^2`;
     `\q:idx. @i:num. q = Ixn i`; `ixsnd`] TR_TENSOR_LAYOUT_AT_PULL) THEN
   REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
   ASM_SIMP_TAC[TR_TENSOR_LAYOUT_AT_ATOM; TR_TENSOR_LAYOUT_LOCAL_SND]);
      (ASM_SIMP_TAC[ABC_COST_COPY_FMT_LEMMA; IMP_CONJ; RIGHT_FORALL_IMP_THM;
         TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
   X_GEN_TAC `x1:idx` THEN DISCH_TAC THEN X_GEN_TAC `x2:idx` THEN
   REPEAT DISCH_TAC THEN
   MP_TAC(ISPECL [`k:A ring`; `\i. (t:num->idx->A) i x1`; `J:num->bool`]
     RING_SUM_EQ_0) THEN
   ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
   DISCH_THEN(X_CHOOSE_THEN `i0:num` STRIP_ASSUME_TAC) THEN
   TRANS_TAC EQ_TRANS `i0:num` THEN CONJ_TAC THENL
    [ALL_TAC; CONV_TAC SYM_CONV] THEN
   FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);
      (ASM_SIMP_TAC[ABC_COST_COPY_FMT_LEMMA; TR_BASIC_FORALL_IN_IXPROD; IMP_CONJ;
         RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
   X_GEN_TAC `x1:idx` THEN DISCH_TAC THEN X_GEN_TAC `j0:num` THEN DISCH_TAC THEN
   REWRITE_TAC[tr_tensor_tmul; TR_BASIC_IXPAIR; TR_BASIC_IDX_INJ] THEN
   SUBGOAL_THEN
    `ring_sum (k:A ring) J
       (\i. ring_mul k ((t:num->idx->A) i x1)
              (if j0 = i then ring_1 k else ring_0 k)) = t j0 x1`
   SUBST1_TAC THENL
    [TRANS_TAC EQ_TRANS
      `ring_sum (k:A ring) J
         (\i. if i = j0 then (t:num->idx->A) j0 x1 else ring_0 k)` THEN
     CONJ_TAC THENL
      [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RID; RING_MUL_RZERO];
       ASM_SIMP_TAC[RING_SUM_DELTA]];
     ALL_TAC] THEN
   COND_CASES_TAC THENL
    [W(fun (asl,w) ->
       let f = rand(rand w) and vv = rand(rator(rand w)) in
       MP_TAC(ISPECL [`k:A ring`; f; `{j0:num}`; vv] RING_SUM_SUPERSET)) THEN
     ASM_SMT_TAC[IN_SING; RING_SUM_SING];
     ASM_SMT_TAC[]])];
    (DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`; `L:(real^2)layout`;
                 `tr_tensor_layout_prod (L:(real^2)layout)
                    (tr_tensor_layout_atom (c:real^2) (IMAGE Ixn (J:num->bool)))`;
                 `\x:idx. ring_sum (k:A ring) (J:num->bool) (\i. (t:num->idx->A) i x)`;
                 `ixfst`] RH_FLEX_PRICE_VAL_PULL_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_SUM; TR_TENSOR_LAYOUT_LOCAL_FST]; REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_tensor_flat_width`; `v:A->real`;
                 `P:plane_price`; `J:num->bool`; `(c:real^2) INSERT s`;
                 `tr_tensor_layout_prod (L:(real^2)layout)
                    (tr_tensor_layout_atom (c:real^2) (IMAGE Ixn (J:num->bool)))`;
                 `\i:num. tr_tensor_tmul (k:A ring) ((t:num->idx->A) i)
                     (\q. if q = Ixn i then ring_1 k else ring_0 k)`]
    RH_PRICE_DIRECT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM rh_plane_price; FINITE_INSERT; NOT_INSERT_EMPTY] THEN
    REPEAT CONJ_TAC THENL
     [(TRANS_TAC SUBSET_TRANS `tr_tensor_layout_supp (L:(real^2)layout) UNION tr_tensor_layout_supp
         (tr_tensor_layout_atom (c:real^2) (IMAGE Ixn (J:num->bool)))` THEN
   ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_SUPP_PROD; UNION_SUBSET] THEN MATCH_MP_TAC SUBSET_TRANS THEN
   EXISTS_TAC `{c:real^2}` THEN ASM_SIMP_TAC[TR_TENSOR_LAYOUT_SUPP_ATOM] THEN
   SET_TAC[]);
      (ASM_SIMP_TAC[ABC_COST_COPY_FMT_LEMMA; IMP_CONJ; RIGHT_FORALL_IMP_THM;
         TR_BASIC_FORALL_IN_IXPROD; tr_tensor_tmul; TR_BASIC_IXPAIR] THEN REPEAT STRIP_TAC THEN
   MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[] THEN
   COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]);
      (REWRITE_TAC[rh_is_block; IN_INSERT] THEN
   REPEAT GEN_TAC THEN
   ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM; tr_tensor_tmul] THEN
   STRIP_TAC THEN
   (SUBGOAL_THEN
     `ixfst x IN tr_tensor_layout_fmt (L:(real^2)layout) /\
      ixfst y IN tr_tensor_layout_fmt L /\
      ixsnd x = Ixn i /\ ixsnd y = Ixn j /\
      ~((t:num->idx->A) i (ixfst x) = ring_0 k) /\
      ~(t j (ixfst y) = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND; RING_MUL_RZERO; RING_MUL_RID];
      ALL_TAC]) THENL
    [UNDISCH_TAC `a':real^2 = c ==> ixsnd x = ixsnd y` THEN
     ASM_REWRITE_TAC[TR_BASIC_IDX_INJ];
     ASM_SMT_TAC[rh_is_block]])];
    REWRITE_TAC[] THEN DISCH_TAC] THEN
  MATCH_MP_TAC ABC_COST_COPY_FINAL_LEMMA THEN
   MAP_EVERY EXISTS_TAC
    [`(P:plane_price)
        (tr_tensor_layout_prod (L:(real^2)layout)
           (tr_tensor_layout_atom (c:real^2) (IMAGE Ixn (J:num->bool))))
        (\w. ring_sum (k:A ring) J
              (\i. tr_tensor_tmul k ((t:num->idx->A) i)
                     (\q. if q = Ixn i then ring_1 k else ring_0 k) w))`;
     `(P:plane_price)
        (tr_tensor_layout_prod (L:(real^2)layout)
           (tr_tensor_layout_atom (c:real^2) (IMAGE Ixn (J:num->bool))))
        (\w. ring_sum (k:A ring) J (\i. (t:num->idx->A) i (ixfst w)))`;
     `tr_tensor_flat_width (c INSERT s)`;
     `(dist(a:real^2,c) + dist(b:real^2,c) - dist(a,b)) / &2`] THEN
   REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
     is_eq(concl th) &&
     can (find_term (fun t -> try fst(dest_const t) = "rh_soft" with _ -> false)) (concl th))) THEN
   MP_TAC(ISPECL [`J:num->bool`; `tr_tensor_flat_width (c INSERT s)`;
                  `SOME(z:real)`] RH_SOFT_CONST) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[rh_bot_add]] THEN
   DISCH_THEN(SUBST1_TAC o SYM) THEN
   MATCH_MP_TAC RH_SOFT_MONO THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   CONJ_TAC THENL
    [ASM_SIMP_TAC[RH_PRICE_WIDTH_NONNEG; GSYM rh_plane_price; FINITE_INSERT; NOT_INSERT_EMPTY];
     X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[RH_FLEX_PRICE_VAL_TMUL;
       RH_FLEX_PRICE_VAL_DELTA; TR_TENSOR_LAYOUT_COND_01; TR_TENSOR_LAYOUT_REL_ATOM;
       FUN_IN_IMAGE] THEN
     FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
       is_forall(concl th) &&
       can (find_term (fun t -> try fst(dest_const t) = "rh_bot_le" with _ -> false)) (concl th))) THEN
     ASM_REWRITE_TAC[] THEN
     SPEC_TAC(`(P:plane_price) L ((t:num->idx->A) i)`, `pp:real option`) THEN
     REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_LE; rh_bot_add] THEN REAL_ARITH_TAC])]);;

let ABC_COST_SCENE_BONUS = prove
 (`!s:abc_cost_scene.
        abc_cost_bonus (:A) (abc_cost_scene_sites s)
          {abc_cost_scene_a s, abc_cost_scene_m s, abc_cost_scene_t s}`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `abc_cost_scene_sites s =
    abc_cost_scene_l s INSERT
      {abc_cost_scene_a s, abc_cost_scene_m s, abc_cost_scene_t s}`
  SUBST1_TAC THENL
   [REWRITE_TAC[abc_cost_scene_sites] THEN SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC ABC_COST_BONUS_INSERT THEN
  MAP_EVERY EXISTS_TAC [`abc_cost_scene_a s`; `abc_cost_scene_m s`] THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT] THEN
  MP_TAC(SPEC_ALL ABC_COST_SCENE_WIDTH_INCREMENT) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[abc_cost_scene_sites] THEN SET_TAC[]);;
