(* ========================================================================= *)
(* Playing a test, the tensor-algebra part of activation (section 12.2 of    *)
(* the abc paper). With n + 1 positions, the marked tensor has the           *)
(* distinguished position at M and test tags at A and T (ends of a wire).    *)
(* The actual output tests the factor at the tagged position; its difference *)
(* from the ideal output splits into errors grouped by test position and     *)
(* hit/miss (ABC_COST_FOCUS_SUM_FLAW), each a restriction of a factor error  *)
(* times n copies of U (ABC_COST_FOCUS_RES_HIT) or times a shorter marked    *)
(* tensor (ABC_COST_FOCUS_RES_MISS); the actual test is a restriction of the *)
(* marked tensor times two wires (ABC_COST_FOCUS_RES_ACTUAL).                *)
(*                                                                           *)
(*   abc_cost_focus_output n X B           the format of the outputs         *)
(*   abc_cost_focus_scene L sm sa st n B   the layout                        *)
(*                                         abc_cost_focal L sm sa st (n + 1) *)
(*                                         with a wire on B from sa to st    *)
(*   abc_cost_focus_word U C kc ic         the factor at the position ic: C  *)
(*                                         if ic = kc, else U                *)
(*   abc_cost_focus_rest k n U C kc jc x   the product of the factors at the *)
(*                                         positions other than jc           *)
(*   abc_cost_focus_actual k n U C test    the actual output                 *)
(*   abc_cost_focus_term k n U C j hit bad the error term at the test        *)
(*                                         position j with the factor error  *)
(*                                         bad                               *)
(*   abc_cost_focus_flaw k n U C test p    the error at the test position    *)
(*                                         FST p, a hit or a miss by SND p   *)
(*   abc_cost_focus_pos c                  the number i of a position code   *)
(*                                         Ixn i                             *)
(*                                                                           *)
(* Encoding (as ABC/abc_cost_focus_defs.ml, ABC/abc_cost_focus_act.ml).      *)
(* - abc_cost_focus_output n X B is the format                               *)
(*   ixprod (abc_cost_focus_idx (n + 1) X) (ixprod B B), with the elements   *)
(*   ixpair (ixpair (ixpair kc x) (ixpair ac tc)) bb with position codes     *)
(*   kc, ac, tc (Ixn i, i < n + 1), the word x (ixfun code) and the packet   *)
(*   pair bb. The sites are sm, sa, st, of any type S.                       *)
(* - abc_cost_focus_word and abc_cost_focus_rest take position codes;        *)
(*   abc_cost_focus_rest is the ring product over the positions i < n + 1    *)
(*   with ~(Ixn i = jc). abc_cost_focus_term and abc_cost_focus_flaw take    *)
(*   the test position as a number j < n + 1 and the hit bit as a bool; the  *)
(*   argument p of abc_cost_focus_flaw is a pair, summed over                *)
(*   {j | j < n + 1} CROSS (:bool) ((j,T) is a hit, (j,F) a miss). In        *)
(*   abc_cost_focus_term the hit bit is compared by (kc = Ixn j <=> hit).    *)
(* - The test is test:(idx->A)->idx->A (the argument of the result is the    *)
(*   code ixpair x bb). The error of the test on C is                        *)
(*   \w. ring_sub k (test C w) (tr_tensor_tmul k C (tr_tensor_wire k) w).    *)
(* - The coefficients are in a ring k:A ring. The theorems hold on the       *)
(*   formats, with the typing of U, C, test U, test C, f, g (values in       *)
(*   ring_carrier k on the formats) and FINITE packet sets (layouts have     *)
(*   finite formats); ABC_COST_FOCUS_RES_MISS has ~(n = 0); the test         *)
(*   position is a number j < n + 1.                                         *)
(* - Internal lemmas: ABC_COST_FOCUS_PLAY_FORALL_IXNUMS_LEMMA,               *)
(*   _SPLIT_LEMMA, _RES_TERM_LEMMA, _RELABEL_LEMMA, _LOCAL_ALT_LEMMA,        *)
(*   _FMT_LEMMA, _POW_PROJ_LEMMA, _AT_ALT_LEMMA, _REPLACE_LEMMA,             *)
(*   _DELTA_LEMMA, _NESTED_RMUL_LEMMA; _SUCC_ABOVE_LEMMA and                 *)
(*   _PRODUCT_SKIP_LEMMA (the positions other than j) stand at the end of    *)
(*   ABC/abc_cost_marked_tensor.ml.                                          *)
(* Arithmetic priority: num.                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_focus_defs.ml";;
needs "Tensor/tr_tensor_layout_restrictions.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let abc_cost_focus_output = new_definition
 `abc_cost_focus_output (n:num) (X:idx->bool) (B:idx->bool) =
    ixprod (abc_cost_focus_idx (n + 1) X) (ixprod B B)`;;

let abc_cost_focus_scene = new_definition
 `abc_cost_focus_scene (L:(S)layout) (sm:S) (sa:S) (st:S) (n:num)
                       (B:idx->bool) =
    tr_tensor_layout_prod (abc_cost_focal L sm sa st (n + 1))
                          (tr_tensor_layout_wire sa st B)`;;

let abc_cost_focus_pos = new_definition
 `abc_cost_focus_pos (c:idx) = @i:num. c = Ixn i`;;

let ABC_COST_FOCUS_POS = prove
 (`!i. abc_cost_focus_pos (Ixn i) = i`,
  REWRITE_TAC[abc_cost_focus_pos; TR_BASIC_IDX_INJ] THEN MESON_TAC[]);;

let abc_cost_focus_word = new_definition
 `abc_cost_focus_word (U:idx->A) (C:idx->A) (kc:idx) (ic:idx) =
    if ic = kc then C else U`;;

let abc_cost_focus_rest = new_definition
 `abc_cost_focus_rest (k:A ring) (n:num) (U:idx->A) (C:idx->A) (kc:idx)
                      (jc:idx) (x:idx) =
    ring_product k {i | i < n + 1 /\ ~(Ixn i = jc)}
      (\i. abc_cost_focus_word U C kc (Ixn i) (ixapp {i | i < n + 1} x i))`;;

let abc_cost_focus_actual = new_definition
 `abc_cost_focus_actual (k:A ring) (n:num) (U:idx->A) (C:idx->A)
                        (test:(idx->A)->idx->A) =
    \y. if ixfst(ixsnd(ixfst y)) = ixsnd(ixsnd(ixfst y))
        then ring_mul k
               (test (abc_cost_focus_word U C (ixfst(ixfst(ixfst y)))
                        (ixfst(ixsnd(ixfst y))))
                     (ixpair (ixapp {i | i < n + 1} (ixsnd(ixfst(ixfst y)))
                                (abc_cost_focus_pos (ixfst(ixsnd(ixfst y)))))
                             (ixsnd y)))
               (abc_cost_focus_rest k n U C (ixfst(ixfst(ixfst y)))
                  (ixfst(ixsnd(ixfst y))) (ixsnd(ixfst(ixfst y))))
        else ring_0 k`;;

let abc_cost_focus_term = new_definition
 `abc_cost_focus_term (k:A ring) (n:num) (U:idx->A) (C:idx->A) (j:num)
                      (hit:bool) (bad:idx->A) =
    \y. if ixfst(ixsnd(ixfst y)) = Ixn j /\ ixsnd(ixsnd(ixfst y)) = Ixn j /\
           (ixfst(ixfst(ixfst y)) = Ixn j <=> hit)
        then ring_mul k
               (bad (ixpair (ixapp {i | i < n + 1} (ixsnd(ixfst(ixfst y))) j)
                            (ixsnd y)))
               (abc_cost_focus_rest k n U C (ixfst(ixfst(ixfst y))) (Ixn j)
                  (ixsnd(ixfst(ixfst y))))
        else ring_0 k`;;

let abc_cost_focus_flaw = new_definition
 `abc_cost_focus_flaw (k:A ring) (n:num) (U:idx->A) (C:idx->A)
                      (test:(idx->A)->idx->A) (p:num#bool) =
    abc_cost_focus_term k n U C (FST p) (SND p)
      (if SND p
       then \w. ring_sub k (test C w) (tr_tensor_tmul k C (tr_tensor_wire k) w)
       else test U)`;;

let ABC_COST_FOCUS_ACTUAL_APPLY = prove
 (`!(k:A ring) n U C test kc x ac tc bb.
        abc_cost_focus_actual k n U C test
          (ixpair (ixpair (ixpair kc x) (ixpair ac tc)) bb) =
        if ac = tc
        then ring_mul k
               (test (abc_cost_focus_word U C kc ac)
                     (ixpair (ixapp {i | i < n + 1} x (abc_cost_focus_pos ac))
                             bb))
               (abc_cost_focus_rest k n U C kc ac x)
        else ring_0 k`,
  REWRITE_TAC[abc_cost_focus_actual; TR_BASIC_IXPAIR]);;

let ABC_COST_FOCUS_TERM_APPLY = prove
 (`!(k:A ring) n U C j hit bad kc x ac tc bb.
        abc_cost_focus_term k n U C j hit bad
          (ixpair (ixpair (ixpair kc x) (ixpair ac tc)) bb) =
        if ac = Ixn j /\ tc = Ixn j /\ (kc = Ixn j <=> hit)
        then ring_mul k (bad (ixpair (ixapp {i | i < n + 1} x j) bb))
                        (abc_cost_focus_rest k n U C kc (Ixn j) x)
        else ring_0 k`,
  REWRITE_TAC[abc_cost_focus_term; TR_BASIC_IXPAIR]);;

let ABC_COST_FOCUS_PLAY_FORALL_IXNUMS_LEMMA = prove
 (`!m P. (!a. a IN ixnums m ==> P a) <=> (!i. i < m ==> P (Ixn i))`,
  REWRITE_TAC[TR_BASIC_IN_IXNUMS] THEN MESON_TAC[]);;

let ABC_COST_FOCUS_PLAY_SPLIT_LEMMA = prove
 (`!(k:A ring) n U C (X:idx->bool) kc j x.
        j < n + 1 /\ x IN ixpow X (n + 1) /\
        (!z. z IN X ==> U z IN ring_carrier k /\ C z IN ring_carrier k)
        ==> abc_cost_marked_tensor k (n + 1) U C (ixpair kc x) =
            ring_mul k (abc_cost_focus_word U C kc (Ixn j)
                          (ixapp {i | i < n + 1} x j))
                       (abc_cost_focus_rest k n U C kc (Ixn j) x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_cost_marked_tensor; abc_cost_focus_rest; TR_BASIC_IXPAIR] THEN
  SUBGOAL_THEN
   `{i | i < n + 1} = j INSERT {i | i < n + 1 /\ ~(Ixn i = Ixn j)}`
  (fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th]) THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM; TR_BASIC_IDX_INJ] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {i | i < n + 1 /\ ~(Ixn i = Ixn j)}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < n + 1}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES] THEN
  REWRITE_TAC[IN_ELIM_THM; abc_cost_focus_word] THEN
  ASM_SMT_TAC[ABC_COST_MARKED_TENSOR_IXAPP_LEMMA]);;

let ABC_COST_FOCUS_SUM_FLAW = prove
 (`!(k:A ring) n U C test (X:idx->bool) (B:idx->bool) y.
        (!x. x IN X ==> U x IN ring_carrier k /\ C x IN ring_carrier k) /\
        (!w. w IN ixprod X (ixprod B B)
             ==> test U w IN ring_carrier k /\ test C w IN ring_carrier k) /\
        y IN abc_cost_focus_output n X B
        ==> ring_sum k ({j | j < n + 1} CROSS (:bool))
              (\p. abc_cost_focus_flaw k n U C test p y) =
            ring_sub k (abc_cost_focus_actual k n U C test y)
              (tr_tensor_tmul k (abc_cost_focus k (n + 1) U C)
                 (tr_tensor_wire k) y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPEAT DISCH_TAC THEN POP_ASSUM MP_TAC THEN SPEC_TAC(`y:idx`,`y:idx`) THEN
  REWRITE_TAC[abc_cost_focus_output; abc_cost_focus_idx; IMP_CONJ; RIGHT_FORALL_IMP_THM;
    TR_BASIC_FORALL_IN_IXPROD; ABC_COST_FOCUS_PLAY_FORALL_IXNUMS_LEMMA] THEN
  MAP_EVERY (fun v -> X_GEN_TAC v THEN DISCH_TAC)
   [`kk:num`; `x:idx`; `ja:num`; `jt:num`; `b1:idx`; `b2:idx`] THEN
  REWRITE_TAC[abc_cost_focus_flaw; ABC_COST_FOCUS_TERM_APPLY;
              ABC_COST_FOCUS_ACTUAL_APPLY; tr_tensor_tmul; tr_tensor_wire;
              abc_cost_focus; TR_BASIC_IXPAIR; TR_BASIC_IDX_INJ;
              ABC_COST_FOCUS_POS] THEN
  ASM_CASES_TAC `ja:num = jt` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!p:num#bool. ~(ja = FST p /\ jt = FST p /\ (kk = FST p <=> SND p))`
      (fun th -> REWRITE_TAC[th]) THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ja:num = kk /\ jt = kk)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SIMP_TAC[RING_SUM_0; RING_MUL_LZERO; TR_TENSOR_LAYOUT_COND_01; RING_SUB_REFL; RING_0]] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    let f = rand(lhand w) and s = rand(rator(lhand w)) in
    MP_TAC(ISPECL [`k:A ring`; f; `{(ja:num,(kk = ja))}`; s] RING_SUM_SUPERSET)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SING_SUBSET; IN_CROSS; IN_ELIM_THM; IN_UNIV; FORALL_PAIR_THM;
                IN_SING; PAIR_EQ] THEN
    ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_SUM_SING]] THEN
  SUBGOAL_THEN `ixapp {i | i < n + 1} x ja IN (X:idx->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_COST_MARKED_TENSOR_IXAPP_LEMMA THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_cost_focus_rest (k:A ring) n (U:idx->A) C (Ixn kk) (Ixn ja) x
    IN ring_carrier k`
  ASSUME_TAC THENL [REWRITE_TAC[abc_cost_focus_rest; RING_PRODUCT]; ALL_TAC] THEN
  ASM_CASES_TAC `kk:num = ja` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`; `U:idx->A`; `C:idx->A`; `X:idx->bool`;
                   `Ixn ja`; `ja:num`; `x:idx`] ABC_COST_FOCUS_PLAY_SPLIT_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[abc_cost_focus_word; TR_BASIC_IXPAIR] THEN
    SUBGOAL_THEN
     `ring_mul (k:A ring)
        (ring_sub k ((test:(idx->A)->idx->A) C
                       (ixpair (ixapp {i | i < n + 1} x ja) (ixpair b1 b2)))
           (ring_mul k ((C:idx->A) (ixapp {i | i < n + 1} x ja))
              (if b1 = b2 then ring_1 k else ring_0 k)))
        (abc_cost_focus_rest k n (U:idx->A) C (Ixn ja) (Ixn ja) x)
      IN ring_carrier k`
     (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT((MATCH_MP_TAC RING_MUL ORELSE MATCH_MP_TAC RING_SUB) THEN
             CONJ_TAC) THEN
      ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXPROD; TR_TENSOR_LAYOUT_COND_01];
      MATCH_MP_TAC(RING_RULE
       `ring_mul r (ring_sub r t (ring_mul r c w)) q =
        ring_sub r (ring_mul r t q) (ring_mul r (ring_mul r c q) w):A`) THEN
      ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXPROD; TR_TENSOR_LAYOUT_COND_01]];
    ASM_SIMP_TAC[abc_cost_focus_word; TR_BASIC_IDX_INJ; RING_MUL; RING_MUL_LZERO;
      TR_TENSOR_LAYOUT_COND_01; RING_SUB_RZERO; TR_BASIC_IXPAIR_IN_IXPROD]]);;

let ABC_COST_FOCUS_PLAY_RES_TERM_LEMMA = prove
 (`!(k:A ring) (L:(S)layout) sm sa st n (B:idx->bool) U C j hit bad
    (N:(S)layout) r readout.
        FINITE B /\ j < n + 1 /\
        (!w. w IN ixprod (tr_tensor_layout_fmt L) (ixprod B B)
             ==> bad w IN ring_carrier k) /\
        (!z. z IN tr_tensor_layout_fmt N ==> r z IN ring_carrier k) /\
        tr_tensor_layout_local (abc_cost_wave L sm (n + 1)) N readout /\
        (!kk x. kk < n + 1 /\ x IN ixpow (tr_tensor_layout_fmt L) (n + 1) /\
                (kk = j <=> hit)
                ==> abc_cost_focus_rest k n U C (Ixn kk) (Ixn j) x =
                    r (readout (ixpair (Ixn kk) x)))
        ==> tr_tensor_layout_res k
              (tr_tensor_layout_prod
                 (tr_tensor_layout_prod L (tr_tensor_layout_wire sa st B)) N)
              (tr_tensor_tmul k bad r)
              (abc_cost_focus_scene L sm sa st n B)
              (abc_cost_focus_term k n U C j hit bad)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `tr_tensor_layout_prod (tr_tensor_layout_prod (L:(S)layout)
       (tr_tensor_layout_wire (sa:S) st (B:idx->bool))) (N:(S)layout)`;
    `abc_cost_focus_scene (L:(S)layout) sm sa st n (B:idx->bool)`;
    `tr_tensor_tmul (k:A ring) (bad:idx->A) (r:idx->A)`;
    `\y. ixpair (ixpair (ixapp {i | i < (n:num) + 1} (ixsnd(ixfst(ixfst y))) j)
                        (ixsnd y))
                ((readout:idx->idx) (ixfst(ixfst y)))`;
    `\y. ring_mul (k:A ring)
             (ring_mul k
                (if ixfst(ixsnd(ixfst y)) = Ixn j then ring_1 k else ring_0 k)
                (if ixsnd(ixsnd(ixfst y)) = Ixn j then ring_1 k else ring_0 k))
             (if (ixfst(ixfst(ixfst y)) = Ixn j <=> hit)
              then ring_1 k else ring_0 k)`]
   TR_TENSOR_LAYOUT_RES_PULL_MUL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [(ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_WIRE;
         TR_BASIC_FORALL_IN_IXPROD; IMP_CONJ; RIGHT_FORALL_IMP_THM; tr_tensor_tmul;
         TR_BASIC_IXPAIR] THEN
   REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
   ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXPROD]);
      (REWRITE_TAC[tr_tensor_layout_local; abc_cost_focus_scene; abc_cost_focal] THEN
   REPEAT GEN_TAC THEN REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD_PAIR;
     TR_TENSOR_LAYOUT_REL_PROD] THEN STRIP_TAC THEN
   REPEAT CONJ_TAC THENL
    [ASM_SMT_TAC[abc_cost_wave; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_POW];
     ASM_REWRITE_TAC[];
     ASM_SMT_TAC[tr_tensor_layout_local]]);
      (MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_MUL THEN CONJ_TAC THENL
    [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_MUL THEN CONJ_TAC; ALL_TAC] THEN
   MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PURE THEN
   REWRITE_TAC[TR_TENSOR_LAYOUT_COND_01] THENL
    [EXISTS_TAC `sa:S`; EXISTS_TAC `st:S`; EXISTS_TAC `sm:S`] THEN
   REWRITE_TAC[tr_tensor_layout_at; abc_cost_focus_scene; abc_cost_focal;
               abc_cost_wave; tr_tensor_layout_wire] THEN
   REPEAT GEN_TAC THEN
   ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
                TR_BASIC_FINITE_IXNUMS] THEN
   STRIP_TAC THEN ASM_REWRITE_TAC[])];
    ALL_TAC] THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ_ALT] TR_TENSOR_LAYOUT_RES_CONGR) THEN
    (ASM_SIMP_TAC[abc_cost_focus_scene; TR_TENSOR_LAYOUT_REL_PROD; ABC_COST_FOCAL_FMT;
       TR_TENSOR_LAYOUT_REL_WIRE; abc_cost_focus_idx] THEN
   REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD;
               ABC_COST_FOCUS_PLAY_FORALL_IXNUMS_LEMMA] THEN
   MAP_EVERY (fun v -> X_GEN_TAC v THEN DISCH_TAC)
    [`kk:num`; `x:idx`; `ja:num`; `jt:num`; `b1:idx`; `b2:idx`] THEN
   REWRITE_TAC[ABC_COST_FOCUS_TERM_APPLY; TR_BASIC_IXPAIR; tr_tensor_tmul;
               TR_BASIC_IDX_INJ] THEN
    SUBGOAL_THEN
   `(bad:idx->A) (ixpair (ixapp {i | i < n + 1} x j) (ixpair b1 b2))
      IN ring_carrier k /\
    (r:idx->A) ((readout:idx->idx) (ixpair (Ixn kk) x)) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THENL
     [ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXPROD; ABC_COST_MARKED_TENSOR_IXAPP_LEMMA];
      ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_IN; ABC_COST_WAVE_FMT; TR_BASIC_IXPAIR_IN_IXPROD;
        TR_BASIC_IN_IXNUMS]];
    ALL_TAC] THEN
  ASM_CASES_TAC `ja:num = j /\ jt = j /\ (kk = j <=> hit)` THENL
   [ASM_SMT_TAC[RING_MUL_RID; RING_1; RING_MUL];
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[DE_MORGAN_THM]) THEN
    FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL; TR_TENSOR_LAYOUT_COND_01]]));;

let ABC_COST_FOCUS_RES_HIT = prove
 (`!(k:A ring) (L:(S)layout) sm sa st n (B:idx->bool) U C test j.
        FINITE B /\ j < n + 1 /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> U x IN ring_carrier k /\ C x IN ring_carrier k) /\
        (!w. w IN ixprod (tr_tensor_layout_fmt L) (ixprod B B)
             ==> test U w IN ring_carrier k /\ test C w IN ring_carrier k)
        ==> tr_tensor_layout_res k
              (tr_tensor_layout_prod
                 (tr_tensor_layout_prod L (tr_tensor_layout_wire sa st B))
                 (tr_tensor_layout_pow L n))
              (tr_tensor_tmul k
                 (\w. ring_sub k (test C w)
                        (tr_tensor_tmul k C (tr_tensor_wire k) w))
                 (tr_tensor_tpow k U n))
              (abc_cost_focus_scene L sm sa st n B)
              (abc_cost_focus_flaw k n U C test (j,T))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_cost_focus_flaw] THEN
  MATCH_MP_TAC ABC_COST_FOCUS_PLAY_RES_TERM_LEMMA THEN
  EXISTS_TAC
   `\z. ixfun {i | i < (n:num)}
          (\i. ixapp {i | i < n + 1} (ixsnd z) (if i < j then i else i + 1))` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [(REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
   REPEAT STRIP_TAC THEN
   REWRITE_TAC[tr_tensor_tmul; tr_tensor_wire; TR_BASIC_IXPAIR] THEN
   MATCH_MP_TAC RING_SUB THEN CONJ_TAC THENL
    [ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXPROD];
     MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[TR_TENSOR_LAYOUT_COND_01]]);
    (REWRITE_TAC[tr_tensor_tpow; tr_tensor_tpi; RING_PRODUCT]);
    (REWRITE_TAC[tr_tensor_layout_local; abc_cost_wave; TR_TENSOR_LAYOUT_REL_PROD;
               TR_TENSOR_LAYOUT_REL_POW] THEN
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   SIMP_TAC[ixpow; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM;
            TR_BASIC_IXAPP_IXFUN] THEN
   REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
    [MATCH_MP_TAC ABC_COST_MARKED_TENSOR_IXAPP_LEMMA;
     MATCH_MP_TAC ABC_COST_MARKED_TENSOR_IXAPP_LEMMA;
     FIRST_X_ASSUM MATCH_MP_TAC] THEN
   ASM_REWRITE_TAC[] THEN
   (COND_CASES_TAC THEN ASM_ARITH_TAC));
    (REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
   ASM_SIMP_TAC[abc_cost_focus_rest; tr_tensor_tpow; tr_tensor_tpi;
     TR_BASIC_IXPAIR; TR_BASIC_IDX_INJ; ABC_COST_FOCUS_PLAY_PRODUCT_SKIP_LEMMA] THEN
   MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:num` THEN
   REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
   ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM; abc_cost_focus_word;
     TR_BASIC_IDX_INJ] THEN
   COND_CASES_TAC THEN REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN
   COND_CASES_TAC THEN ASM_ARITH_TAC)]);;

let ABC_COST_FOCUS_PLAY_RELABEL_LEMMA = prove
 (`!n j c. ~(n = 0) /\ j < n + 1 /\ c IN ixnums (n + 1)
           ==> Ixn (if abc_cost_focus_pos c < j then abc_cost_focus_pos c
                    else abc_cost_focus_pos c - 1) IN ixnums n`,
  ASM_SMT_TAC[TR_BASIC_IN_IXNUMS; ABC_COST_FOCUS_POS]);;

let ABC_COST_FOCUS_RES_MISS = prove
 (`!(k:A ring) (L:(S)layout) sm sa st n (B:idx->bool) U C test j.
        ~(n = 0) /\ FINITE B /\ j < n + 1 /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> U x IN ring_carrier k /\ C x IN ring_carrier k) /\
        (!w. w IN ixprod (tr_tensor_layout_fmt L) (ixprod B B)
             ==> test U w IN ring_carrier k /\ test C w IN ring_carrier k)
        ==> tr_tensor_layout_res k
              (tr_tensor_layout_prod
                 (tr_tensor_layout_prod L (tr_tensor_layout_wire sa st B))
                 (abc_cost_wave L sm n))
              (tr_tensor_tmul k (test U) (abc_cost_marked_tensor k n U C))
              (abc_cost_focus_scene L sm sa st n B)
              (abc_cost_focus_flaw k n U C test (j,F))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_cost_focus_flaw] THEN
  MATCH_MP_TAC ABC_COST_FOCUS_PLAY_RES_TERM_LEMMA THEN
  EXISTS_TAC
   `\z. ixpair (Ixn (if abc_cost_focus_pos (ixfst z) < j
                     then abc_cost_focus_pos (ixfst z)
                     else abc_cost_focus_pos (ixfst z) - 1))
               (ixfun {i | i < (n:num)}
                  (\i. ixapp {i | i < n + 1} (ixsnd z)
                         (if i < j then i else i + 1)))` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [(ASM_SIMP_TAC[]);
    (REWRITE_TAC[abc_cost_marked_tensor; RING_PRODUCT]);
    (SIMP_TAC[tr_tensor_layout_local; abc_cost_wave; TR_TENSOR_LAYOUT_REL_PROD;
       TR_TENSOR_LAYOUT_REL_POW; TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_FINITE_IXNUMS] THEN
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   ASM_SIMP_TAC[ixpow; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM;
     TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD;
     ABC_COST_FOCUS_PLAY_RELABEL_LEMMA] THEN
    REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
    [MATCH_MP_TAC ABC_COST_MARKED_TENSOR_IXAPP_LEMMA;
     MATCH_MP_TAC ABC_COST_MARKED_TENSOR_IXAPP_LEMMA;
     MATCH_MP_TAC ABC_COST_MARKED_TENSOR_IXAPP_LEMMA;
     MATCH_MP_TAC ABC_COST_MARKED_TENSOR_IXAPP_LEMMA;
     FIRST_X_ASSUM MATCH_MP_TAC] THEN
   ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_ARITH_TAC);
    (REPEAT GEN_TAC THEN STRIP_TAC THEN
   ASM_SIMP_TAC[abc_cost_focus_rest; abc_cost_marked_tensor; TR_BASIC_IXPAIR;
     TR_BASIC_IDX_INJ; ABC_COST_FOCUS_POS; ABC_COST_FOCUS_PLAY_PRODUCT_SKIP_LEMMA] THEN
   MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:num` THEN
   REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
   ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM; abc_cost_focus_word;
     TR_BASIC_IDX_INJ] THEN
   AP_THM_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
   REPEAT(POP_ASSUM MP_TAC) THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC)]);;

let ABC_COST_FOCUS_PLAY_LOCAL_ALT_LEMMA = prove
 (`!(L:(S)layout) M f.
        (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L
               ==> !s. tr_tensor_layout_rel L s x y
                       ==> tr_tensor_layout_rel M s (f x) (f y))
        ==> tr_tensor_layout_local L M f`,
  REWRITE_TAC[tr_tensor_layout_local] THEN MESON_TAC[TR_TENSOR_LAYOUT_REL_IN]);;

let ABC_COST_FOCUS_PLAY_FMT_LEMMA = prove
 (`(!(L:(S)layout) M. tr_tensor_layout_fmt (tr_tensor_layout_prod L M) =
          ixprod (tr_tensor_layout_fmt L) (tr_tensor_layout_fmt M)) /\
   (!(s:S) X. FINITE X ==> tr_tensor_layout_fmt (tr_tensor_layout_atom s X) = X) /\
   (!(s:S) t X. FINITE X
              ==> tr_tensor_layout_fmt (tr_tensor_layout_wire s t X) = ixprod X X) /\
   (!(L:(S)layout) n. tr_tensor_layout_fmt (tr_tensor_layout_pow L n) =
                      ixpow (tr_tensor_layout_fmt L) n)`,
  SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
           TR_TENSOR_LAYOUT_REL_WIRE; TR_TENSOR_LAYOUT_REL_POW]);;

let ABC_COST_FOCUS_PLAY_POW_PROJ_LEMMA = prove
 (`!X Y n x i. x IN ixpow (ixprod X Y) n /\ i < n
               ==> ixfst (ixapp {i | i < n} x i) IN X /\
                   ixsnd (ixapp {i | i < n} x i) IN Y`,
  ASM_SMT_TAC[ABC_COST_MARKED_TENSOR_IXAPP_LEMMA; TR_BASIC_IXPROD_FST_SND]);;

let ABC_COST_FOCUS_PLAY_AT_ALT_LEMMA = prove
 (`!(L:(S)layout) s (f:idx->B).
        (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L
               ==> tr_tensor_layout_rel L s x y ==> f x = f y)
        ==> tr_tensor_layout_at L s f`,
  REWRITE_TAC[tr_tensor_layout_at] THEN MESON_TAC[TR_TENSOR_LAYOUT_REL_IN]);;

let ABC_COST_FOCUS_PLAY_REPLACE_LEMMA = prove
 (`!(k:A ring) n U C (X:idx->bool) (Y:idx->bool) kc x j h.
        j < n + 1 /\ x IN ixpow (ixprod X Y) (n + 1) /\ h IN Y /\
        (!z. z IN ixprod X Y ==> U z IN ring_carrier k /\ C z IN ring_carrier k)
        ==> abc_cost_marked_tensor k (n + 1) U C
              (ixpair kc
                 (ixfun {i | i < n + 1}
                    (\i. ixpair (ixfst (ixapp {i | i < n + 1} x i))
                           (if i = j then h
                            else ixsnd (ixapp {i | i < n + 1} x i))))) =
            ring_mul k
              (abc_cost_focus_word U C kc (Ixn j)
                 (ixpair (ixfst (ixapp {i | i < n + 1} x j)) h))
              (abc_cost_focus_rest k n U C kc (Ixn j) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `n:num`; `U:idx->A`; `C:idx->A`; `ixprod X (Y:idx->bool)`;
    `kc:idx`; `j:num`;
    `ixfun {i | i < n + 1}
       (\i. ixpair (ixfst (ixapp {i | i < n + 1} x i))
              (if i = j then (h:idx) else ixsnd (ixapp {i | i < n + 1} x i)))`]
    ABC_COST_FOCUS_PLAY_SPLIT_LEMMA) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN TR_IX_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  AP_TERM_TAC THEN REWRITE_TAC[abc_cost_focus_rest] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT;
    ABC_COST_MARKED_TENSOR_IXAPP_LEMMA; TR_BASIC_IXPROD_FST_SND]);;

let ABC_COST_FOCUS_PLAY_DELTA_LEMMA = prove
 (`!(k:A ring) (V:B->bool) (H:C->bool) v1 (M:C->A) Fa Ga.
        FINITE V /\ FINITE H /\ v1 IN V /\
        (!h. h IN H ==> M h IN ring_carrier k) /\ Fa IN ring_carrier k /\
        (!v h. v IN V /\ h IN H ==> Ga v h IN ring_carrier k)
        ==> ring_sum k V
              (\v2. ring_sum k H
                 (\h. ring_mul k
                        (ring_mul k (ring_mul k (M h) (ring_1 k))
                           (if v1 = v2 then ring_1 k else ring_0 k))
                        (ring_mul k Fa (Ga v2 h)))) =
            ring_sum k H (\h. ring_mul k (M h) (ring_mul k Fa (Ga v1 h)))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:A ring) (V:B->bool)
      (\v2. if v2 = v1
            then ring_sum k (H:C->bool)
                   (\h. ring_mul k ((M:C->A) h) (ring_mul k Fa (Ga v1 h)))
            else ring_0 k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `v2:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `h:C` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      RING_TAC THEN
      ASM_SIMP_TAC[RING_MUL];
      SUBGOAL_THEN `~((v1:B) = v2)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `h:C` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      RING_TAC THEN
      ASM_SIMP_TAC[RING_MUL]];
    ASM_REWRITE_TAC[RING_SUM_DELTA; RING_SUM]]);;

let ABC_COST_FOCUS_PLAY_NESTED_RMUL_LEMMA = prove
 (`!(r:A ring) (W:K->bool) (H:L->bool) c Ga.
        FINITE W /\ FINITE H /\ c IN ring_carrier r /\
        (!w h. w IN W /\ h IN H ==> Ga w h IN ring_carrier r)
        ==> ring_mul r (ring_sum r W (\w. ring_sum r H (\h. Ga w h))) c =
            ring_sum r W (\w. ring_sum r H (\h. ring_mul r (Ga w h) c))`,
  ASM_SMT_TAC[RING_SUM_RMUL; RING_SUM; RING_SUM_EQ]);;

let ABC_COST_FOCUS_RES_ACTUAL = prove
 (`!(k:A ring) (L:(S)layout) sm sa st n (B:idx->bool) (V:idx->bool)
    (H:idx->bool) f g U C.
        FINITE B /\ FINITE V /\ FINITE H /\
        (?D. L = tr_tensor_layout_prod D (tr_tensor_layout_atom st H)) /\
        tr_tensor_layout_at L sa f /\ tr_tensor_layout_at L st g /\
        (!x b w. x IN tr_tensor_layout_fmt L /\ b IN B /\ w IN V
                 ==> f x b w IN ring_carrier k) /\
        (!x b w h. x IN tr_tensor_layout_fmt L /\ b IN B /\ w IN V /\ h IN H
                   ==> g x b w h IN ring_carrier k) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> U x IN ring_carrier k /\ C x IN ring_carrier k)
        ==> tr_tensor_layout_res k
              (abc_cost_focus_scene L sm sa st n V)
              (tr_tensor_tmul k
                 (tr_tensor_tmul k (abc_cost_marked_tensor k (n + 1) U C)
                    (tr_tensor_wire k))
                 (tr_tensor_wire k))
              (abc_cost_focus_scene L sm sa st n B)
              (abc_cost_focus_actual k n U C (abc_cost_act k V H f g))`,
 (let SCENE_TAC ths =
    ASM_SIMP_TAC[abc_cost_focus_scene; abc_cost_focal; abc_cost_wave;
      ABC_COST_FOCUS_PLAY_FMT_LEMMA; TR_BASIC_FINITE_IXNUMS] THEN
    REWRITE_TAC(ths @
      [IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD]) in
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  W(MP_TAC o INST
   [`tr_tensor_layout_prod (tr_tensor_layout_wire (sa:S) st (V:idx->bool))
       (tr_tensor_layout_atom st (H:idx->bool))`,`N:(S)layout`;
    `\p. ixpair (ixpair (ixpair (ixfst(ixfst(ixfst(ixfst(p)))))
           (ixfun {i | i < (n:num) + 1} (\i. ixpair
              (ixfst (ixapp {i | i < (n:num) + 1} (ixsnd(ixfst(ixfst(ixfst(p))))) i))
              (if Ixn i = (ixsnd(ixsnd(ixfst(ixfst(p))))) then (ixsnd(ixsnd(p)))
               else ixsnd (ixapp {i | i < (n:num) + 1}
                             (ixsnd(ixfst(ixfst(ixfst(p))))) i)))))
           (ixpair (ixfst(ixsnd(ixfst(ixfst(p))))) (ixsnd(ixsnd(ixfst(ixfst(p)))))))
           (ixfst(ixsnd(p)))`,`f:idx->idx`;
    `\p. ring_mul (k:A ring)
           ((f:idx->idx->idx->A)
              (ixapp {i | i < (n:num) + 1} (ixsnd(ixfst(ixfst(ixfst(p)))))
                 (abc_cost_focus_pos (ixfst(ixsnd(ixfst(ixfst(p)))))))
              (ixfst(ixsnd(ixfst(p)))) (ixfst(ixfst(ixsnd(p)))))
           ((g:idx->idx->idx->idx->A)
              (ixapp {i | i < (n:num) + 1} (ixsnd(ixfst(ixfst(ixfst(p)))))
                 (abc_cost_focus_pos (ixsnd(ixsnd(ixfst(ixfst(p)))))))
              (ixsnd(ixsnd(ixfst(p)))) (ixsnd(ixfst(ixsnd(p)))) (ixsnd(ixsnd(p))))`,
    `g:idx->A`] o
   PART_MATCH (rator o rand) TR_TENSOR_LAYOUT_RES_PULL_CONTRACT o rator o snd) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [(ASM_SIMP_TAC[abc_cost_focus_scene; TR_TENSOR_LAYOUT_REL_PROD; ABC_COST_FOCAL_FMT;
         TR_TENSOR_LAYOUT_REL_WIRE; abc_cost_focus_idx] THEN
   REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; IMP_CONJ; RIGHT_FORALL_IMP_THM;
               tr_tensor_tmul; tr_tensor_wire; TR_BASIC_IXPAIR] THEN
   REPEAT STRIP_TAC THEN REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
   REWRITE_TAC[abc_cost_marked_tensor; RING_PRODUCT; TR_TENSOR_LAYOUT_COND_01]);
      (MATCH_MP_TAC ABC_COST_FOCUS_PLAY_LOCAL_ALT_LEMMA THEN SCENE_TAC[] THEN
   MAP_EVERY (fun v -> X_GEN_TAC v THEN DISCH_TAC)
    [`kc:idx`; `x:idx`; `ac:idx`; `tc:idx`; `b1:idx`; `b2:idx`;
     `v1:idx`; `v2:idx`; `h:idx`;
     `kc':idx`; `x':idx`; `ac':idx`; `tc':idx`; `b1':idx`; `b2':idx`;
     `v1':idx`; `v2':idx`; `h':idx`] THEN
   X_GEN_TAC `s:S` THEN ASM_SIMP_TAC[TR_BASIC_IXPAIR; TR_TENSOR_LAYOUT_REL_PROD_PAIR;
     TR_TENSOR_LAYOUT_REL_POW; TR_TENSOR_LAYOUT_REL_WIRE; TR_TENSOR_LAYOUT_REL_ATOM;
     TR_BASIC_FINITE_IXNUMS; ABC_COST_FOCUS_PLAY_FMT_LEMMA] THEN
   STRIP_TAC THEN
   SIMP_TAC[ixpow; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM;
            TR_BASIC_IXAPP_IXFUN] THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THENL
    [TR_IX_TAC;
     TR_IX_TAC;
     FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
     ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_IXPAIR;
       TR_BASIC_IXPAIR_IN_IXPROD; ABC_COST_FOCUS_PLAY_POW_PROJ_LEMMA] THEN
     STRIP_TAC THEN
     REPEAT CONJ_TAC THEN
     TRY(COND_CASES_TAC THEN ASM_SIMP_TAC[ABC_COST_FOCUS_PLAY_POW_PROJ_LEMMA] THEN NO_TAC) THEN
     ASM_SIMP_TAC[]]);
      (MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_MUL THEN CONJ_TAC THEN
   MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PURE THENL
    [EXISTS_TAC `sa:S`; EXISTS_TAC `st:S`] THEN
   (CONJ_TAC THENL
     [(MATCH_MP_TAC ABC_COST_FOCUS_PLAY_AT_ALT_LEMMA THEN
  SCENE_TAC[ABC_COST_FOCUS_PLAY_FORALL_IXNUMS_LEMMA] THEN
  MAP_EVERY (fun v -> X_GEN_TAC v THEN DISCH_TAC)
   [`kk:num`; `x:idx`; `ja:num`; `jt:num`; `b1:idx`; `b2:idx`;
    `v1:idx`; `v2:idx`; `h:idx`;
    `kk':num`; `x':idx`; `ja':num`; `jt':num`; `b1':idx`; `b2':idx`;
    `v1':idx`; `v2':idx`; `h':idx`] THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR; TR_TENSOR_LAYOUT_REL_PROD_PAIR; ABC_COST_FOCUS_POS;
    TR_TENSOR_LAYOUT_REL_POW; TR_TENSOR_LAYOUT_REL_WIRE; TR_TENSOR_LAYOUT_REL_ATOM;
    TR_BASIC_FINITE_IXNUMS; ABC_COST_FOCUS_PLAY_FMT_LEMMA; TR_BASIC_IDX_INJ] THEN
  STRIP_TAC) THEN (REPEAT AP_THM_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[tr_tensor_layout_at]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);
      (SCENE_TAC[ABC_COST_FOCUS_PLAY_FORALL_IXNUMS_LEMMA] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[TR_BASIC_IXPAIR; ABC_COST_FOCUS_POS] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ABC_COST_FOCUS_PLAY_FMT_LEMMA; ABC_COST_MARKED_TENSOR_IXAPP_LEMMA])]))];
    ALL_TAC] THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ_ALT] TR_TENSOR_LAYOUT_RES_CONGR) THEN
  SCENE_TAC[ABC_COST_FOCUS_PLAY_FORALL_IXNUMS_LEMMA] THEN
   MAP_EVERY (fun v -> X_GEN_TAC v THEN DISCH_TAC)
    [`kk:num`; `x:idx`; `ja:num`; `jt:num`; `b1:idx`; `b2:idx`] THEN
   REWRITE_TAC[TR_BASIC_IXPAIR; ABC_COST_FOCUS_POS; ABC_COST_FOCUS_ACTUAL_APPLY;
               tr_tensor_tmul; tr_tensor_wire; TR_BASIC_IDX_INJ] THEN
    SUBGOAL_THEN `ixapp {i | i < n + 1} x ja IN
                  ixprod (tr_tensor_layout_fmt (D:(S)layout)) (H:idx->bool) /\
                 ixapp {i | i < n + 1} x jt IN ixprod (tr_tensor_layout_fmt D) H`
   STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_COST_MARKED_TENSOR_IXAPP_LEMMA];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_layout_fmt (tr_tensor_layout_atom (st:S) H) = H`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[ABC_COST_FOCUS_PLAY_FMT_LEMMA; th])) THENL
   [ASM_SIMP_TAC[ABC_COST_FOCUS_PLAY_FMT_LEMMA]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_LAYOUT_RING_SUM_IXPROD o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FORALL_IN_IXPROD; IMP_CONJ;
      RIGHT_FORALL_IMP_THM; TR_BASIC_IXPAIR; RING_MUL; abc_cost_marked_tensor; RING_PRODUCT;
      TR_TENSOR_LAYOUT_COND_01];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[TR_BASIC_IXPAIR] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_LAYOUT_RING_SUM_IXPROD o
     lhand o snd) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[RING_SUM]; DISCH_THEN SUBST1_TAC] THEN
   REWRITE_TAC[TR_BASIC_IXPAIR] THEN
   ASM_CASES_TAC `ja:num = jt` THENL
    [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
     REWRITE_TAC[abc_cost_act; TR_BASIC_IXPAIR] THEN
     W(MP_TAC o PART_MATCH (lhand o rand)
        ABC_COST_FOCUS_PLAY_NESTED_RMUL_LEMMA o rand o snd) THEN
     ANTS_TAC THENL
      [ASM_REWRITE_TAC[abc_cost_focus_rest; RING_PRODUCT] THEN
       REPEAT STRIP_TAC THEN REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
       TRY(FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
       REWRITE_TAC[abc_cost_focus_word] THEN COND_CASES_TAC THEN
       ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXPROD;
                    ABC_COST_FOCUS_PLAY_POW_PROJ_LEMMA];
       DISCH_THEN SUBST1_TAC] THEN
     MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `v1:idx` THEN DISCH_TAC THEN
     REWRITE_TAC[] THEN
     W(MP_TAC o PART_MATCH (lhand o rand) ABC_COST_FOCUS_PLAY_DELTA_LEMMA o
       lhand o snd) THEN
     ANTS_TAC THENL
      [ASM_SIMP_TAC[abc_cost_marked_tensor; RING_PRODUCT];
       DISCH_THEN SUBST1_TAC] THEN
     MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `h:idx` THEN DISCH_TAC THEN
     REWRITE_TAC[] THEN
     MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
      `m = ring_mul r w q
       ==> ring_mul r m (ring_mul r a b) =
           ring_mul r (ring_mul r b (ring_mul r a w)) q:A`)) THEN
     CONJ_TAC THENL
      [ASM_SIMP_TAC[abc_cost_focus_rest; RING_PRODUCT; abc_cost_focus_word;
                    abc_cost_marked_tensor] THEN
       COND_CASES_TAC THEN
       ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXPROD;
                    ABC_COST_FOCUS_PLAY_POW_PROJ_LEMMA];
       MATCH_MP_TAC ABC_COST_FOCUS_PLAY_REPLACE_LEMMA THEN
       ASM_SMT_TAC[]];
     (ASM_REWRITE_TAC[] THEN
   REPLICATE_TAC 3
    (MATCH_MP_TAC RING_SUM_EQ_0 THEN GEN_TAC THEN STRIP_TAC THEN
     REWRITE_TAC[]) THEN
   MATCH_MP_TAC(RING_RULE
    `ring_mul r (ring_mul r (ring_mul r m (ring_0 r)) w) (ring_mul r a b) =
     ring_0 r:A`) THEN
   ASM_SIMP_TAC[abc_cost_marked_tensor; RING_PRODUCT; TR_TENSOR_LAYOUT_COND_01])]));;
