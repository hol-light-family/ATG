(* ------------------------------------------------------------------------- *)
(* A bounded-arity decision rule for a separator round: a heavy neighbour of *)
(* a block (arc weight above 1/1024 of its degree) appears among 1024        *)
(* quantiles of the weight histogram, each certified by two additive         *)
(* statistics (tr_tensor_diagonal_separator_hit); the merge choices          *)
(* (tr_tensor_diagonal_separator_pick among the eligible quantiles, earlier  *)
(* survivors in the order tr_tensor_diagonal_separator_before) are unique by *)
(* triangularity (TR_TENSOR_DIAGONAL_SEPARATOR_RULE_EXISTS_UNIQUE), and a    *)
(* solution is a merging step of                                             *)
(* Tensor/tr_tensor_diagonal_separator_progress.ml                           *)
(* (TR_TENSOR_DIAGONAL_SEPARATOR_RULE_STEP).                                 *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_separator_progress.ml  *)
(* and Tensor/tr_tensor_diagonal_separator_tree.ml):                         *)
(* - The labels are the numbers below M; the trials are the numbers below    *)
(*   1024 (the set tr_tensor_diagonal_separator_trial). The functions w, q,  *)
(*   f are functions on num; sums over the labels are nsum over the numbers  *)
(*   below M, so tr_tensor_diagonal_separator_below and                      *)
(*   tr_tensor_diagonal_separator_quantile take M;                           *)
(*   tr_tensor_diagonal_separator_hit does not need M.                       *)
(* - tr_tensor_diagonal_separator_quantile is the choice of the unique hit   *)
(*   below M; TR_TENSOR_DIAGONAL_SEPARATOR_HIT_IFF and the typing lemma      *)
(*   TR_TENSOR_DIAGONAL_SEPARATOR_QUANTILE_LT assume i < M and k < 1024.     *)
(* - tr_tensor_diagonal_separator_before is stated for numbers; its          *)
(*   well-foundedness (TR_TENSOR_DIAGONAL_SEPARATOR_BEFORE_WF) is stated on  *)
(*   the numbers below M (on num the relation is not WF).                    *)
(* - tr_tensor_diagonal_separator_targets, tr_tensor_diagonal_separator_ok   *)
(*   and tr_tensor_diagonal_separator_rule take the vertex set V, the map G  *)
(*   and M (the label set of Tensor/tr_tensor_diagonal_separator_progress.ml *)
(*   is the set of numbers below M). Uniqueness of f is                      *)
(*   tr_tensor_diagonal_unique_labelling on the numbers below M with values  *)
(*   below M.                                                                *)
(* - The typing hypotheses (FINITE V, tr_tensor_diagonal_map V G, p v < M    *)
(*   for v IN V) are explicit in                                             *)
(*   TR_TENSOR_DIAGONAL_SEPARATOR_RULE_EXISTS_UNIQUE, _TARGETED and          *)
(*   _RULE_STEP.                                                             *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_separator_progress.ml";;
needs "Tensor/tr_tensor_diagonal_separator_tree.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Quantile claims.                                                          *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_separator_trial = new_definition
 `tr_tensor_diagonal_separator_trial = {k:num | k < 1024}`;;

let tr_tensor_diagonal_separator_hit = new_definition
 `tr_tensor_diagonal_separator_hit (fallback:num) (k:num) (d:num) (x:num) (lo:num) (ms:num) <=>
    (d = 0 ==> x = fallback) /\
    (~(d = 0) ==> 1024 * lo <= k * d /\ k * d < 1024 * (lo + ms))`;;

let tr_tensor_diagonal_separator_below = new_definition
 `tr_tensor_diagonal_separator_below M (w:num->num) x =
    nsum {j:num | j < M} (\j. if j < x then w j else 0)`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_BELOW_PLUS = prove
 (`!M (w:num->num) x.
     x < M
     ==> tr_tensor_diagonal_separator_below M w x + w x =
         nsum {j:num | j < M} (\j. if j <= x then w j else 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_separator_below] THEN
  SUBGOAL_THEN `(w:num->num) x = nsum {j:num | j < M} (\j. if j = x then w x else 0)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[NSUM_DELTA; IN_ELIM_THM]; ALL_TAC] THEN
  SIMP_TAC[GSYM NSUM_ADD; FINITE_NUMSEG_LT] THEN ASM_SMT_TAC[NSUM_EQ]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_BELOW_LT = prove
 (`!M (w:num->num) x y.
     x < y /\ y < M
     ==> tr_tensor_diagonal_separator_below M w x + w x <= tr_tensor_diagonal_separator_below M w y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x < M` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_BELOW_PLUS; tr_tensor_diagonal_separator_below] THEN
  ASM_SMT_TAC[NSUM_LE; FINITE_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_BELOW_ZERO = prove
 (`!M (w:num->num). tr_tensor_diagonal_separator_below M w 0 = 0`,
  REWRITE_TAC[tr_tensor_diagonal_separator_below; LT; NSUM_0]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_BELOW_SUC = prove
 (`!M (w:num->num) t.
     t < M
     ==> tr_tensor_diagonal_separator_below M w (SUC t) =
         tr_tensor_diagonal_separator_below M w t + w t`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_BELOW_PLUS;
    tr_tensor_diagonal_separator_below; LT_SUC_LE]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_WINDOW = prove
 (`!M (w:num->num) i t.
     t < M /\ i < 1024 * (tr_tensor_diagonal_separator_below M w t + w t)
     ==> ?x. x < M /\ 1024 * tr_tensor_diagonal_separator_below M w x <= i /\
             i < 1024 * (tr_tensor_diagonal_separator_below M w x + w x)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_BELOW_ZERO];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_BELOW_SUC]]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_BELOW_TOP = prove
 (`!M (w:num->num). 0 < M
     ==> tr_tensor_diagonal_separator_below M w (M - 1) + w (M - 1) = nsum {j:num | j < M} w`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_BELOW_PLUS; NSUM_EQ]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_HIT = prove
 (`!M (w:num->num) i k.
     i < M /\ k < 1024
     ==> ?!x. x < M /\
              tr_tensor_diagonal_separator_hit i k (nsum {j:num | j < M} w) x
                (tr_tensor_diagonal_separator_below M w x) (w x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_separator_hit] THEN
  ASM_CASES_TAC `nsum {j:num | j < M} (w:num->num) = 0` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[EXISTS_UNIQUE] THEN EXISTS_TAC `i:num` THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_WINDOW THEN EXISTS_TAC `M - 1` THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_BELOW_TOP; LT_MULT_RCANCEL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN STRIP_TAC THEN
  REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC (SPECL [`x:num`; `y:num`] LT_CASES) THEN
  ASM_REWRITE_TAC[] THENL
   [MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SEPARATOR_BELOW_LT);
    MP_TAC(SPECL [`M:num`; `w:num->num`; `y:num`; `x:num`] TR_TENSOR_DIAGONAL_SEPARATOR_BELOW_LT)] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let tr_tensor_diagonal_separator_quantile = new_definition
 `tr_tensor_diagonal_separator_quantile M (w:num->num) i k =
    @x. x < M /\
        tr_tensor_diagonal_separator_hit i k (nsum {j:num | j < M} w) x
          (tr_tensor_diagonal_separator_below M w x) (w x)`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_QUANTILE_SPEC = prove
 (`!M (w:num->num) i k.
     i < M /\ k < 1024
     ==> tr_tensor_diagonal_separator_quantile M w i k < M /\
         tr_tensor_diagonal_separator_hit i k (nsum {j:num | j < M} w)
           (tr_tensor_diagonal_separator_quantile M w i k)
           (tr_tensor_diagonal_separator_below M w (tr_tensor_diagonal_separator_quantile M w i k))
           (w (tr_tensor_diagonal_separator_quantile M w i k))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SEPARATOR_HIT) THEN
  ASM_SMT_TAC[tr_tensor_diagonal_separator_quantile]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_QUANTILE_LT = prove
 (`!M (w:num->num) i k.
     i < M /\ k < 1024 ==> tr_tensor_diagonal_separator_quantile M w i k < M`,
  MESON_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_QUANTILE_SPEC]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_HIT_IFF = prove
 (`!M (w:num->num) i k x.
     i < M /\ k < 1024 /\ x < M
     ==> (tr_tensor_diagonal_separator_hit i k (nsum {j:num | j < M} w) x
            (tr_tensor_diagonal_separator_below M w x) (w x) <=>
          x = tr_tensor_diagonal_separator_quantile M w i k)`,
  REPEAT STRIP_TAC THEN
  EQ_TAC THENL
   [ASM_MESON_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_HIT; TR_TENSOR_DIAGONAL_SEPARATOR_QUANTILE_SPEC];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_QUANTILE_SPEC]]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_HEAVY_QUANTILE = prove
 (`!M (w:num->num) i x.
     i < M /\ x < M /\ nsum {j:num | j < M} w < 1024 * w x
     ==> ?k. k < 1024 /\ x = tr_tensor_diagonal_separator_quantile M w i k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SEPARATOR_BELOW_PLUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `nsum {j:num | j < M} (\j. if j <= x then (w:num->num) j else 0) <= nsum {j:num | j < M} w`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[NSUM_LE; FINITE_NUMSEG_LT]; ALL_TAC] THEN
  ABBREV_TAC `d = nsum {j:num | j < M} (w:num->num)` THEN
  ABBREV_TAC `b = tr_tensor_diagonal_separator_below M w x` THEN
  ABBREV_TAC `t = b + (w:num->num) x` THEN
  SUBGOAL_THEN `t <= d /\ 0 < (w:num->num) x /\ ~(d = 0)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `(1024 * t - 1) DIV d` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RDIV_LT_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(1024 * t - 1) DIV d < 1024` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RDIV_LT_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM TR_TENSOR_DIAGONAL_SEPARATOR_HIT_IFF] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_separator_hit]);;

(* ------------------------------------------------------------------------- *)
(* Picking the first eligible trial; the priority order.                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_separator_pick = new_definition
 `tr_tensor_diagonal_separator_pick (i:num) (q:num->num) (P:num->bool) (x:num) <=>
    ((!k. k < 1024 ==> ~P k) /\ x = i) \/
    (?k. k < 1024 /\ P k /\ x = q k /\ !l. l < 1024 /\ P l ==> k <= l)`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_PICK = prove
 (`!i (q:num->num) P. ?!x. tr_tensor_diagonal_separator_pick i q P x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_separator_pick] THEN
  ASM_CASES_TAC `?k. k < 1024 /\ (P:num->bool) k` THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [num_WOP]) THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[EXISTS_UNIQUE] THEN EXISTS_TAC `i:num` THEN ASM_MESON_TAC[]]);;

let tr_tensor_diagonal_separator_before = new_definition
 `tr_tensor_diagonal_separator_before (i:num) (j:num) (h:num) (h':num) <=>
    h' < h \/ (h = h' /\ i < j)`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_BEFORE_WF = prove
 (`!M (h:num->num).
     WF (\i j. i < M /\ j < M /\ tr_tensor_diagonal_separator_before i j (h i) (h j))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC WF_FINITE THEN
  REWRITE_TAC[tr_tensor_diagonal_separator_before] THEN REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    REPEAT GEN_TAC THEN ARITH_TAC;
    X_GEN_TAC `j:num` THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{i:num | i < M}` THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The decision rule of a round.                                             *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_separator_targets = new_definition
 `tr_tensor_diagonal_separator_targets (V:A->bool) (G:A#num->A#num) M (p:A->num) i k =
    tr_tensor_diagonal_separator_quantile M (tr_tensor_diagonal_separator_wt V G p i) i k`;;

let tr_tensor_diagonal_separator_ok = new_definition
 `tr_tensor_diagonal_separator_ok (V:A->bool) (G:A#num->A#num) M (p:A->num) Q (f:num->num) i j <=>
    tr_tensor_diagonal_separator_before j i
      (tr_tensor_diagonal_separator_load V G {k:num | k < M} p Q j)
      (tr_tensor_diagonal_separator_load V G {k:num | k < M} p Q i) /\
    f j = j /\
    tr_tensor_diagonal_separator_load V G {k:num | k < M} p Q i <
    (1024 * Q) * tr_tensor_diagonal_separator_wt V G p i j`;;

let tr_tensor_diagonal_separator_rule = new_definition
 `tr_tensor_diagonal_separator_rule (V:A->bool) (G:A#num->A#num) M (p:A->num) Q (f:num->num) <=>
    !i. i < M
        ==> tr_tensor_diagonal_separator_pick i (tr_tensor_diagonal_separator_targets V G M p i)
              (\k. tr_tensor_diagonal_separator_ok V G M p Q f i
                     (tr_tensor_diagonal_separator_targets V G M p i k))
              (f i)`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_PICK_CONG = prove
 (`!i (q:num->num) P P' x.
     (!k. k < 1024 ==> (P k <=> P' k))
     ==> (tr_tensor_diagonal_separator_pick i q P x <=> tr_tensor_diagonal_separator_pick i q P' x)`,
  ASM_SMT_TAC[tr_tensor_diagonal_separator_pick]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PICK_RANGE = prove
 (`!i (q:num->num) P x M.
     i < M /\ (!k. k < 1024 ==> q k < M) /\ tr_tensor_diagonal_separator_pick i q P x ==> x < M`,
  REWRITE_TAC[tr_tensor_diagonal_separator_pick] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_TARGETS_LT = prove
 (`!(V:A->bool) G M p i k.
     i < M /\ k < 1024 ==> tr_tensor_diagonal_separator_targets V G M p i k < M`,
  SIMP_TAC[tr_tensor_diagonal_separator_targets; TR_TENSOR_DIAGONAL_SEPARATOR_QUANTILE_LT]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PICK_SELECT = prove
 (`!i (q:num->num) P. tr_tensor_diagonal_separator_pick i q P (@x. tr_tensor_diagonal_separator_pick i q P x)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PICK]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_RULE_EXISTS_UNIQUE = prove
 (`!(V:A->bool) G M p Q.
     FINITE V /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v < M)
     ==> tr_tensor_diagonal_unique_labelling {i:num | i < M} {i:num | i < M}
           (\f. tr_tensor_diagonal_separator_rule V G M p Q f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{i:num | i < M}`;
                 `\j i. j < M /\ i < M /\
                        tr_tensor_diagonal_separator_before j i
                          (tr_tensor_diagonal_separator_load (V:A->bool) G {k:num | k < M} p Q j)
                          (tr_tensor_diagonal_separator_load V G {k:num | k < M} p Q i)`;
                 `\(f:num->num) i. @x. tr_tensor_diagonal_separator_pick i
                          (tr_tensor_diagonal_separator_targets (V:A->bool) G M p i)
                          (\k. tr_tensor_diagonal_separator_ok V G M p Q f i
                                 (tr_tensor_diagonal_separator_targets V G M p i k)) x`]
        TR_TENSOR_DIAGONAL_SEPARATOR_TRIANGULAR) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_BEFORE_WF];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      AP_TERM_TAC THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PICK_CONG;
        tr_tensor_diagonal_separator_ok; TR_TENSOR_DIAGONAL_SEPARATOR_TARGETS_LT]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->num` STRIP_ASSUME_TAC) THEN
  POP_ASSUM(fun uniq ->
  REWRITE_TAC[tr_tensor_diagonal_unique_labelling; IN_ELIM_THM] THEN
  EXISTS_TAC `f:num->num` THEN
  SUBGOAL_THEN `tr_tensor_diagonal_separator_rule (V:A->bool) G M p Q f` ASSUME_TAC THENL
   [ASM_SIMP_TAC[tr_tensor_diagonal_separator_rule; TR_TENSOR_DIAGONAL_SEPARATOR_PICK_SELECT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [
   ASM_MESON_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PICK_RANGE; TR_TENSOR_DIAGONAL_SEPARATOR_TARGETS_LT;
     TR_TENSOR_DIAGONAL_SEPARATOR_PICK_SELECT];
    ALL_TAC] THEN
  X_GEN_TAC `g:num->num` THEN STRIP_TAC THEN MATCH_MP_TAC uniq THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`i:num`; `tr_tensor_diagonal_separator_targets (V:A->bool) G M p i`;
      `\k. tr_tensor_diagonal_separator_ok (V:A->bool) G M p Q g i (tr_tensor_diagonal_separator_targets V G M p i k)`]
     TR_TENSOR_DIAGONAL_SEPARATOR_PICK) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PICK_SELECT] THEN
  UNDISCH_TAC `tr_tensor_diagonal_separator_rule (V:A->bool) G M p Q g` THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_separator_rule]));;

let TR_TENSOR_DIAGONAL_SEPARATOR_DEGREE_ARITH = prove
 (`!Q D v W. Q * D + v < (1024 * Q) * W ==> D < 1024 * W`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[NOT_LT] THEN
  DISCH_TAC THEN MATCH_MP_TAC(ARITH_RULE `a <= b ==> a <= b + v`) THEN
  ONCE_REWRITE_TAC[ARITH_RULE `(1024 * Q) * W = Q * (1024 * W)`] THEN
  ASM_SIMP_TAC[LE_MULT_LCANCEL]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_TARGETED = prove
 (`!(V:A->bool) G M p Q i j.
     FINITE V /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v < M) /\ i < M /\ j < M /\
     tr_tensor_diagonal_separator_load V G {k:num | k < M} p Q i <
     (1024 * Q) * tr_tensor_diagonal_separator_wt V G p i j
     ==> ?k. k < 1024 /\ j = tr_tensor_diagonal_separator_targets V G M p i k`,
  ASM_SIMP_TAC[tr_tensor_diagonal_separator_targets; TR_TENSOR_DIAGONAL_SEPARATOR_HEAVY_QUANTILE;
    TR_TENSOR_DIAGONAL_SEPARATOR_DEGREE_ARITH; tr_tensor_diagonal_separator_load;
    tr_tensor_diagonal_separator_degree; ETA_AX]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_RULE_OK = prove
 (`!(V:A->bool) G M p Q f i.
     tr_tensor_diagonal_separator_rule V G M p Q f /\ i < M /\ ~(f i = i)
     ==> tr_tensor_diagonal_separator_ok V G M p Q f i (f i)`,
  ASM_SMT_TAC[tr_tensor_diagonal_separator_rule; tr_tensor_diagonal_separator_pick]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_RULE_NO = prove
 (`!(V:A->bool) G M p Q f i j.
     FINITE V /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v < M) /\
     tr_tensor_diagonal_separator_rule V G M p Q f /\ i < M /\ j < M /\ f i = i
     ==> ~tr_tensor_diagonal_separator_ok V G M p Q f i j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SEPARATOR_TARGETED) THEN
  ASM_SMT_TAC[tr_tensor_diagonal_separator_ok; tr_tensor_diagonal_separator_rule;
    tr_tensor_diagonal_separator_pick; tr_tensor_diagonal_separator_before]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_RULE_LIGHT = prove
 (`!(V:A->bool) G M p Q f i j.
     FINITE V /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v < M) /\
     tr_tensor_diagonal_separator_rule V G M p Q f /\ i < M /\ j < M /\ f i = i /\ f j = j /\
     tr_tensor_diagonal_separator_before j i
       (tr_tensor_diagonal_separator_load V G {k:num | k < M} p Q j)
       (tr_tensor_diagonal_separator_load V G {k:num | k < M} p Q i)
     ==> (1024 * Q) * tr_tensor_diagonal_separator_wt V G p i j <=
         tr_tensor_diagonal_separator_load V G {k:num | k < M} p Q i`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SEPARATOR_RULE_NO) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_separator_ok; NOT_LT]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_WT_REFL = prove
 (`!(V:A->bool) G (p:A->I) i. tr_tensor_diagonal_separator_wt V G p i i = 0`,
  REWRITE_TAC[tr_tensor_diagonal_separator_wt; NSUM_0]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_RULE_STEP = prove
 (`!(V:A->bool) G M p Q f.
     FINITE V /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v < M) /\
     tr_tensor_diagonal_separator_rule V G M p Q f
     ==> tr_tensor_diagonal_separator_step V G {i:num | i < M} p Q f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_separator_step; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [
   ASM_MESON_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PICK_RANGE; TR_TENSOR_DIAGONAL_SEPARATOR_TARGETS_LT;
     tr_tensor_diagonal_separator_rule];
    ASM_MESON_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_RULE_OK; tr_tensor_diagonal_separator_ok];
    ASM_MESON_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_RULE_OK; tr_tensor_diagonal_separator_ok];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `i:num = j` THENL
     [ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_WT_REFL; MULT_CLAUSES; LE_0]; ALL_TAC] THEN
    ASM_CASES_TAC `tr_tensor_diagonal_separator_before j i
       (tr_tensor_diagonal_separator_load (V:A->bool) G {k:num | k < M} p Q j)
       (tr_tensor_diagonal_separator_load V G {k:num | k < M} p Q i)` THENL
     [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_RULE_LIGHT]; ALL_TAC] THEN
    MP_TAC(SPECL [`V:A->bool`; `G:A#num->A#num`; `M:num`; `p:A->num`; `Q:num`; `f:num->num`; `j:num`; `i:num`]
           TR_TENSOR_DIAGONAL_SEPARATOR_RULE_LIGHT) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_WT_SYMM; tr_tensor_diagonal_separator_before]]);;

