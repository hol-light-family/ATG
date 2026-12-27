(* ========================================================================= *)
(* Finite-subset reductions for the fitting argument. Comparison with        *)
(* overhead (RH_REFLECTION_MIRROR_FIT_COMPARE): if every price charges x at  *)
(* most y (x, y nonzero, over a field that is not a number field), then      *)
(* after sharing a binary label on a finite site set and further powering,   *)
(* the powers of y and the label restrict to the powers of x; and a max      *)
(* probe (RH_REFLECTION_MIRROR_FIT_MAX_PROBE): some object restricting to    *)
(* both n-th powers costs n times the larger price up to a bounded           *)
(* overhead.                                                                 *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_tensor_price_basic.ml and                    *)
(* Tensor/tr_schanuel_tensor_price_tensor.ml).                               *)
(* - Coefficients are a ring k:A ring (field k, implied by a price; a        *)
(*   number field is number_field k). An object x is                         *)
(*   x IN tr_schanuel_tensor_price_obj k; powers, products, restriction and  *)
(*   zero are tr_schanuel_tensor_price_obj_pow,                              *)
(*   tr_schanuel_tensor_price_obj_mul, tr_schanuel_tensor_price_obj_res and  *)
(*   tr_schanuel_tensor_price_obj_zero. A price on the sites S is            *)
(*   tr_schanuel_tensor_price_is_price k q.                                  *)
(* - RH_REFLECTION_MIRROR_FIT_COMPARE follows the site set convention of     *)
(*   Tensor/rh_tensor_rate_basic.ml (needed by the fitting theorem on the    *)
(*   pages of two copies of the plane): the sites are a nonempty site set    *)
(*   Ss:S->bool, the objects x and y are supported in Ss, and the site set s *)
(*   of the shared label is a finite subset of Ss (Ss = UNIV is the case of  *)
(*   all sites of the type S; prices on the site set are restrictions of     *)
(*   prices on S). The label is                                              *)
(*   tr_schanuel_tensor_price_raw_label k s (\a. a) (ixnums 2).              *)
(* - Internal lemmas: RH_REFLECTION_MIRROR_FIT_COMPARE_FINITE, _MAX_FINITE   *)
(*   and RH_REFLECTION_MIRROR_FIT_FINITE_BASE_ID, _LE_ADD; the               *)
(*   finite site set is the union of the supports with one more site.        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_tensor_price_basic.ml";;
needs "Tensor/rh_tensor_rate_powers.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: comparison on a finite site set.                         *)
(* ------------------------------------------------------------------------- *)

let RH_REFLECTION_MIRROR_FIT_FINITE_BASE_ID = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)).
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_base k (\a:A. a) x = x`,
  ASM_SIMP_TAC[tr_schanuel_tensor_price_obj_base; tr_schanuel_tensor_price_raw_base; ETA_AX;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_REP]);;

let RH_REFLECTION_MIRROR_FIT_COMPARE_FINITE = prove
 (`!(k:A ring) (s:S->bool) (x:(S)layout#(idx->A)) y.
        field k /\ ~(number_field k) /\ FINITE s /\ ~(s = {}) /\
        x IN rh_tensor_rate_objs k s /\ y IN rh_tensor_rate_objs k s /\
        ~(x = tr_schanuel_tensor_price_obj_zero k) /\
        ~(y = tr_schanuel_tensor_price_obj_zero k) /\
        (!q. tr_schanuel_tensor_price_is_price k q ==> q x <= q y)
        ==> ?n. 0 < n /\
                tr_schanuel_tensor_price_obj_res k
                  (tr_schanuel_tensor_price_obj_pow k
                     (tr_schanuel_tensor_price_obj_mul k
                        (tr_schanuel_tensor_price_raw_obj k
                           (tr_schanuel_tensor_price_raw_label k s
                              (\a:S. a) (ixnums 2))) y) n)
                  (tr_schanuel_tensor_price_obj_pow k x n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_asymptotic_order (k:A ring)
                  {x:(S)layout#(idx->A)} {y}` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_OF_PRICES; FINITE_SING;
     tr_schanuel_tensor_price_live; RH_TENSOR_RATE_OBJS_OBJ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `\a:A. a`; `s:S->bool`;
                 `x:(S)layout#(idx->A)`; `y:(S)layout#(idx->A)`; `&1`]
         RH_TENSOR_RATE_POWER_COMPARISON_POWERS) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ID; REAL_LT_01;
               RH_REFLECTION_MIRROR_FIT_FINITE_BASE_ID; RPOW_POW; REAL_POW_1;
                 RH_TENSOR_RATE_OBJS_OBJ] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N + 1`)) THEN
  REWRITE_TAC[ARITH_RULE `N <= N + 1`] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  EXISTS_TAC `N + 1` THEN REWRITE_TAC[ARITH_RULE `0 < N + 1`] THEN
  POP_ASSUM MP_TAC THEN
  SPEC_TAC(`N + 1`,`n:num`) THEN GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_OBJS_CLAUSES) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_obj_res (k:A ring)
      (tr_schanuel_tensor_price_obj_pow k
         (tr_schanuel_tensor_price_raw_obj k
            (tr_schanuel_tensor_price_raw_label k (s:S->bool) (\a:S. a)
               (ixnums 2))) n)
      (tr_schanuel_tensor_price_raw_obj k
            (tr_schanuel_tensor_price_raw_label k (s:S->bool) (\a:S. a)
               (ixnums m)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_POW; TR_BASIC_FINITE_IXNUMS] THEN
    MP_TAC(ISPECL [`ixnums m`; `ixpow (ixnums 2) n`] CARD_LE_INJ) THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_FINITE_IXPOW; TR_BASIC_CARD_IXPOW;
                 TR_BASIC_CARD_IXNUMS] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `&m <= &2 pow n` THEN
      REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:idx->idx` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_INJ THEN
    EXISTS_TAC `e:idx->idx` THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_FINITE_IXPOW] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_LE;
    RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_MUL; RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_POW;
    RH_TENSOR_RATE_TENSOR_CLASS_DIAG_FIN; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_TRANS;
    RH_TENSOR_RATE_OBJS_OBJ; TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_OBJ_MUL_POW;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_MUL; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_REFL;
      RH_TENSOR_RATE_LABEL_IN_OBJS; TR_BASIC_FINITE_IXNUMS]);;

let RH_REFLECTION_MIRROR_FIT_COMPARE = prove
 (`!(k:A ring) (Ss:S->bool) (x:(S)layout#(idx->A)) y.
        field k /\ ~(number_field k) /\ ~(Ss = {}) /\
        x IN rh_tensor_rate_objs k Ss /\ y IN rh_tensor_rate_objs k Ss /\
        ~(x = tr_schanuel_tensor_price_obj_zero k) /\
        ~(y = tr_schanuel_tensor_price_obj_zero k) /\
        (!q. tr_schanuel_tensor_price_is_price k q ==> q x <= q y)
        ==> ?s. FINITE s /\ s SUBSET Ss /\
                !m. ?n. 0 < n /\
                        tr_schanuel_tensor_price_obj_res k
                          (tr_schanuel_tensor_price_obj_pow k
                             (tr_schanuel_tensor_price_obj_mul k
                                (tr_schanuel_tensor_price_raw_obj k
                                   (tr_schanuel_tensor_price_raw_label k s
                                      (\a:S. a) (ixnums 2)))
                                (tr_schanuel_tensor_price_obj_pow k y m))
                             n)
                          (tr_schanuel_tensor_price_obj_pow k
                             (tr_schanuel_tensor_price_obj_pow k x m) n)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  DISCH_THEN(X_CHOOSE_TAC `a0:S`) THEN
  SUBGOAL_THEN
   `(x:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k /\
    tr_schanuel_tensor_price_obj_supp k x SUBSET Ss /\
    (y:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k /\
    tr_schanuel_tensor_price_obj_supp k y SUBSET Ss`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[rh_tensor_rate_objs; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `s = (a0:S) INSERT
              (tr_schanuel_tensor_price_obj_supp (k:A ring) (x:(S)layout#(idx->A)) UNION
               tr_schanuel_tensor_price_obj_supp k y)` THEN
  SUBGOAL_THEN
   `FINITE (s:S->bool) /\ ~(s = {}) /\ s SUBSET Ss /\
    (x:(S)layout#(idx->A)) IN rh_tensor_rate_objs k s /\
    y IN rh_tensor_rate_objs k s`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_UNION; TR_SCHANUEL_TENSOR_PRICE_OBJ_FINITE_SUPP;
                NOT_INSERT_EMPTY; rh_tensor_rate_objs; IN_ELIM_THM] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `s:S->bool` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:num` THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_FIT_COMPARE_FINITE THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_POW_NE_ZERO; RH_TENSOR_RATE_OBJS_CLAUSES;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_POW; REAL_LE_LMUL; REAL_POS]);;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: the approximate max on a finite site set.                *)
(* ------------------------------------------------------------------------- *)

let RH_REFLECTION_MIRROR_FIT_FINITE_LE_ADD = prove
 (`!(k:A ring) (s:S->bool) c d.
        field k /\ FINITE s /\ ~(s = {}) /\
        c IN rh_tensor_rate_tensor_classes k s /\
        d IN rh_tensor_rate_tensor_classes k s
        ==> rh_tensor_rate_tensor_class_le k s c
              (rh_tensor_rate_tensor_class_add k s c d) /\
            rh_tensor_rate_tensor_class_le k s d
              (rh_tensor_rate_tensor_class_add k s c d)`,
  ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_COMM_SEMIRING; rh_tensor_rate_comm_semiring;
    RH_TENSOR_RATE_TENSOR_CLASS_ADD_LE_ADD; RH_TENSOR_RATE_TENSOR_CLASS_NONNEG]);;

let RH_REFLECTION_MIRROR_FIT_MAX_FINITE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (s:S->bool) (x:(S)layout#(idx->A)) y.
        tr_schanuel_tensor_price_is_price k p /\ FINITE s /\ ~(s = {}) /\
        x IN rh_tensor_rate_objs k s /\ y IN rh_tensor_rate_objs k s
        ==> ?z. z IN tr_schanuel_tensor_price_obj k /\
                tr_schanuel_tensor_price_obj_res k z x /\
                tr_schanuel_tensor_price_obj_res k z y /\
                p z <= max (p x) (p y) +
                       tr_schanuel_tensor_price_price_width k p s (\a:S. a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_READING_RULES) THEN
  ASM_REWRITE_TAC[rh_tensor_rate_reading_rules] THEN
  DISCH_THEN(MP_TAC o SPECL [`{Ixn 0, Ixn 1}`;
       `\j:idx. if j = Ixn 0 then rh_tensor_rate_tensor_class (k:A ring) (s:S->bool) x
                else rh_tensor_rate_tensor_class k s y`] o
     CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RH_TENSOR_RATE_TENSOR_CLASS_IN];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:(S)layout` (X_CHOOSE_THEN `t:idx->idx->A` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `tr_schanuel_tensor_price_raw_obj (k:A ring)
                ((L:(S)layout),(\u. ring_sum k {Ixn 0, Ixn 1} (\j. (t:idx->idx->A) j u)))` THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `Ixn 0` th) THEN MP_TAC(SPEC `Ixn 1` th)) THEN
  REWRITE_TAC[IN_INSERT; RH_TENSOR_RATE_IXN01] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_raw_obj (k:A ring)
      ((L:(S)layout),(\u. ring_sum k {Ixn 0, Ixn 1} (\j. (t:idx->idx->A) j u)))
    IN rh_tensor_rate_objs k (s:S->bool) /\
    tr_schanuel_tensor_price_raw_obj k (L,t (Ixn 0)) IN rh_tensor_rate_objs k s /\
    tr_schanuel_tensor_price_raw_obj k (L,t (Ixn 1)) IN rh_tensor_rate_objs k s`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_TENSOR_RATE_OBJS_RAW; RING_SUM; IN_INSERT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:S->bool`; `L:(S)layout`; `t:idx->idx->A`;
                 `Ixn 0`; `Ixn 1`] RH_TENSOR_RATE_TENSOR_CLASS_ADD_REP) THEN
  ASM_REWRITE_TAC[RH_TENSOR_RATE_IXN01] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:S->bool`;
                 `rh_tensor_rate_tensor_class (k:A ring) (s:S->bool) x`;
                 `rh_tensor_rate_tensor_class (k:A ring) (s:S->bool) y`]
         RH_REFLECTION_MIRROR_FIT_FINITE_LE_ADD) THEN
  ASM_SIMP_TAC[RH_TENSOR_RATE_TENSOR_CLASS_IN;
               RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_LE] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw;
               RING_SUM] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`; `L:(S)layout`;
                 `{Ixn 0, Ixn 1}`; `t:idx->idx->A`; `s:S->bool`; `\a:S. a`]
         TR_SCHANUEL_TENSOR_PRICE_PRICE_SUMMATION) THEN
  ASM_REWRITE_TAC[IMAGE_ID; FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY;
    GSYM TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2_EQ; TR_TENSOR_FLAT_PROFILE_BITS_IXNUMS2;
    REAL_MUL_RID] THEN
  REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:idx` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(REAL_ARITH `!a. b <= a + w /\ a <= m ==> b <= m + w`) THEN
  EXISTS_TAC `(p:(S)layout#(idx->A)->real)
                (tr_schanuel_tensor_price_raw_obj k (L,(t:idx->idx->A) j))` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o
    REWRITE_RULE[IN_INSERT; NOT_IN_EMPTY]) THENL
   [MATCH_MP_TAC(REAL_ARITH `a <= x ==> a <= max x y`);
    MATCH_MP_TAC(REAL_ARITH `a <= y ==> a <= max x y`)] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_PRICE_RES THEN
  EXISTS_TAC `k:A ring` THEN ASM_SMT_TAC[RH_TENSOR_RATE_OBJS_OBJ; RH_TENSOR_RATE_TENSOR_CLASS_EQ]);;

let RH_REFLECTION_MIRROR_FIT_MAX_PROBE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (x:(S)layout#(idx->A)) y.
        tr_schanuel_tensor_price_is_price k p /\
        x IN tr_schanuel_tensor_price_obj k /\
        y IN tr_schanuel_tensor_price_obj k
        ==> ?B. !n. ?z. z IN tr_schanuel_tensor_price_obj k /\
                        tr_schanuel_tensor_price_obj_res k z
                          (tr_schanuel_tensor_price_obj_pow k x n) /\
                        tr_schanuel_tensor_price_obj_res k z
                          (tr_schanuel_tensor_price_obj_pow k y n) /\
                        p z <= &n * max (p x) (p y) + B`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s = (@a:S. T) INSERT
                  (tr_schanuel_tensor_price_obj_supp (k:A ring) (x:(S)layout#(idx->A)) UNION
                   tr_schanuel_tensor_price_obj_supp k y)` THEN
  SUBGOAL_THEN `FINITE (s:S->bool) /\ ~(s = {})` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INSERT; FINITE_UNION; TR_SCHANUEL_TENSOR_PRICE_OBJ_FINITE_SUPP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:(S)layout#(idx->A)) IN rh_tensor_rate_objs k s /\
                (y:(S)layout#(idx->A)) IN rh_tensor_rate_objs k s`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rh_tensor_rate_objs; IN_ELIM_THM] THEN EXPAND_TAC "s" THEN
    SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `tr_schanuel_tensor_price_price_width (k:A ring)
                (p:(S)layout#(idx->A)->real) (s:S->bool) (\a:S. a)` THEN
  X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`; `s:S->bool`;
                 `tr_schanuel_tensor_price_obj_pow (k:A ring) (x:(S)layout#(idx->A)) n`;
                 `tr_schanuel_tensor_price_obj_pow (k:A ring) (y:(S)layout#(idx->A)) n`]
         RH_REFLECTION_MIRROR_FIT_MAX_FINITE) THEN
  ASM_SIMP_TAC[RH_TENSOR_RATE_OBJS_CLAUSES] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:(S)layout#(idx->A)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
    `a <= b + w ==> b <= c ==> a <= c + w`)) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_POW; REAL_MAX_LE] THEN
  ASM_SMT_TAC[REAL_LE_LMUL]);;
