(* ========================================================================= *)
(* Bounding by rank. Spectral points are monotone multiplicative and at      *)
(* least 1 on nonzero objects; on finite nonempty site sets they factor      *)
(* through a semiring map on the classes (rh_tensor_rate_point_value), with  *)
(* value |X| on the label with alphabet X. Classes below a finite sum,       *)
(* every class is below a natural number, tensor rank is the least such      *)
(* number, and spectral points are at most the rank.                         *)
(*                                                                           *)
(*   rh_tensor_rate_point_value k s ph    the semiring map of the point ph   *)
(*                                                                           *)
(* Encoding (Tensor/rh_tensor_rate_spectrum.ml).                             *)
(* - A spectral point is ph with rh_tensor_rate_is_point k s ph, on a finite *)
(*   nonempty site set s. rh_tensor_rate_point_value k s ph is chosen        *)
(*   (RH_TENSOR_RATE_POINT_EXISTS_VALUE) among the semiring homomorphisms of *)
(*   the classes to the reals (rh_tensor_rate_semiring_hom) that agree with  *)
(*   ph on classes.                                                          *)
(* - The class of a natural number m is rh_tensor_rate_tensor_class_nat k s  *)
(*   m; finite sums of classes over J are rh_tensor_rate_tensor_class_sum k  *)
(*   s J; in RH_TENSOR_RATE_TENSOR_CLASS_LE_SUM u has values in the carrier  *)
(*   on the format and that t is the sum of the u j is equality on the       *)
(*   format.                                                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 24 of the 27 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/rh_tensor_rate_spectrum.ml";;
needs "Tensor/tr_schanuel_tensor_price_labels.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Spectral points.                                                          *)
(* ------------------------------------------------------------------------- *)

let RH_TENSOR_RATE_POINT_RES = prove
 (`!(k:A ring) (s:S->bool) ph x y.
        rh_tensor_rate_is_point k s ph /\
        x IN rh_tensor_rate_objs k s /\ y IN rh_tensor_rate_objs k s /\
        tr_schanuel_tensor_price_obj_res k x y
        ==> ph y <= ph x`,
  SIMP_TAC[rh_tensor_rate_is_point]);;

let RH_TENSOR_RATE_POINT_MUL = prove
 (`!(k:A ring) (s:S->bool) ph x y.
        rh_tensor_rate_is_point k s ph /\
        x IN rh_tensor_rate_objs k s /\ y IN rh_tensor_rate_objs k s
        ==> ph (tr_schanuel_tensor_price_obj_mul k x y) = ph x * ph y`,
  SIMP_TAC[rh_tensor_rate_is_point]);;

let RH_TENSOR_RATE_POINT_POW = prove
 (`!(k:A ring) (s:S->bool) ph x n.
        field k /\ rh_tensor_rate_is_point k s ph /\ x IN rh_tensor_rate_objs k s
        ==> ph (tr_schanuel_tensor_price_obj_pow k x n) = ph x pow n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_tensor_rate_is_point]) THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_OBJS_CLAUSES) THEN STRIP_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0; real_pow; RH_TENSOR_RATE_OBJS_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC] THEN
  REWRITE_TAC[REAL_MUL_SYM]);;

let RH_TENSOR_RATE_POINT_NONNEG = prove
 (`!(k:A ring) (s:S->bool) ph x.
        rh_tensor_rate_is_point k s ph /\ x IN rh_tensor_rate_objs k s
        ==> &0 <= ph x`,
  SIMP_TAC[rh_tensor_rate_is_point]);;

let RH_TENSOR_RATE_POINT_ONE_LE = prove
 (`!(k:A ring) (s:S->bool) ph x.
        field k /\ rh_tensor_rate_is_point k s ph /\ x IN rh_tensor_rate_objs k s /\
        ~(x = tr_schanuel_tensor_price_obj_zero k)
        ==> &1 <= ph x`,
  ASM_SMT_TAC[RH_TENSOR_RATE_OBJS_CLAUSES;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_ONE; RH_TENSOR_RATE_OBJS_OBJ; rh_tensor_rate_is_point]);;

let RH_TENSOR_RATE_POINT_POS = prove
 (`!(k:A ring) (s:S->bool) ph x.
        field k /\ rh_tensor_rate_is_point k s ph /\ x IN rh_tensor_rate_objs k s /\
        ~(x = tr_schanuel_tensor_price_obj_zero k)
        ==> &0 < ph x`,
  ASM_SMT_TAC[RH_TENSOR_RATE_POINT_ONE_LE]);;

let RH_TENSOR_RATE_POINT_EXISTS_VALUE = prove
 (`!(k:A ring) (s:S->bool) ph.
        field k /\ FINITE s /\ ~(s = {}) /\ rh_tensor_rate_is_point k s ph
        ==> ?f. rh_tensor_rate_semiring_hom (rh_tensor_rate_tensor_classes k s)
                  (rh_tensor_rate_tensor_class_zero k s)
                  (rh_tensor_rate_tensor_class_one k s)
                  (rh_tensor_rate_tensor_class_add k s)
                  (rh_tensor_rate_tensor_class_mul k s) f /\
                !x. x IN rh_tensor_rate_objs k s
                    ==> f (rh_tensor_rate_tensor_class k s x) = ph x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:S->bool`;
                 `rh_tensor_rate_tensor_class_zero (k:A ring) (s:S->bool)`;
                 `rh_tensor_rate_tensor_class_one (k:A ring) (s:S->bool)`;
                 `rh_tensor_rate_tensor_class_add (k:A ring) (s:S->bool)`;
                 `rh_tensor_rate_tensor_class_mul (k:A ring) (s:S->bool)`;
                 `ph:(S)layout#(idx->A)->real`] RH_TENSOR_RATE_POINT_IFF) THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_COMM_SEMIRING; RH_TENSOR_RATE_TENSOR_CLASS_OPS]);;

let rh_tensor_rate_point_value = new_definition
 `rh_tensor_rate_point_value (k:A ring) (s:S->bool) (ph:(S)layout#(idx->A)->real) =
    @f. rh_tensor_rate_semiring_hom (rh_tensor_rate_tensor_classes k s)
          (rh_tensor_rate_tensor_class_zero k s) (rh_tensor_rate_tensor_class_one k s)
          (rh_tensor_rate_tensor_class_add k s) (rh_tensor_rate_tensor_class_mul k s) f /\
        !x. x IN rh_tensor_rate_objs k s
            ==> f (rh_tensor_rate_tensor_class k s x) = ph x`;;

let RH_TENSOR_RATE_POINT_VALUE_SPEC = prove
 (`!(k:A ring) (s:S->bool) ph.
        field k /\ FINITE s /\ ~(s = {}) /\ rh_tensor_rate_is_point k s ph
        ==> rh_tensor_rate_semiring_hom (rh_tensor_rate_tensor_classes k s)
              (rh_tensor_rate_tensor_class_zero k s) (rh_tensor_rate_tensor_class_one k s)
              (rh_tensor_rate_tensor_class_add k s) (rh_tensor_rate_tensor_class_mul k s)
              (rh_tensor_rate_point_value k s ph) /\
            !x. x IN rh_tensor_rate_objs k s
                ==> rh_tensor_rate_point_value k s ph (rh_tensor_rate_tensor_class k s x) =
                    ph x`,
  ASM_SMT_TAC[RH_TENSOR_RATE_POINT_EXISTS_VALUE; rh_tensor_rate_point_value]);;

let RH_TENSOR_RATE_POINT_VALUE_HOM = prove
 (`!(k:A ring) (s:S->bool) ph.
        field k /\ FINITE s /\ ~(s = {}) /\ rh_tensor_rate_is_point k s ph
        ==> rh_tensor_rate_semiring_hom (rh_tensor_rate_tensor_classes k s)
              (rh_tensor_rate_tensor_class_zero k s) (rh_tensor_rate_tensor_class_one k s)
              (rh_tensor_rate_tensor_class_add k s) (rh_tensor_rate_tensor_class_mul k s)
              (rh_tensor_rate_point_value k s ph)`,
  MESON_TAC[RH_TENSOR_RATE_POINT_VALUE_SPEC]);;

let RH_TENSOR_RATE_POINT_VALUE_TENSOR_CLASS = prove
 (`!(k:A ring) (s:S->bool) ph x.
        field k /\ FINITE s /\ ~(s = {}) /\ rh_tensor_rate_is_point k s ph /\
        x IN rh_tensor_rate_objs k s
        ==> rh_tensor_rate_point_value k s ph (rh_tensor_rate_tensor_class k s x) = ph x`,
  MESON_TAC[RH_TENSOR_RATE_POINT_VALUE_SPEC]);;

let RH_TENSOR_RATE_POINT_MONOTONE = prove
 (`!(k:A ring) (s:S->bool) ph c d.
        field k /\ FINITE s /\ ~(s = {}) /\ rh_tensor_rate_is_point k s ph /\
        c IN rh_tensor_rate_tensor_classes k s /\ d IN rh_tensor_rate_tensor_classes k s /\
        rh_tensor_rate_tensor_class_le k s c d
        ==> rh_tensor_rate_point_value k s ph c <= rh_tensor_rate_point_value k s ph d`,
  REPEAT STRIP_TAC THEN
  RH_TENSOR_RATE_CLASS_ELIM_TAC `y:(S)layout#(idx->A)` THEN
  RH_TENSOR_RATE_CLASS_ELIM_TAC `x:(S)layout#(idx->A)` THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_POINT_VALUE_TENSOR_CLASS; RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_LE;
    RH_TENSOR_RATE_POINT_RES]);;

let RH_TENSOR_RATE_SEMIRING_HOM_NAT = prove
 (`!(C:B->bool) z u ad mu g.
        rh_tensor_rate_comm_semiring C z u ad mu /\
        rh_tensor_rate_semiring_hom C z u ad mu g
        ==> !n. g (rh_tensor_rate_semiring_nat z u ad n) = &n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`u:B`] o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_TENSOR_RATE_SEMIRING_NSMUL_IN)) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2(REWRITE_RULE
    [rh_tensor_rate_comm_semiring] th))]) THEN
  DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_tensor_rate_comm_semiring; rh_tensor_rate_semiring_hom]) THEN
  REWRITE_TAC[rh_tensor_rate_semiring_nat] THEN
  INDUCT_TAC THEN ASM_SMT_TAC[rh_tensor_rate_semiring_nsmul]);;

let RH_TENSOR_RATE_POINT_DIAG = prove
 (`!(k:A ring) (s:S->bool) ph (X:idx->bool).
        field k /\ FINITE s /\ ~(s = {}) /\ rh_tensor_rate_is_point k s ph /\ FINITE X
        ==> ph (tr_schanuel_tensor_price_raw_obj k
                  (tr_schanuel_tensor_price_raw_label k s (\a. a) X)) = &(CARD X)`,
  ASM_SMT_TAC[RH_TENSOR_RATE_POINT_VALUE_TENSOR_CLASS; RH_TENSOR_RATE_LABEL_IN_OBJS;
              RH_TENSOR_RATE_TENSOR_CLASS_DIAG; rh_tensor_rate_tensor_class_nat;
              RH_TENSOR_RATE_SEMIRING_HOM_NAT; RH_TENSOR_RATE_TENSOR_CLASS_COMM_SEMIRING;
              RH_TENSOR_RATE_POINT_VALUE_HOM]);;

(* ------------------------------------------------------------------------- *)
(* Classes below sums and natural numbers; rank.                             *)
(* ------------------------------------------------------------------------- *)

let RH_TENSOR_RATE_LE_DOWN_IFF = prove
 (`!(k:A ring) (s:S->bool) (L:(S)layout) t c.
        (!x. x IN tr_tensor_layout_fmt L ==> t x IN ring_carrier k)
        ==> (rh_tensor_rate_tensor_class_le k s
               (rh_tensor_rate_tensor_class k s (tr_schanuel_tensor_price_raw_obj k (L,t))) c <=>
             (\y. if y IN tr_tensor_layout_fmt L then t y else ring_0 k) IN
             rh_tensor_rate_tensor_class_down k s L c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_tensor_rate_tensor_class_down; IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR]);;

let RH_TENSOR_RATE_TENSOR_CLASS_LE_SUM = prove
 (`!(k:A ring) (s:S->bool) (L:(S)layout) t (J:B->bool) c.
        field k /\ FINITE s /\ ~(s = {}) /\ tr_tensor_layout_supp L SUBSET s /\
        (!x. x IN tr_tensor_layout_fmt L ==> t x IN ring_carrier k) /\
        FINITE J /\ (!j. j IN J ==> c j IN rh_tensor_rate_tensor_classes k s)
        ==> (rh_tensor_rate_tensor_class_le k s
               (rh_tensor_rate_tensor_class k s (tr_schanuel_tensor_price_raw_obj k (L,t)))
               (rh_tensor_rate_tensor_class_sum k s J c) <=>
             ?u. (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> u j x IN ring_carrier k) /\
                 (!x. x IN tr_tensor_layout_fmt L ==> t x = ring_sum k J (\j. u j x)) /\
                 !j. j IN J
                     ==> rh_tensor_rate_tensor_class_le k s
                           (rh_tensor_rate_tensor_class k s
                              (tr_schanuel_tensor_price_raw_obj k (L,u j)))
                           (c j))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_TENSOR_RATE_LE_DOWN_IFF; RH_TENSOR_RATE_TENSOR_CLASS_DOWN_SUM; IN_ELIM_THM] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `u:B->idx->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `u:B->idx->A` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[rh_tensor_rate_tensor_class_down; IN_ELIM_THM]) THEN
    ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `u:B->idx->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\j y. if y IN tr_tensor_layout_fmt (L:(S)layout) then (u:B->idx->A) j y
                      else ring_0 (k:A ring)` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RH_TENSOR_RATE_LE_DOWN_IFF];
      REWRITE_TAC[FUN_EQ_THM] THEN ASM_SMT_TAC[RING_SUM_0]]]);;

let RH_TENSOR_RATE_TENSOR_CLASS_NAT_IN = prove
 (`!(k:A ring) (s:S->bool) n.
        field k /\ FINITE s /\ ~(s = {})
        ==> rh_tensor_rate_tensor_class_nat k s n IN rh_tensor_rate_tensor_classes k s`,
  ASM_SMT_TAC[rh_tensor_rate_tensor_class_nat; rh_tensor_rate_semiring_nat;
    RH_TENSOR_RATE_SEMIRING_NSMUL_IN; RH_TENSOR_RATE_TENSOR_CLASS_COMM_SEMIRING;
    rh_tensor_rate_tensor_class_one; RH_TENSOR_RATE_TENSOR_CLASS_IN; RH_TENSOR_RATE_OBJS_CLAUSES]);;

let RH_TENSOR_RATE_TENSOR_CLASS_NAT_MONO = prove
 (`!(k:A ring) (s:S->bool) m n.
        field k /\ FINITE s /\ ~(s = {}) /\ m <= n
        ==> rh_tensor_rate_tensor_class_le k s (rh_tensor_rate_tensor_class_nat k s m)
              (rh_tensor_rate_tensor_class_nat k s n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN SPEC_TAC(`m:num`,`m:num`) THEN
  MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_TENSOR_CLASS_PARTIAL_ORDER) THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[RH_TENSOR_RATE_TENSOR_CLASS_NAT_IN];
    ASM_MESON_TAC[];
    ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_COMM_SEMIRING; rh_tensor_rate_comm_semiring;
      RH_TENSOR_RATE_TENSOR_CLASS_NAT_IN; RH_TENSOR_RATE_TENSOR_CLASS_ADD_LE_ADD;
      RH_TENSOR_RATE_TENSOR_CLASS_NONNEG; rh_tensor_rate_tensor_class_nat;
      rh_tensor_rate_semiring_nat; rh_tensor_rate_semiring_nsmul]]);;

let RH_TENSOR_RATE_TENSOR_CLASS_NAT_0 = prove
 (`!(k:A ring) (s:S->bool).
        rh_tensor_rate_tensor_class_nat k s 0 =
        rh_tensor_rate_tensor_class k s (tr_schanuel_tensor_price_obj_zero k)`,
  REWRITE_TAC[rh_tensor_rate_tensor_class_nat; rh_tensor_rate_semiring_nat;
              rh_tensor_rate_semiring_nsmul; rh_tensor_rate_tensor_class_zero]);;

let RH_TENSOR_RATE_TENSOR_CLASS_LE_CARD = prove
 (`!(k:A ring) (s:S->bool) c m n.
        field k /\ FINITE s /\ ~(s = {}) /\ c IN rh_tensor_rate_tensor_classes k s /\
        m <= n /\
        rh_tensor_rate_tensor_class_le k s c (rh_tensor_rate_tensor_class_nat k s m)
        ==> rh_tensor_rate_tensor_class_le k s c (rh_tensor_rate_tensor_class_nat k s n)`,
  ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_PARTIAL_ORDER; RH_TENSOR_RATE_TENSOR_CLASS_NAT_MONO]);;

let RH_TENSOR_RATE_EXISTS_NAT_BOUND = prove
 (`!(k:A ring) (s:S->bool) c.
        field k /\ FINITE s /\ ~(s = {}) /\ c IN rh_tensor_rate_tensor_classes k s
        ==> ?n. rh_tensor_rate_tensor_class_le k s c (rh_tensor_rate_tensor_class_nat k s n)`,
  REPEAT STRIP_TAC THEN
  RH_TENSOR_RATE_CLASS_ELIM_TAC `x:(S)layout#(idx->A)` THEN
  ASM_CASES_TAC `x:(S)layout#(idx->A) = tr_schanuel_tensor_price_obj_zero k` THENL
   [EXISTS_TAC `0` THEN ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_NAT_0;
     RH_TENSOR_RATE_TENSOR_CLASS_PARTIAL_ORDER; RH_TENSOR_RATE_TENSOR_CLASS_IN];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_TENSOR_RATE_OBJS_REP) THEN
  DISCH_THEN(X_CHOOSE_THEN `L:(S)layout` (X_CHOOSE_THEN `t:idx->A` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  EXISTS_TAC `CARD (tr_tensor_layout_fmt (L:(S)layout))` THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_DIAG; TR_TENSOR_LAYOUT_FINITE;
    RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_LE; RH_TENSOR_RATE_LABEL_IN_OBJS;
    TR_SCHANUEL_TENSOR_PRICE_RAW_FORMAT; IMAGE_ID; tr_schanuel_tensor_price_raw;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_NE]);;

let RH_TENSOR_RATE_RES_LABEL_IFF = prove
 (`!(k:A ring) (s:S->bool) x n.
        field k /\ FINITE s /\ ~(s = {}) /\ x IN rh_tensor_rate_objs k s
        ==> (tr_schanuel_tensor_price_obj_res k
               (tr_schanuel_tensor_price_raw_obj k
                  (tr_schanuel_tensor_price_raw_label k s (\a. a) (ixnums n))) x <=>
             rh_tensor_rate_tensor_class_le k s (rh_tensor_rate_tensor_class k s x)
               (rh_tensor_rate_tensor_class_nat k s n))`,
  ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_DIAG_FIN; TR_BASIC_FINITE_IXNUMS;
    RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_LE; RH_TENSOR_RATE_LABEL_IN_OBJS]);;

let RH_TENSOR_RATE_RANK_IFF = prove
 (`!(k:A ring) (s:S->bool) x n.
        field k /\ FINITE s /\ ~(s = {}) /\ x IN rh_tensor_rate_objs k s
        ==> (rh_tensor_rate_tensor_rank k s x <= n <=>
             rh_tensor_rate_tensor_class_le k s (rh_tensor_rate_tensor_class k s x)
               (rh_tensor_rate_tensor_class_nat k s n))`,
  ASM_SMT_TAC[rh_tensor_rate_tensor_rank; RH_TENSOR_RATE_RES_LABEL_IFF;
    RH_TENSOR_RATE_EXISTS_NAT_BOUND; RH_TENSOR_RATE_TENSOR_CLASS_IN; MINIMAL;
    RH_TENSOR_RATE_TENSOR_CLASS_LE_CARD]);;

let RH_TENSOR_RATE_POINT_LE_RANK = prove
 (`!(k:A ring) (s:S->bool) ph x.
        field k /\ FINITE s /\ ~(s = {}) /\ rh_tensor_rate_is_point k s ph /\
        x IN rh_tensor_rate_objs k s
        ==> ph x <= &(rh_tensor_rate_tensor_rank k s x)`,
  ASM_SMT_TAC[RH_TENSOR_RATE_RANK_IFF; RH_TENSOR_RATE_POINT_MONOTONE;
    RH_TENSOR_RATE_TENSOR_CLASS_IN; RH_TENSOR_RATE_TENSOR_CLASS_NAT_IN;
    RH_TENSOR_RATE_POINT_VALUE_TENSOR_CLASS; rh_tensor_rate_tensor_class_nat;
    RH_TENSOR_RATE_SEMIRING_HOM_NAT; RH_TENSOR_RATE_TENSOR_CLASS_COMM_SEMIRING;
    RH_TENSOR_RATE_POINT_VALUE_HOM]);;
