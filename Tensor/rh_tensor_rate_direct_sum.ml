(* ========================================================================= *)
(* The order and the commutative semiring of tensor classes. The order is    *)
(* restriction (the larger class restricts to the smaller), zero, one and    *)
(* products come from objects, and the sum is defined by the sets of all     *)
(* restrictions to a test layout (down sets), which send readable direct     *)
(* sums to Minkowski sums (RH_TENSOR_RATE_TENSOR_CLASS_DOWN_READS) and       *)
(* detect equality (RH_TENSOR_RATE_TENSOR_CLASS_EXT_DOWN).                   *)
(*                                                                           *)
(*   rh_tensor_rate_tensor_class_le k s c d   the order of the classes       *)
(*   rh_tensor_rate_tensor_class_zero k s, _one k s, _mul k s c d,           *)
(*   _add k s c d                             zero, one, product, sum        *)
(*   rh_tensor_rate_tensor_class_sum k s J f, _nat k s n, _pow k s c n       *)
(*                                            finite sums, natural numbers   *)
(*                                            and powers in the semiring     *)
(*   rh_tensor_rate_tensor_class_down k s M c the down set of c on M         *)
(*                                                                           *)
(* Encoding (Tensor/rh_tensor_rate_semiring.ml).                             *)
(* - Classes are the elements of rh_tensor_rate_tensor_classes k s for a     *)
(*   site set s; test layouts M have support in s. The order and the         *)
(*   product are lifted from objects by representatives; the sum is chosen   *)
(*   among the classes whose down sets are the Minkowski sums of the down    *)
(*   sets, for every test layout (RH_TENSOR_RATE_TENSOR_CLASS_EXISTS_ADD,    *)
(*   _DOWN_ADD); it is meaningful for finite nonempty s and a field.         *)
(* - rh_tensor_rate_tensor_class_down k s M c is the set of functions        *)
(*   u:idx->A that are ring_0 off the format of M, in the carrier on it,     *)
(*   with class at most c; Minkowski sums of sets of functions are the sets  *)
(*   of pointwise ring sums, for finite families the sets of the functions   *)
(*   \y. ring_sum k J (\j. u j y) with u j IN down for j IN J; the down set  *)
(*   of zero is the singleton of the zero function (_DOWN_ZERO).             *)
(* - The laws of the order and of the semiring are the theorems              *)
(*   RH_TENSOR_RATE_TENSOR_CLASS_PARTIAL_ORDER, _COMM_SEMIRING and           *)
(*   _ADD_LE_ADD; finite sums, natural numbers, powers and multiples are the *)
(*   generic semiring constructions of Tensor/rh_tensor_rate_semiring.ml at  *)
(*   the operations of the classes. The class map                            *)
(*   rh_tensor_rate_tensor_class takes zero, one and products of objects to  *)
(*   those of classes: RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_ZERO,        *)
(*   _TENSOR_CLASS_ONE, _TENSOR_CLASS_MUL.                                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 47 of the 49 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/rh_tensor_rate_blocks.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Order, zero, one, product.                                                *)
(* ------------------------------------------------------------------------- *)

let rh_tensor_rate_tensor_class_le = new_definition
 `rh_tensor_rate_tensor_class_le (k:A ring) (s:S->bool) c d <=>
    ?x y. x IN rh_tensor_rate_objs k s /\ y IN rh_tensor_rate_objs k s /\
          c = rh_tensor_rate_tensor_class k s x /\
          d = rh_tensor_rate_tensor_class k s y /\
          tr_schanuel_tensor_price_obj_res k y x`;;

let RH_TENSOR_RATE_OBJS_REP = prove
 (`!(k:A ring) (s:S->bool) x.
        x IN rh_tensor_rate_objs k s
        ==> ?(L:(S)layout) t. tr_tensor_layout_supp L SUBSET s /\
                              (!y. y IN tr_tensor_layout_fmt L ==> t y IN ring_carrier k) /\
                              x = tr_schanuel_tensor_price_raw_obj k (L,t)`,
  REWRITE_TAC[rh_tensor_rate_objs; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `x = tr_schanuel_tensor_price_obj_zero (k:A ring):(S)layout#(idx->A)` THENL
   [MAP_EVERY EXISTS_TAC
     [`FST(tr_schanuel_tensor_price_raw_zero (k:A ring):(S)layout#(idx->A))`;
      `SND(tr_schanuel_tensor_price_raw_zero (k:A ring):(S)layout#(idx->A))`] THEN
    ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_ZERO_OBJ; tr_tensor_layout_supp;
      TR_SCHANUEL_TENSOR_PRICE_RAW_ZERO_FMT; SUBSET; IN_ELIM_THM; IN_SING; RING_0] THEN
    MESON_TAC[];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_REP; tr_schanuel_tensor_price_raw;
      tr_schanuel_tensor_price_obj_supp]]);;

let RH_TENSOR_RATE_RES_ZERO_IMP = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)).
        x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_res k (tr_schanuel_tensor_price_obj_zero k) x
        ==> x = tr_schanuel_tensor_price_obj_zero k`,
  MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_NE; TR_SCHANUEL_TENSOR_PRICE_OBJ_ZERO_IN]);;

let RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_LE = prove
 (`!(k:A ring) (s:S->bool) x y.
        x IN rh_tensor_rate_objs k s /\ y IN rh_tensor_rate_objs k s
        ==> (rh_tensor_rate_tensor_class_le k s (rh_tensor_rate_tensor_class k s x)
               (rh_tensor_rate_tensor_class k s y) <=>
             tr_schanuel_tensor_price_obj_res k y x)`,
  ASM_SMT_TAC[rh_tensor_rate_tensor_class_le; RH_TENSOR_RATE_TENSOR_CLASS_EQ;
    RH_TENSOR_RATE_OBJS_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_TRANS]);;

let RH_TENSOR_RATE_TENSOR_CLASS_IN = prove
 (`!(k:A ring) (s:S->bool) x.
        x IN rh_tensor_rate_objs k s
        ==> rh_tensor_rate_tensor_class k s x IN rh_tensor_rate_tensor_classes k s`,
  ASM_SMT_TAC[rh_tensor_rate_tensor_classes; IN_IMAGE]);;

let RH_TENSOR_RATE_TENSOR_CLASS_PARTIAL_ORDER = prove
 (`!(k:A ring) (s:S->bool).
        (!c. c IN rh_tensor_rate_tensor_classes k s
             ==> rh_tensor_rate_tensor_class_le k s c c) /\
        (!c d e. rh_tensor_rate_tensor_class_le k s c d /\
                 rh_tensor_rate_tensor_class_le k s d e
                 ==> rh_tensor_rate_tensor_class_le k s c e) /\
        (!c d. rh_tensor_rate_tensor_class_le k s c d /\
               rh_tensor_rate_tensor_class_le k s d c
               ==> c = d)`,
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THENL
   [MESON_TAC[RH_TENSOR_RATE_TENSOR_CLASS_ONTO; RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_LE;
              TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_REFL; RH_TENSOR_RATE_OBJS_OBJ];
    ALL_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[rh_tensor_rate_tensor_class_le; RH_TENSOR_RATE_TENSOR_CLASS_EQ;
    RH_TENSOR_RATE_OBJS_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_TRANS]);;

let rh_tensor_rate_tensor_class_zero = new_definition
 `rh_tensor_rate_tensor_class_zero (k:A ring) (s:S->bool) =
    rh_tensor_rate_tensor_class k s (tr_schanuel_tensor_price_obj_zero k)`;;

let rh_tensor_rate_tensor_class_one = new_definition
 `rh_tensor_rate_tensor_class_one (k:A ring) (s:S->bool) =
    rh_tensor_rate_tensor_class k s (tr_schanuel_tensor_price_obj_one k)`;;

let rh_tensor_rate_tensor_class_mul = new_definition
 `rh_tensor_rate_tensor_class_mul (k:A ring) (s:S->bool) c d =
    @e. ?x y. x IN rh_tensor_rate_objs k s /\ y IN rh_tensor_rate_objs k s /\
              c = rh_tensor_rate_tensor_class k s x /\
              d = rh_tensor_rate_tensor_class k s y /\
              e = rh_tensor_rate_tensor_class k s (tr_schanuel_tensor_price_obj_mul k x y)`;;

let RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_ZERO = prove
 (`!(k:A ring) (s:S->bool).
        rh_tensor_rate_tensor_class k s (tr_schanuel_tensor_price_obj_zero k) =
        rh_tensor_rate_tensor_class_zero k s`,
  REWRITE_TAC[rh_tensor_rate_tensor_class_zero]);;

let RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_ONE = prove
 (`!(k:A ring) (s:S->bool).
        rh_tensor_rate_tensor_class k s (tr_schanuel_tensor_price_obj_one k) =
        rh_tensor_rate_tensor_class_one k s`,
  REWRITE_TAC[rh_tensor_rate_tensor_class_one]);;

let RH_TENSOR_RATE_TENSOR_CLASS_MUL_WELLDEF = prove
 (`!(k:A ring) (s:S->bool) x y x' y'.
        x IN rh_tensor_rate_objs k s /\ y IN rh_tensor_rate_objs k s /\
        x' IN rh_tensor_rate_objs k s /\ y' IN rh_tensor_rate_objs k s /\
        rh_tensor_rate_tensor_class k s x = rh_tensor_rate_tensor_class k s x' /\
        rh_tensor_rate_tensor_class k s y = rh_tensor_rate_tensor_class k s y'
        ==> rh_tensor_rate_tensor_class k s (tr_schanuel_tensor_price_obj_mul k x y) =
            rh_tensor_rate_tensor_class k s (tr_schanuel_tensor_price_obj_mul k x' y')`,
  ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_EQ; RH_TENSOR_RATE_OBJS_CLAUSES; RH_TENSOR_RATE_OBJS_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_MUL]);;

let RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_MUL = prove
 (`!(k:A ring) (s:S->bool) x y.
        field k /\ x IN rh_tensor_rate_objs k s /\ y IN rh_tensor_rate_objs k s
        ==> rh_tensor_rate_tensor_class k s (tr_schanuel_tensor_price_obj_mul k x y) =
            rh_tensor_rate_tensor_class_mul k s (rh_tensor_rate_tensor_class k s x)
              (rh_tensor_rate_tensor_class k s y)`,
  ASM_SMT_TAC[rh_tensor_rate_tensor_class_mul; RH_TENSOR_RATE_TENSOR_CLASS_MUL_WELLDEF]);;

let RH_TENSOR_RATE_TENSOR_CLASS_NONNEG = prove
 (`!(k:A ring) (s:S->bool) c.
        c IN rh_tensor_rate_tensor_classes k s
        ==> rh_tensor_rate_tensor_class_le k s (rh_tensor_rate_tensor_class_zero k s) c`,
  ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_ONTO; RH_TENSOR_RATE_OBJS_CLAUSES;
    rh_tensor_rate_tensor_class_zero; RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_LE;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_ZERO; RH_TENSOR_RATE_OBJS_OBJ]);;

(* ------------------------------------------------------------------------- *)
(* Down sets and the sum.                                                    *)
(* ------------------------------------------------------------------------- *)

let rh_tensor_rate_tensor_class_down = new_definition
 `rh_tensor_rate_tensor_class_down (k:A ring) (s:S->bool) (M:(S)layout) c =
    {u | (!y. ~(y IN tr_tensor_layout_fmt M) ==> u y = ring_0 k) /\
         (!y. y IN tr_tensor_layout_fmt M ==> u y IN ring_carrier k) /\
         rh_tensor_rate_tensor_class_le k s
           (rh_tensor_rate_tensor_class k s (tr_schanuel_tensor_price_raw_obj k (M,u)))
           c}`;;

let rh_tensor_rate_tensor_class_add = new_definition
 `rh_tensor_rate_tensor_class_add (k:A ring) (s:S->bool) c d =
    @e. e IN rh_tensor_rate_tensor_classes k s /\
        !M:(S)layout.
           tr_tensor_layout_supp M SUBSET s
           ==> rh_tensor_rate_tensor_class_down k s M e =
               {(\y. ring_add k (u y) (v y)) | u,v |
                u IN rh_tensor_rate_tensor_class_down k s M c /\
                v IN rh_tensor_rate_tensor_class_down k s M d}`;;

let rh_tensor_rate_tensor_class_sum = new_definition
 `rh_tensor_rate_tensor_class_sum (k:A ring) (s:S->bool) (J:B->bool) f =
    rh_tensor_rate_semiring_sum (rh_tensor_rate_tensor_class_zero k s)
      (rh_tensor_rate_tensor_class_add k s) J f`;;

let rh_tensor_rate_tensor_class_nat = new_definition
 `rh_tensor_rate_tensor_class_nat (k:A ring) (s:S->bool) n =
    rh_tensor_rate_semiring_nat (rh_tensor_rate_tensor_class_zero k s)
      (rh_tensor_rate_tensor_class_one k s) (rh_tensor_rate_tensor_class_add k s) n`;;

let rh_tensor_rate_tensor_class_pow = new_definition
 `rh_tensor_rate_tensor_class_pow (k:A ring) (s:S->bool) c n =
    rh_tensor_rate_semiring_pow (rh_tensor_rate_tensor_class_one k s)
      (rh_tensor_rate_tensor_class_mul k s) c n`;;

let RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_POW = prove
 (`!(k:A ring) (s:S->bool) x n.
        field k /\ x IN rh_tensor_rate_objs k s
        ==> rh_tensor_rate_tensor_class k s (tr_schanuel_tensor_price_obj_pow k x n) =
            rh_tensor_rate_tensor_class_pow k s (rh_tensor_rate_tensor_class k s x) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_tensor_rate_tensor_class_pow] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_SMT_TAC[rh_tensor_rate_semiring_pow; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0;
    RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_ONE; RH_TENSOR_RATE_OBJS_CLAUSES;
    RH_TENSOR_RATE_OBJS_OBJ; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC;
    RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_MUL]);;

let RH_TENSOR_RATE_DOWN_IN = prove
 (`!(k:A ring) (s:S->bool) (M:(S)layout) c u.
        tr_tensor_layout_supp M SUBSET s /\ u IN rh_tensor_rate_tensor_class_down k s M c
        ==> tr_schanuel_tensor_price_raw_obj k (M,u) IN rh_tensor_rate_objs k s`,
  ASM_SIMP_TAC[rh_tensor_rate_tensor_class_down; IN_ELIM_THM; RH_TENSOR_RATE_OBJS_RAW]);;

let RH_TENSOR_RATE_TENSOR_CLASS_LE_IFF_DOWN = prove
 (`!(k:A ring) (s:S->bool) c d.
        c IN rh_tensor_rate_tensor_classes k s /\ d IN rh_tensor_rate_tensor_classes k s
        ==> (rh_tensor_rate_tensor_class_le k s c d <=>
             !M:(S)layout. tr_tensor_layout_supp M SUBSET s
                 ==> rh_tensor_rate_tensor_class_down k s M c SUBSET
                     rh_tensor_rate_tensor_class_down k s M d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; rh_tensor_rate_tensor_class_down; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_PARTIAL_ORDER];
    DISCH_TAC] THEN
  UNDISCH_TAC `(c:((S)layout#(idx->A))->bool) IN rh_tensor_rate_tensor_classes k s` THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(S)layout#(idx->A)` STRIP_ASSUME_TAC o
    MATCH_MP RH_TENSOR_RATE_TENSOR_CLASS_ONTO) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_TENSOR_RATE_OBJS_REP) THEN
  DISCH_THEN(X_CHOOSE_THEN `L:(S)layout` (X_CHOOSE_THEN `t:idx->A` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `L:(S)layout`) THEN ASM_REWRITE_TAC[SUBSET] THEN
  DISCH_THEN(MP_TAC o SPEC `\y. if y IN tr_tensor_layout_fmt (L:(S)layout) then (t:idx->A) y
                                else ring_0 k`) THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_raw_obj k
                  ((L:(S)layout),(\y. if y IN tr_tensor_layout_fmt L then (t:idx->A) y
                                      else ring_0 k)) =
                tr_schanuel_tensor_price_raw_obj k (L,t)` ASSUME_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_tensor_rate_tensor_class_down; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_PARTIAL_ORDER; RH_TENSOR_RATE_TENSOR_CLASS_IN]);;

let RH_TENSOR_RATE_TENSOR_CLASS_EXT_DOWN = prove
 (`!(k:A ring) (s:S->bool) c d.
        c IN rh_tensor_rate_tensor_classes k s /\ d IN rh_tensor_rate_tensor_classes k s /\
        (!M:(S)layout. tr_tensor_layout_supp M SUBSET s
             ==> rh_tensor_rate_tensor_class_down k s M c =
                 rh_tensor_rate_tensor_class_down k s M d)
        ==> c = d`,
  ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_PARTIAL_ORDER;
    RH_TENSOR_RATE_TENSOR_CLASS_LE_IFF_DOWN]);;

let RH_TENSOR_RATE_TENSOR_CLASS_DOWN_ZERO = prove
 (`!(k:A ring) (s:S->bool) (M:(S)layout).
        field k /\ tr_tensor_layout_supp M SUBSET s
        ==> rh_tensor_rate_tensor_class_down k s M (rh_tensor_rate_tensor_class_zero k s) =
            {(\y. ring_0 k)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_SING] THEN X_GEN_TAC `u:idx->A` THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_OBJS_CLAUSES) THEN STRIP_TAC THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `tr_schanuel_tensor_price_raw_obj k ((M:(S)layout),(u:idx->A)) IN
                  rh_tensor_rate_objs k s` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RH_TENSOR_RATE_DOWN_IN]; ALL_TAC] THEN
    UNDISCH_TAC `(u:idx->A) IN rh_tensor_rate_tensor_class_down (k:A ring) (s:S->bool)
                   (M:(S)layout) (rh_tensor_rate_tensor_class_zero k s)` THEN
    REWRITE_TAC[rh_tensor_rate_tensor_class_down; IN_ELIM_THM] THEN
    ASM_SMT_TAC[rh_tensor_rate_tensor_class_zero; RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_LE;
      RH_TENSOR_RATE_RES_ZERO_IMP; RH_TENSOR_RATE_OBJS_OBJ;
      TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[rh_tensor_rate_tensor_class_down; IN_ELIM_THM; RING_0] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF; rh_tensor_rate_tensor_class_zero;
      RH_TENSOR_RATE_TENSOR_CLASS_PARTIAL_ORDER; RH_TENSOR_RATE_TENSOR_CLASS_IN]]);;

let RH_TENSOR_RATE_LE_RAW_RES = prove
 (`!(k:A ring) (s:S->bool) (L:(S)layout) TT (M:(S)layout) u.
        tr_tensor_layout_supp L SUBSET s /\ tr_tensor_layout_supp M SUBSET s /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!y. y IN tr_tensor_layout_fmt M ==> u y IN ring_carrier k)
        ==> (rh_tensor_rate_tensor_class_le k s
               (rh_tensor_rate_tensor_class k s (tr_schanuel_tensor_price_raw_obj k (M,u)))
               (rh_tensor_rate_tensor_class k s (tr_schanuel_tensor_price_raw_obj k (L,TT))) <=>
             tr_tensor_layout_res k L TT M u)`,
  ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_LE; RH_TENSOR_RATE_OBJS_RAW;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ; tr_schanuel_tensor_price_raw]);;

let RH_TENSOR_RATE_TENSOR_CLASS_DOWN_READS = prove
 (`!(k:A ring) (s:S->bool) (J:B->bool) (L:(S)layout) (t:B->idx->A) (M:(S)layout).
        field k /\ FINITE s /\ ~(s = {}) /\ FINITE J /\
        tr_tensor_layout_supp L SUBSET s /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        (!a. a IN s ==> rh_tensor_rate_reads k J L t a) /\
        tr_tensor_layout_supp M SUBSET s
        ==> rh_tensor_rate_tensor_class_down k s M
              (rh_tensor_rate_tensor_class k s
                 (tr_schanuel_tensor_price_raw_obj k (L,\x. ring_sum k J (\j. t j x)))) =
            {(\y. ring_sum k J (\j. u j y)) | u |
             !j. j IN J
                 ==> u j IN rh_tensor_rate_tensor_class_down k s M
                              (rh_tensor_rate_tensor_class k s
                                 (tr_schanuel_tensor_price_raw_obj k (L,t j)))}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `w:idx->A` THEN
  REWRITE_TAC[rh_tensor_rate_tensor_class_down; IN_ELIM_THM] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:S->bool`; `L:(S)layout`; `\x. ring_sum (k:A ring) (J:B->bool)
                     (\j. (t:B->idx->A) j x)`; `M:(S)layout`; `w:idx->A`]
      RH_TENSOR_RATE_LE_RAW_RES) THEN
    ASM_SIMP_TAC[RING_SUM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:S->bool`; `J:B->bool`; `L:(S)layout`; `M:(S)layout`;
                   `t:B->idx->A`; `w:idx->A`] RH_TENSOR_RATE_READS_RES) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:B->idx->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\j y. if y IN tr_tensor_layout_fmt (M:(S)layout) then (v:B->idx->A) j y
                      else ring_0 (k:A ring)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RH_TENSOR_RATE_RES_CARRIER; RH_TENSOR_RATE_LE_RAW_RES;
        TR_TENSOR_LAYOUT_RES_CONGR];
      REWRITE_TAC[FUN_EQ_THM] THEN ASM_SMT_TAC[RING_SUM_0]];
    DISCH_THEN(X_CHOOSE_THEN `u:B->idx->A` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ_0];
      REWRITE_TAC[RING_SUM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RH_TENSOR_RATE_LE_RAW_RES; RING_SUM] THEN
    MP_TAC(ISPECL [`k:A ring`; `s:S->bool`; `J:B->bool`; `L:(S)layout`; `M:(S)layout`;
                   `t:B->idx->A`; `\y. ring_sum (k:A ring) (J:B->bool) (\j. (u:B->idx->A) j y)`]
      RH_TENSOR_RATE_READS_RES) THEN
    ASM_SMT_TAC[RH_TENSOR_RATE_LE_RAW_RES]]);;

let RH_TENSOR_RATE_DOWN_CARRIER = prove
 (`!(k:A ring) (s:S->bool) (M:(S)layout) c u y.
        u IN rh_tensor_rate_tensor_class_down k s M c ==> u y IN ring_carrier k`,
  REWRITE_TAC[rh_tensor_rate_tensor_class_down; IN_ELIM_THM] THEN ASM_SMT_TAC[RING_0]);;

let RH_TENSOR_RATE_MINK2_LEMMA = prove
 (`!(k:A ring) (i0:B) i1 (D:B->(idx->A)->bool).
        ~(i0 = i1) /\ (!j u y. u IN D j ==> u y IN ring_carrier k)
        ==> {(\y. ring_sum k {i0,i1} (\j. u j y)) | u | !j. j IN {i0,i1} ==> u j IN D j} =
            {(\y. ring_add k (u y) (v y)) | u,v | u IN D i0 /\ v IN D i1}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `w:idx->A` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `u:B->idx->A` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`(u:B->idx->A) i0`; `(u:B->idx->A) i1`] THEN
    ASM_SMT_TAC[RING_SUM_2];
    DISCH_THEN(X_CHOOSE_THEN `u:idx->A` (X_CHOOSE_THEN `v:idx->A` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `\j:B. if j = i0 then (u:idx->A) else v` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `j:B` THEN STRIP_TAC THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[RING_SUM_2]]]);;

let RH_TENSOR_RATE_IXN01 = prove
 (`~(Ixn 0 = Ixn 1)`,
  REWRITE_TAC[injectivity "idx"; ARITH_EQ]);;

let RH_TENSOR_RATE_TENSOR_CLASS_EXISTS_ADD = prove
 (`!(k:A ring) (s:S->bool) c d.
        field k /\ FINITE s /\ ~(s = {}) /\
        c IN rh_tensor_rate_tensor_classes k s /\ d IN rh_tensor_rate_tensor_classes k s
        ==> ?e. e IN rh_tensor_rate_tensor_classes k s /\
                !M:(S)layout.
                   tr_tensor_layout_supp M SUBSET s
                   ==> rh_tensor_rate_tensor_class_down k s M e =
                       {(\y. ring_add k (u y) (v y)) | u,v |
                        u IN rh_tensor_rate_tensor_class_down k s M c /\
                        v IN rh_tensor_rate_tensor_class_down k s M d}`,
  REPEAT STRIP_TAC THEN
   MP_TAC(SPEC_ALL RH_TENSOR_RATE_READING_RULES) THEN
   ASM_REWRITE_TAC[rh_tensor_rate_reading_rules] THEN
   DISCH_THEN(MP_TAC o SPECL [`{Ixn 0, Ixn 1}`;
       `\j:idx. if j = Ixn 0 then (c:((S)layout#(idx->A))->bool) else d`] o
     CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
   ANTS_TAC THENL
    [ASM_SMT_TAC[FINITE_INSERT; FINITE_EMPTY]; ALL_TAC] THEN
   DISCH_THEN(X_CHOOSE_THEN `L:(S)layout` (X_CHOOSE_THEN `t:idx->idx->A` STRIP_ASSUME_TAC)) THEN
   EXISTS_TAC `rh_tensor_rate_tensor_class k s
     (tr_schanuel_tensor_price_raw_obj k ((L:(S)layout),
        (\x. ring_sum (k:A ring) {Ixn 0, Ixn 1} (\j. (t:idx->idx->A) j x))))` THEN
   ASM_SIMP_TAC[RH_TENSOR_RATE_TENSOR_CLASS_IN; RH_TENSOR_RATE_OBJS_RAW; RING_SUM;
     RH_TENSOR_RATE_TENSOR_CLASS_DOWN_READS; FINITE_INSERT; FINITE_EMPTY;
     RH_TENSOR_RATE_MINK2_LEMMA; RH_TENSOR_RATE_IXN01; RH_TENSOR_RATE_DOWN_CARRIER; IN_INSERT]);;

let RH_TENSOR_RATE_TENSOR_CLASS_DOWN_ADD = prove
 (`!(k:A ring) (s:S->bool) (M:(S)layout) c d.
        field k /\ FINITE s /\ ~(s = {}) /\ tr_tensor_layout_supp M SUBSET s /\
        c IN rh_tensor_rate_tensor_classes k s /\ d IN rh_tensor_rate_tensor_classes k s
        ==> rh_tensor_rate_tensor_class_add k s c d IN rh_tensor_rate_tensor_classes k s /\
            rh_tensor_rate_tensor_class_down k s M (rh_tensor_rate_tensor_class_add k s c d) =
            {(\y. ring_add k (u y) (v y)) | u,v |
             u IN rh_tensor_rate_tensor_class_down k s M c /\
             v IN rh_tensor_rate_tensor_class_down k s M d}`,
  ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_EXISTS_ADD; GSYM rh_tensor_rate_tensor_class_add]);;

let RH_TENSOR_RATE_TENSOR_CLASS_ADD_IN = prove
 (`!(k:A ring) (s:S->bool) c d.
        field k /\ FINITE s /\ ~(s = {}) /\
        c IN rh_tensor_rate_tensor_classes k s /\ d IN rh_tensor_rate_tensor_classes k s
        ==> rh_tensor_rate_tensor_class_add k s c d IN rh_tensor_rate_tensor_classes k s`,
  ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_EXISTS_ADD; GSYM rh_tensor_rate_tensor_class_add]);;

let RH_TENSOR_RATE_MINK_INSERT_LEMMA = prove
 (`!(k:A ring) (h:B) Ts (D:B->(idx->A)->bool).
        FINITE Ts /\ ~(h IN Ts) /\ (!j u y. u IN D j ==> u y IN ring_carrier k)
        ==> {(\y. ring_add k (u y) (v y)) | u,v |
             u IN D h /\
             v IN {(\y. ring_sum k Ts (\j. w j y)) | w | !j. j IN Ts ==> w j IN D j}} =
            {(\y. ring_sum k (h INSERT Ts) (\j. w j y)) | w |
             !j. j IN h INSERT Ts ==> w j IN D j}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `z:idx->A` THEN ASM_SIMP_TAC[RING_SUM_CLAUSES] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    EXISTS_TAC `\j:B. if j = h then (u:idx->A) else w j` THEN
    REWRITE_TAC[IN_INSERT] THEN CONJ_TAC THENL
     [X_GEN_TAC `j:B` THEN ASM_CASES_TAC `j:B = h` THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:idx` THEN
      COND_CASES_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
      ASM_SMT_TAC[]];
    ASM_SMT_TAC[]]);;

let RH_TENSOR_RATE_DOWN_ITLIST_LEMMA = prove
 (`!(k:A ring) (s:S->bool) (f:B->((S)layout#(idx->A))->bool) l.
        field k /\ FINITE s /\ ~(s = {}) /\
        CARD (set_of_list l) = LENGTH l /\
        (!j. MEM j l ==> f j IN rh_tensor_rate_tensor_classes k s)
        ==> ITLIST (\j a. rh_tensor_rate_tensor_class_add k s (f j) a) l
              (rh_tensor_rate_tensor_class_zero k s) IN rh_tensor_rate_tensor_classes k s /\
            !M:(S)layout.
               tr_tensor_layout_supp M SUBSET s
               ==> rh_tensor_rate_tensor_class_down k s M
                     (ITLIST (\j a. rh_tensor_rate_tensor_class_add k s (f j) a) l
                        (rh_tensor_rate_tensor_class_zero k s)) =
                   {(\y. ring_sum k (set_of_list l) (\j. u j y)) | u |
                    !j. j IN set_of_list l
                        ==> u j IN rh_tensor_rate_tensor_class_down k s M (f j)}`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [ASM_SMT_TAC[ITLIST; set_of_list; RING_SUM_CLAUSES;
     rh_tensor_rate_tensor_class_zero; RH_TENSOR_RATE_TENSOR_CLASS_IN; RH_TENSOR_RATE_OBJS_CLAUSES;
     RH_TENSOR_RATE_TENSOR_CLASS_DOWN_ZERO];
    ALL_TAC] THEN
  REWRITE_TAC[ITLIST; set_of_list; LENGTH; MEM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((h:B) IN set_of_list t) /\ CARD (set_of_list t) = LENGTH (t:B list)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_SET_OF_LIST_LE; CARD_CLAUSES; FINITE_SET_OF_LIST]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  ASM_SIMP_TAC[RH_TENSOR_RATE_TENSOR_CLASS_ADD_IN] THEN
  X_GEN_TAC `M:(S)layout` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_TENSOR_RATE_TENSOR_CLASS_DOWN_ADD] THEN
  MATCH_MP_TAC RH_TENSOR_RATE_MINK_INSERT_LEMMA THEN
  ASM_SMT_TAC[FINITE_SET_OF_LIST; RH_TENSOR_RATE_DOWN_CARRIER]);;

let RH_TENSOR_RATE_TENSOR_CLASS_SUM_IN = prove
 (`!(k:A ring) (s:S->bool) (J:B->bool) f.
        field k /\ FINITE s /\ ~(s = {}) /\ FINITE J /\
        (!j. j IN J ==> f j IN rh_tensor_rate_tensor_classes k s)
        ==> rh_tensor_rate_tensor_class_sum k s J f IN rh_tensor_rate_tensor_classes k s`,
  ASM_SIMP_TAC[rh_tensor_rate_tensor_class_sum; rh_tensor_rate_semiring_sum;
    RH_TENSOR_RATE_DOWN_ITLIST_LEMMA; SET_OF_LIST_OF_SET; LENGTH_LIST_OF_SET; MEM_LIST_OF_SET]);;

let RH_TENSOR_RATE_TENSOR_CLASS_DOWN_SUM = prove
 (`!(k:A ring) (s:S->bool) (M:(S)layout) (J:B->bool) f.
        field k /\ FINITE s /\ ~(s = {}) /\ tr_tensor_layout_supp M SUBSET s /\
        FINITE J /\ (!j. j IN J ==> f j IN rh_tensor_rate_tensor_classes k s)
        ==> rh_tensor_rate_tensor_class_down k s M (rh_tensor_rate_tensor_class_sum k s J f) =
            {(\y. ring_sum k J (\j. u j y)) | u |
             !j. j IN J ==> u j IN rh_tensor_rate_tensor_class_down k s M (f j)}`,
  ASM_SIMP_TAC[rh_tensor_rate_tensor_class_sum; rh_tensor_rate_semiring_sum;
    RH_TENSOR_RATE_DOWN_ITLIST_LEMMA; SET_OF_LIST_OF_SET; LENGTH_LIST_OF_SET; MEM_LIST_OF_SET]);;

let RH_TENSOR_RATE_TENSOR_CLASS_DIRECT = prove
 (`!(k:A ring) (s:S->bool) (J:B->bool) (L:(S)layout) (t:B->idx->A).
        field k /\ FINITE s /\ ~(s = {}) /\ FINITE J /\
        tr_tensor_layout_supp L SUBSET s /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        (!a. a IN s ==> rh_tensor_rate_reads k J L t a)
        ==> rh_tensor_rate_tensor_class k s
              (tr_schanuel_tensor_price_raw_obj k (L,\x. ring_sum k J (\j. t j x))) =
            rh_tensor_rate_tensor_class_sum k s J
              (\j. rh_tensor_rate_tensor_class k s
                     (tr_schanuel_tensor_price_raw_obj k (L,t j)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `s:S->bool`] RH_TENSOR_RATE_TENSOR_CLASS_EXT_DOWN) THEN
  SUBGOAL_THEN `!j. j IN (J:B->bool)
                    ==> rh_tensor_rate_tensor_class k s
                          (tr_schanuel_tensor_price_raw_obj k ((L:(S)layout),(t:B->idx->A) j))
                        IN rh_tensor_rate_tensor_classes (k:A ring) (s:S->bool)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_IN; RH_TENSOR_RATE_OBJS_RAW]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_TENSOR_RATE_TENSOR_CLASS_SUM_IN; RH_TENSOR_RATE_TENSOR_CLASS_IN;
    RH_TENSOR_RATE_OBJS_RAW; RING_SUM; RH_TENSOR_RATE_TENSOR_CLASS_DOWN_READS;
    RH_TENSOR_RATE_TENSOR_CLASS_DOWN_SUM]);;

let RH_TENSOR_RATE_TENSOR_CLASS_ADD_REP = prove
 (`!(k:A ring) (s:S->bool) (L:(S)layout) (t:idx->idx->A) i0 i1.
        field k /\ FINITE s /\ ~(s = {}) /\ ~(i0 = i1) /\ tr_tensor_layout_supp L SUBSET s /\
        (!j x. j IN {i0,i1} /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        (!a. a IN s ==> rh_tensor_rate_reads k {i0,i1} L t a)
        ==> rh_tensor_rate_tensor_class_add k s
              (rh_tensor_rate_tensor_class k s (tr_schanuel_tensor_price_raw_obj k (L,t i0)))
              (rh_tensor_rate_tensor_class k s (tr_schanuel_tensor_price_raw_obj k (L,t i1))) =
            rh_tensor_rate_tensor_class k s
              (tr_schanuel_tensor_price_raw_obj k (L,\x. ring_sum k {i0,i1} (\j. t j x)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `s:S->bool`] RH_TENSOR_RATE_TENSOR_CLASS_EXT_DOWN) THEN
  SUBGOAL_THEN `!j. j IN {i0,i1}
                    ==> rh_tensor_rate_tensor_class k s
                          (tr_schanuel_tensor_price_raw_obj k ((L:(S)layout),(t:idx->idx->A) j))
                        IN rh_tensor_rate_tensor_classes (k:A ring) (s:S->bool)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_IN; RH_TENSOR_RATE_OBJS_RAW]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_INSERT; RH_TENSOR_RATE_TENSOR_CLASS_IN;
    RH_TENSOR_RATE_OBJS_RAW; RING_SUM; RH_TENSOR_RATE_TENSOR_CLASS_DOWN_ADD;
    RH_TENSOR_RATE_TENSOR_CLASS_DOWN_READS; FINITE_INSERT; FINITE_EMPTY;
    RH_TENSOR_RATE_MINK2_LEMMA; RH_TENSOR_RATE_DOWN_CARRIER]);;

let RH_TENSOR_RATE_TENSOR_CLASS_PROD_RAW = prove
 (`!(k:A ring) (s:S->bool) (L:(S)layout) (M:(S)layout) t u.
        field k /\ tr_tensor_layout_supp L SUBSET s /\ tr_tensor_layout_supp M SUBSET s /\
        (!x. x IN tr_tensor_layout_fmt L ==> t x IN ring_carrier k) /\
        (!y. y IN tr_tensor_layout_fmt M ==> u y IN ring_carrier k)
        ==> rh_tensor_rate_tensor_class k s
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_tensor_layout_prod L M,tr_tensor_tmul k t u)) =
            rh_tensor_rate_tensor_class_mul k s
              (rh_tensor_rate_tensor_class k s (tr_schanuel_tensor_price_raw_obj k (L,t)))
              (rh_tensor_rate_tensor_class k s (tr_schanuel_tensor_price_raw_obj k (M,u)))`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw_prod; TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ;
    tr_schanuel_tensor_price_raw; RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_MUL;
    RH_TENSOR_RATE_OBJS_RAW]);;

let RH_TENSOR_RATE_READS_TMUL = prove
 (`!(k:A ring) (J:B->bool) (Lr:(S)layout) (L:(S)layout) tr t a.
        rh_tensor_rate_reads k J L t a /\
        (!x. x IN tr_tensor_layout_fmt Lr ==> tr x IN ring_carrier k)
        ==> rh_tensor_rate_reads k J (tr_tensor_layout_prod Lr L)
              (\j. tr_tensor_tmul k tr (t j)) a`,
  ASM_SMT_TAC[rh_tensor_rate_reads; TR_TENSOR_TMUL_APPLY; TR_TENSOR_LAYOUT_REL_PROD;
    TR_TENSOR_LAYOUT_REL_IN; RING_MUL_RZERO]);;

let RH_TENSOR_RATE_MINK_SYM = prove
 (`!(k:A ring) (D1:(idx->A)->bool) D2.
        (!u y. u IN D1 ==> u y IN ring_carrier k) /\
        (!u y. u IN D2 ==> u y IN ring_carrier k)
        ==> {(\y. ring_add k (u y) (v y)) | u,v | u IN D1 /\ v IN D2} =
            {(\y. ring_add k (u y) (v y)) | u,v | u IN D2 /\ v IN D1}`,
  ASM_SMT_TAC[RING_ADD_SYM]);;

let RH_TENSOR_RATE_MINK_ASSOC = prove
 (`!(k:A ring) (D1:(idx->A)->bool) D2 D3.
        (!u y. u IN D1 ==> u y IN ring_carrier k) /\
        (!u y. u IN D2 ==> u y IN ring_carrier k) /\
        (!u y. u IN D3 ==> u y IN ring_carrier k)
        ==> {(\y. ring_add k (u y) (v y)) | u,v | u IN D1 /\
              v IN {(\y. ring_add k (u y) (v y)) | u,v | u IN D2 /\ v IN D3}} =
            {(\y. ring_add k (u y) (v y)) | u,v |
              u IN {(\y. ring_add k (u y) (v y)) | u,v | u IN D1 /\ v IN D2} /\ v IN D3}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `w:idx->A` THEN EQ_TAC THEN ASM_SMT_TAC[RING_ADD_ASSOC]);;

let RH_TENSOR_RATE_MINK_ZERO = prove
 (`!(k:A ring) (D:(idx->A)->bool).
        (!u y. u IN D ==> u y IN ring_carrier k)
        ==> {(\y. ring_add k (u y) (v y)) | u,v | u IN {(\y. ring_0 k)} /\ v IN D} = D`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `w:idx->A` THEN EQ_TAC THENL
   [ASM_SMT_TAC[FUN_EQ_THM; RING_ADD_LZERO];
    ASM_SMT_TAC[RING_ADD_LZERO]]);;

let RH_TENSOR_RATE_TENSOR_CLASS_DISTRIB = prove
 (`!(k:A ring) (s:S->bool) c d e.
        field k /\ FINITE s /\ ~(s = {}) /\
        c IN rh_tensor_rate_tensor_classes k s /\ d IN rh_tensor_rate_tensor_classes k s /\
        e IN rh_tensor_rate_tensor_classes k s
        ==> rh_tensor_rate_tensor_class_mul k s c (rh_tensor_rate_tensor_class_add k s d e) =
            rh_tensor_rate_tensor_class_add k s (rh_tensor_rate_tensor_class_mul k s c d)
              (rh_tensor_rate_tensor_class_mul k s c e)`,
  REPEAT STRIP_TAC THEN
   MP_TAC(SPEC_ALL RH_TENSOR_RATE_READING_RULES) THEN
   ASM_REWRITE_TAC[rh_tensor_rate_reading_rules] THEN
   DISCH_THEN(MP_TAC o SPECL [`{Ixn 0, Ixn 1}`;
       `\j:idx. if j = Ixn 0 then (d:((S)layout#(idx->A))->bool) else e`] o
     CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
   ANTS_TAC THENL
    [ASM_SMT_TAC[FINITE_INSERT; FINITE_EMPTY]; ALL_TAC] THEN
   DISCH_THEN(X_CHOOSE_THEN `L:(S)layout` (X_CHOOSE_THEN `t:idx->idx->A` STRIP_ASSUME_TAC)) THEN
   FIRST_ASSUM(MP_TAC o SPEC `Ixn 0`) THEN FIRST_ASSUM(MP_TAC o SPEC `Ixn 1`) THEN
   REWRITE_TAC[IN_INSERT; RH_TENSOR_RATE_IXN01] THEN
   REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
   UNDISCH_TAC `(c:((S)layout#(idx->A))->bool) IN rh_tensor_rate_tensor_classes k s` THEN
   DISCH_THEN(X_CHOOSE_THEN `x0:(S)layout#(idx->A)` STRIP_ASSUME_TAC o
     MATCH_MP RH_TENSOR_RATE_TENSOR_CLASS_ONTO) THEN
   FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
   FIRST_X_ASSUM(MP_TAC o MATCH_MP RH_TENSOR_RATE_OBJS_REP) THEN
   DISCH_THEN(X_CHOOSE_THEN `Lr:(S)layout` (X_CHOOSE_THEN `tr:idx->A` STRIP_ASSUME_TAC)) THEN
   FIRST_X_ASSUM SUBST1_TAC THEN
   ASM_SIMP_TAC[RH_TENSOR_RATE_TENSOR_CLASS_ADD_REP; RH_TENSOR_RATE_IXN01;
     GSYM RH_TENSOR_RATE_TENSOR_CLASS_PROD_RAW; RING_SUM; IN_INSERT] THEN
   MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `s:S->bool`; `tr_tensor_layout_prod (Lr:(S)layout) L`;
                  `\j. tr_tensor_tmul (k:A ring) (tr:idx->A) ((t:idx->idx->A) j)`;
                  `Ixn 0`; `Ixn 1`] RH_TENSOR_RATE_TENSOR_CLASS_ADD_REP)) THEN
   REWRITE_TAC[RH_TENSOR_RATE_IXN01] THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
      [ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_PROD];
       ASM_SMT_TAC[RH_TENSOR_RATE_IXFST_IN_PROD; TR_TENSOR_TMUL_APPLY; RING_MUL];
       REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_TENSOR_RATE_READS_TMUL THEN ASM_SIMP_TAC[]];
     DISCH_THEN SUBST1_TAC THEN
   AP_TERM_TAC THEN
   MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR THEN
   ASM_SIMP_TAC[RH_TENSOR_RATE_IXFST_IN_PROD; TR_TENSOR_TMUL_APPLY; RING_SUM_LMUL; FINITE_INSERT;
     FINITE_EMPTY]]);;

(* ------------------------------------------------------------------------- *)
(* The ordered commutative semiring.                                         *)
(* ------------------------------------------------------------------------- *)

let RH_TENSOR_RATE_CLASS_ELIM_TAC v =
  FIRST_X_ASSUM(X_CHOOSE_THEN v (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) o
    MATCH_MP RH_TENSOR_RATE_TENSOR_CLASS_ONTO);;

let RH_TENSOR_RATE_TENSOR_CLASS_MUL_IN = prove
 (`!(k:A ring) (s:S->bool) c d.
        field k /\ c IN rh_tensor_rate_tensor_classes k s /\
        d IN rh_tensor_rate_tensor_classes k s
        ==> rh_tensor_rate_tensor_class_mul k s c d IN rh_tensor_rate_tensor_classes k s`,
  REPEAT STRIP_TAC THEN
  RH_TENSOR_RATE_CLASS_ELIM_TAC `y:(S)layout#(idx->A)` THEN
  RH_TENSOR_RATE_CLASS_ELIM_TAC `x:(S)layout#(idx->A)` THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_MUL; RH_TENSOR_RATE_TENSOR_CLASS_IN;
    RH_TENSOR_RATE_OBJS_CLAUSES]);;

let RH_TENSOR_RATE_TENSOR_CLASS_COMM_SEMIRING = prove
 (`!(k:A ring) (s:S->bool).
        field k /\ FINITE s /\ ~(s = {})
        ==> rh_tensor_rate_comm_semiring (rh_tensor_rate_tensor_classes k s)
              (rh_tensor_rate_tensor_class_zero k s) (rh_tensor_rate_tensor_class_one k s)
              (rh_tensor_rate_tensor_class_add k s) (rh_tensor_rate_tensor_class_mul k s)`,
  let EXT_TAC thl th =
    MATCH_MP_TAC(ISPECL [`k:A ring`; `s:S->bool`] RH_TENSOR_RATE_TENSOR_CLASS_EXT_DOWN) THEN
    ASM_SIMP_TAC[RH_TENSOR_RATE_TENSOR_CLASS_ADD_IN] THEN
    X_GEN_TAC `M:(S)layout` THEN DISCH_TAC THEN
    ASM_SIMP_TAC(RH_TENSOR_RATE_TENSOR_CLASS_DOWN_ADD::
                 RH_TENSOR_RATE_TENSOR_CLASS_ADD_IN::thl) THEN
    MATCH_MP_TAC th THEN ASM_MESON_TAC[]
  and MUL_TAC vl defs th =
    MAP_EVERY RH_TENSOR_RATE_CLASS_ELIM_TAC vl THEN REWRITE_TAC defs THEN
    ASM_SIMP_TAC[GSYM RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_MUL] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC th THEN ASM_MESON_TAC[RH_TENSOR_RATE_OBJS_OBJ] in
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_tensor_rate_comm_semiring] THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_OBJS_CLAUSES) THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_tensor_rate_tensor_class_zero k s IN
                  rh_tensor_rate_tensor_classes (k:A ring) (s:S->bool) /\
                rh_tensor_rate_tensor_class_one k s IN rh_tensor_rate_tensor_classes k s`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rh_tensor_rate_tensor_class_zero; rh_tensor_rate_tensor_class_one] THEN
    CONJ_TAC THEN MATCH_MP_TAC RH_TENSOR_RATE_TENSOR_CLASS_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_TENSOR_RATE_TENSOR_CLASS_ADD_IN; RH_TENSOR_RATE_TENSOR_CLASS_MUL_IN] THEN
  SUBGOAL_THEN `!M:(S)layout c u y. c IN rh_tensor_rate_tensor_classes (k:A ring) s /\
                  u IN rh_tensor_rate_tensor_class_down k s M c ==> u y IN ring_carrier k`
  ASSUME_TAC THENL [MESON_TAC[RH_TENSOR_RATE_DOWN_CARRIER]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`c:((S)layout#(idx->A))->bool`; `d:((S)layout#(idx->A))->bool`] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [EXT_TAC [] RH_TENSOR_RATE_MINK_SYM;
      MUL_TAC [`y:(S)layout#(idx->A)`; `x:(S)layout#(idx->A)`] []
        TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_SYM];
    MAP_EVERY X_GEN_TAC [`c:((S)layout#(idx->A))->bool`; `d:((S)layout#(idx->A))->bool`;
                         `f:((S)layout#(idx->A))->bool`] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [EXT_TAC [] RH_TENSOR_RATE_MINK_ASSOC;
      MUL_TAC [`z:(S)layout#(idx->A)`; `y:(S)layout#(idx->A)`; `x:(S)layout#(idx->A)`] []
        TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_ASSOC;
      MATCH_MP_TAC RH_TENSOR_RATE_TENSOR_CLASS_DISTRIB THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `c:((S)layout#(idx->A))->bool` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [EXT_TAC [RH_TENSOR_RATE_TENSOR_CLASS_DOWN_ZERO] RH_TENSOR_RATE_MINK_ZERO;
      MUL_TAC [`x:(S)layout#(idx->A)`] [rh_tensor_rate_tensor_class_one]
        TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID;
      MUL_TAC [`x:(S)layout#(idx->A)`] [rh_tensor_rate_tensor_class_zero]
        TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LZERO]]);;

let RH_TENSOR_RATE_TENSOR_CLASS_ADD_LE_ADD = prove
 (`!(k:A ring) (s:S->bool) c d e.
        field k /\ FINITE s /\ ~(s = {}) /\
        c IN rh_tensor_rate_tensor_classes k s /\ d IN rh_tensor_rate_tensor_classes k s /\
        e IN rh_tensor_rate_tensor_classes k s /\
        rh_tensor_rate_tensor_class_le k s c d
        ==> rh_tensor_rate_tensor_class_le k s (rh_tensor_rate_tensor_class_add k s c e)
              (rh_tensor_rate_tensor_class_add k s d e)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_TENSOR_RATE_TENSOR_CLASS_LE_IFF_DOWN; RH_TENSOR_RATE_TENSOR_CLASS_ADD_IN] THEN
  X_GEN_TAC `M:(S)layout` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_TENSOR_RATE_TENSOR_CLASS_DOWN_ADD] THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_LE_IFF_DOWN]);;
