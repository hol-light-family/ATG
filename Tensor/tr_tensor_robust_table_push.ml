(* ========================================================================= *)
(* Pushing tables through routing kernels. A table is controlled if the      *)
(* row entries are bounded by weights on the fibers of a code whose fibers   *)
(* are confusable, the weights of each row summing to the archimedean bound; *)
(* control survives powers and bounds sums over separated sets. Pushing a    *)
(* table through a kernel keeps divisibility, gives the archimedean bound    *)
(* for a controlled table and a route, and carries the zero-one total of     *)
(* the ideal inputs to the zero-one total of the outputs. The input table    *)
(* of the robust price proof (tr_tensor_robust_table_split_table) splits a   *)
(* zero-one tensor Y close to Z + D in two rows and three columns; it is     *)
(* divisible and controlled.                                                 *)
(*                                                                           *)
(*   tr_tensor_robust_table_controlled Ir J X Tb r  Tb is controlled with    *)
(*                                                  respect to r             *)
(*   tr_tensor_robust_table_push X Tb ok            the push of Tb through   *)
(*                                                  the kernel ok            *)
(*   tr_tensor_robust_table_split_table Y Z D n b d the input table          *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_robust_table.ml and             *)
(* Tensor/tr_tensor_robust_amplifier_spec.ml): tables are                    *)
(* (B,C)tr_tensor_robust_table with rows of type B and columns of type C,    *)
(* the rows and columns in use are finite sets Ir:B->bool and J:C->bool,     *)
(* the format is a set X of idx, given explicitly to                         *)
(* tr_tensor_robust_table_controlled and tr_tensor_robust_table_push.        *)
(* Kernels are ok:idx->bool on the codes ixpair x y.                         *)
(* - tr_tensor_robust_table_controlled: there are a finite set Cs of idx     *)
(*   codes with code mapping X into Cs and weights w:B->idx->real;           *)
(*   TR_TENSOR_ROBUST_TABLE_CONTROLLED_INTRO accepts codes of any type. The  *)
(*   quantifiers range over Ir, Cs and X.                                    *)
(* - TR_TENSOR_ROBUST_TABLE_CONTROLLED_POWER: the power over a finite set K  *)
(*   of any type with rows and columns cartesian_product K, format ixpi K,   *)
(*   as TR_TENSOR_ROBUST_TABLE_POWER_ROW; the relation of the power compares *)
(*   the coordinates ixapp K x k for k IN K.                                 *)
(* - tr_tensor_robust_table_push: the sum over the format is vsum X; the     *)
(*   push leaves the components a and d as they are                          *)
(*   (TR_TENSOR_ROBUST_TABLE_PUSH_FIELDS).                                   *)
(*   TR_TENSOR_ROBUST_TABLE_CONTROLLED_PUSH_ARCH and                         *)
(*   TR_TENSOR_ROBUST_TABLE_PUSH_TOTAL_ROUTE take the input format X = the   *)
(*   format of L and conclude on the format of M.                            *)
(* - tr_tensor_robust_table_split_table: the rows have type bool and the     *)
(*   columns type (bool)option (F unmarked, T marked; NONE, SOME F, SOME T), *)
(*   the row and column sets are (:bool) and (:bool option), the latter      *)
(*   described by TR_TENSOR_ROBUST_TABLE_UNIV_BOOL_OPTION. The hypotheses    *)
(*   on all points x are stated on the format X, with FINITE X.              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_tensor_robust_table.ml";;
needs "Tensor/tr_tensor_robust_amplifier_spec.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Controlled tables.                                                        *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_robust_table_controlled = new_definition
 `tr_tensor_robust_table_controlled (Ir:B->bool) (J:C->bool) (X:idx->bool)
     (Tb:(B,C)tr_tensor_robust_table) (r:idx->idx->bool) <=>
    ?(Cs:idx->bool) (code:idx->idx) (w:B->idx->real).
      FINITE Cs /\ (!x. x IN X ==> code x IN Cs) /\
      (!x y. x IN X /\ y IN X /\ code x = code y ==> r x y) /\
      (!i c. i IN Ir /\ c IN Cs ==> &0 <= w i c) /\
      (!i x. i IN Ir /\ x IN X
             ==> norm(tr_tensor_robust_table_row J Tb i x) <= w i (code x)) /\
      (!i. i IN Ir
           ==> sum Cs (w i) <= &2 rpow (--(tr_tensor_robust_table_a Tb i)))`;;

let TR_TENSOR_ROBUST_TABLE_BIJ_INVERSE_LEMMA = prove
 (`!(f:A->B) s t.
        BIJ f s t
        ==> ?g. (!y. y IN t ==> g y IN s /\ f (g y) = y) /\
                (!x. x IN s ==> g (f x) = x)`,
  MATCH_ACCEPT_TAC TR_TENSOR_FLAT_PROFILE_BIJ_INVERSE);;

let TR_TENSOR_ROBUST_TABLE_SUM_CARTESIAN_LEMMA = prove
 (`!(K:D->bool) (t:D->E->bool) (g:D->E->real).
        FINITE K /\ (!k. k IN K ==> FINITE (t k))
        ==> sum (cartesian_product K t) (\mu. product K (\k. g k (mu k))) =
            product K (\k. sum (t k) (g k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`real_ring`; `K:D->bool`; `t:D->E->bool`; `g:D->E->real`]
    RING_SUM_PRODUCT_CARTESIAN_PRODUCT) THEN
  ASM_REWRITE_TAC[REAL_RING_SUM; REAL_RING_PRODUCT; REAL_RING_CLAUSES; IN_UNIV]);;

let TR_TENSOR_ROBUST_TABLE_PRODUCT_RPOW_LEMMA = prove
 (`!(s:D->bool) f.
        FINITE s ==> product s (\i. &2 rpow f i) = &2 rpow sum s f`,
  SIMP_TAC[TR_TENSOR_ROBUST_TABLE_RPOW_SUM_LEMMA]);;

let TR_TENSOR_ROBUST_TABLE_CONTROLLED_INTRO = prove
 (`!(Ir:B->bool) (J:C->bool) X (Tb:(B,C)tr_tensor_robust_table) r
    (Cs:D->bool) (code:idx->D) (w:B->D->real).
      FINITE Cs /\ (!x. x IN X ==> code x IN Cs) /\
      (!x y. x IN X /\ y IN X /\ code x = code y ==> r x y) /\
      (!i c. i IN Ir /\ c IN Cs ==> &0 <= w i c) /\
      (!i x. i IN Ir /\ x IN X
             ==> norm(tr_tensor_robust_table_row J Tb i x) <= w i (code x)) /\
      (!i. i IN Ir
           ==> sum Cs (w i) <= &2 rpow (--(tr_tensor_robust_table_a Tb i)))
      ==> tr_tensor_robust_table_controlled Ir J X Tb r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `e:idx->D` o MATCH_MP TR_TENSOR_ENUM_LEMMA) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `e':D->idx` STRIP_ASSUME_TAC o
    MATCH_MP TR_TENSOR_ROBUST_TABLE_BIJ_INVERSE_LEMMA) THEN
  REWRITE_TAC[tr_tensor_robust_table_controlled] THEN
  MAP_EVERY EXISTS_TAC
   [`ixnums (CARD (Cs:D->bool))`; `\x. (e':D->idx) ((code:idx->D) x)`;
    `\i c'. (w:B->D->real) i ((e:idx->D) c')`] THEN
  REWRITE_TAC[TR_BASIC_FINITE_IXNUMS] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[BIJ; INJ];
    ASM_SMT_TAC[];
    X_GEN_TAC `i:B` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `sum (Cs:D->bool) ((w:B->D->real) i)` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    SUBGOAL_THEN `Cs = IMAGE (e:idx->D) (ixnums (CARD (Cs:D->bool)))` MP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [BIJ]) THEN
      REWRITE_TAC[INJ; SURJ] THEN SET_TAC[];
      DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [th])] THEN
    ASM_SMT_TAC[SUM_IMAGE; o_DEF]]);;

let TR_TENSOR_ROBUST_TABLE_CONTROLLED_POWER = prove
 (`!(Ir:B->bool) (J:C->bool) X (Tb:(B,C)tr_tensor_robust_table) r (K:D->bool).
        FINITE K /\ FINITE J /\ tr_tensor_robust_table_controlled Ir J X Tb r
        ==> tr_tensor_robust_table_controlled
              (cartesian_product K (\k. Ir)) (cartesian_product K (\k. J))
              (ixpi K (\k. X)) (tr_tensor_robust_table_power K Tb)
              (\x y. !k. k IN K ==> r (ixapp K x k) (ixapp K y k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `Cs:idx->bool` (X_CHOOSE_THEN `code:idx->idx`
    (X_CHOOSE_THEN `w:B->idx->real` STRIP_ASSUME_TAC)) o
    GEN_REWRITE_RULE I [tr_tensor_robust_table_controlled]) THEN
  MATCH_MP_TAC(ISPECL
   [`cartesian_product (K:D->bool) (\k. Ir:B->bool)`;
    `cartesian_product (K:D->bool) (\k. J:C->bool)`;
    `ixpi (K:D->bool) (\k. X:idx->bool)`;
    `tr_tensor_robust_table_power (K:D->bool) (Tb:(B,C)tr_tensor_robust_table)`;
    `\x y. !k. k IN K ==> (r:idx->idx->bool) (ixapp (K:D->bool) x k) (ixapp K y k)`;
    `cartesian_product (K:D->bool) (\k. Cs:idx->bool)`;
    `\x. RESTRICTION (K:D->bool) (\k. (code:idx->idx) (ixapp K x k))`;
    `\(i:D->B) (c:D->idx). product K (\k. (w:B->idx->real) (i k) (c k))`]
   TR_TENSOR_ROBUST_TABLE_CONTROLLED_INTRO) THEN
  BETA_TAC THEN
  SUBGOAL_THEN `!x k. x IN ixpi K (\k:D. X) /\ k IN K ==> ixapp K x k IN X`
  ASSUME_TAC THENL [ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_CARTESIAN_PRODUCT; RESTRICTION_IN_CARTESIAN_PRODUCT;
    FINITE_CARTESIAN_PRODUCT_FINITE] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RESTRICTION_EXTENSION];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[TR_TENSOR_ROBUST_TABLE_POWER_ROW; NORM_CPRODUCT; PRODUCT_LE; NORM_POS_LE;
      RESTRICTION];
    X_GEN_TAC `i:D->B` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_ROBUST_TABLE_SUM_CARTESIAN_LEMMA] THEN
    ASM_SMT_TAC[tr_tensor_robust_table_power; tr_tensor_robust_table_a; SUM_NEG;
                TR_TENSOR_ROBUST_TABLE_PRODUCT_RPOW_LEMMA; PRODUCT_LE; SUM_POS_LE]]);;

let TR_TENSOR_ROBUST_TABLE_CONTROLLED_NORM_SUM_LE = prove
 (`!(Ir:B->bool) (J:C->bool) X (Tb:(B,C)tr_tensor_robust_table) r i s.
        tr_tensor_robust_table_controlled Ir J X Tb r /\ i IN Ir /\
        FINITE s /\ s SUBSET X /\
        (!x y. x IN s /\ y IN s /\ r x y ==> x = y)
        ==> norm(vsum s (\x. tr_tensor_robust_table_row J Tb i x)) <=
            &2 rpow (--(tr_tensor_robust_table_a Tb i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_robust_table_controlled] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `Cs:idx->bool` (X_CHOOSE_THEN
    `code:idx->idx` (X_CHOOSE_THEN `w:B->idx->real` STRIP_ASSUME_TAC)))
    STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum s (\x. norm(tr_tensor_robust_table_row (J:C->bool) Tb (i:B) x))` THEN
  ASM_SIMP_TAC[VSUM_NORM] THEN
  TRANS_TAC REAL_LE_TRANS `sum (s:idx->bool) (\x. (w:B->idx->real) i (code x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum (Cs:idx->bool) ((w:B->idx->real) i)` THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `sum (s:idx->bool) (\x. (w:B->idx->real) i (code x)) =
                sum (IMAGE code s) (w i)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]];
    MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN ASM_SIMP_TAC[IN_DIFF] THEN ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Pushing a table through a kernel.                                         *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_robust_table_push = new_definition
 `tr_tensor_robust_table_push (X:idx->bool) (Tb:(B,C)tr_tensor_robust_table)
                              (ok:idx->bool) =
    tr_tensor_robust_table_mk
      (\i j y. vsum X (\x. tr_tensor_robust_table_z Tb i j x *
                           tr_tensor_robust_ind (ok (ixpair x y))))
      (tr_tensor_robust_table_a Tb) (tr_tensor_robust_table_d Tb)`;;

let TR_TENSOR_ROBUST_TABLE_PUSH_FIELDS = prove
 (`!X (Tb:(B,C)tr_tensor_robust_table) ok.
        tr_tensor_robust_table_z (tr_tensor_robust_table_push X Tb ok) =
        (\i j y. vsum X (\x. tr_tensor_robust_table_z Tb i j x *
                             tr_tensor_robust_ind (ok (ixpair x y)))) /\
        tr_tensor_robust_table_a (tr_tensor_robust_table_push X Tb ok) =
        tr_tensor_robust_table_a Tb /\
        tr_tensor_robust_table_d (tr_tensor_robust_table_push X Tb ok) =
        tr_tensor_robust_table_d Tb`,
  REWRITE_TAC[tr_tensor_robust_table_push; tr_tensor_robust_table_z;
              tr_tensor_robust_table_a; tr_tensor_robust_table_d]);;

let TR_TENSOR_ROBUST_TABLE_DIVISIBLE_PUSH = prove
 (`!(Ir:B->bool) (J:C->bool) X Tb ok Z.
        FINITE X /\ tr_tensor_robust_table_divisible Ir J X Tb
        ==> tr_tensor_robust_table_divisible Ir J Z
              (tr_tensor_robust_table_push X Tb ok)`,
  SMT_TAC[tr_tensor_robust_table_divisible; TR_TENSOR_ROBUST_TABLE_PUSH_FIELDS;
          TR_TENSOR_ROBUST_DIV_BY_SUM; tr_tensor_robust_ind; COMPLEX_MUL_RID;
          COMPLEX_MUL_RZERO; TR_TENSOR_ROBUST_DIV_BY_ZERO]);;

let TR_TENSOR_ROBUST_TABLE_PUSH_ROW = prove
 (`!(J:C->bool) X (Tb:(B,C)tr_tensor_robust_table) ok i y.
        FINITE J /\ FINITE X
        ==> tr_tensor_robust_table_row J (tr_tensor_robust_table_push X Tb ok)
              i y =
            vsum X (\x. tr_tensor_robust_table_row J Tb i x *
                        tr_tensor_robust_ind (ok (ixpair x y)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_robust_table_row; TR_TENSOR_ROBUST_TABLE_PUSH_FIELDS] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o lhs o snd) THEN
  ASM_REWRITE_TAC[]);;

let TR_TENSOR_ROBUST_TABLE_PUSH_TOTAL = prove
 (`!(Ir:B->bool) (J:C->bool) X Tb ok y.
        FINITE Ir /\ FINITE J /\ FINITE X
        ==> tr_tensor_robust_table_total Ir J
              (tr_tensor_robust_table_push X Tb ok) y =
            vsum X (\x. tr_tensor_robust_table_total Ir J Tb x *
                        tr_tensor_robust_ind (ok (ixpair x y)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[tr_tensor_robust_table_total;
    TR_TENSOR_ROBUST_TABLE_PUSH_ROW; GSYM VSUM_COMPLEX_RMUL] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o lhs o snd) THEN
  ASM_REWRITE_TAC[]);;

let TR_TENSOR_ROBUST_TABLE_CONTROLLED_PUSH_ARCH = prove
 (`!(Ir:B->bool) (J:C->bool) Tb (L:(real^2)layout) P r (M:(real^2)layout)
    Q c ok.
        FINITE J /\
        tr_tensor_robust_table_controlled Ir J (tr_tensor_layout_fmt L) Tb r /\
        tr_tensor_robust_is_route L P r M Q c ok
        ==> tr_tensor_robust_table_arch Ir J (tr_tensor_layout_fmt M)
              (tr_tensor_robust_table_push (tr_tensor_layout_fmt L) Tb ok)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_robust_table_arch; TR_TENSOR_ROBUST_TABLE_PUSH_FIELDS] THEN
  MAP_EVERY X_GEN_TAC [`i:B`; `y:idx`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_ROBUST_TABLE_PUSH_ROW; TR_TENSOR_LAYOUT_FINITE] THEN
  SUBGOAL_THEN
   `vsum (tr_tensor_layout_fmt (L:(real^2)layout))
      (\x. tr_tensor_robust_table_row (J:C->bool) Tb (i:B) x *
           tr_tensor_robust_ind ((ok:idx->bool) (ixpair x y))) =
    vsum {x | x IN tr_tensor_layout_fmt L /\ ok (ixpair x y)}
      (\x. tr_tensor_robust_table_row J Tb i x)` SUBST1_TAC THENL
   [REWRITE_TAC[VSUM_RESTRICT_SET] THEN ASM_SMT_TAC[VSUM_EQ; tr_tensor_robust_ind;
     COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
    ALL_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] TR_TENSOR_ROBUST_TABLE_CONTROLLED_NORM_SUM_LE)) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; TR_TENSOR_LAYOUT_FINITE; SUBSET_RESTRICT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[tr_tensor_robust_is_route]);;

let TR_TENSOR_ROBUST_TABLE_PUSH_TOTAL_ROUTE = prove
 (`!(Ir:B->bool) (J:C->bool) Tb (L:(real^2)layout) P r (M:(real^2)layout)
    Q c ok.
        FINITE Ir /\ FINITE J /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> tr_tensor_robust_table_total Ir J Tb x =
                 tr_tensor_robust_ind (P x)) /\
        tr_tensor_robust_is_route L P r M Q c ok /\
        (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L /\
               P x /\ P y ==> r x y)
        ==> !z. z IN tr_tensor_layout_fmt M
                ==> tr_tensor_robust_table_total Ir J
                      (tr_tensor_robust_table_push (tr_tensor_layout_fmt L) Tb ok)
                      z =
                    tr_tensor_robust_ind (Q z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_ROBUST_TABLE_PUSH_TOTAL; TR_TENSOR_LAYOUT_FINITE] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [tr_tensor_robust_is_route]) THEN
  STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum (tr_tensor_layout_fmt (L:(real^2)layout))
      (\x. tr_tensor_robust_ind ((P:idx->bool) x /\ (ok:idx->bool) (ixpair x z)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[TR_TENSOR_ROBUST_IND_AND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Q:idx->bool) z <=> ?x. x IN tr_tensor_layout_fmt (L:(real^2)layout) /\
                            (P:idx->bool) x /\ (ok:idx->bool) (ixpair x z)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC TR_TENSOR_ROBUST_IND_EXISTS THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE]);;

(* ------------------------------------------------------------------------- *)
(* The input table.                                                          *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_ROBUST_TABLE_UNIV_BOOL_OPTION = prove
 (`(:bool option) = {NONE, SOME F, SOME T} /\ FINITE (:bool option) /\
   FINITE (:bool)`,
  SUBGOAL_THEN `(:bool option) = {NONE, SOME F, SOME T}`
    (fun th -> REWRITE_TAC[th; FINITE_INSERT; FINITE_EMPTY; FINITE_BOOL]) THEN
  REWRITE_TAC[EXTENSION; IN_UNIV; IN_INSERT; NOT_IN_EMPTY] THEN
  ASM_SMT_TAC[option_INDUCT]);;

let tr_tensor_robust_table_split_table = new_definition
 `tr_tensor_robust_table_split_table (Y:idx->complex) (Z:idx->complex)
     (D:idx->complex) (n:num) (b:int) (d:int) =
    tr_tensor_robust_table_mk
      (\(i:bool) (j:bool option) x.
           if i then (if j = NONE then Y x
                      else if j = SOME F then --(Z x) else --(D x))
           else (if j = NONE then Cx(&0)
                 else if j = SOME F then Z x else D x))
      (\i. if i then &n - &2 else --(&2))
      (\j. if j = NONE then &0 else if j = SOME F then b else d)`;;

let TR_TENSOR_ROBUST_TABLE_VSUM_OPTION_LEMMA = prove
 (`!f:bool option->real^N.
        vsum (:bool option) f = f NONE + f (SOME F) + f (SOME T)`,
  GEN_TAC THEN SIMP_TAC[TR_TENSOR_ROBUST_TABLE_UNIV_BOOL_OPTION; VSUM_CLAUSES;
    FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; option_DISTINCT; option_INJ] THEN
  VECTOR_ARITH_TAC);;

let TR_TENSOR_ROBUST_TABLE_VSUM_BOOL_LEMMA = prove
 (`!f:bool->real^N. vsum (:bool) f = f T + f F`,
  GEN_TAC THEN
  SUBGOAL_THEN `(:bool) = {T, F}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIV; IN_INSERT; NOT_IN_EMPTY] THEN CONV_TAC TAUT;
    SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN VECTOR_ARITH_TAC]);;

let TR_TENSOR_ROBUST_TABLE_SUM_OPTION_LEMMA = prove
 (`!(X:A->bool) (f:A option->real).
        FINITE X
        ==> sum (NONE INSERT IMAGE SOME X) f = f NONE + sum X (\x. f (SOME x))`,
  ASM_SMT_TAC[SUM_CLAUSES; FINITE_IMAGE; IN_IMAGE; SUM_IMAGE; o_DEF]);;

let TR_TENSOR_ROBUST_TABLE_SPLIT_TABLE_MARKED = prove
 (`!Y Z D n b d x.
        tr_tensor_robust_table_row (:bool option)
          (tr_tensor_robust_table_split_table Y Z D n b d) T x =
        Y x - Z x - D x`,
  REWRITE_TAC[tr_tensor_robust_table_row; TR_TENSOR_ROBUST_TABLE_VSUM_OPTION_LEMMA;
    tr_tensor_robust_table_split_table; tr_tensor_robust_table_z; option_DISTINCT;
    option_INJ] THEN
  VECTOR_ARITH_TAC);;

let TR_TENSOR_ROBUST_TABLE_SPLIT_TABLE_UNMARKED = prove
 (`!Y Z D n b d x.
        tr_tensor_robust_table_row (:bool option)
          (tr_tensor_robust_table_split_table Y Z D n b d) F x =
        Y x - (Y x - Z x - D x)`,
  REWRITE_TAC[tr_tensor_robust_table_row; TR_TENSOR_ROBUST_TABLE_VSUM_OPTION_LEMMA;
    tr_tensor_robust_table_split_table; tr_tensor_robust_table_z; option_DISTINCT;
    option_INJ; GSYM COMPLEX_VEC_0] THEN VECTOR_ARITH_TAC);;

let TR_TENSOR_ROBUST_TABLE_SPLIT_TABLE_TOTAL = prove
 (`!Y Z D n b d x.
        tr_tensor_robust_table_total (:bool) (:bool option)
          (tr_tensor_robust_table_split_table Y Z D n b d) x =
        Y x`,
  REWRITE_TAC[tr_tensor_robust_table_total; TR_TENSOR_ROBUST_TABLE_VSUM_BOOL_LEMMA;
    TR_TENSOR_ROBUST_TABLE_SPLIT_TABLE_MARKED;
    TR_TENSOR_ROBUST_TABLE_SPLIT_TABLE_UNMARKED] THEN
  VECTOR_ARITH_TAC);;

let TR_TENSOR_ROBUST_TABLE_SPLIT_TABLE_DIVISIBLE = prove
 (`!Y Z D n b d X.
        (!x. x IN X ==> Y x = Cx(&0) \/ Y x = Cx(&1)) /\
        (!x. x IN X ==> tr_tensor_robust_div_by (Z x) b) /\
        (!x. x IN X ==> tr_tensor_robust_div_by (D x) d)
        ==> tr_tensor_robust_table_divisible (:bool) (:bool option) X
              (tr_tensor_robust_table_split_table Y Z D n b d)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_robust_table_divisible; tr_tensor_robust_table_split_table;
              tr_tensor_robust_table_z; tr_tensor_robust_table_d; IN_UNIV;
              FORALL_BOOL_THM; FORALL_OPTION_THM;
              option_DISTINCT; option_INJ] THEN
  ASM_SMT_TAC[TR_TENSOR_ROBUST_DIV_BY_NEG; TR_TENSOR_ROBUST_DIV_BY_ZERO;
    TR_TENSOR_ROBUST_DIV_BY_ONE]);;

let TR_TENSOR_ROBUST_TABLE_SPLIT_TABLE_CONTROLLED = prove
 (`!Y Z D n b d X.
        FINITE X /\
        (!x. x IN X ==> Y x = Cx(&0) \/ Y x = Cx(&1)) /\
        sum X (\x. norm(Y x - Z x - D x)) <= inv(&2 pow n)
        ==> tr_tensor_robust_table_controlled (:bool) (:bool option) X
              (tr_tensor_robust_table_split_table Y Z D n b d)
              (tr_tensor_robust_confusable (\x. ~(Y x = Cx(&0))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`(:bool)`; `(:bool option)`; `X:idx->bool`;
    `tr_tensor_robust_table_split_table Y Z D n b d`;
    `tr_tensor_robust_confusable (\x. ~((Y:idx->complex) x = Cx(&0)))`;
    `(NONE:idx option) INSERT IMAGE SOME (X:idx->bool)`;
    `\x:idx. if (Y:idx->complex) x = Cx(&0) then SOME x else NONE`;
    `\(i:bool) (c:idx option). if c = NONE
        then (if i then inv(&2 pow n) else &1 + inv(&2 pow n))
        else norm((Y:idx->complex) (@y. SOME y = c) -
                  (Z:idx->complex) (@y. SOME y = c) -
                  (D:idx->complex) (@y. SOME y = c))`]
   TR_TENSOR_ROBUST_TABLE_CONTROLLED_INTRO) THEN
  SUBGOAL_THEN
   `!x:idx. x IN X ==> norm((Y:idx->complex) x - Z x - D x) <= inv(&2 pow n)`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUM_POS_BOUND; NORM_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= inv(&2 pow n) /\ inv(&2 pow n) <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_INV_EQ; REAL_INV_LE_1; REAL_POW_LE_1];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE];
    ASM_SMT_TAC[IN_IMAGE];
    ASM_SMT_TAC[tr_tensor_robust_confusable];
    ASM_SMT_TAC[NORM_POS_LE];
    REWRITE_TAC[IN_UNIV; FORALL_BOOL_THM;
                TR_TENSOR_ROBUST_TABLE_SPLIT_TABLE_MARKED;
                TR_TENSOR_ROBUST_TABLE_SPLIT_TABLE_UNMARKED] THEN
    CONJ_TAC THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(Y:idx->complex) x = Cx(&0)` THEN
    ASM_SIMP_TAC[option_DISTINCT; option_INJ; REAL_LE_REFL] THENL
     [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN CONV_TAC NORM_ARITH;
      MATCH_MP_TAC(NORM_ARITH
       `norm(y - z - d:real^2) <= k /\ norm(y:real^2) = &1
        ==> norm(y - (y - z - d)) <= &1 + k`) THEN
      ASM_SMT_TAC[COMPLEX_NORM_CX]];
    ASM_SIMP_TAC[IN_UNIV; FORALL_BOOL_THM; TR_TENSOR_ROBUST_TABLE_SUM_OPTION_LEMMA;
      option_DISTINCT; option_INJ; tr_tensor_robust_table_split_table;
      tr_tensor_robust_table_a; REAL_NEG_NEG; REAL_ARITH `--(&n - &2) = &2 - &n`] THEN
    ASM_SMT_TAC[RPOW_SUB; RPOW_POW; real_div]]);;
