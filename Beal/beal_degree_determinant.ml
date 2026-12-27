(* ========================================================================= *)
(* The diagonal of a triangular representative is majorized by the singular  *)
(* values (BEAL_DEG_HINGE), the midpoint energy comparison                   *)
(* (BEAL_DEG_MID_ENERGY), matrix prices on tuples of invertible matrices     *)
(* (beal_deg_matrix_price), the quantitative span test (beal_deg_span_test), *)
(* and the determinant bound BEAL_DEG_DET_BOUND: a matrix price invariant    *)
(* under a family of isometries that passes the span test is bounded below   *)
(* by the price of the identity plus the normalized log-prices of the        *)
(* determinants minus the losses.                                            *)
(*                                                                           *)
(*   beal_deg_energy v s d             the energy of d                       *)
(*   beal_deg_glt k J D                the group of the tuples of invertible *)
(*                                     matrices                              *)
(*   beal_deg_dias k J D m             the tuple of the diagonal matrices    *)
(*   beal_deg_matrix_price k v J D f   f is a matrix price                   *)
(*   beal_deg_total v J D d            the sum of the energies over J        *)
(*   beal_deg_span_test k v s gs U loss   the span test                      *)
(*                                                                           *)
(* Encoding (matrices: see Beal/beal_degree_singular_values.ml).             *)
(* - The index set is a finite set J:M->bool of any type M; the family of    *)
(*   the index sets of the matrices is D:M->N->bool with FINITE (D j) for    *)
(*   j IN J (and ~(D j = {}) where they must be nonempty).                   *)
(* - A tuple of invertible matrices is A:M->N->N->A, an element of the       *)
(*   carrier of the product group                                            *)
(*     beal_deg_glt k J D =                                                  *)
(*       product_group J (\j. rmatrix_general_linear_group k (D j))          *)
(*   (Library/grouptheory.ml): extensional outside J with A j in the general *)
(*   linear group for j IN J (BEAL_DEG_GLT_CARRIER). Tuples are normalized   *)
(*   because the matrix price f is an arbitrary function of tuples. The      *)
(*   pointwise product, the unit and the inverse are group_mul, group_id,    *)
(*   group_inv of beal_deg_glt k J D (BEAL_DEG_GLT_MUL, _ID, _INV give the   *)
(*   components); the tuple of the diagonal matrices of m times A is         *)
(*   group_mul (beal_deg_glt k J D) (beal_deg_dias k J D m) A                *)
(*   (BEAL_DEG_DIAS: the typing of beal_deg_dias).                           *)
(* - A matrix price is f:(M->N->N->A)->real; only its values on the carrier  *)
(*   of beal_deg_glt k J D matter.                                           *)
(* - beal_deg_matrix_price is the conjunction of two laws, which are also    *)
(*   given as the theorems BEAL_DEG_MATRIX_PRICE_LEFT and                    *)
(*   BEAL_DEG_MATRIX_PRICE_MID.                                              *)
(* - The index set of a family U of matrices (beal_deg_span_test,            *)
(*   BEAL_DEG_DET_BOUND) is a set gs:G->bool of any type G.                  *)
(*   U:G->N->N->A for beal_deg_span_test and U:G->M->N->N->A for             *)
(*   BEAL_DEG_DET_BOUND.                                                     *)
(* - That beal_deg_sp v is surjective on the units is written out:           *)
(*   !y. ?x. ring_unit k x /\ beal_deg_sp v x = y.                           *)
(* - The validity of the arguments (tuples in the carrier, units, the U g in *)
(*   the general linear group) is a hypothesis of the statements; the        *)
(*   variables that the definitions and the existential statements bind      *)
(*   carry their typing.                                                     *)
(* Inputs: Beal/beal_degree_singular_values.ml.                              *)
(* Used in Beal/beal_degree_span.ml (BEAL_DEG_REP_SPAN: the span test for    *)
(* beal_deg_rep) and in Beal/beal_degree_tensor.ml (BEAL_DEG_DET_BOUND for   *)
(* the envelope matrix price of a set of tensors, which is proved there to   *)
(* be a matrix price).                                                       *)
(* Proofs. BEAL_DEG_MID_ENERGY takes the sums through the real lemma         *)
(* BEAL_DEG_MID_ENERGY_REAL. BEAL_DEG_MIN_ENERGY and BEAL_DEG_NEAR_CENTER    *)
(* are the minimal energy argument (the inf of the set of the totals, a set  *)
(* of reals bounded below: INF). BEAL_DEG_DET_BOUND follows from the         *)
(* inequality for every delta > 0. Further lemmas:                           *)
(* BEAL_DEG_NEAR_CENTER_STEP (the step of BEAL_DEG_NEAR_CENTER at one index  *)
(* set, which the theorem takes at every j of J and joins by SKOLEM_THM),    *)
(* BEAL_DEG_ENDPOINT (its endpoint identity in the general linear group),    *)
(* BEAL_DEG_SUM_SINGLE_LE, BEAL_DEG_EXISTS_MAX.                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 27 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_degree_singular_values.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The hinge inequalities and the midpoint energy comparison.                *)
(* ------------------------------------------------------------------------- *)

let BEAL_DEG_HINGE_MAX = prove
 (`!(k:A ring) v (s:N->bool) A d e u.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE s /\
        A IN group_carrier (rmatrix_general_linear_group k s) /\
        (!i. i IN s ==> ring_unit k (d i)) /\
        (!i. i IN s ==> ring_unit k (e i)) /\
        beal_deg_sing k v s A d /\ beal_deg_tdiag k v s A e /\
        ring_unit k u
        ==> sum s (\i. max (beal_deg_sp v (e i)) (beal_deg_sp v u)) <=
            sum s (\i. max (beal_deg_sp v (d i)) (beal_deg_sp v u))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_deg_tdiag]) THEN
  DISCH_THEN(X_CHOOSE_THEN `R:N->N->A` (X_CHOOSE_THEN `rho:N->num`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `s:N->bool`; `A:N->N->A`;
                 `R:N->N->A`; `d:N->A`] BEAL_DEG_SING_RIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `Mr = rmatrix_mul k s s s (A:N->N->A) R` THEN
  SUBGOAL_THEN
   `(Mr:N->N->A) IN group_carrier (rmatrix_general_linear_group k s)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL; RMATRIX_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[beal_deg_sing] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:N->N->A` (X_CHOOSE_THEN `Q:N->N->A`
    STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `Qi = rmatrix_inv k s (Q:N->N->A)` THEN
  SUBGOAL_THEN
   `(Qi:N->N->A) IN group_carrier (rmatrix_general_linear_group k s) /\
    beal_deg_iso k v s Qi /\
    rmatrix_mul k s s s (Q:N->N->A) Qi = rmatrix_1 k s`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_DEG_ISO_INV; GROUP_INV; RMATRIX_GENERAL_LINEAR_GROUP;
     RMATRIX_MUL_RINV; IN_RMATRIX_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(P:N->N->A) IN rmatrix k s s /\ (Q:N->N->A) IN rmatrix k s s /\
    (Qi:N->N->A) IN rmatrix k s s /\ (Mr:N->N->A) IN rmatrix k s s /\
    beal_deg_dia k s (d:N->A) IN rmatrix k s s /\
    (!i. i IN s ==> d i IN ring_carrier k) /\
    (!i. i IN s ==> (e:N->A) i IN ring_carrier k) /\
    (u:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RMATRIX_GENERAL_LINEAR_GROUP; BEAL_DEG_DIA; ring_unit];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rmatrix_mul k s s s (Mr:N->N->A) Qi =
    rmatrix_mul k s s s P (beal_deg_dia k s (d:N->A))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RMATRIX_MUL_ASSOC; RMATRIX_MUL; RMATRIX_MUL_RID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhand(concl th)))) THEN
  SUBGOAL_THEN
   `?M:N->N->A.
        M IN rmatrix k s s /\
        !i j. i IN s /\ j IN s
              ==> M i j = if beal_deg_sp v u <= beal_deg_sp v (e i)
                          then (Mr:N->N->A) i j
                          else if i = j then (u:A) else ring_0 k`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `RESTRICTION (s:N->bool)
        (\i. RESTRICTION s
               (\j. if beal_deg_sp v u <= beal_deg_sp v ((e:N->A) i)
                    then (Mr:N->N->A) i j
                    else if i = j then (u:A) else ring_0 k))` THEN
    SIMP_TAC[RESTRICTION; RMATRIX_RESTRICTION] THEN
    ASM_SMT_TAC[RING_0; RMATRIX_ENTRY];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_deg_tri k (s:N->bool) rho (M:N->N->A)` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_deg_tri];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `v (ring_det k s (M:N->N->A)) =
    exp (sum s (\i. max (beal_deg_sp v ((e:N->A) i)) (beal_deg_sp v (u:A))))`
  (LABEL_TAC "detM") THENL
   [MP_TAC(SPEC_ALL BEAL_DEG_TRI_DET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SMT_TAC[ABSOLUTE_VALUE_RING_PRODUCT; REAL_EXP_SUM; PRODUCT_EQ;
      BEAL_DEG_EXP_SP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(v:A->real) (ring_det k s (rmatrix_mul k s s s (M:N->N->A) Qi)) =
    v (ring_det k s M)`
  (LABEL_TAC "detMQ") THENL
   [ASM_SIMP_TAC[RING_DET_RMATRIX_MUL; ABSOLUTE_VALUE_MUL; RING_DET] THEN
    ASM_SMT_TAC[BEAL_DEG_EXP_LCD; BEAL_DEG_ISO_LCD_ZERO; REAL_EXP_0];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [GSYM REAL_EXP_MONO_LE] THEN
  REMOVE_THEN "detM" (SUBST1_TAC o SYM) THEN
  REMOVE_THEN "detMQ" (SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[REAL_EXP_SUM] THEN
  MATCH_MP_TAC BEAL_DEG_AV_DET_LE THEN ASM_REWRITE_TAC[RMATRIX_MUL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(P:N->N->A) i j IN ring_carrier k /\ (Qi:N->N->A) i j IN ring_carrier k /\
    v (P i j) <= &1 /\ v (Qi i j) <= &1 /\ &0 <= v ((d:N->A) j) /\
    &0 <= v (u:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_deg_iso; beal_deg_size; RMATRIX_ENTRY; ABSOLUTE_VALUE_POS];
    ALL_TAC] THEN
  ASM_CASES_TAC `beal_deg_sp v (u:A) <= beal_deg_sp v ((e:N->A) i)` THENL
   [SUBGOAL_THEN
     `rmatrix_mul k s s s (M:N->N->A) Qi i j =
      ring_mul k ((P:N->N->A) i j) ((d:N->A) j)`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `rmatrix_mul k s s s (Mr:N->N->A) Qi i j` THEN
      ASM_SMT_TAC[RMATRIX_MUL_COMPONENT; RING_SUM_EQ; BEAL_DEG_MUL_DIA];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
    TRANS_TAC REAL_LE_TRANS `&1 * (v:A->real) ((d:N->A) j)` THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_MUL_LID; BEAL_DEG_EXP_SP; REAL_EXP_MONO_LE];
    SUBGOAL_THEN
     `rmatrix_mul k s s s (M:N->N->A) Qi i j =
      ring_mul k (u:A) ((Qi:N->N->A) i j)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum k (s:N->bool)
          (\l. if l = i then ring_mul k (u:A) ((Qi:N->N->A) i j)
               else ring_0 k)` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LZERO; RMATRIX_ENTRY];
        ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
    TRANS_TAC REAL_LE_TRANS `(v:A->real) u * &1` THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_MUL_RID; BEAL_DEG_EXP_SP; REAL_EXP_MONO_LE]]);;

let BEAL_DEG_HINGE = prove
 (`!(k:A ring) v (s:N->bool) A d e u.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE s /\
        A IN group_carrier (rmatrix_general_linear_group k s) /\
        (!i. i IN s ==> ring_unit k (d i)) /\
        (!i. i IN s ==> ring_unit k (e i)) /\
        beal_deg_sing k v s A d /\ beal_deg_tdiag k v s A e /\
        ring_unit k u
        ==> sum s (\i. abs (beal_deg_sp v (e i) - beal_deg_sp v u)) <=
            sum s (\i. abs (beal_deg_sp v (d i) - beal_deg_sp v u))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_DEG_HINGE_MAX) THEN
  MP_TAC(SPEC_ALL BEAL_DEG_SING_SUM) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `s:N->bool`; `A:N->N->A`;
                 `e:N->A`] BEAL_DEG_TDIAG_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[REAL_ARITH
   `abs(x - c) = &2 * max x c - x - c`] THEN
  ASM_SIMP_TAC[SUM_SUB; SUM_LMUL; SUM_CONST] THEN REAL_ARITH_TAC);;

let beal_deg_energy = new_definition
 `beal_deg_energy (v:A->real) (s:N->bool) (d:N->A) =
    sum s (\j. sum s (\i. abs (beal_deg_sp v (d i) - beal_deg_sp v (d j))))`;;

let BEAL_DEG_MID_ENERGY_REAL = prove
 (`!(s:N->bool) (ee:N->real) mu dl.
        FINITE s /\
        (!j. j IN s
             ==> sum s (\i. abs((ee i - mu i) - ee j)) <=
                 sum s (\i. abs(dl i - ee j)) /\
                 sum s (\i. abs((ee i + mu i) - ee j)) <=
                 sum s (\i. abs(dl i - ee j)) /\
                 sum s (\i. abs((ee i - mu i) - dl j)) <=
                 sum s (\i. abs(dl i - dl j)) /\
                 sum s (\i. abs((ee i + mu i) - dl j)) <=
                 sum s (\i. abs(dl i - dl j)))
        ==> sum s (\j. sum s (\i. abs(ee i - ee j))) + sum s (\i. abs(mu i)) <=
            sum s (\j. sum s (\i. abs(dl i - dl j)))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (s:N->bool) (\j. sum s (\i. abs((dl:N->real) i - ee j)))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM SUM_ADD] THEN MATCH_MP_TAC SUM_LE THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:N` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:N`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MP_TAC(CONJUNCT1 th) THEN
                         MP_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
    MATCH_MP_TAC(REAL_ARITH
     `&2 * (x + m) <= a + b ==> b <= d ==> a <= d ==> x + m <= d`) THEN
    MP_TAC(ISPECL
     [`\i:N. abs((ee i - mu i) - ee j) + abs((ee i + mu i) - ee j) -
             &2 * abs((ee:N->real) i - ee (j:N))`;
      `s:N->bool`; `j:N`] SUM_DELETE) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `&0 <= sum ((s:N->bool) DELETE j)
              (\i. abs((ee i - mu i) - ee j) + abs((ee i + mu i) - ee j) -
                   &2 * abs((ee:N->real) i - ee (j:N)))`
    MP_TAC THENL
     [ASM_SMT_TAC[SUM_POS_LE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_SUB; SUM_LMUL; SUM_ADD] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:N` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:N`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th))) THEN
                       MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))) THEN
  MATCH_MP_TAC(REAL_ARITH
   `&2 * x <= a + b ==> b <= d ==> a <= d ==> x <= d`) THEN
  ASM_SMT_TAC[SUM_ADD; SUM_LMUL; SUM_LE]);;

(* The main energy comparison *)
let BEAL_DEG_MID_ENERGY = prove
 (`!(k:A ring) v (s:N->bool) A d e r m.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE s /\
        A IN group_carrier (rmatrix_general_linear_group k s) /\
        (!i. i IN s ==> ring_unit k (d i)) /\
        (!i. i IN s ==> ring_unit k (e i)) /\
        (!i. i IN s ==> ring_unit k (r i)) /\
        (!i. i IN s ==> ring_unit k (m i)) /\
        beal_deg_sing k v s A d /\
        beal_deg_sing k v s (rmatrix_mul k s s s (beal_deg_dia k s r) A) d /\
        (!i. i IN s ==> beal_deg_sp v (m i) = beal_deg_sp v (r i) / &2) /\
        beal_deg_tdiag k v s (rmatrix_mul k s s s (beal_deg_dia k s m) A) e
        ==> beal_deg_energy v s e + sum s (\i. abs (beal_deg_sp v (m i))) <=
            beal_deg_energy v s d`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `(!i. i IN s ==> ring_unit k (ring_inv k ((m:N->A) i))) /\
    (!i. i IN s ==> ring_unit k (ring_mul k (ring_inv k (m i)) ((e:N->A) i))) /\
    (!i. i IN s
         ==> ring_unit k (ring_mul k ((r:N->A) i)
                            (ring_mul k (ring_inv k (m i)) (e i))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_MUL; RING_UNIT_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rmatrix_mul k s s s (beal_deg_dia k s (m:N->A)) (A:N->N->A) IN
      group_carrier (rmatrix_general_linear_group k s) /\
    rmatrix_mul k s s s (beal_deg_dia k s (r:N->A)) A IN
      group_carrier (rmatrix_general_linear_group k s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL; RMATRIX_GENERAL_LINEAR_GROUP; BEAL_DEG_DIA];
      ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_deg_tdiag k v s (A:N->N->A)
      (\i. ring_mul k (ring_inv k ((m:N->A) i)) ((e:N->A) i))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`; `s:N->bool`;
      `rmatrix_mul k s s s (beal_deg_dia k s (m:N->A)) (A:N->N->A)`;
      `e:N->A`; `\i:N. ring_inv k ((m:N->A) i)`] BEAL_DEG_TDIAG_LEFT) THEN
    ASM_SMT_TAC[BEAL_DEG_DIA_MAP_INV; RMATRIX_MUL_ASSOC;
      IN_RMATRIX_GENERAL_LINEAR_GROUP; RMATRIX_MUL_LINV; RMATRIX_MUL_LID;
        BEAL_DEG_DIA];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!u. ring_unit k u
         ==> sum s (\i. abs((beal_deg_sp v ((e:N->A) i) -
                             beal_deg_sp v ((m:N->A) i)) - beal_deg_sp v u)) <=
             sum s (\i. abs(beal_deg_sp v ((d:N->A) i) - beal_deg_sp v u))) /\
    (!u. ring_unit k u
         ==> sum s (\i. abs((beal_deg_sp v ((e:N->A) i) +
                             beal_deg_sp v ((m:N->A) i)) - beal_deg_sp v u)) <=
             sum s (\i. abs(beal_deg_sp v ((d:N->A) i) - beal_deg_sp v u)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `u:A` THEN DISCH_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `v:A->real`; `s:N->bool`; `A:N->N->A`; `d:N->A`;
        `\i:N. ring_mul k (ring_inv k ((m:N->A) i)) ((e:N->A) i)`; `u:A`]
       BEAL_DEG_HINGE);
      MP_TAC(ISPECL
       [`k:A ring`; `v:A->real`; `s:N->bool`;
        `rmatrix_mul k s s s (beal_deg_dia k s (r:N->A)) (A:N->N->A)`;
        `d:N->A`;
        `\i:N. ring_mul k ((r:N->A) i)
                 (ring_mul k (ring_inv k ((m:N->A) i)) ((e:N->A) i))`; `u:A`]
       BEAL_DEG_HINGE)] THEN
    ASM_SMT_TAC[SUM_EQ; BEAL_DEG_SP_INV; BEAL_DEG_SP_MUL; BEAL_DEG_TDIAG_LEFT];
    ALL_TAC] THEN
  REWRITE_TAC[beal_deg_energy] THEN
  MATCH_MP_TAC BEAL_DEG_MID_ENERGY_REAL THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Tuples of invertible matrices.                                            *)
(* ------------------------------------------------------------------------- *)

(* The group of tuples *)
let beal_deg_glt = new_definition
 `beal_deg_glt (k:A ring) (J:M->bool) (D:M->N->bool) =
    product_group J (\j. rmatrix_general_linear_group k (D j))`;;

let BEAL_DEG_GLT_CARRIER = prove
 (`!(k:A ring) (J:M->bool) (D:M->N->bool) A.
        A IN group_carrier (beal_deg_glt k J D) <=>
        EXTENSIONAL J A /\
        !j. j IN J
            ==> A j IN group_carrier (rmatrix_general_linear_group k (D j))`,
  REWRITE_TAC[beal_deg_glt; PRODUCT_GROUP; IN_CARTESIAN_PRODUCT]);;

let BEAL_DEG_GLT_MUL = prove
 (`!(k:A ring) (J:M->bool) (D:M->N->bool) A B.
        (!j. j IN J ==> FINITE (D j))
        ==> group_mul (beal_deg_glt k J D) A B =
            RESTRICTION J
              (\j. rmatrix_mul k (D j) (D j) (D j) (A j) (B j))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_deg_glt; PRODUCT_GROUP] THEN
  ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION; RMATRIX_GENERAL_LINEAR_GROUP]);;

let BEAL_DEG_GLT_ID = prove
 (`!(k:A ring) (J:M->bool) (D:M->N->bool).
        (!j. j IN J ==> FINITE (D j))
        ==> group_id (beal_deg_glt k J D) =
            RESTRICTION J (\j. rmatrix_1 k (D j))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_deg_glt; PRODUCT_GROUP] THEN
  ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION; RMATRIX_GENERAL_LINEAR_GROUP]);;

let BEAL_DEG_GLT_INV = prove
 (`!(k:A ring) (J:M->bool) (D:M->N->bool) A.
        (!j. j IN J ==> FINITE (D j))
        ==> group_inv (beal_deg_glt k J D) A =
            RESTRICTION J (\j. rmatrix_inv k (D j) (A j))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_deg_glt; PRODUCT_GROUP] THEN
  ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION; RMATRIX_GENERAL_LINEAR_GROUP]);;

(* The tuple of diagonal matrices *)
let beal_deg_dias = new_definition
 `beal_deg_dias (k:A ring) (J:M->bool) (D:M->N->bool) (m:M->N->A) =
    RESTRICTION J (\j. beal_deg_dia k (D j) (m j))`;;

let BEAL_DEG_DIAS = prove
 (`!(k:A ring) (J:M->bool) (D:M->N->bool) m.
        field k /\ (!j. j IN J ==> FINITE (D j)) /\
        (!j i. j IN J /\ i IN D j ==> ring_unit k (m j i))
        ==> beal_deg_dias k J D m IN group_carrier (beal_deg_glt k J D)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BEAL_DEG_GLT_CARRIER; beal_deg_dias;
              REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  ASM_SMT_TAC[RESTRICTION; BEAL_DEG_DIA]);;

(* Matrix prices: the basic laws required of the function of leg matrices    *)
let beal_deg_matrix_price = new_definition
 `beal_deg_matrix_price (k:A ring) (v:A->real) (J:M->bool) (D:M->N->bool)
                        (f:(M->N->N->A)->real) <=>
    (!A B b. A IN group_carrier (beal_deg_glt k J D) /\
             B IN group_carrier (beal_deg_glt k J D) /\
             (!j. j IN J ==> beal_deg_size v (D j) (A j) (exp (b j)))
             ==> f (group_mul (beal_deg_glt k J D) A B) <= f B + sum J b) /\
    (!A r m. A IN group_carrier (beal_deg_glt k J D) /\
             (!j i. j IN J /\ i IN D j
                    ==> ring_unit k (r j i) /\ ring_unit k (m j i)) /\
             (!j i. j IN J /\ i IN D j
                    ==> beal_deg_sp v (m j i) = beal_deg_sp v (r j i) / &2)
             ==> f (group_mul (beal_deg_glt k J D)
                      (beal_deg_dias k J D m) A) <=
                 max (f A)
                     (f (group_mul (beal_deg_glt k J D)
                           (beal_deg_dias k J D r) A)))`;;

(* The first law: a price upper bound for applying local maps                *)
let BEAL_DEG_MATRIX_PRICE_LEFT = prove
 (`!(k:A ring) v (J:M->bool) (D:M->N->bool) f A B b.
        beal_deg_matrix_price k v J D f /\
        A IN group_carrier (beal_deg_glt k J D) /\
        B IN group_carrier (beal_deg_glt k J D) /\
        (!j. j IN J ==> beal_deg_size v (D j) (A j) (exp (b j)))
        ==> f (group_mul (beal_deg_glt k J D) A B) <= f B + sum J b`,
  ASM_SMT_TAC[beal_deg_matrix_price]);;

(* The second law: joint midpoint quasiconvexity for row scalings            *)
let BEAL_DEG_MATRIX_PRICE_MID = prove
 (`!(k:A ring) v (J:M->bool) (D:M->N->bool) f A r m.
        beal_deg_matrix_price k v J D f /\
        A IN group_carrier (beal_deg_glt k J D) /\
        (!j i. j IN J /\ i IN D j
               ==> ring_unit k (r j i) /\ ring_unit k (m j i)) /\
        (!j i. j IN J /\ i IN D j
               ==> beal_deg_sp v (m j i) = beal_deg_sp v (r j i) / &2)
        ==> f (group_mul (beal_deg_glt k J D) (beal_deg_dias k J D m) A) <=
            max (f A)
                (f (group_mul (beal_deg_glt k J D)
                      (beal_deg_dias k J D r) A))`,
  ASM_SMT_TAC[beal_deg_matrix_price]);;

let BEAL_DEG_MATRIX_PRICE_ISO = prove
 (`!(k:A ring) v (J:M->bool) (D:M->N->bool) f A B.
        field k /\ absolute_value k v /\ FINITE J /\
        (!j. j IN J ==> FINITE (D j)) /\
        beal_deg_matrix_price k v J D f /\
        A IN group_carrier (beal_deg_glt k J D) /\
        B IN group_carrier (beal_deg_glt k J D) /\
        (!j. j IN J ==> beal_deg_iso k v (D j) (A j))
        ==> f (group_mul (beal_deg_glt k J D) A B) <= f B`,
  ASM_SMT_TAC[BEAL_DEG_MATRIX_PRICE_LEFT; REAL_EXP_0; SUM_0; REAL_ADD_RID;
    beal_deg_iso]);;

let beal_deg_total = new_definition
 `beal_deg_total (v:A->real) (J:M->bool) (D:M->N->bool) (d:M->N->A) =
    sum J (\j. beal_deg_energy v (D j) (d j))`;;

let BEAL_DEG_MIN_ENERGY = prove
 (`!(k:A ring) v (J:M->bool) (D:M->N->bool) f A delta.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE J /\
        (!j. j IN J ==> FINITE (D j)) /\
        A IN group_carrier (beal_deg_glt k J D) /\ &0 < delta
        ==> ?B d.
              B IN group_carrier (beal_deg_glt k J D) /\
              (!j i. j IN J /\ i IN D j ==> ring_unit k (d j i)) /\
              f B <= f A /\
              (!j. j IN J
                   ==> beal_deg_lcd k v (D j) (B j) =
                       beal_deg_lcd k v (D j) (A j)) /\
              (!j. j IN J ==> beal_deg_sing k v (D j) (B j) (d j)) /\
              !C e. C IN group_carrier (beal_deg_glt k J D) /\
                    (!j i. j IN J /\ i IN D j ==> ring_unit k (e j i)) /\
                    f C <= f B /\
                    (!j. j IN J
                         ==> beal_deg_lcd k v (D j) (C j) =
                             beal_deg_lcd k v (D j) (B j)) /\
                    (!j. j IN J ==> beal_deg_sing k v (D j) (C j) (e j))
                    ==> beal_deg_total v J D d <=
                        beal_deg_total v J D e + delta`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `S = {x | ?(B:M->N->N->A) (d:M->N->A).
              B IN group_carrier (beal_deg_glt k J D) /\
              (!j i. j IN J /\ i IN D j ==> ring_unit k (d j i)) /\
              (f:(M->N->N->A)->real) B <= f A /\
              (!j. j IN J
                   ==> beal_deg_lcd k v (D j) (B j) =
                       beal_deg_lcd k v (D j) (A j)) /\
              (!j. j IN J ==> beal_deg_sing k v (D j) (B j) (d j)) /\
              x = beal_deg_total v J D d}` THEN
  SUBGOAL_THEN `~(S:real->bool = {})` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `?d:M->N->A.
          !j. j IN J
              ==> (!i. i IN D j ==> ring_unit k (d j i)) /\
                  beal_deg_sing k v (D j) ((A:M->N->N->A) j) (d j)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
      ASM_SMT_TAC[BEAL_DEG_EXISTS_SING; BEAL_DEG_GLT_CARRIER];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `beal_deg_total v (J:M->bool) (D:M->N->bool) (d:M->N->A)` THEN
    EXPAND_TAC "S" THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN S ==> &0 <= x` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SMT_TAC[beal_deg_total; beal_deg_energy; SUM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x. x IN S /\ x < inf S + delta` MP_TAC THENL
   [ASM_SMT_TAC[INF];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  EXPAND_TAC "S" THEN GEN_REWRITE_TAC LAND_CONV [IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:M->N->N->A` (X_CHOOSE_THEN `d:M->N->A`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`B:M->N->N->A`; `d:M->N->A`] THEN
  ASM_SIMP_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_deg_total v (J:M->bool) (D:M->N->bool) (e:M->N->A) IN S`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SMT_TAC[];
    ASM_SMT_TAC[INF]]);;

let BEAL_DEG_ENDPOINT = prove
 (`!(k:A ring) (s:N->bool) b u p q rr.
        FINITE s /\
        b IN group_carrier (rmatrix_general_linear_group k s) /\
        u IN group_carrier (rmatrix_general_linear_group k s) /\
        p IN group_carrier (rmatrix_general_linear_group k s) /\
        q IN group_carrier (rmatrix_general_linear_group k s) /\
        rr IN group_carrier (rmatrix_general_linear_group k s) /\
        rmatrix_mul k s s s (rmatrix_mul k s s s b u) (rmatrix_inv k s b) =
        rmatrix_mul k s s s (rmatrix_mul k s s s p rr) q
        ==> rmatrix_mul k s s s rr (rmatrix_mul k s s s q b) =
            rmatrix_mul k s s s (rmatrix_inv k s p) (rmatrix_mul k s s s b u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`rmatrix_general_linear_group (k:A ring) (s:N->bool)`; `b:N->N->A`;
    `rmatrix_mul k s s s (b:N->N->A) u`]
   (GROUP_RULE
     `!(G:X group) b x.
        b IN group_carrier G /\ x IN group_carrier G
        ==> group_mul G (group_mul G x (group_inv G b)) b = x`)) THEN
  MP_TAC(ISPECL
   [`rmatrix_general_linear_group (k:A ring) (s:N->bool)`; `b:N->N->A`;
    `p:N->N->A`; `q:N->N->A`; `rr:N->N->A`]
   (GROUP_RULE
     `!(G:X group) b p q r.
        b IN group_carrier G /\ p IN group_carrier G /\
        q IN group_carrier G /\ r IN group_carrier G
        ==> group_mul G (group_inv G p)
              (group_mul G (group_mul G (group_mul G p r) q) b) =
            group_mul G r (group_mul G q b)`)) THEN
  ASM_SMT_TAC[GROUP_MUL; RMATRIX_GENERAL_LINEAR_GROUP]);;

let BEAL_DEG_SUM_SINGLE_LE = prove
 (`!(f:X->real) s a.
        FINITE s /\ (!x. x IN s ==> &0 <= f x) /\ a IN s ==> f a <= sum s f`,
  ASM_SMT_TAC[SUM_DELETE; SUM_POS_LE]);;

(* The step of the minimal energy argument at one index set: the conjugate   *)
(* of an isometry U by B has singular values r; the row scaling by m with    *)
(* half the log-prices of r, after an isometry Q, keeps the determinant      *)
(* price of B and lowers the energy by the sum of the abs of the log-prices  *)
(* of m, which bound the size of the conjugate                               *)
let BEAL_DEG_NEAR_CENTER_STEP = prove
 (`!(k:A ring) v (s:N->bool) B U d.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE s /\
        (!y. ?x. ring_unit k x /\ beal_deg_sp v x = y) /\
        B IN group_carrier (rmatrix_general_linear_group k s) /\
        U IN group_carrier (rmatrix_general_linear_group k s) /\
        beal_deg_iso k v s U /\
        (!i. i IN s ==> ring_unit k (d i)) /\ beal_deg_sing k v s B d
        ==> ?r m P Q e.
              (!i. i IN s ==> ring_unit k (r i) /\ ring_unit k (e i)) /\
              (!i. ring_unit k (m i) /\
                   beal_deg_sp v (m i) = beal_deg_sp v (r i) / &2) /\
              P IN group_carrier (rmatrix_general_linear_group k s) /\
              Q IN group_carrier (rmatrix_general_linear_group k s) /\
              beal_deg_iso k v s P /\ beal_deg_iso k v s Q /\
              rmatrix_mul k s s s (beal_deg_dia k s r)
                                  (rmatrix_mul k s s s Q B) =
              rmatrix_mul k s s s P (rmatrix_mul k s s s B U) /\
              beal_deg_lcd k v s
                (rmatrix_mul k s s s (beal_deg_dia k s m)
                                     (rmatrix_mul k s s s Q B)) =
              beal_deg_lcd k v s B /\
              beal_deg_sing k v s
                (rmatrix_mul k s s s (beal_deg_dia k s m)
                                     (rmatrix_mul k s s s Q B)) e /\
              beal_deg_energy v s e +
              sum s (\i. abs (beal_deg_sp v (m i))) <=
              beal_deg_energy v s d /\
              !b. (!i. i IN s ==> abs (beal_deg_sp v (m i)) <= b)
                  ==> beal_deg_size v s
                        (rmatrix_mul k s s s (rmatrix_mul k s s s B U)
                                             (rmatrix_inv k s B))
                        (exp (&2 * b))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `rmatrix_mul k s s s (B:N->N->A) U IN
    group_carrier (rmatrix_general_linear_group k s) /\
    rmatrix_inv k s B IN group_carrier (rmatrix_general_linear_group k s) /\
    rmatrix_mul k s s s (rmatrix_mul k s s s B U) (rmatrix_inv k s B) IN
    group_carrier (rmatrix_general_linear_group k s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RMATRIX_GENERAL_LINEAR_GROUP; GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `s:N->bool`;
    `rmatrix_mul k s s s (rmatrix_mul k s s s (B:N->N->A) U)
                         (rmatrix_inv k s B)`] BEAL_DEG_EXISTS_SING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:N->A` (CONJUNCTS_THEN2 ASSUME_TAC
   (fun th -> ASSUME_TAC th THEN MP_TAC th))) THEN
  GEN_REWRITE_TAC LAND_CONV [beal_deg_sing] THEN
  INTRO_TAC "@P Q. Pin Qin Piso Qiso dec" THEN
  SUBGOAL_THEN
   `?m:N->A. !i. ring_unit k (m i) /\
                 beal_deg_sp v (m i) = beal_deg_sp v ((r:N->A) i) / &2`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SKOLEM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rmatrix_inv k s (P:N->N->A) IN
    group_carrier (rmatrix_general_linear_group k s) /\
    beal_deg_dia k s (r:N->A) IN
    group_carrier (rmatrix_general_linear_group k s) /\
    beal_deg_dia k s (m:N->A) IN
    group_carrier (rmatrix_general_linear_group k s) /\
    rmatrix_mul k s s s Q (B:N->N->A) IN
    group_carrier (rmatrix_general_linear_group k s) /\
    rmatrix_mul k s s s (beal_deg_dia k s m) (rmatrix_mul k s s s Q B) IN
    group_carrier (rmatrix_general_linear_group k s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_DEG_DIA; GSYM RMATRIX_GENERAL_LINEAR_GROUP; GROUP_MUL;
                 GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rmatrix_mul k s s s (beal_deg_dia k s (r:N->A)) (rmatrix_mul k s s s Q B) =
    rmatrix_mul k s s s (rmatrix_inv k s P) (rmatrix_mul k s s s B U)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_DEG_ENDPOINT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "dec" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `beal_deg_lcd k v s
      (rmatrix_mul k s s s (beal_deg_dia k s (m:N->A))
                           (rmatrix_mul k s s s Q B)) =
    beal_deg_lcd k v s (B:N->N->A)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_DEG_LCD_MUL; BEAL_DEG_ISO_LCD_ZERO; BEAL_DEG_LCD_DIA] THEN
    SUBGOAL_THEN `sum s (\i. beal_deg_sp v ((r:N->A) i) / &2) = &0`
    SUBST1_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    REWRITE_TAC[real_div; SUM_RMUL] THEN
    ASM_SMT_TAC[BEAL_DEG_SING_SUM; BEAL_DEG_LCD_MUL; BEAL_DEG_LCD_INV;
      BEAL_DEG_ISO_LCD_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `s:N->bool`;
    `rmatrix_mul k s s s (beal_deg_dia k s (m:N->A))
                         (rmatrix_mul k s s s Q (B:N->N->A))`]
   BEAL_DEG_EXISTS_SING_TRI) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:N->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `beal_deg_energy v s (e:N->A) +
    sum s (\i. abs (beal_deg_sp v ((m:N->A) i))) <=
    beal_deg_energy v s (d:N->A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_DEG_MID_ENERGY THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `rmatrix_mul k s s s (Q:N->N->A) B`; `r:N->A`] THEN
    ASM_SMT_TAC[BEAL_DEG_SING_LEFT; BEAL_DEG_ISO_INV; BEAL_DEG_SING_RIGHT];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`r:N->A`; `m:N->A`; `rmatrix_inv k s (P:N->N->A)`; `Q:N->N->A`;
    `e:N->A`] THEN
  ASM_SMT_TAC[BEAL_DEG_ISO_INV; BEAL_DEG_SING_SIZE]);;

(* A tuple B in the price sublevel of A, with the determinant prices of A,   *)
(* that conjugates every allowed symmetry into the exp(2 delta)-ball         *)
let BEAL_DEG_NEAR_CENTER = prove
 (`!(k:A ring) v (J:M->bool) (D:M->N->bool) f A delta.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE J /\
        (!j. j IN J ==> FINITE (D j)) /\
        (!y. ?x. ring_unit k x /\ beal_deg_sp v x = y) /\
        beal_deg_matrix_price k v J D f /\
        A IN group_carrier (beal_deg_glt k J D) /\ &0 < delta
        ==> ?B. B IN group_carrier (beal_deg_glt k J D) /\
                f B <= f A /\
                (!j. j IN J
                     ==> beal_deg_lcd k v (D j) (B j) =
                         beal_deg_lcd k v (D j) (A j)) /\
                !U. U IN group_carrier (beal_deg_glt k J D) /\
                    (!j. j IN J ==> beal_deg_iso k v (D j) (U j)) /\
                    f (group_mul (beal_deg_glt k J D) B U) <= f B
                    ==> !j. j IN J
                            ==> beal_deg_size v (D j)
                                  (rmatrix_mul k (D j) (D j) (D j)
                                     (rmatrix_mul k (D j) (D j) (D j)
                                        (B j) (U j))
                                     (rmatrix_inv k (D j) (B j)))
                                  (exp (&2 * delta))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(SPEC_ALL BEAL_DEG_MIN_ENERGY) THEN ASM_REWRITE_TAC[] THEN
  INTRO_TAC "@B d. Bin dunit fB lcdB singB min" THEN
  EXISTS_TAC `B:M->N->N->A` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `U:M->N->N->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!j. j IN J
         ==> (B:M->N->N->A) j IN
             group_carrier (rmatrix_general_linear_group k (D j))) /\
    (!j. j IN J
         ==> (U:M->N->N->A) j IN
             group_carrier (rmatrix_general_linear_group k (D j)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_DEG_GLT_CARRIER]; ALL_TAC] THEN
  MP_TAC(GEN `j:M` (DISCH `(j:M) IN J` (ISPECL
   [`k:A ring`; `v:A->real`; `(D:M->N->bool) j`; `(B:M->N->N->A) j`;
    `(U:M->N->N->A) j`; `(d:M->N->A) j`] BEAL_DEG_NEAR_CENTER_STEP))) THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(LABEL_TAC "loc") THEN
  SUBGOAL_THEN
   `?(Pt:M->N->N->A) (Qt:M->N->N->A).
        Pt IN group_carrier (beal_deg_glt k J D) /\
        Qt IN group_carrier (beal_deg_glt k J D) /\
        (!j. j IN J ==> Pt j = (P:M->N->N->A) j /\ Qt j = (Q:M->N->N->A) j)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`RESTRICTION J (P:M->N->N->A)`; `RESTRICTION J (Q:M->N->N->A)`] THEN
    ASM_SMT_TAC[BEAL_DEG_GLT_CARRIER; IN; RESTRICTION_IN_EXTENSIONAL;
      RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:(M->N->N->A)->real)
      (group_mul (beal_deg_glt k J D) (beal_deg_dias k J D (m:M->N->A))
         (group_mul (beal_deg_glt k J D) Qt B)) <= f B`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`; `J:M->bool`; `D:M->N->bool`;
      `f:(M->N->N->A)->real`;
      `group_mul (beal_deg_glt k J D) (Qt:M->N->N->A) B`; `r:M->N->A`;
      `m:M->N->A`] BEAL_DEG_MATRIX_PRICE_MID) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`; `J:M->bool`; `D:M->N->bool`;
      `f:(M->N->N->A)->real`; `Qt:M->N->N->A`; `B:M->N->N->A`]
     BEAL_DEG_MATRIX_PRICE_ISO) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`; `J:M->bool`; `D:M->N->bool`;
      `f:(M->N->N->A)->real`; `Pt:M->N->N->A`;
      `group_mul (beal_deg_glt k J D) (B:M->N->N->A) U`]
     BEAL_DEG_MATRIX_PRICE_ISO) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    SUBGOAL_THEN
     `group_mul (beal_deg_glt k J D) (Pt:M->N->N->A)
        (group_mul (beal_deg_glt k J D) (B:M->N->N->A) U) =
      group_mul (beal_deg_glt k J D) (beal_deg_dias k J D (r:M->N->A))
        (group_mul (beal_deg_glt k J D) Qt B)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[BEAL_DEG_GLT_MUL; RESTRICTION_EXTENSION; RESTRICTION;
        beal_deg_dias];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum J (\j. sum ((D:M->N->bool) j)
                 (\i. abs (beal_deg_sp v ((m:M->N->A) j i)))) <= delta`
  ASSUME_TAC THENL
   [REMOVE_THEN "min" (MP_TAC o SPECL
     [`group_mul (beal_deg_glt k J D) (beal_deg_dias k J D (m:M->N->A))
         (group_mul (beal_deg_glt k J D) (Qt:M->N->N->A) B)`;
      `e:M->N->A`]) THEN
    ASM_SIMP_TAC[GROUP_MUL; BEAL_DEG_GLT_MUL; RESTRICTION; beal_deg_dias;
      BEAL_DEG_DIAS; beal_deg_total] THEN
    SUBGOAL_THEN
     `sum J (\j. beal_deg_energy v ((D:M->N->bool) j) ((e:M->N->A) j) +
                 sum (D j) (\i. abs (beal_deg_sp v ((m:M->N->A) j i)))) <=
      sum J (\j. beal_deg_energy v (D j) ((d:M->N->A) j))`
    MP_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[SUM_ADD] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `j:M` THEN DISCH_TAC THEN
  REMOVE_THEN "loc" (MP_TAC o SPEC `j:M`) THEN ASM_SIMP_TAC[] THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  X_GEN_TAC `i:N` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\j:M. sum ((D:M->N->bool) j)
             (\i. abs (beal_deg_sp v ((m:M->N->A) j i)))`;
    `J:M->bool`; `j:M`] BEAL_DEG_SUM_SINGLE_LE) THEN
  MP_TAC(ISPECL
   [`\i:N. abs (beal_deg_sp v ((m:M->N->A) j i))`;
    `(D:M->N->bool) j`; `i:N`] BEAL_DEG_SUM_SINGLE_LE) THEN
  ASM_SMT_TAC[SUM_POS_LE]);;

(* The span test: quantitative span in dual form; loss is an additive        *)
(* log-price loss                                                            *)
let beal_deg_span_test = new_definition
 `beal_deg_span_test (k:A ring) (v:A->real) (s:N->bool) (gs:G->bool)
                     (U:G->N->N->A) (loss:real) <=>
    !x b. (!i j. i IN s /\ j IN s ==> x i j IN ring_carrier k) /\
          (!g. g IN gs
               ==> v (ring_sum k s
                        (\i. ring_sum k s
                               (\j. ring_mul k (x i j) (U g i j)))) <=
                   exp b)
          ==> !i j. i IN s /\ j IN s ==> v (x i j) <= exp (b + loss)`;;

let BEAL_DEG_EXISTS_MAX = prove
 (`!(f:X->real) u.
        FINITE u /\ ~(u = {}) ==> ?x. x IN u /\ !y. y IN u ==> f y <= f x`,
  MATCH_ACCEPT_TAC BEAL_DEG_ARGMAX);;

let BEAL_DEG_INV_OF_SPAN = prove
 (`!(k:A ring) v (s:N->bool) (gs:G->bool) U loss B b.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE s /\
        ~(s = {}) /\
        (!g. g IN gs
             ==> U g IN group_carrier (rmatrix_general_linear_group k s)) /\
        beal_deg_span_test k v s gs U loss /\
        B IN group_carrier (rmatrix_general_linear_group k s) /\
        (!g. g IN gs
             ==> beal_deg_size v s
                   (rmatrix_mul k s s s (rmatrix_mul k s s s B (U g))
                                        (rmatrix_inv k s B))
                   (exp b))
        ==> beal_deg_size v s (rmatrix_inv k s B)
              (exp (b + loss - beal_deg_lcd k v s B / &(CARD s)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ABBREV_TAC `Bi = rmatrix_inv k s (B:N->N->A)` THEN
  SUBGOAL_THEN
   `(!a c:N. a IN s /\ c IN s ==> (B:N->N->A) a c IN ring_carrier k) /\
    (!a c:N. a IN s /\ c IN s ==> (Bi:N->N->A) a c IN ring_carrier k) /\
    (!g a c:N. g IN gs /\ a IN s /\ c IN s
               ==> (U:G->N->N->A) g a c IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Bi" THEN
    ASM_SMT_TAC[RMATRIX_ENTRY; RMATRIX_INV; IN_RMATRIX_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\(a:N,c:N). (v:A->real) ((B:N->N->A) a c)`;
                 `(s:N->bool) CROSS s`] BEAL_DEG_EXISTS_MAX) THEN
  ASM_SIMP_TAC[FINITE_CROSS; CROSS_EQ_EMPTY; EXISTS_PAIR_THM; FORALL_PAIR_THM;
    IN_CROSS] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:N` (X_CHOOSE_THEN `i:N` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `exp (beal_deg_lcd k v s (B:N->N->A) / &(CARD (s:N->bool))) <= v (B j i)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `CARD (s:N->bool)` THEN
    ASM_SMT_TAC[CARD_EQ_0; ABSOLUTE_VALUE_POS; REAL_EXP_N; REAL_DIV_LMUL;
      BEAL_DEG_SIZE_DET_LE; beal_deg_size];
    ALL_TAC] THEN
  REWRITE_TAC[beal_deg_size] THEN MAP_EVERY X_GEN_TAC [`a:N`; `l:N`] THEN
  STRIP_TAC THEN
  SIMP_TAC[REAL_ARITH `b + loss - L = (b + loss) - L`; REAL_EXP_SUB;
    REAL_LE_RDIV_EQ; REAL_EXP_POS_LT] THEN
  TRANS_TAC REAL_LE_TRANS `v ((Bi:N->N->A) a l) * v ((B:N->N->A) j i)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; ABSOLUTE_VALUE_POS];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`\(i':N) (a':N). ring_mul k ((B:N->N->A) j i') ((Bi:N->N->A) a' l)`;
    `b:real`] o GEN_REWRITE_RULE I [beal_deg_span_test]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    X_GEN_TAC `g:G` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:G` o check
     (fun th -> can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "beal_deg_size")) (concl th))) THEN
    ASM_REWRITE_TAC[beal_deg_size] THEN
    DISCH_THEN(MP_TAC o SPECL [`j:N`; `l:N`]) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k (s:N->bool)
        (\a'. ring_sum k s
                (\i'. ring_mul k
                        (ring_mul k ((B:N->N->A) j i') ((U:G->N->N->A) g i' a'))
                        ((Bi:N->N->A) a' l)))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RMATRIX_MUL_COMPONENT; RING_SUM_EQ; RING_SUM_RMUL; RING_MUL];
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i':N` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a':N` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC(RING_RULE
       `!(r:A ring) x y z.
          x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r
          ==> ring_mul r (ring_mul r x y) z = ring_mul r (ring_mul r x z) y`) THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPECL [`i:N`; `a:N`]) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; REAL_MUL_SYM]]);;

let BEAL_DEG_DET_BOUND = prove
 (`!(k:A ring) v (J:M->bool) (D:M->N->bool) f (gs:G->bool) U loss A.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE J /\
        (!j. j IN J ==> FINITE (D j) /\ ~(D j = {})) /\
        (!y. ?x. ring_unit k x /\ beal_deg_sp v x = y) /\
        beal_deg_matrix_price k v J D f /\
        (!g. g IN gs ==> U g IN group_carrier (beal_deg_glt k J D)) /\
        (!g j. g IN gs /\ j IN J ==> beal_deg_iso k v (D j) (U g j)) /\
        (!B g. B IN group_carrier (beal_deg_glt k J D) /\ g IN gs
               ==> f (group_mul (beal_deg_glt k J D) B (U g)) <= f B) /\
        (!j. j IN J
             ==> beal_deg_span_test k v (D j) gs (\g. U g j) (loss j)) /\
        A IN group_carrier (beal_deg_glt k J D)
        ==> f (group_id (beal_deg_glt k J D)) +
            sum J (\j. beal_deg_lcd k v (D j) (A j) / &(CARD (D j)) -
                       loss j) <=
            f A`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!j. j IN J ==> FINITE ((D:M->N->bool) j)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!delta. &0 < delta
            ==> (f:(M->N->N->A)->real) (group_id (beal_deg_glt k J D)) <=
                f A +
                sum J (\j. &2 * delta -
                           (beal_deg_lcd k v (D j) (A j) / &(CARD (D j)) -
                            loss j))`
  ASSUME_TAC THENL
   [X_GEN_TAC `delta:real` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL BEAL_DEG_NEAR_CENTER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:M->N->N->A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`; `J:M->bool`; `D:M->N->bool`;
      `f:(M->N->N->A)->real`; `group_inv (beal_deg_glt k J D) (B:M->N->N->A)`;
      `B:M->N->N->A`;
      `\j:M. &2 * delta -
             (beal_deg_lcd k v (D j) ((A:M->N->N->A) j) / &(CARD (D j)) -
              loss j)`] BEAL_DEG_MATRIX_PRICE_LEFT) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV; BEAL_DEG_GLT_INV; RESTRICTION] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `j:M` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `v:A->real`; `(D:M->N->bool) j`; `gs:G->bool`;
        `\g:G. (U:G->M->N->N->A) g j`; `(loss:M->real) j`;
        `(B:M->N->N->A) j`; `&2 * delta`] BEAL_DEG_INV_OF_SPAN) THEN
      ASM_SMT_TAC[BEAL_DEG_GLT_CARRIER];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC
   `c = sum J (\j. beal_deg_lcd k v ((D:M->N->bool) j) ((A:M->N->N->A) j) /
                   &(CARD (D j)) - loss j)` THEN
  SUBGOAL_THEN
   `!delta. &0 < delta
            ==> (f:(M->N->N->A)->real) (group_id (beal_deg_glt k J D)) <=
                f A + (&(CARD (J:M->bool)) * &2 * delta - c)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_SUB; SUM_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  ABBREV_TAC
   `eps = (f:(M->N->N->A)->real) (group_id (beal_deg_glt k J D)) + c - f A` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `eps / (&2 * &(CARD (J:M->bool)) + &2)`) THEN
  ASM_SMT_TAC[REAL_LT_DIV; REAL_DIV_RMUL]);;

type_invention_error := false;;
