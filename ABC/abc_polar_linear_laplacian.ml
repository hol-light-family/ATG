(* ========================================================================= *)
(* Koszul positivity: on the real-valued closed 1-forms supported in one low *)
(* layer of the cube, the Laplacian (divergence followed by gradient) is     *)
(* injective (ABC_POLAR_CUBE_HARMONIC).                                      *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Cube functions as in ABC/abc_polar_linear_cube.ml, with values in the   *)
(*   ring real_ring; the divergence sum over l IN JJ is the real sum. The    *)
(*   equalities of functions (closedness, the hypothesis that the Laplacian  *)
(*   vanishes and the conclusion that y vanishes) are stated for j, l IN JJ  *)
(*   and s SUBSET II.                                                        *)
(* - Lemmas: the real forms of the operators (ABC_POLAR_CUBE_REAL_LOWER,     *)
(*   _REAL_RAISE, _REAL_DOWN, _REAL_UP, _REAL_LOWER_SUM, _REAL_DOWN_SUM,     *)
(*   _REAL_DOWN_UP), adjointness for the dot product over the subsets of II  *)
(*   (ABC_POLAR_CUBE_RAISE_ADJOINT, _UP_ADJOINT), the quadratic forms Q_s    *)
(*   (ABC_POLAR_CUBE_Q_POS, _Q_NONNEG), the identities ABC_POLAR_CUBE_POINT, *)
(*   _PAIR and _LAPLACIAN, and ABC_POLAR_SUM_SWAP3.                          *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_polar_moments.ml";;
needs "ABC/abc_polar_linear_cube.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_POLAR_CUBE_REAL_LOWER = prove
 (`!(i:A) (v:(A->bool)->real) s.
        abc_polar_cube_lower real_ring i v s =
        if i IN s then &0 else v (i INSERT s)`,
  REWRITE_TAC[abc_polar_cube_lower; REAL_RING_CLAUSES]);;

let ABC_POLAR_CUBE_REAL_RAISE = prove
 (`!(i:A) (v:(A->bool)->real) s.
        abc_polar_cube_raise real_ring i v s =
        if i IN s then v (s DELETE i) else &0`,
  REWRITE_TAC[abc_polar_cube_raise; REAL_RING_CLAUSES]);;

let ABC_POLAR_CUBE_REAL_DOWN = prove
 (`!(II:A->bool) (A:A->B->int) j (v:(A->bool)->real) s.
        abc_polar_cube_down real_ring II A j v s =
        sum II (\i. real_of_int(A i j) * abc_polar_cube_lower real_ring i v s)`,
  REWRITE_TAC[abc_polar_cube_down; REAL_RING_SUM; REAL_RING_OF_INT;
              REAL_RING_CLAUSES]);;

let ABC_POLAR_CUBE_REAL_UP = prove
 (`!(II:A->bool) (A:A->B->int) j (v:(A->bool)->real) s.
        abc_polar_cube_up real_ring II A j v s =
        sum II (\i. real_of_int(A i j) * abc_polar_cube_raise real_ring i v s)`,
  REWRITE_TAC[abc_polar_cube_up; REAL_RING_SUM; REAL_RING_OF_INT;
              REAL_RING_CLAUSES]);;

let ABC_POLAR_CUBE_RAISE_ADJOINT = prove
 (`!(II:A->bool) i (v:(A->bool)->real) w.
        FINITE II /\ i IN II
        ==> sum {s | s SUBSET II}
              (\s. v s * abc_polar_cube_raise real_ring i w s) =
            sum {s | s SUBSET II}
              (\s. abc_polar_cube_lower real_ring i v s * w s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ABC_POLAR_CUBE_REAL_LOWER; ABC_POLAR_CUBE_REAL_RAISE; COND_RAND;
    COND_RATOR; REAL_MUL_RZERO; REAL_MUL_LZERO] THEN
  ONCE_REWRITE_TAC[MESON[] `(if p then &0 else x:real) = (if ~p then x else &0)`] THEN
  REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
  MATCH_MP_TAC SUM_EQ_GENERAL_INVERSES THEN
  MAP_EVERY EXISTS_TAC [`\s:A->bool. s DELETE i`; `\s:A->bool. i INSERT s`] THEN
  ASM_SMT_TAC[]);;

let ABC_POLAR_CUBE_UP_ADJOINT = prove
 (`!(II:A->bool) (A:A->B->int) l (v:(A->bool)->real) w.
        FINITE II
        ==> sum {s | s SUBSET II}
              (\s. v s * abc_polar_cube_up real_ring II A l w s) =
            sum {s | s SUBSET II}
              (\s. abc_polar_cube_down real_ring II A l v s * w s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ABC_POLAR_CUBE_REAL_DOWN; ABC_POLAR_CUBE_REAL_UP; GSYM SUM_LMUL;
    GSYM SUM_RMUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_POWERSET] THEN DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o rand o snd) THEN
  ASM_SIMP_TAC[FINITE_POWERSET] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN BETA_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o ABS_CONV)
   [REAL_ARITH `v * a * r:real = a * v * r`] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC; SUM_LMUL] THEN
  ASM_SMT_TAC[ABC_POLAR_CUBE_RAISE_ADJOINT]);;

let ABC_POLAR_CUBE_Q_POS = prove
 (`!(II:A->bool) (JJ:B->bool) (A:A->B->int) (s:A->bool) (v:B->real).
        FINITE II /\ ~(II = {}) /\ FINITE JJ /\ abc_polar_moments II JJ A /\
        s SUBSET II /\ 100 * CARD s <= CARD II /\
        (?j. j IN JJ /\ ~(v j = &0))
        ==> &0 < sum II (\i. (if i IN s then --(&1) else &1) *
                             sum JJ (\j. real_of_int(A i j) * v j) pow 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_polar_moments] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:B->real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:B->real`) THEN
  ABBREV_TAC `b = sum JJ (\j. (v:B->real) j pow 2)` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 < b` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_POS_LT; REAL_POW_2; REAL_LT_SQUARE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&10 * b * sum II (\i. (if i IN s then --(&1) else &1) *
                          sum JJ (\j. real_of_int((A:A->B->int) i j) *
                                      (v:B->real) j) pow 2) >=
    sum II (\i. &10 * b * sum JJ (\j. real_of_int(A i j) * v j) pow 2 -
                sum JJ (\j. real_of_int(A i j) * v j) pow 4 -
                (if (i:A) IN s then &100 * b pow 2 else &0))`
  (LABEL_TAC "key") THENL
   [REWRITE_TAC[GSYM SUM_LMUL; real_ge] THEN MATCH_MP_TAC SUM_LE THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `i:A` THEN
    DISCH_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THENL
     [MP_TAC(SPEC `sum JJ (\j. real_of_int((A:A->B->int) i j) * (v:B->real) j)
                   pow 2 - &10 * b` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      MP_TAC(SPEC `sum JJ (\j. real_of_int((A:A->B->int) i j) * (v:B->real) j)
                   pow 2` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum II (\i. (if (i:A) IN s then &100 * b pow 2 else &0)) =
    &(CARD(s:A->bool)) * (&100 * b pow 2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
    SUBGOAL_THEN `{i:A | i IN II /\ i IN s} = s` SUBST1_TAC THENL
     [ASM SET_TAC[];
      ASM_SMT_TAC[SUM_CONST; FINITE_SUBSET]];
    ALL_TAC] THEN
  REMOVE_THEN "key" MP_TAC THEN
  ASM_SIMP_TAC[SUM_SUB; SUM_LMUL] THEN
  SUBGOAL_THEN `(&100 * &(CARD(s:A->bool))) * b pow 2 <=
                &(CARD(II:A->bool)) * b pow 2`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_POW_2];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LT_MUL_EQ; CARD_EQ_0]);;

let ABC_POLAR_CUBE_REAL_LOWER_SUM = prove
 (`!(i:A) (L:C->bool) (g:C->(A->bool)->real) s.
        abc_polar_cube_lower real_ring i (\t. sum L (\l. g l t)) s =
        sum L (\l. abc_polar_cube_lower real_ring i (g l) s)`,
  REWRITE_TAC[ABC_POLAR_CUBE_REAL_LOWER] THEN ASM_SMT_TAC[SUM_0]);;

let ABC_POLAR_CUBE_REAL_DOWN_SUM = prove
 (`!(II:A->bool) (A:A->B->int) j (L:C->bool) (g:C->(A->bool)->real) s.
        FINITE II /\ FINITE L
        ==> abc_polar_cube_down real_ring II A j (\t. sum L (\l. g l t)) s =
            sum L (\l. abc_polar_cube_down real_ring II A j (g l) s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ABC_POLAR_CUBE_REAL_DOWN; ABC_POLAR_CUBE_REAL_LOWER_SUM;
    GSYM SUM_LMUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let ABC_POLAR_CUBE_REAL_DOWN_UP = prove
 (`!(II:A->bool) (A:A->B->int) j l (v:(A->bool)->real) s.
        FINITE II /\ s SUBSET II
        ==> abc_polar_cube_down real_ring II A j
              (abc_polar_cube_up real_ring II A l v) s =
            sum II (\i. real_of_int(A i l) * real_of_int(A i j) *
                        (if i IN s then --(&1) else &1) * v s) +
            abc_polar_cube_up real_ring II A l
              (abc_polar_cube_down real_ring II A j v) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`real_ring`; `II:A->bool`; `A:A->B->int`; `j:B`; `l:B`;
                 `v:(A->bool)->real`; `s:A->bool`] ABC_POLAR_CUBE_DOWN_UP) THEN
  ASM_REWRITE_TAC[REAL_RING_CLAUSES; IN_UNIV; REAL_RING_SUM; REAL_RING_OF_INT;
                  ring_sub] THEN
  ASM_SMT_TAC[SUM_EQ]);;

let ABC_POLAR_SUM_SWAP3 = prove
 (`!(s:A->bool) (t:B->bool) (u:C->bool) F.
        FINITE s /\ FINITE t /\ FINITE u
        ==> sum s (\i. sum t (\j. sum u (\l. F i j l))) =
            sum t (\j. sum u (\l. sum s (\i. F i j l)))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:B` THEN DISCH_TAC THEN BETA_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[]);;

let ABC_POLAR_CUBE_POINT = prove
 (`!(II:A->bool) (JJ:B->bool) (A:A->B->int) (e:A->real) (z:B->real).
        FINITE II /\ FINITE JJ
        ==> sum JJ (\j. sum JJ (\l. z j *
                sum II (\i. real_of_int(A i l) * real_of_int(A i j) * e i * z l))) =
            sum II (\i. e i * sum JJ (\j. real_of_int(A i j) * z j) pow 2)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `sum II (\i. sum JJ (\j. sum JJ (\l.
       (e:A->real) i * (real_of_int((A:A->B->int) i j) * (z:B->real) j) *
       (real_of_int(A i l) * z l))))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[SUM_EQ; REAL_POW_2; REAL_MUL_SUM; SUM_LMUL]] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_POLAR_SUM_SWAP3 o rand o snd) THEN
  ASM_SMT_TAC[SUM_EQ; SUM_LMUL]);;

let ABC_POLAR_CUBE_PAIR = prove
 (`!(II:A->bool) (A:A->B->int) j l (y:B->(A->bool)->real).
        FINITE II /\
        (!s. s SUBSET II
             ==> abc_polar_cube_down real_ring II A j (y l) s =
                 abc_polar_cube_down real_ring II A l (y j) s)
        ==> sum {s | s SUBSET II}
              (\s. y j s * abc_polar_cube_down real_ring II A j
                             (abc_polar_cube_up real_ring II A l (y l)) s) =
            sum {s | s SUBSET II}
              (\s. y j s * sum II (\i. real_of_int(A i l) * real_of_int(A i j) *
                                       (if i IN s then --(&1) else &1) *
                                       y l s)) +
            sum {s | s SUBSET II}
              (\s. abc_polar_cube_down real_ring II A l (y j) s pow 2)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `sum {s | s SUBSET II}
      (\s. (y:B->(A->bool)->real) j s *
           sum II (\i. real_of_int((A:A->B->int) i l) * real_of_int(A i j) *
                       (if i IN s then --(&1) else &1) * y l s) +
           y j s * abc_polar_cube_up real_ring II A l
                     (abc_polar_cube_down real_ring II A j (y l)) s)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_EQ; ABC_POLAR_CUBE_REAL_DOWN_UP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_ADD; FINITE_POWERSET] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[ABC_POLAR_CUBE_UP_ADJOINT] THEN ASM_SMT_TAC[SUM_EQ; ETA_AX]);;

let ABC_POLAR_CUBE_LAPLACIAN = prove
 (`!(II:A->bool) (JJ:B->bool) (A:A->B->int) (y:B->(A->bool)->real).
        FINITE II /\ FINITE JJ /\
        (!j l s. j IN JJ /\ l IN JJ /\ s SUBSET II
                 ==> abc_polar_cube_down real_ring II A j (y l) s =
                     abc_polar_cube_down real_ring II A l (y j) s)
        ==> sum JJ (\j. sum {s | s SUBSET II}
              (\s. y j s *
                   abc_polar_cube_down real_ring II A j
                     (\t. sum JJ (\l. abc_polar_cube_up real_ring II A l (y l) t))
                     s)) =
            sum {s | s SUBSET II}
              (\s. sum II (\i. (if i IN s then --(&1) else &1) *
                               sum JJ (\j. real_of_int(A i j) * y j s) pow 2)) +
            sum JJ (\j. sum JJ (\l. sum {s | s SUBSET II}
              (\s. abc_polar_cube_down real_ring II A l (y j) s pow 2)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_POLAR_CUBE_REAL_DOWN_SUM; ETA_AX] THEN
  TRANS_TAC EQ_TRANS
   `sum JJ (\j. sum JJ (\l. sum {s | s SUBSET II}
      (\s. (y:B->(A->bool)->real) j s *
           abc_polar_cube_down real_ring II (A:A->B->int) j
             (abc_polar_cube_up real_ring II A l (y l)) s)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:B` THEN DISCH_TAC THEN BETA_TAC THEN
    REWRITE_TAC[GSYM SUM_LMUL] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_POWERSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_POLAR_CUBE_PAIR; SUM_ADD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_POLAR_SUM_SWAP3 o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_POWERSET] THEN DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_POLAR_SUM_SWAP3 o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_POWERSET; ABC_POLAR_CUBE_POINT]);;

let ABC_POLAR_CUBE_Q_NONNEG = prove
 (`!(II:A->bool) (JJ:B->bool) (A:A->B->int) d (y:B->(A->bool)->real) s.
        FINITE II /\ ~(II = {}) /\ FINITE JJ /\ abc_polar_moments II JJ A /\
        100 * d <= CARD II /\
        (!j. j IN JJ ==> abc_polar_cube_pure real_ring II d (y j)) /\
        s SUBSET II
        ==> &0 <= sum II (\i. (if i IN s then --(&1) else &1) *
                              sum JJ (\j. real_of_int(A i j) * y j s) pow 2) /\
            ((?j. j IN JJ /\ ~(y j s = &0))
             ==> &0 < sum II (\i. (if i IN s then --(&1) else &1) *
                                  sum JJ (\j. real_of_int(A i j) * y j s) pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(q ==> p) /\ (~r ==> p) /\ (r ==> q) ==> p /\ (r ==> q)`) THEN
  REPEAT CONJ_TAC THENL
   [REAL_ARITH_TAC;
    ASM_SMT_TAC[SUM_EQ_0];
    DISCH_THEN(X_CHOOSE_THEN `j:B` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC ABC_POLAR_CUBE_Q_POS THEN ASM_SMT_TAC[abc_polar_cube_pure;
      REAL_RING_CLAUSES]]);;

let ABC_POLAR_CUBE_HARMONIC = prove
 (`!(II:A->bool) (JJ:B->bool) (A:A->B->int) (d:num) (y:B->(A->bool)->real).
        FINITE II /\ ~(II = {}) /\ FINITE JJ /\ abc_polar_moments II JJ A /\
        100 * d <= CARD II /\
        (!j. j IN JJ ==> abc_polar_cube_pure real_ring II d (y j)) /\
        (!j l s. j IN JJ /\ l IN JJ /\ s SUBSET II
                 ==> abc_polar_cube_down real_ring II A j (y l) s =
                     abc_polar_cube_down real_ring II A l (y j) s) /\
        (!j s. j IN JJ /\ s SUBSET II
               ==> abc_polar_cube_down real_ring II A j
                     (\t. sum JJ
                            (\l. abc_polar_cube_up real_ring II A l (y l) t))
                     s = &0)
        ==> !j s. j IN JJ /\ s SUBSET II ==> y j s = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_POLAR_CUBE_LAPLACIAN) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_MUL_RZERO; SUM_0] THEN
  SUBGOAL_THEN
   `&0 <= sum JJ (\j. sum JJ (\l. sum {s | s SUBSET II}
      (\s. abc_polar_cube_down real_ring II (A:A->B->int) l
             ((y:B->(A->bool)->real) j) s pow 2)))`
  MP_TAC THENL
   [ASM_SIMP_TAC[SUM_POS_LE; REAL_LE_POW_2]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN {s | s SUBSET II}
        ==> &0 <= sum II (\i. (if (i:A) IN s then --(&1) else &1) *
                    sum JJ (\j. real_of_int((A:A->B->int) i j) *
                                (y:B->(A->bool)->real) j s) pow 2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL ABC_POLAR_CUBE_Q_NONNEG) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  X_GEN_TAC `j0:B` THEN X_GEN_TAC `s0:A->bool` THEN
  STRIP_TAC THEN
  ONCE_REWRITE_TAC[TAUT `p <=> ~ ~p`] THEN DISCH_THEN(ASSUME_TAC o
    REWRITE_RULE[REAL_NOT_LT]) THEN
  SUBGOAL_THEN
   `&0 < sum {s | s SUBSET II}
      (\s. sum II (\i. (if (i:A) IN s then --(&1) else &1) *
             sum JJ (\j. real_of_int((A:A->B->int) i j) *
                         (y:B->(A->bool)->real) j s) pow 2))`
  MP_TAC THENL
   [MATCH_MP_TAC SUM_POS_LT THEN ASM_SIMP_TAC[FINITE_POWERSET] THEN
    EXISTS_TAC `s0:A->bool` THEN ASM_SIMP_TAC[IN_ELIM_THM] THEN
    MP_TAC(INST [`s0:A->bool`,`s:A->bool`] (SPEC_ALL ABC_POLAR_CUBE_Q_NONNEG)) THEN
    ASM_SMT_TAC[];
    ASM_REAL_ARITH_TAC]);;
