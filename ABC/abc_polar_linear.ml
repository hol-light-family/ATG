(* ========================================================================= *)
(* The linear retraction theorem (ABC_POLAR_LINE_RETRACTION): the statement  *)
(* of ABC/abc_polar_linear_statement.ml holds, by the rational recurrence    *)
(* for the matrix with rows repeated q - 1 times, its reduction mod p, the   *)
(* square-free retraction and folding; the left inverse is A^t / card I mod  *)
(* p for p > card I (second moment: A^t A = card I).                         *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The statement is abc_polar_line_retraction_statement u v;               *)
(*   ABC_POLAR_LINE_RETRACTION holds for all universe sets u, v.             *)
(* Proof (internal lemmas of this file). ABC_POLAR_MOMENTS_MIXED and         *)
(* _ORTHOGONAL are the polarization of the second moment and the integer     *)
(* identity sum A i j * A i l = card I for j = l and 0 otherwise;            *)
(* ABC_POLAR_LINE_INVERSE gives the left inverse (b j i =                    *)
(* (card I)^-1 * A i j in integer_mod_ring p, p > card I). The main proof    *)
(* takes T = {t | t < q - 1}, applies ABC_POLAR_CUBE_RECURRENCE_MOD to the   *)
(* replicated matrix (ABC_POLAR_MOMENTS_REPLICATE), ABC_POLAR_CUBE_SQUARE    *)
(* and ABC_POLAR_FOLD_RETRACTION. Helper: ABC_POLAR_SUM_DELTA_MUL.           *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_polar_linear_fold.ml";;
needs "ABC/abc_polar_linear_reduction.ml";;
needs "ABC/abc_polar_linear_square.ml";;
needs "ABC/abc_polar_linear_statement.ml";;
needs "ABC/abc_polar_repeat.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas.                                                          *)
(* ------------------------------------------------------------------------- *)

let ABC_POLAR_MOMENTS_MIXED = prove
 (`!(II:A->bool) (JJ:B->bool) (A:A->B->int) v w.
        FINITE II /\ FINITE JJ /\ abc_polar_moments II JJ A
        ==> sum II (\i. sum JJ (\k. real_of_int(A i k) * v k) *
                        sum JJ (\k. real_of_int(A i k) * w k)) =
            &(CARD II) * sum JJ (\k. v k * w k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`II:A->bool`; `JJ:B->bool`; `A:A->B->int`;
                 `\k:B. (v:B->real) k + w k`] ABC_POLAR_MOMENTS_SECOND) THEN
  MP_TAC(SPEC_ALL ABC_POLAR_MOMENTS_SECOND) THEN
  MP_TAC(ISPECL [`II:A->bool`; `JJ:B->bool`; `A:A->B->int`; `w:B->real`]
    ABC_POLAR_MOMENTS_SECOND) THEN
  ASM_REWRITE_TAC[REAL_ADD_LDISTRIB] THEN
  ASM_SIMP_TAC[SUM_ADD; SUM_LMUL; REAL_ARITH
    `(x + y) pow 2 = x pow 2 + &2 * (x * y) + y pow 2`] THEN
  ASM_SMT_TAC[]);;

let ABC_POLAR_SUM_DELTA_MUL = prove
 (`!(s:B->bool) (f:B->real) a.
        a IN s ==> sum s (\k. f k * (if k = a then &1 else &0)) = f a`,
  ASM_SMT_TAC[SUM_EQ; SUM_DELTA]);;

let ABC_POLAR_MOMENTS_ORTHOGONAL = prove
 (`!(II:A->bool) (JJ:B->bool) (A:A->B->int) j l.
        FINITE II /\ FINITE JJ /\ abc_polar_moments II JJ A /\
        j IN JJ /\ l IN JJ
        ==> isum II (\i. A i j * A i l) =
            &(CARD II) * (if j = l then &1 else &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[int_eq; int_isum; int_mul_th; COND_RAND;
    int_of_num_th; REAL_MUL_RID; REAL_MUL_RZERO] THEN
  MP_TAC(ISPECL [`II:A->bool`; `JJ:B->bool`; `A:A->B->int`;
                 `\k:B. if k = j then &1 else &0`;
                 `\k:B. if k = l then &1 else &0`] ABC_POLAR_MOMENTS_MIXED) THEN
  ASM_SIMP_TAC[ABC_POLAR_SUM_DELTA_MUL] THEN ASM_SMT_TAC[]);;

let ABC_POLAR_LINE_INVERSE = prove
 (`!(II:A->bool) (JJ:B->bool) (A:A->B->int) p.
        FINITE II /\ ~(II = {}) /\ FINITE JJ /\ abc_polar_moments II JJ A /\
        prime p /\ CARD II < p
        ==> ?b:B->A->int.
              (!j i. j IN JJ /\ i IN II
                     ==> b j i IN ring_carrier(integer_mod_ring p)) /\
              (!j l. j IN JJ /\ l IN JJ
                     ==> ring_sum (integer_mod_ring p) II
                           (\i. ring_mul (integer_mod_ring p) (b j i)
                                  (ring_of_int (integer_mod_ring p) (A i l))) =
                         (if j = l then ring_1 (integer_mod_ring p)
                          else ring_0 (integer_mod_ring p)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(integer_mod_ring p)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_int (integer_mod_ring p) (&(CARD(II:A->bool))) =
      ring_0 (integer_mod_ring p))`
  ASSUME_TAC THENL
   [REWRITE_TAC[INTEGER_MOD_RING_CLAUSES;
                INT_REM_EQ_0; GSYM num_divides] THEN
    ASM_SMT_TAC[DIVIDES_LE; CARD_EQ_0];
    ALL_TAC] THEN
  ABBREV_TAC
   `c = ring_inv (integer_mod_ring p)
          (ring_of_int (integer_mod_ring p) (&(CARD(II:A->bool))))` THEN
  SUBGOAL_THEN `(c:int) IN ring_carrier(integer_mod_ring p)` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN SIMP_TAC[RING_INV; RING_OF_INT]; ALL_TAC] THEN
  EXISTS_TAC
   `\j i. ring_mul (integer_mod_ring p) c
            (ring_of_int (integer_mod_ring p) ((A:A->B->int) i j))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_OF_INT]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_mul (integer_mod_ring p) c
      (ring_sum (integer_mod_ring p) II
        (\i. ring_mul (integer_mod_ring p)
               (ring_of_int (integer_mod_ring p) ((A:A->B->int) i j))
               (ring_of_int (integer_mod_ring p) (A i l))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_LMUL; RING_MUL; RING_OF_INT; RING_SUM_EQ; RING_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum (integer_mod_ring p) II
      (\i. ring_mul (integer_mod_ring p)
             (ring_of_int (integer_mod_ring p) ((A:A->B->int) i j))
             (ring_of_int (integer_mod_ring p) (A i l))) =
    ring_of_int (integer_mod_ring p) (isum II (\i. A i j * A i l))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`\i. (A:A->B->int) i j * A i l`; `II:A->bool`]
      (MATCH_MP RING_HOMOMORPHISM_SUM
        (ISPEC `integer_mod_ring p` RING_HOMOMORPHISM_INTEGER_RING_OF_INT))) THEN
    ASM_SIMP_TAC[INTEGER_RING; IN_UNIV; INTEGER_RING_SUM; o_DEF; RING_OF_INT_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_POLAR_MOMENTS_ORTHOGONAL] THEN
  ASM_SMT_TAC[FIELD_MUL_LINV; RING_OF_INT; RING_OF_INT_0;
    RING_MUL_RZERO]);;

let ABC_POLAR_LINE_RETRACTION = prove
 (`!(u:A->bool) (v:B->bool). abc_polar_line_retraction_statement u v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_polar_line_retraction_statement] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ABBREV_TAC `TT = {t:num | t < q - 1}` THEN
  SUBGOAL_THEN `FINITE(TT:num->bool) /\ CARD TT = q - 1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "TT" THEN REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(TT:num->bool = {})` ASSUME_TAC THENL
   [EXPAND_TAC "TT" THEN REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `0`) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `D = (CARD(II:A->bool) * q) DIV 10000` THEN
  SUBGOAL_THEN `100 * D <= CARD((TT:num->bool) CROSS (II:A->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_CROSS] THEN
    SUBGOAL_THEN `CARD(II:A->bool) * q <= 2 * ((q - 1) * CARD II)`
    MP_TAC THENL
     [SUBGOAL_THEN `?r. q = r + 2` (CHOOSE_THEN SUBST_ALL_TAC) THENL
       [EXISTS_TAC `q - 2` THEN ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SMT_TAC[RIGHT_ADD_DISTRIB];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(TT:num->bool) CROSS (II:A->bool)`; `JJ:B->bool`;
                 `\x:num#A. (A:A->B->int) (SND x)`; `D:num`]
    ABC_POLAR_CUBE_RECURRENCE_MOD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; ABC_POLAR_MOMENTS_REPLICATE; CROSS_EQ_EMPTY];
    DISCH_THEN(X_CHOOSE_TAC `N1:num`)] THEN
  EXISTS_TAC `MAX N1 (CARD(II:A->bool) + 1)` THEN
  X_GEN_TAC `p:num` THEN
  REWRITE_TAC[ARITH_RULE `MAX a b <= p <=> a <= p /\ b <= p`] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_LINE_INVERSE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(num#A->bool)->(B->num)->int`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `(TT:num->bool) CROSS (II:A->bool)`;
                 `JJ:B->bool`; `\x:num#A. (A:A->B->int) (SND x)`; `D:num`;
                 `w:(num#A->bool)->(B->num)->int`] ABC_POLAR_CUBE_SQUARE) THEN
  ASM_SIMP_TAC[FINITE_CROSS] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:((num#A->num)->int)->((B->num)->int)`
    (ASSUME_TAC o BETA_RULE)) THEN
  MATCH_MP_TAC(INST_TYPE [`:num`,`:C`] ABC_POLAR_FOLD_RETRACTION) THEN
  ASM_SMT_TAC[RING_OF_INT]);;
