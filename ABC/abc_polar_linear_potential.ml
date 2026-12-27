(* ========================================================================= *)
(* Koszul exactness in degree one: a closed 1-form y (down A j (y l) =       *)
(* down A l (y j)) supported in a low layer d of the cube is a gradient,     *)
(* y j = down A j v with v supported in layer d + 1                          *)
(* (ABC_POLAR_CUBE_POTENTIAL).                                               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The values are rational numbers: cube functions with values in          *)
(*   real_ring satisfying the predicate rational (Library/floor.ml) on the   *)
(*   subsets of II, and the solution v is rational-valued.                   *)
(*   ABC/abc_polar_linear_recurrence.ml applies the theorem to forms with    *)
(*   polynomial values coefficientwise, one monomial at a time (the          *)
(*   operators act on each coefficient separately).                          *)
(* - Cube functions and pointwise equalities as in                           *)
(*   ABC/abc_polar_linear_cube.ml.                                           *)
(* Proof (the definitions and lemmas of this file).                          *)
(* - abc_polar_cube_div x = sum over l of up A l (x l) (the adjoint of the   *)
(*   gradient v -> (down A j v)_j), abc_polar_cube_curl x j l =              *)
(*   down A j (x l) - down A l (x j), abc_polar_cube_curlt (the adjoint of   *)
(*   curl) and abc_polar_cube_hodge x = grad (div x) + curlt (curl x).       *)
(* - ABC_POLAR_CUBE_HODGE_IDENTITY: the pairing of hodge x with x is the sum *)
(*   of the squares of div x and curl x; with ABC_POLAR_CUBE_HARMONIC this   *)
(*   makes hodge injective on 1-forms of layer d (_HODGE_INJ).               *)
(* - ABC_POLAR_LINSYS_RAT: an injective square rational system has a         *)
(*   rational solution (ABC_POLAR_LINSYS over rational_field).               *)
(* - ABC_POLAR_CUBE_POT_SOLVE: hodge X = y with X rational in layer d, by    *)
(*   ABC_POLAR_LINSYS_RAT in the coordinates (j,s) with CARD s = d.          *)
(* - ABC_POLAR_CUBE_POT_FINISH: y closed forces curl (curlt (curl X)) = 0,   *)
(*   hence by the curl adjunction (_CURL_ADJOINT) curlt (curl X) = 0, so     *)
(*   v = div X.                                                              *)
(* - Helpers: ABC_POLAR_CUBE_REAL_LOWER_LIN, _REAL_RAISE_LIN,                *)
(*   _REAL_DOWN_LIN, _REAL_UP_LIN, _REAL_DOWN_RATIONAL, _REAL_UP_RATIONAL,   *)
(*   _GRAD_DIV_ADJOINT, _CURL_ADJOINT, _DIV_LIN, _CURL_LIN, _CURLT_LIN,      *)
(*   _HODGE_LIN, _CURL_ZERO, _DIV_PURE, _HODGE_PURE, _HODGE_RATIONAL,        *)
(*   _FORM_APPLY, _REAL_DOWN_SUB, _REAL_DOWN_COMM.                           *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_polar_linear_cube.ml";;
needs "ABC/abc_polar_linear_laplacian.ml";;
needs "ABC/abc_polar_moments.ml";;
needs "ABC/abc_polar_dual_pairing.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The operators: divergence, curl, its adjoint, Hodge operator.             *)
(* ------------------------------------------------------------------------- *)

let abc_polar_cube_div = new_definition
 `abc_polar_cube_div (II:A->bool) (JJ:B->bool) (A:A->B->int)
                     (x:B->(A->bool)->real) =
        \t. sum JJ (\l. abc_polar_cube_up real_ring II A l (x l) t)`;;
let abc_polar_cube_curl = new_definition
 `abc_polar_cube_curl (II:A->bool) (A:A->B->int) (x:B->(A->bool)->real) =
        \j l r. abc_polar_cube_down real_ring II A j (x l) r -
                abc_polar_cube_down real_ring II A l (x j) r`;;
let abc_polar_cube_curlt = new_definition
 `abc_polar_cube_curlt (II:A->bool) (JJ:B->bool) (A:A->B->int)
                       (z:B->B->(A->bool)->real) =
        \m s. sum JJ (\j. abc_polar_cube_up real_ring II A j (z j m) s) -
              sum JJ (\l. abc_polar_cube_up real_ring II A l (z m l) s)`;;
let abc_polar_cube_hodge = new_definition
 `abc_polar_cube_hodge (II:A->bool) (JJ:B->bool) (A:A->B->int)
                       (x:B->(A->bool)->real) =
        \j s. abc_polar_cube_down real_ring II A j
                (abc_polar_cube_div II JJ A x) s +
              abc_polar_cube_curlt II JJ A (abc_polar_cube_curl II A x) j s`;;

(* ------------------------------------------------------------------------- *)
(* Lemmas.                                                                   *)
(* ------------------------------------------------------------------------- *)

let ABC_POLAR_CUBE_REAL_LOWER_LIN = prove
 (`!(i:A) (K:Q->bool) (c:Q->real) (w:Q->(A->bool)->real) s.
        abc_polar_cube_lower real_ring i (\t. sum K (\q. c q * w q t)) s =
        sum K (\q. c q * abc_polar_cube_lower real_ring i (w q) s)`,
  REWRITE_TAC[ABC_POLAR_CUBE_REAL_LOWER] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_RZERO; SUM_0]);;

let ABC_POLAR_CUBE_REAL_RAISE_LIN = prove
 (`!(i:A) (K:Q->bool) (c:Q->real) (w:Q->(A->bool)->real) s.
        abc_polar_cube_raise real_ring i (\t. sum K (\q. c q * w q t)) s =
        sum K (\q. c q * abc_polar_cube_raise real_ring i (w q) s)`,
  REWRITE_TAC[ABC_POLAR_CUBE_REAL_RAISE] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_RZERO; SUM_0]);;

let ABC_POLAR_CUBE_REAL_DOWN_LIN = prove
 (`!(II:A->bool) (A:A->B->int) j (K:Q->bool) (c:Q->real)
    (w:Q->(A->bool)->real) s.
        FINITE II /\ FINITE K
        ==> abc_polar_cube_down real_ring II A j
              (\t. sum K (\q. c q * w q t)) s =
            sum K (\q. c q * abc_polar_cube_down real_ring II A j (w q) s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ABC_POLAR_CUBE_REAL_DOWN; ABC_POLAR_CUBE_REAL_LOWER_LIN; GSYM SUM_LMUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  ASM_SMT_TAC[SUM_EQ]);;

let ABC_POLAR_CUBE_REAL_UP_LIN = prove
 (`!(II:A->bool) (A:A->B->int) j (K:Q->bool) (c:Q->real)
    (w:Q->(A->bool)->real) s.
        FINITE II /\ FINITE K
        ==> abc_polar_cube_up real_ring II A j
              (\t. sum K (\q. c q * w q t)) s =
            sum K (\q. c q * abc_polar_cube_up real_ring II A j (w q) s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ABC_POLAR_CUBE_REAL_UP; ABC_POLAR_CUBE_REAL_RAISE_LIN; GSYM SUM_LMUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  ASM_SMT_TAC[SUM_EQ]);;

let ABC_POLAR_CUBE_REAL_DOWN_RATIONAL = prove
 (`!(II:A->bool) (A:A->B->int) j (w:(A->bool)->real) s.
        (!t. rational(w t))
        ==> rational(abc_polar_cube_down real_ring II A j w s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ABC_POLAR_CUBE_REAL_DOWN] THEN
  MATCH_MP_TAC RATIONAL_SUM THEN ASM_SMT_TAC[ABC_POLAR_CUBE_REAL_LOWER; RATIONAL_CLOSED;
    INTEGER_REAL_OF_INT]);;

let ABC_POLAR_CUBE_REAL_UP_RATIONAL = prove
 (`!(II:A->bool) (A:A->B->int) j (w:(A->bool)->real) s.
        (!t. rational(w t))
        ==> rational(abc_polar_cube_up real_ring II A j w s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ABC_POLAR_CUBE_REAL_UP] THEN
  MATCH_MP_TAC RATIONAL_SUM THEN ASM_SMT_TAC[ABC_POLAR_CUBE_REAL_RAISE; RATIONAL_CLOSED;
    INTEGER_REAL_OF_INT]);;

let ABC_POLAR_CUBE_GRAD_DIV_ADJOINT = prove
 (`!(II:A->bool) (JJ:B->bool) (A:A->B->int) (v:(A->bool)->real) x.
        FINITE II /\ FINITE JJ
        ==> sum JJ (\j. sum {s | s SUBSET II}
                  (\s. abc_polar_cube_down real_ring II A j v s * x j s)) =
            sum {s | s SUBSET II} (\t. v t * abc_polar_cube_div II JJ A x t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_cube_div; GSYM SUM_LMUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o rand o snd) THEN
  ASM_SIMP_TAC[FINITE_POWERSET; ABC_POLAR_CUBE_UP_ADJOINT]);;

let ABC_POLAR_CUBE_CURL_ADJOINT = prove
 (`!(II:A->bool) (JJ:B->bool) (A:A->B->int) (x:B->(A->bool)->real) z.
        FINITE II /\ FINITE JJ
        ==> sum JJ (\j. sum JJ (\l. sum {s | s SUBSET II}
                  (\r. abc_polar_cube_curl II A x j l r * z j l r))) =
            sum JJ (\m. sum {s | s SUBSET II}
                  (\s. x m s * abc_polar_cube_curlt II JJ A z m s))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_polar_cube_curl; abc_polar_cube_curlt; REAL_SUB_RDISTRIB; REAL_SUB_LDISTRIB] THEN
  ASM_SIMP_TAC[SUM_SUB; FINITE_POWERSET] THEN BINOP_TAC THEN
  ASM_SIMP_TAC[GSYM ABC_POLAR_CUBE_UP_ADJOINT; ETA_AX; GSYM SUM_LMUL] THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) ABC_POLAR_SUM_SWAP3 o lhand o snd);
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:B` THEN DISCH_TAC THEN BETA_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd)] THEN
  ASM_SIMP_TAC[FINITE_POWERSET]);;

let ABC_POLAR_CUBE_HODGE_IDENTITY = prove
 (`!(II:A->bool) (JJ:B->bool) (A:A->B->int) (x:B->(A->bool)->real).
        FINITE II /\ FINITE JJ
        ==> sum JJ (\j. sum {s | s SUBSET II}
                  (\s. abc_polar_cube_hodge II JJ A x j s * x j s)) =
            sum {s | s SUBSET II} (\t. abc_polar_cube_div II JJ A x t pow 2) +
            sum JJ (\j. sum JJ (\l. sum {s | s SUBSET II}
                  (\r. abc_polar_cube_curl II A x j l r pow 2)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_cube_hodge; REAL_ADD_RDISTRIB] THEN
  ASM_SIMP_TAC[SUM_ADD; FINITE_POWERSET] THEN BINOP_TAC THENL
   [ASM_SIMP_TAC[ABC_POLAR_CUBE_GRAD_DIV_ADJOINT; REAL_POW_2];
    ASM_SIMP_TAC[ABC_POLAR_CUBE_CURL_ADJOINT; REAL_POW_2] THEN
    MATCH_MP_TAC SUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC SUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    REWRITE_TAC[ETA_AX] THEN REAL_ARITH_TAC]);;

let ABC_POLAR_CUBE_SUM_POS_EQ_0_IFF = prove
 (`!(f:Z->real) s.
        FINITE s /\ (!x. x IN s ==> &0 <= f x)
        ==> (sum s f = &0 <=> !x. x IN s ==> f x = &0)`,
  MESON_TAC[SUM_POS_EQ_0; SUM_EQ_0]);;

let ABC_POLAR_CUBE_HODGE_INJ = prove
 (`!(II:A->bool) (JJ:B->bool) (A:A->B->int) (d:num) (x:B->(A->bool)->real).
        FINITE II /\ ~(II = {}) /\ FINITE JJ /\ abc_polar_moments II JJ A /\
        100 * d <= CARD II /\
        (!j. j IN JJ ==> abc_polar_cube_pure real_ring II d (x j)) /\
        (!j s. j IN JJ /\ s SUBSET II ==> abc_polar_cube_hodge II JJ A x j s = &0)
        ==> !j s. j IN JJ /\ s SUBSET II ==> x j s = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {s:A->bool | s SUBSET II}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_POWERSET]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL ABC_POLAR_CUBE_HODGE_IDENTITY) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `sum JJ (\j. sum {s | s SUBSET II}
      (\s. abc_polar_cube_hodge II JJ (A:A->B->int) (x:B->(A->bool)->real) j s *
           x j s)) = &0` SUBST1_TAC THENL
   [ASM_SIMP_TAC[REAL_MUL_LZERO; SUM_0]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REAL_ARITH
   `&0 = a + b ==> &0 <= a /\ &0 <= b ==> a = &0 /\ b = &0`)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[SUM_POS_LE; REAL_LE_POW_2]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_POLAR_CUBE_SUM_POS_EQ_0_IFF; SUM_POS_LE; REAL_LE_POW_2;
               IN_ELIM_THM; REAL_POW_EQ_0; ARITH_EQ] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC ABC_POLAR_CUBE_HARMONIC THEN
  MAP_EVERY EXISTS_TAC [`A:A->B->int`; `d:num`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[abc_polar_cube_curl];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`real_ring`; `II:A->bool`; `A:A->B->int`; `j:B`;
                   `s:A->bool`;
                   `abc_polar_cube_div II JJ (A:A->B->int) (x:B->(A->bool)->real)`]
      ABC_POLAR_CUBE_DOWN_ZERO) THEN
    ASM_SIMP_TAC[REAL_RING_CLAUSES; abc_polar_cube_div]]);;

let ABC_POLAR_CUBE_DIV_LIN = prove
 (`!(II:A->bool) (JJ:B->bool) (A:A->B->int) (K:Q->bool) (c:Q->real)
    (w:Q->B->(A->bool)->real) t.
        FINITE II /\ FINITE JJ /\ FINITE K
        ==> abc_polar_cube_div II JJ A (\j s. sum K (\q. c q * w q j s)) t =
            sum K (\q. c q * abc_polar_cube_div II JJ A (w q) t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_cube_div] THEN
  ASM_SIMP_TAC[ABC_POLAR_CUBE_REAL_UP_LIN] THEN REWRITE_TAC[ETA_AX] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[]);;

let ABC_POLAR_CUBE_CURL_LIN = prove
 (`!(II:A->bool) (A:A->B->int) (K:Q->bool) (c:Q->real)
    (w:Q->B->(A->bool)->real) j l r.
        FINITE II /\ FINITE K
        ==> abc_polar_cube_curl II A (\j s. sum K (\q. c q * w q j s)) j l r =
            sum K (\q. c q * abc_polar_cube_curl II A (w q) j l r)`,
  ASM_SIMP_TAC[abc_polar_cube_curl; ABC_POLAR_CUBE_REAL_DOWN_LIN; ETA_AX; SUM_SUB;
    REAL_SUB_LDISTRIB]);;

let ABC_POLAR_CUBE_CURLT_LIN = prove
 (`!(II:A->bool) (JJ:B->bool) (A:A->B->int) (K:Q->bool) (c:Q->real)
    (z:Q->B->B->(A->bool)->real) m s.
        FINITE II /\ FINITE JJ /\ FINITE K
        ==> abc_polar_cube_curlt II JJ A
              (\j l r. sum K (\q. c q * z q j l r)) m s =
            sum K (\q. c q * abc_polar_cube_curlt II JJ A (z q) m s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_cube_curlt] THEN
  ASM_SIMP_TAC[ABC_POLAR_CUBE_REAL_UP_LIN] THEN REWRITE_TAC[ETA_AX] THEN
  REWRITE_TAC[REAL_SUB_LDISTRIB] THEN ASM_SIMP_TAC[SUM_SUB] THEN
  BINOP_TAC THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[]);;

let ABC_POLAR_CUBE_HODGE_LIN = prove
 (`!(II:A->bool) (JJ:B->bool) (A:A->B->int) (K:Q->bool) (c:Q->real)
    (w:Q->B->(A->bool)->real) j s.
        FINITE II /\ FINITE JJ /\ FINITE K
        ==> abc_polar_cube_hodge II JJ A (\j s. sum K (\q. c q * w q j s)) j s =
            sum K (\q. c q * abc_polar_cube_hodge II JJ A (w q) j s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_cube_hodge] THEN
  SUBGOAL_THEN
   `abc_polar_cube_div II JJ (A:A->B->int)
      (\j s. sum K (\q. (c:Q->real) q * (w:Q->B->(A->bool)->real) q j s)) =
    \t. sum K (\q. c q * abc_polar_cube_div II JJ A (w q) t)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[FUN_EQ_THM; ABC_POLAR_CUBE_DIV_LIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_polar_cube_curl II (A:A->B->int)
      (\j s. sum K (\q. (c:Q->real) q * (w:Q->B->(A->bool)->real) q j s)) =
    \j l r. sum K (\q. c q * abc_polar_cube_curl II A (w q) j l r)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[FUN_EQ_THM; ABC_POLAR_CUBE_CURL_LIN];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_POLAR_CUBE_REAL_DOWN_LIN; ABC_POLAR_CUBE_CURLT_LIN; ETA_AX; SUM_ADD;
    REAL_ADD_LDISTRIB]);;

let ABC_POLAR_CUBE_CURL_ZERO = prove
 (`!(II:A->bool) (A:A->B->int) d (x:B->(A->bool)->real) j l r.
        FINITE II /\ abc_polar_cube_pure real_ring II d (x j) /\
        abc_polar_cube_pure real_ring II d (x l) /\
        r SUBSET II /\ ~(CARD r + 1 = d)
        ==> abc_polar_cube_curl II A x j l r = &0`,
  REWRITE_TAC[abc_polar_cube_pure; REAL_RING_CLAUSES] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_cube_curl] THEN
  ASM_SMT_TAC[ABC_POLAR_CUBE_DOWN_ZERO; REAL_RING_CLAUSES]);;

let ABC_POLAR_CUBE_DIV_PURE = prove
 (`!(II:A->bool) (JJ:B->bool) (A:A->B->int) d (x:B->(A->bool)->real).
        FINITE II /\
        (!j. j IN JJ ==> abc_polar_cube_pure real_ring II d (x j))
        ==> abc_polar_cube_pure real_ring II (d + 1)
              (abc_polar_cube_div II JJ A x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_polar_cube_pure; REAL_RING_CLAUSES; abc_polar_cube_div] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_EQ_0 THEN
  X_GEN_TAC `l:B` THEN DISCH_TAC THEN BETA_TAC THEN
  MP_TAC(ISPECL [`real_ring`; `II:A->bool`; `A:A->B->int`; `l:B`; `d:num`;
                 `(x:B->(A->bool)->real) l`] ABC_POLAR_CUBE_PURE_UP) THEN
  ASM_SMT_TAC[abc_polar_cube_pure; REAL_RING_CLAUSES]);;

let ABC_POLAR_CUBE_HODGE_PURE = prove
 (`!(II:A->bool) (JJ:B->bool) (A:A->B->int) d (x:B->(A->bool)->real).
        FINITE II /\ FINITE JJ /\
        (!j. j IN JJ ==> abc_polar_cube_pure real_ring II d (x j))
        ==> !j s. j IN JJ /\ s SUBSET II /\ ~(CARD s = d)
                  ==> abc_polar_cube_hodge II JJ A x j s = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_cube_hodge] THEN
  MATCH_MP_TAC(REAL_ARITH `x = &0 /\ y = &0 ==> x + y = &0`) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`real_ring`; `II:A->bool`; `A:A->B->int`; `j:B`; `d:num`;
                   `abc_polar_cube_div II JJ (A:A->B->int) (x:B->(A->bool)->real)`]
      ABC_POLAR_CUBE_PURE_DOWN) THEN
    ASM_SMT_TAC[ABC_POLAR_CUBE_DIV_PURE; abc_polar_cube_pure; REAL_RING_CLAUSES];
    REWRITE_TAC[abc_polar_cube_curlt] THEN
    MATCH_MP_TAC(REAL_ARITH `x = &0 /\ y = &0 ==> x - y = &0`) THEN
    CONJ_TAC THEN (MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC `i':B` THEN
    DISCH_TAC THEN BETA_TAC THEN
    REWRITE_TAC[ABC_POLAR_CUBE_REAL_UP] THEN MATCH_MP_TAC SUM_EQ_0 THEN
    X_GEN_TAC `i:A` THEN DISCH_TAC THEN BETA_TAC THEN
    REWRITE_TAC[ABC_POLAR_CUBE_REAL_RAISE] THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_RZERO] THEN
    MATCH_MP_TAC(MESON[REAL_MUL_RZERO] `!a x:real. x = &0 ==> a * x = &0`) THEN
    MATCH_MP_TAC ABC_POLAR_CUBE_CURL_ZERO THEN EXISTS_TAC `d:num` THEN
    ASM_SIMP_TAC[CARD_DELETE; FINITE_SUBSET] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(CARD(s:A->bool) = 0)` MP_TAC THENL
     [ASM_SIMP_TAC[CARD_EQ_0; FINITE_SUBSET] THEN ASM SET_TAC[]; ASM_ARITH_TAC])]);;

let ABC_POLAR_CUBE_HODGE_RATIONAL = prove
 (`!(II:A->bool) (JJ:B->bool) (A:A->B->int) (x:B->(A->bool)->real).
        (!j s. rational(x j s))
        ==> !j s. rational(abc_polar_cube_hodge II JJ A x j s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!j l r. rational(abc_polar_cube_curl II (A:A->B->int)
                                     (x:B->(A->bool)->real) j l r)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[abc_polar_cube_curl; RATIONAL_CLOSED; ABC_POLAR_CUBE_REAL_DOWN_RATIONAL];
    ALL_TAC] THEN
  REWRITE_TAC[abc_polar_cube_hodge; abc_polar_cube_curlt] THEN
  MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 RATIONAL_CLOSED))) THEN
  ASM_SIMP_TAC[ABC_POLAR_CUBE_REAL_DOWN_RATIONAL; abc_polar_cube_div; RATIONAL_SUM;
    ABC_POLAR_CUBE_REAL_UP_RATIONAL; RATIONAL_CLOSED]);;

let ABC_POLAR_CUBE_FORM_APPLY = prove
 (`!(X1:B#(A->bool)->bool) (c:B#(A->bool)->real) j s.
        sum X1 (\q. c q * (if (j,s) = q then &1 else &0)) =
        if (j,s) IN X1 then c(j,s) else &0`,
  REPEAT GEN_TAC THEN
  TRANS_TAC EQ_TRANS
   `sum X1 (\q. if q = (j,s) then (c:B#(A->bool)->real) (j,s) else &0)` THEN
  ASM_SMT_TAC[SUM_DELTA; SUM_EQ]);;

let ABC_POLAR_CUBE_REAL_DOWN_SUB = prove
 (`!(II:A->bool) (A:A->B->int) j (f:(A->bool)->real) g r.
        FINITE II
        ==> abc_polar_cube_down real_ring II A j (\t. f t - g t) r =
            abc_polar_cube_down real_ring II A j f r -
            abc_polar_cube_down real_ring II A j g r`,
  ASM_SMT_TAC[ABC_POLAR_CUBE_REAL_DOWN; ABC_POLAR_CUBE_REAL_LOWER; SUM_SUB; SUM_EQ]);;

let ABC_POLAR_CUBE_REAL_DOWN_COMM = prove
 (`!(II:A->bool) (A:A->B->int) j l (v:(A->bool)->real) r.
        FINITE II /\ r SUBSET II
        ==> abc_polar_cube_down real_ring II A j
              (abc_polar_cube_down real_ring II A l v) r =
            abc_polar_cube_down real_ring II A l
              (abc_polar_cube_down real_ring II A j v) r`,
  ASM_SMT_TAC[ABC_POLAR_CUBE_DOWN_COMM; REAL_RING_CLAUSES]);;

let ABC_POLAR_LINSYS_RAT = prove
 (`!(X:Q->bool) (a:Q->Q->real).
        FINITE X /\ (!p q. p IN X /\ q IN X ==> rational(a p q)) /\
        (!c. (!q. q IN X ==> rational(c q)) /\
             (!p. p IN X ==> sum X (\q. a p q * c q) = &0)
             ==> !q. q IN X ==> c q = &0)
        ==> !b. (!p. p IN X ==> rational(b p))
                ==> ?y. (!q. q IN X ==> rational(y q)) /\
                        !p. p IN X ==> sum X (\q. a p q * y q) = b p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `X:Q->bool`; `a:Q->Q->real`]
    ABC_POLAR_LINSYS) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES; IN_RATIONAL_FIELD] THEN
  SUBGOAL_THEN
   `!c. (!q. q IN X ==> rational(c q))
        ==> !p. p IN X
                ==> ring_sum rational_field X (\q. (a:Q->Q->real) p q * c q) =
                    sum X (\q. a p q * c q)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RATIONAL_FIELD_SUM; IN_RATIONAL_FIELD; RATIONAL_MUL];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `c:Q->real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th) ORELSE ALL_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
    X_GEN_TAC `b:Q->real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `b:Q->real`) THEN ASM_SMT_TAC[]]);;

let ABC_POLAR_CUBE_POT_SOLVE = prove
 (`!(II:A->bool) (JJ:B->bool) (A:A->B->int) (d:num) (y:B->(A->bool)->real).
        FINITE II /\ ~(II = {}) /\ FINITE JJ /\ abc_polar_moments II JJ A /\
        100 * d <= CARD II /\
        (!j s. j IN JJ /\ s SUBSET II ==> rational(y j s)) /\
        (!j. j IN JJ ==> abc_polar_cube_pure real_ring II d (y j))
        ==> ?X. (!j s. rational(X j s)) /\
                (!j. j IN JJ ==> abc_polar_cube_pure real_ring II d (X j)) /\
                (!j s. j IN JJ /\ s SUBSET II
                       ==> abc_polar_cube_hodge II JJ A X j s = y j s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `X1 = {p:B#(A->bool) | FST p IN JJ /\ SND p SUBSET II /\
                                    CARD(SND p) = d}` THEN
  SUBGOAL_THEN `FINITE(X1:B#(A->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "X1" THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `(JJ:B->bool) CROSS {s:A->bool | s SUBSET II}` THEN
    ASM_SMT_TAC[FINITE_CROSS; FINITE_POWERSET; IN_CROSS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j s. (j,s) IN X1 <=> (j:B) IN JJ /\ (s:A->bool) SUBSET II /\ CARD s = d`
  ASSUME_TAC THENL
   [EXPAND_TAC "X1" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:B#(A->bool)->real.
        (!j. j IN JJ ==> abc_polar_cube_pure real_ring II d
               (\s. sum X1 (\q. c q * (if (j,s) = q then &1 else &0))))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[abc_polar_cube_pure; REAL_RING_CLAUSES; ABC_POLAR_CUBE_FORM_APPLY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:B#(A->bool)->real. !j s.
       abc_polar_cube_hodge II JJ (A:A->B->int)
         (\j s. sum X1 (\q. c q * (if (j,s) = q then &1 else &0))) j s =
       sum X1 (\q. c q * abc_polar_cube_hodge II JJ A
                     (\j s. if (j,s) = q then &1 else &0) j s)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_POLAR_CUBE_HODGE_LIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`X1:B#(A->bool)->bool`;
                 `\p q. abc_polar_cube_hodge II JJ (A:A->B->int)
                          (\j s. if (j,s) = q then &1 else &0) (FST p) (SND p)`]
    ABC_POLAR_LINSYS_RAT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM]
                     ABC_POLAR_CUBE_HODGE_RATIONAL) THEN
      ASM_SMT_TAC[RATIONAL_NUM];
      ALL_TAC] THEN
    X_GEN_TAC `c:B#(A->bool)->real` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ker")) THEN
    MP_TAC(ISPECL [`II:A->bool`; `JJ:B->bool`; `A:A->B->int`; `d:num`;
                   `\j s. sum X1 (\q. (c:B#(A->bool)->real) q *
                                      (if (j,s) = q then &1 else &0))`]
      ABC_POLAR_CUBE_HODGE_INJ) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_CASES_TAC `CARD(s:A->bool) = d` THENL
       [REMOVE_THEN "ker" (MP_TAC o SPEC `(j:B,s:A->bool)`) THEN
        ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[SUM_EQ];
        MP_TAC(ISPECL [`II:A->bool`; `JJ:B->bool`; `A:A->B->int`; `d:num`;
                       `\j s. sum X1 (\q. (c:B#(A->bool)->real) q *
                                          (if (j,s) = q then &1 else &0))`]
          ABC_POLAR_CUBE_HODGE_PURE) THEN
        ASM_SMT_TAC[]];
      DISCH_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
      ASM_SMT_TAC[ABC_POLAR_CUBE_FORM_APPLY]];
    DISCH_THEN(MP_TAC o SPEC
      `\p:B#(A->bool). (y:B->(A->bool)->real) (FST p) (SND p)`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FORALL_PAIR_THM];
      DISCH_THEN(X_CHOOSE_THEN `xs:B#(A->bool)->real`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sol")))] THEN
    EXISTS_TAC `\j s. sum X1 (\q. (xs:B#(A->bool)->real) q *
                                  (if (j,s) = q then &1 else &0))` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[ABC_POLAR_CUBE_FORM_APPLY; RATIONAL_NUM];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `CARD(s:A->bool) = d` THENL
     [ASM_SMT_TAC[SUM_EQ];
      MP_TAC(ISPECL [`II:A->bool`; `JJ:B->bool`; `A:A->B->int`; `d:num`;
                     `\j s. sum X1 (\q. (xs:B#(A->bool)->real) q *
                                        (if (j,s) = q then &1 else &0))`]
        ABC_POLAR_CUBE_HODGE_PURE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`j:B`; `s:A->bool`]) THEN
      ASM_SMT_TAC[abc_polar_cube_pure; REAL_RING_CLAUSES]]]);;

let ABC_POLAR_CUBE_POT_FINISH = prove
 (`!(II:A->bool) (JJ:B->bool) (A:A->B->int) (y:B->(A->bool)->real)
    (X:B->(A->bool)->real).
        FINITE II /\ FINITE JJ /\
        (!j l s. j IN JJ /\ l IN JJ /\ s SUBSET II
                 ==> abc_polar_cube_down real_ring II A j (y l) s =
                     abc_polar_cube_down real_ring II A l (y j) s) /\
        (!j s. j IN JJ /\ s SUBSET II
               ==> abc_polar_cube_hodge II JJ A X j s = y j s)
        ==> !j s. j IN JJ /\ s SUBSET II
                  ==> abc_polar_cube_down real_ring II A j
                        (abc_polar_cube_div II JJ A X) s = y j s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "closed") (LABEL_TAC "hodge")))) THEN
  ABBREV_TAC `D = abc_polar_cube_div II JJ (A:A->B->int)
                    (X:B->(A->bool)->real)` THEN
  ABBREV_TAC `Z = abc_polar_cube_curl II (A:A->B->int)
                    (X:B->(A->bool)->real)` THEN
  ABBREV_TAC `W = abc_polar_cube_curlt II JJ (A:A->B->int)
                    (Z:B->B->(A->bool)->real)` THEN
  SUBGOAL_THEN
   `!j s. j IN JJ /\ s SUBSET II
          ==> (W:B->(A->bool)->real) j s =
              (y:B->(A->bool)->real) j s -
              abc_polar_cube_down real_ring II (A:A->B->int) j D s`
  (LABEL_TAC "W") THENL
   [ASM_SMT_TAC[abc_polar_cube_hodge];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j l r. j IN JJ /\ l IN JJ /\ r SUBSET II
            ==> abc_polar_cube_down real_ring II (A:A->B->int) j
                  ((W:B->(A->bool)->real) l) r =
                abc_polar_cube_down real_ring II A j
                  ((y:B->(A->bool)->real) l) r -
                abc_polar_cube_down real_ring II A j
                  (abc_polar_cube_down real_ring II A l D) r`
  (LABEL_TAC "DW") THENL
   [ASM_SMT_TAC[ABC_POLAR_CUBE_DOWN_CONGR; ABC_POLAR_CUBE_REAL_DOWN_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j l r. j IN JJ /\ l IN JJ /\ r SUBSET II
            ==> abc_polar_cube_curl II (A:A->B->int)
                  (W:B->(A->bool)->real) j l r = &0`
  (LABEL_TAC "CW") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_cube_curl] THEN
    ASM_SMT_TAC[ABC_POLAR_CUBE_REAL_DOWN_COMM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m s. m IN JJ /\ s SUBSET II ==> (W:B->(A->bool)->real) m s = &0`
  (LABEL_TAC "W0") THENL
   [MP_TAC(ISPECL [`II:A->bool`; `JJ:B->bool`; `A:A->B->int`;
                   `W:B->(A->bool)->real`; `Z:B->B->(A->bool)->real`]
       ABC_POLAR_CUBE_CURL_ADJOINT) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `sum JJ (\j. sum JJ (\l. sum {s:A->bool | s SUBSET II}
         (\r. abc_polar_cube_curl II (A:A->B->int) (W:B->(A->bool)->real)
                j l r * (Z:B->B->(A->bool)->real) j l r))) = &0`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_MUL_LZERO; SUM_0]; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [EQ_SYM_EQ] THEN
    ASM_SIMP_TAC[ABC_POLAR_CUBE_SUM_POS_EQ_0_IFF; SUM_POS_LE; FINITE_POWERSET;
                 REAL_LE_SQUARE; IN_ELIM_THM; REAL_ENTIRE];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let ABC_POLAR_CUBE_POTENTIAL = prove
 (`!(II:A->bool) (JJ:B->bool) (A:A->B->int) (d:num) (y:B->(A->bool)->real).
        FINITE II /\ ~(II = {}) /\ FINITE JJ /\ abc_polar_moments II JJ A /\
        100 * d <= CARD II /\
        (!j s. j IN JJ /\ s SUBSET II ==> rational(y j s)) /\
        (!j. j IN JJ ==> abc_polar_cube_pure real_ring II d (y j)) /\
        (!j l s. j IN JJ /\ l IN JJ /\ s SUBSET II
                 ==> abc_polar_cube_down real_ring II A j (y l) s =
                     abc_polar_cube_down real_ring II A l (y j) s)
        ==> ?v. (!s. s SUBSET II ==> rational(v s)) /\
                abc_polar_cube_pure real_ring II (d + 1) v /\
                !j s. j IN JJ /\ s SUBSET II
                      ==> abc_polar_cube_down real_ring II A j v s = y j s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_POLAR_CUBE_POT_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `X:B->(A->bool)->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `abc_polar_cube_div II JJ (A:A->B->int) (X:B->(A->bool)->real)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[abc_polar_cube_div; RATIONAL_SUM; ABC_POLAR_CUBE_REAL_UP_RATIONAL];
    MATCH_MP_TAC ABC_POLAR_CUBE_DIV_PURE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ABC_POLAR_CUBE_POT_FINISH THEN ASM_REWRITE_TAC[]]);;
