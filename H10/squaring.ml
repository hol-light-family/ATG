(* ========================================================================= *)
(* Hilbert's tenth problem over Q: squaring of indices.                      *)
(*                                                                           *)
(* The integer n is represented by the point h10_pt n of the group Gamma on  *)
(* the curve y^2 = x^3 - d^2 x over Q(sqrt 2) (H10/model.ml). For a natural  *)
(* number m0 the relation h10_sq m0 (P1,P2) is the test relation of          *)
(* H10/defs.ml at the four rational coordinates of x([m0]P1) and x([m0]P2).  *)
(* This file proves that for a suitable m0 it holds exactly when the index   *)
(* of P2 is the square of the index of P1 (M. Bhargava and A. Burungale, "A  *)
(* Diophantine definition of Z in Q", Lemmas 5.5 and 5.6 and Proposition     *)
(* 5.1; the choice of a large fixed multiple follows Proposition 4.1 of      *)
(* their "Hilbert's tenth problem over number fields").                      *)
(*                                                                           *)
(* - H10_SQ_PT: h10_sq at points of Gamma, written with indices.             *)
(*                                                                           *)
(* - H10_TEST_HEIGHT: if the test relation holds at (h10_pt n1,h10_pt n2)    *)
(*   for a list bs, and Delta = n1^2 - n2 is not zero, then every member b   *)
(*   of bs has height at most 2 C^2 Delta^2, for a constant C with           *)
(*   h10_height_bound C: the shift s and s + b have height at most           *)
(*   C |Delta|, and b is their difference.                                   *)
(*                                                                           *)
(* - H10_HEIGHT_BOUND: some C has the property h10_height_bound C. It is     *)
(*   ABC_ODD_CONTACT_SEXTIC_DIVIDES of ABC/abc_app_odd_radical.ml, a         *)
(*   consequence of the abc conjecture, with the definition folded. The      *)
(*   theorems below choose their C by it.                                    *)
(*                                                                           *)
(* - H10_SQ_SOUND: for every m0 beyond a bound, h10_sq m0 (h10_pt n1,        *)
(*   h10_pt n2) implies n2 = n1^2. Let C be a constant with                  *)
(*   h10_height_bound C. If Delta were not zero, let n be the one of n1, n2  *)
(*   of larger absolute value X >= 1, so that |Delta| <= 2 X^2. The two      *)
(*   coordinates of the point of index m0 n then have heights H, H' at most  *)
(*   8 C^2 X^4, while 2 log(4 H H') is at least c0 (m0 X)^2 - C1             *)
(*   (H10_PT_COORD_HEIGHT); for large m0 this fails for every X >= 1. The    *)
(*   point O needs no separate case.                                         *)
(*                                                                           *)
(* - H10_SQ_COMPLETE: h10_sq m0 (h10_pt n,h10_pt(n^2)) holds for every m0    *)
(*   and n (the test relation is complete for Delta = 0).                    *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 9 theorems of this file are kept.    *)

(* The proof of the abc conjecture, which this file needs for the            *)
(* height bound, is loaded first, as in H10/hilbert_tenth_over_q.ml: its     *)
(* files load the complex library whole (Multivariate/make_complex.ml),      *)
(* which cannot be read after its parts, and they leave type_invention_error *)
(* on; the files of this directory are read in the state in which HOL Light  *)
(* starts.                                                                   *)

needs "ABC/abc_app_odd_radical.ml";;
type_invention_error := false;;
needs "H10/model.ml";;
needs "H10/contact.ml";;
needs "H10/gadget.ml";;
needs "H10/complete.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The squaring relation at points of Gamma, and the height of the members   *)
(* of a list at which the test relation holds.                               *)
(* ------------------------------------------------------------------------- *)

let H10_SQ_PT = prove
 (`!m0 n1 n2.
        h10_sq m0 (h10_pt n1,h10_pt n2) <=>
        h10_test (h10_pt n1,h10_pt n2)
         [h10_x0(h10_pt(&m0 * n1)); h10_x1(h10_pt(&m0 * n1));
          h10_x0(h10_pt(&m0 * n2)); h10_x1(h10_pt(&m0 * n2))]`,
  REWRITE_TAC[h10_sq; H10_PT_CLAUSES]);;

let H10_TEST_HEIGHT = prove
 (`!C. h10_height_bound C
       ==> !n1 n2 bs b. h10_test (h10_pt n1,h10_pt n2) bs /\
                        ~(n1 pow 2 = n2) /\ MEM b bs
                        ==> &(rat_height b) <=
                            &2 * C pow 2 *
                            real_of_int(n1 pow 2 - n2) pow 2`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[h10_test] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `s:real` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `rational(s + b)` ASSUME_TAC THENL
   [UNDISCH_TAC `h10_cond (h10_pt n1,h10_pt n2) (s + b)` THEN
    SIMP_TAC[h10_cond];
    ALL_TAC] THEN
  MP_TAC(SPECL [`s + b:real`; `s:real`] H10_RAT_HEIGHT_SUB) THEN
  ASM_REWRITE_TAC[REAL_ARITH `(s + b) - s:real = b`; GSYM REAL_OF_NUM_LE;
    GSYM REAL_OF_NUM_MUL] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP H10_COND_HEIGHT) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`n1:int`; `n2:int`; `s:real`] th) THEN
    MP_TAC(SPECL [`n1:int`; `n2:int`; `s + b:real`] th)) THEN
  ASM_SMT_TAC[int_abs_th; REAL_LE_MUL2; REAL_POS]);;

(* ------------------------------------------------------------------------- *)
(* Two inequalities: a quadratic beats a logarithm uniformly, and            *)
(* |n1^2 - n2| <= 2 max(|n1|,|n2|)^2.                                        *)
(* ------------------------------------------------------------------------- *)

let HSQ_GROWTH = prove
 (`!c0 C1 K.
        &0 < c0
        ==> ?M. !m0 X. M <= m0 /\ &1 <= X
                       ==> C1 + K + &16 * log X < c0 * (&m0 * X) pow 2`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `a = abs C1 + abs K` THEN
  X_CHOOSE_TAC `M:num` (SPEC `(a + &16) / c0 + &1` REAL_ARCH_SIMPLE) THEN
  EXISTS_TAC `M:num` THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (X - &1) * X` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= a * (X pow 2 - &1)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a + &16) * X pow 2 < (c0 * &m0) * X pow 2` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_RMUL; REAL_LT_LDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (c0 * (&m0 - &1) * &m0) * X pow 2` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_DIV];
    ALL_TAC] THEN
  ASM_SMT_TAC[LOG_LT_X]);;

let HSQ_DELTA_BOUND = prove
 (`!n1 n2 n:int.
        ~(n1 pow 2 = n2) /\ abs n1 <= abs n /\ abs n2 <= abs n
        ==> &1 <= abs n /\ abs(n1 pow 2 - n2) <= &2 * n pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[INT_ARITH `&1:int <= abs n <=> ~(n = &0)`] THEN
    ASM_SMT_TAC[];
    DISCH_TAC THEN
    SUBGOAL_THEN `n1 pow 2 <= (n:int) pow 2` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM INT_LE_SQUARE_ABS]; ALL_TAC] THEN
    SUBGOAL_THEN `abs n <= (n:int) pow 2` ASSUME_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM INT_POW2_ABS] THEN
      REWRITE_TAC[INT_POW_2] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM INT_MUL_RID] THEN
      MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[INT_ABS_POS];
      ALL_TAC] THEN
    MP_TAC(SPEC `n1:int` INT_LE_POW_2) THEN ASM_INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The height bound holds for some constant: the consequence of the abc      *)
(* conjecture for the split sextic form (ABC/abc_app_odd_radical.ml).        *)
(* ------------------------------------------------------------------------- *)

let H10_HEIGHT_BOUND = prove
 (`?C:real. h10_height_bound C`,
  ASM_SIMP_TAC[h10_height_bound; ABC_ODD_CONTACT_SEXTIC_DIVIDES]);;

(* ------------------------------------------------------------------------- *)
(* Soundness: the squaring relation forces n2 = n1^2.                        *)
(* ------------------------------------------------------------------------- *)

let H10_SQ_SOUND = prove
 (`?M. !m0. M <= m0
            ==> !n1 n2. h10_sq m0 (h10_pt n1,h10_pt n2)
                        ==> n2 = n1 pow 2`,
  X_CHOOSE_TAC `C:real` H10_HEIGHT_BOUND THEN
  X_CHOOSE_THEN `c0:real` (X_CHOOSE_THEN `C1:real` STRIP_ASSUME_TAC)
    H10_PT_COORD_HEIGHT THEN
  MP_TAC(SPECL [`c0:real`; `C1:real`; `&2 * log(&256 * C pow 4)`]
    HSQ_GROWTH) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `M:num` THEN DISCH_TAC THEN
  X_GEN_TAC `m0:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[H10_SQ_PT] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
   [h10_height_bound]) THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP H10_TEST_HEIGHT) THEN
  ABBREV_TAC `n:int = if abs n2 <= abs n1 then n1 else n2` THEN
  SUBGOAL_THEN `abs n1 <= abs(n:int) /\ abs n2 <= abs n` STRIP_ASSUME_TAC
  THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `h0 = &(rat_height(h10_x0(h10_pt(&m0 * n)))):real` THEN
  ABBREV_TAC `h1 = &(rat_height(h10_x1(h10_pt(&m0 * n)))):real` THEN
  ABBREV_TAC `D = real_of_int(n1 pow 2 - n2)` THEN
  SUBGOAL_THEN
   `h0 <= &2 * C pow 2 * D pow 2 /\ h1 <= &2 * C pow 2 * D pow 2`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["h0"; "h1"; "D"] THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC
     `[h10_x0(h10_pt(&m0 * n1)); h10_x1(h10_pt(&m0 * n1));
       h10_x0(h10_pt(&m0 * n2)); h10_x1(h10_pt(&m0 * n2))]` THEN
    ASM_REWRITE_TAC[MEM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= h0 /\ &1 <= h1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RAT_HEIGHT_POS; H10_PT_COORD_RATIONAL];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL HSQ_DELTA_BOUND) THEN
  ASM_REWRITE_TAC[int_le; int_abs_th; int_of_num_th; int_mul_th;
    int_pow_th] THEN
  ABBREV_TAC `X = abs(real_of_int n)` THEN
  SUBGOAL_THEN `real_of_int n pow 2 = X pow 2` SUBST1_TAC THENL
   [EXPAND_TAC "X" THEN REWRITE_TAC[REAL_POW2_ABS]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `D pow 2 <= &4 * X pow 4` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`2`; `abs D`; `&2 * X pow 2`] REAL_POW_LE2) THEN
    ASM_REWRITE_TAC[REAL_ABS_POS; REAL_POW2_ABS;
      REAL_ARITH `(&2 * X pow 2) pow 2 = &4 * X pow 4`];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * C pow 2 * D pow 2 <= &8 * C pow 2 * X pow 4`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`&2 * C pow 2`; `D pow 2`; `&4 * X pow 4`]
      REAL_LE_LMUL) THEN
    ASM_SMT_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `h0 * h1 <= (&8 * C pow 2 * X pow 4) * (&8 * C pow 2 * X pow 4)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < h0 * h1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `log(&4 * h0 * h1) <= log(&256 * C pow 4) + &8 * log X`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `log(&256 * C pow 4) + &8 * log X =
                  log((&256 * C pow 4) * X pow 8)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[REAL_POW_LT; LOG_MUL; LOG_POW];
      ASM_SMT_TAC[LOG_MONO_LE_IMP]];
    ALL_TAC] THEN
  UNDISCH_TAC
   `!n. c0 * real_of_int n pow 2 - C1 <=
        &2 * log(&4 * &(rat_height(h10_x0(h10_pt n))) *
                      &(rat_height(h10_x1(h10_pt n))))` THEN
  DISCH_THEN(MP_TAC o SPEC `&m0 * n:int`) THEN
  ASM_REWRITE_TAC[int_mul_th; int_of_num_th] THEN
  ASM_SMT_TAC[REAL_POW_MUL; REAL_POW2_ABS]);;

(* ------------------------------------------------------------------------- *)
(* Completeness.                                                             *)
(* ------------------------------------------------------------------------- *)

let H10_SQ_COMPLETE = prove
 (`!m0 n. h10_sq m0 (h10_pt n,h10_pt(n pow 2))`,
  ASSUME_TAC H10_TEST_COMPLETE THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[H10_SQ_PT] THEN
  ASM_SMT_TAC[MEM; H10_PT_COORD_RATIONAL; INT_SUB_REFL; INT_DIVIDES_0]);;
