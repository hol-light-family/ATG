(* ========================================================================= *)
(* The box count for ideals.                                                 *)
(*                                                                           *)
(* For a number field k with ring of integers O there is a constant C such   *)
(* that every nonzero ideal j of O has at most C (1 + prod_g rho_g / N(j))   *)
(* elements u with |g u| <= rho_g at all complex embeddings g, for all       *)
(* positive radii rho_g (PBEAL_X2_BOX_COUNT; the radii need not be equal at  *)
(* conjugate embeddings).                                                    *)
(*                                                                           *)
(* Used in Beal/pbeal_x2r_a.ml (for Minkowski's second theorem in rank two,  *)
(* HEIGHT, Section 8.2).                                                     *)
(*                                                                           *)
(* Proof. Let rho' g = min (rho g) (rho (cnj o g)), with product P' <= P.    *)
(* A nonzero u in j has prod_g |g u| = N((u)) >= N(j). Let m be the least    *)
(* natural number with 4^n P' / N(j) < m^n. The real forms l_g(u) = Re(g u)  *)
(* + Im(g u) take values in [-2 rho' g, 2 rho' g] on the box; cut each of    *)
(* these intervals into m parts. Two points u, u' of the box in the same     *)
(* cell (for all g) have |l_g(u - u')| < 4 rho' g / m for g and its          *)
(* conjugate, hence |g(u - u')| < 4 rho' g / m for all g, and the product of *)
(* these bounds is less than N(j): u = u'. So the box has at most (m+1)^n    *)
(* points, and (m+1)^n <= 3^n (1 + 4^n P' / N(j)) by the minimality of m.    *)
(* The constant is 12^n. Cutting the n real forms uniformly avoids the       *)
(* distinction of real and complex places.                                   *)
(*                                                                           *)
(* Inputs: ANT/infinite_places.ml (COMPLEX_EMBEDDINGS_CNJ,                   *)
(* NUMBER_FIELD_IDEAL_NORM_PRINCIPAL_EMBEDDINGS), ANT/ideal_norm.ml          *)
(* (IDEAL_NORM_SUBSET_DIVIDES), ANT/ring_of_integers.ml                      *)
(* (RING_OF_INTEGERS_FINITE_QUOTIENT), ANT/complex_embeddings.ml             *)
(* (RING_OF_INTEGERS_BOUNDED_CONJUGATES_FINITE).                             *)
(*                                                                           *)
(* Overload priority: prioritize_real, then prioritize_num (numerals are     *)
(* natural numbers unless the context forces reals).                         *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 6 theorems of this file are kept.    *)

needs "Beal/pbeal_prelude.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A nonzero element of an ideal j has absolute norm at least N(j).           *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X2_BOX_NORM_LE = prove
 (`!(k:A ring) j u.
        number_field k /\ ring_ideal (ring_of_integers k) j /\
        u IN j /\ ~(u = ring_0 k)
        ==> &(ideal_norm (ring_of_integers k) j)
            <= product (complex_embeddings k) (\g. norm(g u))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM NUMBER_FIELD_IDEAL_NORM_PRINCIPAL_EMBEDDINGS;
    REAL_OF_NUM_LE] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                 `ideal_generated (ring_of_integers k) {u:A}`;
                 `j:A->bool`] IDEAL_NORM_SUBSET_DIVIDES) THEN
  ASM_SMT_TAC[RING_OF_INTEGERS_FINITE_QUOTIENT; RING_IDEAL_IDEAL_GENERATED;
    IN_IDEAL_GENERATED_SELF; IDEAL_GENERATED_MINIMAL; DIVIDES_LE;
    IDEAL_NORM_POS]);;

(* ------------------------------------------------------------------------- *)
(* The cells: the interval [-2r,2r] is cut into m parts by the floor of      *)
(* (a + 2r) m / (4r); the values of the floor are 0..m, and two points with  *)
(* the same value are at distance less than 4r/m.                            *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X2_BOX_CELL_RANGE = prove
 (`!a r m. &0 < r /\ abs a <= &2 * r
           ==> ?N. floor((a + &2 * r) * &m / (&4 * r)) = &N /\ N <= m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(a + &2 * r) * &m / (&4 * r) = ((a + &2 * r) / (&4 * r)) * &m`
  SUBST1_TAC THENL [REWRITE_TAC[real_div; REAL_MUL_AC]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= (a + &2 * r) / (&4 * r) /\ (a + &2 * r) / (&4 * r) <= &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  ABBREV_TAC `t = (a + &2 * r) / (&4 * r)` THEN
  SUBGOAL_THEN `&0 <= t * &m /\ t * &m <= &m` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_POS];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_POS]];
    ALL_TAC] THEN
  ASM_SMT_TAC[FLOOR_POS; FLOOR]);;

let PBEAL_X2_BOX_CELL_SAME = prove
 (`!a b r m.
        &0 < r /\ ~(m = 0) /\
        floor((a + &2 * r) * &m / (&4 * r)) =
        floor((b + &2 * r) * &m / (&4 * r))
        ==> abs(a - b) < &4 * r / &m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `abs((a + &2 * r) * &m / (&4 * r) - (b + &2 * r) * &m / (&4 * r)) < &1`
  MP_TAC THENL
   [ASM_SMT_TAC[FLOOR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a + &2 * r) * &m / (&4 * r) - (b + &2 * r) * &m / (&4 * r) =
    ((a - b) * &m) / (&4 * r)`
  SUBST1_TAC THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_ABS_DIV; REAL_LT_RDIV_EQ;
    REAL_LT_LDIV_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The box count.                                                            *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X2_BOX_COUNT = prove
 (`!(k:A ring).
        number_field k
        ==> ?C. !(j:A->bool) (rho:(A->complex)->real).
                  ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                  (!g. g IN complex_embeddings k ==> &0 < rho g)
                  ==> FINITE {u | u IN j /\
                                  !g. g IN complex_embeddings k
                                      ==> norm(g u) <= rho g} /\
                      &(CARD {u | u IN j /\
                                  !g. g IN complex_embeddings k
                                      ==> norm(g u) <= rho g})
                      <= C * (&1 + product (complex_embeddings k) rho /
                                   &(ideal_norm (ring_of_integers k) j))`,
  X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  ABBREV_TAC `n = CARD(complex_embeddings (k:A ring))` THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[CARD_EQ_0]; ALL_TAC] THEN
  EXISTS_TAC `&12 pow n` THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!u:A. u IN j ==> u IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; RING_OF_INTEGERS_SUBSET; SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC
   `S = {u:A | u IN j /\
               !g. g IN complex_embeddings k ==> norm(g u) <= rho g}` THEN
  SUBGOAL_THEN `FINITE(S:A->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rho:(A->complex)->real`; `complex_embeddings (k:A ring)`]
      UPPER_BOUND_FINITE_SET_REAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `R:real`) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{x:A | x IN ring_carrier(ring_of_integers k) /\
             !g. g IN complex_embeddings k ==> norm(g x) <= R}` THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_BOUNDED_CONJUGATES_FINITE] THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET; REAL_LE_TRANS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* conjugation of embeddings and the symmetrized radii *)
  ABBREV_TAC
   `cj = \g:A->complex. RESTRICTION (ring_carrier (k:A ring)) (cnj o g)` THEN
  SUBGOAL_THEN
   `(!g:A->complex. g IN complex_embeddings k
                    ==> cj g IN complex_embeddings k /\ cj(cj g) = g) /\
    (!(g:A->complex) x. x IN ring_carrier k ==> cj g x = cnj(g x))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "cj" THEN ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ;
      COMPLEX_EMBEDDINGS_CNJ_CNJ; RESTRICTION; o_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `rho' = \g:A->complex.
              min (rho g) (rho ((cj:(A->complex)->(A->complex)) g))` THEN
  SUBGOAL_THEN
   `!g:A->complex. g IN complex_embeddings k
                   ==> &0 < rho' g /\ rho' g <= rho g /\
                       rho'((cj:(A->complex)->(A->complex)) g) = rho' g`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN EXPAND_TAC "rho'" THEN
    ASM_SIMP_TAC[REAL_LT_MIN] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u (g:A->complex).
        u IN S /\ g IN complex_embeddings k ==> norm(g u) <= rho' g`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN EXPAND_TAC "rho'" THEN
    REWRITE_TAC[IN_ELIM_THM; REAL_LE_MIN] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(cj:(A->complex)->(A->complex)) g`) THEN
    ASM_SIMP_TAC[COMPLEX_NORM_CNJ];
    ALL_TAC] THEN
  (* the number of parts *)
  ABBREV_TAC `Nj = &(ideal_norm (ring_of_integers k) (j:A->bool))` THEN
  SUBGOAL_THEN `&1 <= Nj` ASSUME_TAC THENL
   [EXPAND_TAC "Nj" THEN ASM_SIMP_TAC[REAL_OF_NUM_LE; IDEAL_NORM_POS;
      RING_OF_INTEGERS_FINITE_QUOTIENT];
    ALL_TAC] THEN
  ABBREV_TAC `P' = product (complex_embeddings (k:A ring)) rho'` THEN
  SUBGOAL_THEN
   `&0 < P' /\ P' <= product (complex_embeddings (k:A ring)) rho`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P'" THEN ASM_SIMP_TAC[PRODUCT_POS_LT; PRODUCT_LE;
      REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ABBREV_TAC `X = (&4 pow n * P') / Nj` THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?m. X < &m pow n /\ !m'. m' < m ==> ~(X < &m' pow n)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `\m. X < &m pow n` num_WOP) THEN REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPEC `X:real` REAL_ARCH_SIMPLE) THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N + 1` THEN
    TRANS_TAC REAL_LTE_TRANS `&(N + 1) pow 1` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_POW_1; GSYM REAL_OF_NUM_ADD] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_MONO THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `X < &0 pow n` THEN
    ASM_REWRITE_TAC[REAL_POW_ZERO] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &m` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `&(m - 1) pow n <= X` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `m - 1`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[REAL_NOT_LT]];
    ALL_TAC] THEN
  (* the cells *)
  ABBREV_TAC
   `idx = \u:A. \g:A->complex.
            if g IN complex_embeddings k
            then floor((Re(g u) + Im(g u) + &2 * rho' g) * &m /
                       (&4 * rho' g))
            else &0` THEN
  ABBREV_TAC
   `cells = {f:(A->complex)->real |
               (!g. g IN complex_embeddings (k:A ring)
                    ==> f g IN IMAGE (&) (0..m)) /\
               (!g. ~(g IN complex_embeddings k) ==> f g = &0)}` THEN
  SUBGOAL_THEN
   `FINITE(cells:((A->complex)->real)->bool) /\ CARD cells = (m + 1) EXP n`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "cells" THEN
    ASM_SIMP_TAC[FINITE_FUNSPACE; CARD_FUNSPACE; FINITE_IMAGE; FINITE_NUMSEG;
                 CARD_IMAGE_INJ; REAL_OF_NUM_EQ; CARD_NUMSEG; SUB_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (idx:A->(A->complex)->real) S SUBSET cells`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `u:A` THEN
    DISCH_TAC THEN EXPAND_TAC "cells" THEN EXPAND_TAC "idx" THEN
    SIMP_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE; IN_NUMSEG; LE_0;
      REAL_ARITH `a + b + c:real = (a + b) + c`] THEN
    MP_TAC(ISPECL [`Re((g:A->complex) u) + Im(g u)`;
                   `(rho':(A->complex)->real) g`; `m:num`]
      PBEAL_X2_BOX_CELL_RANGE) THEN
    ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`u:A`; `g:A->complex`]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `(g:A->complex) u` COMPLEX_NORM_GE_RE_IM) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u u':A. u IN S /\ u' IN S /\ (idx:A->(A->complex)->real) u = idx u'
             ==> u = u'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `u:A = u'` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(u:A) IN j /\ (u':A) IN j` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(u:A) IN S` THEN UNDISCH_TAC `(u':A) IN S` THEN
      EXPAND_TAC "S" THEN SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    ABBREV_TAC `d:A = ring_sub k u u'` THEN
    SUBGOAL_THEN `(d:A) IN j /\ ~(d = ring_0 k) /\ d IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_SUB_EQ_0; RING_SUB] THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `j:A->bool`; `u:A`; `u':A`]
        IN_RING_IDEAL_SUB) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g:A->complex. g IN complex_embeddings k ==> g d = g u - g u'`
    ASSUME_TAC THENL
     [REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      EXPAND_TAC "d" THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
      REWRITE_TAC[COMPLEX_RING_SUB];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g:A->complex. g IN complex_embeddings k
                     ==> abs(Re(g d) + Im(g d)) < &4 * rho' g / &m`
    ASSUME_TAC THENL
     [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RE_SUB; IM_SUB; REAL_ARITH `(a - b) + (c - d):real = (a + c)
        - (b + d)`] THEN
      MATCH_MP_TAC PBEAL_X2_BOX_CELL_SAME THEN ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `(idx:A->(A->complex)->real) u = idx u'` THEN
      DISCH_THEN(MP_TAC o C AP_THM `g:A->complex`) THEN
      EXPAND_TAC "idx" THEN ASM_REWRITE_TAC[REAL_ARITH `a + b + c:real = (a + b)
        + c`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g:A->complex. g IN complex_embeddings k
                     ==> norm(g d) <= &4 * rho' g / &m`
    ASSUME_TAC THENL
     [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      MP_TAC(SPEC `(g:A->complex) d` COMPLEX_NORM_LE_RE_IM) THEN
      FIRST_ASSUM(MP_TAC o SPEC `g:A->complex`) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(cj:(A->complex)->(A->complex)) g`) THEN
      ASM_SIMP_TAC[RE_CNJ; IM_CNJ] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `j:A->bool`; `d:A`] PBEAL_X2_BOX_NORM_LE) THEN
    ASM_REWRITE_TAC[REAL_NOT_LE] THEN
    TRANS_TAC REAL_LET_TRANS `product (complex_embeddings (k:A ring)) (\g. (&4 /
      &m) * rho' g)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
      X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex`) THEN ASM_REWRITE_TAC[real_div;
        REAL_MUL_AC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[PRODUCT_MUL; PRODUCT_CONST; REAL_POW_DIV;
      REAL_ARITH `a / b * p:real = (a * p) / b`; REAL_LT_LDIV_EQ;
      REAL_POW_LT] THEN
    UNDISCH_TAC `X < &m pow n` THEN EXPAND_TAC "X" THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_ARITH `&1 <= x ==> &0 < x`; REAL_MUL_AC];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(S:A->bool) <= (m + 1) EXP n` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`idx:A->(A->complex)->real`; `S:A->bool`]
      CARD_IMAGE_INJ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
      (fun th -> is_eq(concl th) && is_binary "EXP" (rand(concl th)))) THEN
    MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the arithmetic *)
  TRANS_TAC REAL_LE_TRANS `&((m + 1) EXP n)` THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE; GSYM REAL_OF_NUM_POW] THEN
  TRANS_TAC REAL_LE_TRANS `&3 pow n * (&1 + X)` THEN
  CONJ_TAC THENL
   [ASM_CASES_TAC `m = 1` THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
      TRANS_TAC REAL_LE_TRANS `&3 pow n * &1` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[REAL_MUL_RID] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
        REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[REAL_POW_LE; REAL_POS] THEN ASM_REAL_ARITH_TAC];
      TRANS_TAC REAL_LE_TRANS `(&3 * &(m - 1)) pow n` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN
        REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE; LE_0] THEN
        ASM_ARITH_TAC;
        REWRITE_TAC[REAL_POW_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[REAL_POW_LE; REAL_POS] THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&12 pow n = &3 pow n * &4 pow n` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_MUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  SIMP_TAC[REAL_POW_LE; REAL_POS] THEN
  SUBGOAL_THEN
   `X <= &4 pow n * product (complex_embeddings (k:A ring)) rho / Nj`
  MP_TAC THENL
   [EXPAND_TAC "X" THEN
    REWRITE_TAC[REAL_ARITH `(a * p) / b:real = a * p / b`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS;
      REAL_LE_DIV2_EQ; REAL_ARITH `&1 <= x ==> &0 < x`];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&1 <= f /\ &0 <= q ==> x <= f * q ==> &1 + x <= f * (&1 + q)`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]]);;
