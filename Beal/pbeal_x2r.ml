(* ========================================================================= *)
(* Minkowski's second theorem for O-lattices of rank two, the                *)
(* ideal-theoretic core (PBEAL_X2_RANK2).                                    *)
(*                                                                           *)
(* Source: HEIGHT (Absolute spectral height inequalities on the projective   *)
(* line), Section 8.2 (the successive minima, used in rank one and two).     *)
(*                                                                           *)
(* PBEAL_X2_RANK2. For a number field k with ring of integers O there is C > *)
(* 0 such that every O-submodule L of O^2 that has a finite set R of         *)
(* elements of O^2 meeting every class of O^2 modulo L contains x, y with x1 *)
(* y2 - x2 y1 <> 0, |g x_i| <= M1, |g y_i| <= M2 at all complex embeddings   *)
(* g, and (M1 M2)^[k:Q] <= C #R. (C = 2 C0 |d| A^(2n).) Proof:               *)
(* t with t^(2n) <= #R < (t+1)^(2n) gives x <> 0 in L with conjugates at     *)
(* most A t (PBEAL_X2R_GRID_PIGEON); PBEAL_X2R_LINE_B gives x' on the line   *)
(* of x with conjugates at most kap; for the least t' with 2 C0 #R <         *)
(* (t'+1)^(2n) and 2 C0 #R A^n sqrt|d| < (t'+1)^n kap^n the set D of         *)
(* PBEAL_X2R_GRID_PIGEON has more elements than L has points on the line in  *)
(* the box A t', so some y in D is off the line; M1 = kap, M2 = A t'.        *)
(* The statement has the hypothesis that R lies in O^2 (without it the       *)
(* statement cannot be proved: ring_sub k x r is unspecified for r off the   *)
(* carrier), and 0 < M1, 0 < M2 in the conclusion.                           *)
(*                                                                           *)
(* Inputs: Beal/pbeal_x2r_a.ml; Beal/pbeal_x2b_a.ml (not used by the         *)
(* proofs). Used in Beal/pbeal_x2b.ml (PBEAL_X2_RANK2).                      *)
(*                                                                           *)
(* Overload priority: prioritize_real, then prioritize_num (numerals are     *)
(* natural numbers unless the context forces reals).                         *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 8 theorems of this file are kept.    *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_x2r_a.ml";;
needs "Beal/pbeal_x2b_a.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Real arithmetic of the main theorem.                                      *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X2R_REAL3 = prove
 (`!a b J c. &0 <= a /\ &0 <= b /\ &0 <= J /\ &1 <= c /\
             a * a <= J /\ b * b <= c * J
             ==> a * b <= c * J`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
  REWRITE_TAC[ARITH_EQ] THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  REWRITE_TAC[REAL_POW_2] THEN
  TRANS_TAC REAL_LE_TRANS `J * (c * J):real` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH `((a:real) * b) * a * b = (a * a) * (b * b)`] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_LE_SQUARE];
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= (c - &1) * J ==> J <= c * J`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC]]);;

let PBEAL_X2R_REAL4 = prove
 (`!Sn tn J C0 z cD.
        &0 <= tn /\ tn <= Sn /\ &0 <= J /\ &0 <= C0 /\ &0 <= z /\
        &2 * C0 * J < Sn * Sn /\ &2 * C0 * J * z < Sn /\
        Sn * Sn <= cD * J /\ cD <= C0 * (&1 + z * tn)
        ==> F`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `cD * J <= (C0 * (&1 + z * tn)) * J` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(&2 * C0 * J * z) * tn <= Sn * tn` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `(Sn:real) * tn <= Sn * Sn` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let PBEAL_X2R_REAL5 = prove
 (`!kn tn An sd d C0 J T1n.
        &0 < kn /\ &0 <= tn /\ &1 <= An /\ &1 <= sd /\ sd <= d /\
        &1 <= C0 /\ &1 <= J /\ &0 <= T1n /\ T1n * T1n <= J /\
        kn <= sd * An * T1n /\
        (tn * tn <= &2 * C0 * J \/ tn <= &2 * C0 * J * (An * sd / kn))
        ==> kn * (An * tn) <= (&2 * C0 * d * (An * An)) * J`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `kn * tn <= &2 * C0 * J * An * d` ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [TRANS_TAC REAL_LE_TRANS `(sd * An * T1n) * tn:real` THEN
      (CONJ_TAC THENL
        [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
      TRANS_TAC REAL_LE_TRANS `(sd * An) * ((&2 * C0) * J)` THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_ARITH `((sd:real) * An * T1n) * tn = (sd * An) * (T1n * tn)`] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN
        (CONJ_TAC THENL
          [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
        MATCH_MP_TAC PBEAL_X2R_REAL3 THEN ASM_REWRITE_TAC[] THEN
        ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_ARITH
         `(sd * An) * (&2 * C0) * J = sd * (&2 * C0 * J * An) /\
          &2 * C0 * J * An * d = d * (&2 * C0 * J * An)`] THEN
        ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_MUL]];
      TRANS_TAC REAL_LE_TRANS `kn * (&2 * C0 * J * (An * sd / kn))` THEN
      (CONJ_TAC THENL
        [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
         ALL_TAC]) THEN
      ASM_SIMP_TAC[REAL_FIELD `&0 < kn ==> kn * (&2 * C0 * J * (An * sd / kn)) = (&2 * C0 * J *
        An) * sd`; REAL_ARITH `&2 * C0 * J * An * d = (&2 * C0 * J * An) * d`] THEN
      ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH
   `kn * (An * tn) = An * (kn * tn) /\
    (&2 * C0 * d * (An * An)) * J = An * (&2 * C0 * J * An * d)`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* PBEAL_X2_RANK2.                                                           *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X2_RANK2 = prove
 (`!(k:A ring).
        number_field k
        ==> ?C. &0 < C /\
                !(L:A#A->bool) (R:A#A->bool).
                    (!x. x IN L
                         ==> FST x IN ring_carrier(ring_of_integers k) /\
                             SND x IN ring_carrier(ring_of_integers k)) /\
                    (!x y. x IN L /\ y IN L
                           ==> (ring_add k (FST x) (FST y),
                                ring_add k (SND x) (SND y)) IN L) /\
                    (!a x. a IN ring_carrier(ring_of_integers k) /\ x IN L
                           ==> (ring_mul k a (FST x),ring_mul k a (SND x)) IN L) /\
                    FINITE R /\
                    (!r. r IN R
                         ==> FST r IN ring_carrier(ring_of_integers k) /\
                             SND r IN ring_carrier(ring_of_integers k)) /\
                    (!x1 x2. x1 IN ring_carrier(ring_of_integers k) /\
                             x2 IN ring_carrier(ring_of_integers k)
                             ==> ?r. r IN R /\
                                     (ring_sub k x1 (FST r),
                                      ring_sub k x2 (SND r)) IN L)
                    ==> ?x y M1 M2.
                            x IN L /\ y IN L /\
                            ~(ring_sub k (ring_mul k (FST x) (SND y))
                                         (ring_mul k (SND x) (FST y)) = ring_0 k) /\
                            &0 < M1 /\ &0 < M2 /\
                            (!g. g IN complex_embeddings k
                                 ==> norm(g(FST x)) <= M1 /\ norm(g(SND x)) <= M1 /\
                                     norm(g(FST y)) <= M2 /\ norm(g(SND y)) <= M2) /\
                            (M1 * M2) pow (extension_degree(subfield_generated k {},k) I)
                            <= C * &(CARD R)`,
  X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `A:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "grid")) o
    MATCH_MP PBEAL_X2R_GRID_PIGEON) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `C0:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "line")) o
    MATCH_MP PBEAL_X2R_LINE_B) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PBEAL_X2R_DISC_GE_1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  STRIP_ASSUME_TAC(SPEC_ALL PBEAL_X2R_OINT) THEN
  ABBREV_TAC `n = extension_degree(subfield_generated (k:A ring) {},k) I` THEN
  ABBREV_TAC `d = abs(real_of_int(number_field_discriminant (k:A ring)))` THEN
  ABBREV_TAC `sd = sqrt d` THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= sd /\ sd <= d` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "sd" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_REWRITE_TAC[REAL_POW_ONE];
      MATCH_MP_TAC REAL_LE_LSQRT THEN REWRITE_TAC[REAL_POW_2] THEN
      (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= A pow n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `An = A pow n` THEN
  EXISTS_TAC `&2 * C0 * d * (An * An)` THEN
  (CONJ_TAC THENL
    [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
     ALL_TAC]) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `pbeal_x2_lat (k:A ring) L` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[pbeal_x2_lat]; ALL_TAC] THEN
  SUBGOAL_THEN `~(R:A#A->bool = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= &(CARD(R:A#A->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LE; ARITH_RULE `1 <= m <=> ~(m = 0)`; CARD_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= C0 * &(CARD(R:A#A->bool))` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_POS];
    ALL_TAC] THEN
  (* the first vector *)
  SUBGOAL_THEN
   `?t. &t pow n * &t pow n <= &(CARD(R:A#A->bool)) /\ &(CARD(R:A#A->bool)) < &(t + 1) pow n *
       &(t + 1) pow n`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `\t. &(CARD(R:A#A->bool)) < &(t + 1) pow n * &(t + 1) pow n` num_WOP) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
     [MP_TAC(SPEC `&(CARD(R:A#A->bool))` REAL_ARCH_SIMPLE) THEN
      MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[PBEAL_X2R_POW_GE];
      DISCH_THEN(X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `t:num` THEN ASM_REWRITE_TAC[] THEN
      DISJ_CASES_TAC(SPEC `t:num` num_CASES) THENL
       [ASM_REWRITE_TAC[REAL_POW_ZERO] THEN ASM_REAL_ARITH_TAC;
        ASM_SMT_TAC[ADD1]]];
    ALL_TAC] THEN
  USE_THEN "grid" (MP_TAC o SPECL
   [`L:A#A->bool`; `R:A#A->bool`; `t:num`]) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `D1:A#A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?x:A#A. x IN D1 /\ ~(x = (ring_0 k,ring_0 k))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE
     [NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`]) THEN
    SUBGOAL_THEN `CARD(D1:A#A->bool) <= 1` ASSUME_TAC THENL
     [TRANS_TAC LE_TRANS `CARD {(ring_0 k:A,ring_0 k:A)}` THEN CONJ_TAC THENL
       [MATCH_MP_TAC CARD_SUBSET THEN REWRITE_TAC[FINITE_SING] THEN
        ASM SET_TAC[];
        REWRITE_TAC[CARD_SING; LE_REFL]];
      ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A#A) IN L` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings (k:A ring)
        ==> &0 <= pbeal_x2_sup k x g /\ pbeal_x2_sup k x g <= A * &t`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->complex` THEN ASM_SMT_TAC[pbeal_x2_sup; NORM_POS_LE];
    ALL_TAC] THEN
  REMOVE_THEN "line" (MP_TAC o SPECL [`L:A#A->bool`; `x:A#A`]) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `x':A#A` (X_CHOOSE_THEN `kap:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "count"))))))) THEN
  SUBGOAL_THEN `&0 < kap pow n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `kap pow n <= sd * An * &t pow n` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `sd * product (complex_embeddings (k:A ring)) (pbeal_x2_sup k x)`
      THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    TRANS_TAC REAL_LE_TRANS `product (complex_embeddings (k:A ring)) (\g. A * &t)` THEN
    ASM_SIMP_TAC[PRODUCT_LE; PRODUCT_CONST; REAL_POW_MUL; REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sd / kap pow n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= An * sd / kap pow n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &2 * C0 * &(CARD(R:A#A->bool)) * (An * sd / kap pow n)` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the second box *)
  SUBGOAL_THEN
   `?t'. ~(t' = 0) /\
         (&2 * C0 * &(CARD(R:A#A->bool)) < &(t' + 1) pow n * &(t' + 1) pow n /\
          &2 * C0 * &(CARD(R:A#A->bool)) * (An * sd / kap pow n) < &(t' + 1) pow n) /\
         (&t' pow n * &t' pow n <= &2 * C0 * &(CARD(R:A#A->bool)) \/
          &t' pow n <= &2 * C0 * &(CARD(R:A#A->bool)) * (An * sd / kap pow n))`
  (X_CHOOSE_THEN `t':num` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC))) THENL
   [MP_TAC(SPEC
     `\t'. &2 * C0 * &(CARD(R:A#A->bool)) < &(t' + 1) pow n * &(t' + 1) pow n /\
           &2 * C0 * &(CARD(R:A#A->bool)) * (An * sd / kap pow n) < &(t' + 1) pow n`
     num_WOP) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
     [MP_TAC(SPEC `&2 * C0 * &(CARD(R:A#A->bool)) + &2 * C0 * &(CARD(R:A#A->bool)) * (An * sd /
         kap pow n)`
        REAL_ARCH_SIMPLE) THEN
      MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[PBEAL_X2R_POW_GE];
      DISCH_THEN(X_CHOOSE_THEN `t':num`
       (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "min"))) THEN
      EXISTS_TAC `t':num` THEN ASM_REWRITE_TAC[] THEN
      DISJ_CASES_TAC(SPEC `t':num` num_CASES) THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        ASM_SMT_TAC[REAL_POW_ONE];
        FIRST_X_ASSUM(X_CHOOSE_THEN `u:num` SUBST_ALL_TAC) THEN
        REWRITE_TAC[NOT_SUC] THEN
        REMOVE_THEN "min" (MP_TAC o SPEC `u:num`) THEN
        REWRITE_TAC[LT; ADD1; DE_MORGAN_THM; REAL_NOT_LT]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < A * &t'` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  REMOVE_THEN "grid" (MP_TAC o SPECL
   [`L:A#A->bool`; `R:A#A->bool`; `t':num`]) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `D2:A#A->bool` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "count" (MP_TAC o SPEC `A * &t'`) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `Y = {y:A#A | y IN L /\ pbeal_x2_det k x' y = ring_0 k /\
                 !g. g IN complex_embeddings k
                     ==> norm(g(FST y)) <= A * &t' /\
                         norm(g(SND y)) <= A * &t'}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?y:A#A. y IN D2 /\ ~(pbeal_x2_det k x' y = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE
     [NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`]) THEN
    SUBGOAL_THEN `(D2:A#A->bool) SUBSET Y` ASSUME_TAC THENL
     [EXPAND_TAC "Y" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `y:A#A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC PBEAL_X2R_REAL4 THEN MAP_EVERY EXISTS_TAC [`&(t' + 1) pow n`; `&t' pow n`;
      `&(CARD(R:A#A->bool))`; `C0:real`; `An * sd / kap pow n`; `&(CARD(D2:A#A->bool))`] THEN
    ASM_SMT_TAC[REAL_POW_LE; REAL_POW_LE2; REAL_POW_MUL; CARD_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:A#A) IN L` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`x':A#A`; `y:A#A`; `kap:real`; `A * &t'`] THEN
  ASM_SMT_TAC[pbeal_x2_det; REAL_POW_MUL; PBEAL_X2R_REAL5; REAL_POW_LE]);;
