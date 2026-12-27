(* ========================================================================= *)
(* INT_DIVIDES_ZERO of Library/integer.ml, which this file's needs           *)
(* closure does not load, replaced in its 2 places by INTEGER_RULE `!x:int.  *)
(* &0 divides x <=> x = &0` (core), the same statement. (A needs line on     *)
(* Library/integer.ml would leave its prioritize_int() in force for the rest *)
(* of the session.)                                                          *)
(* ========================================================================= *)
(* ========================================================================= *)
(* The Hermite class bound for number fields. For a number field k of degree *)
(* n with d_K = number_field_discriminant k and N = ideal_norm O_K:          *)
(*                                                                           *)
(* Main results: every nonzero ideal j of O_K contains x <> 0 with           *)
(* n^(2 n) N((x))^4 <= (4/3)^(n (n - 1)) d_K^2 N(j)^4                        *)
(* (NUMBER_FIELD_IDEAL_HERMITE_NORM), so every ideal class contains an       *)
(* integral ideal j with n^(2 n) N(j)^4 <= (4/3)^(n (n - 1)) d_K^2           *)
(* (NUMBER_FIELD_IDEAL_CLASS_HERMITE), that is N(j) <= (4/3)^(n (n - 1) / 4) *)
(* n^(-n/2) sqrt|d_K|, below the bound sqrt|d_K| of                          *)
(* NUMBER_FIELD_IDEAL_CLASS_MINKOWSKI for every n >= 2; hence O_K is a PID   *)
(* when every nonzero prime within that bound is principal                   *)
(* (NUMBER_FIELD_PID_HERMITE). The class-group consequences hold for any     *)
(* condition Q on norms that is closed under smaller norms                   *)
(* (NUMBER_FIELD_CLASS_GROUP_BOUND, NUMBER_FIELD_PID_BOUND of                *)
(* ANT/minkowski_theory.ml), on the general Dedekind lemma                   *)
(* DEDEKIND_IDEAL_CLASS_IN_SUBGROUP_PRIMES of ANT/classgroup_group.ml.       *)
(*                                                                           *)
(* Routes. As in ANT/hermite.ml for O_K itself, but on a Z-basis w of j that *)
(* is a Q-basis of k (NUMBER_FIELD_IDEAL_INTEGRAL_BASIS). For an enumeration *)
(* e of the complex embeddings, det(e_i(w_j))^2 = N(j)^2 d_K                 *)
(* (NUMBER_FIELD_IDEAL_DISCRIMINANT with                                     *)
(* NUMBER_FIELD_DISCRIMINANT_HOMOMORPHISMS), so the Gram matrix of the form  *)
(* sum_g |g x|^2 has det^2 = (N(j)^2 d_K)^2                                  *)
(* (NUMBER_FIELD_IDEAL_EMBEDDING_GRAM_DET); HERMITE_INEQUALITY gives x <> 0  *)
(* in j with a small value of the form, and AM-GM (AGM_ROOT) bounds the      *)
(* product of the |g x|, which is N((x))                                     *)
(* (NUMBER_FIELD_IDEAL_NORM_PRINCIPAL_EMBEDDINGS).                           *)
(*                                                                           *)
(* Use: class number one of Q(zeta_p) for p = 5, 7, 11, 13.                  *)
(* ========================================================================= *)

needs "ANT/hermite.ml";;
needs "ANT/minkowski_theory.ml";;

(* ------------------------------------------------------------------------- *)
(* The embedding determinant and the Gram determinant of an ideal basis.     *)
(* ------------------------------------------------------------------------- *)

(* For a Q-basis w of k with Z-span j, det(e_i(w_j))^2 = N(j)^2 d_K.         *)
let NUMBER_FIELD_IDEAL_DISCRIMINANT_EMBEDDINGS = prove
 (`!k j n w (e:num->A->complex).
        number_field k /\ ring_ideal (ring_of_integers k) j /\
        free_basis (subfield_generated k {},k) I n w /\
        {ring_sum k {i | i < n} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
         c IN (:num->int)} = j /\
        (!i. i < n ==> e i IN complex_embeddings k) /\
        (!i i'. i < n /\ i' < n /\ e i = e i' ==> i = i')
        ==> ring_det complex_ring {i | i < n} (\i i'. e i (w i')) pow 2 =
            Cx(&(ideal_norm (ring_of_integers k) j) pow 2 *
               real_of_int(number_field_discriminant k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[complex_embeddings; IN_ELIM_THM]) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `g:A->complex` (STRIP_ASSUME_TAC o
    REWRITE_RULE[complex_embeddings; IN_ELIM_THM]) o
    REWRITE_RULE[GSYM MEMBER_NOT_EMPTY] o
    MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_IDEAL_DISCRIMINANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `g:A->complex`) THEN
  REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT (ASSUME
   `ring_homomorphism(k,complex_ring) (g:A->complex)`);
   COMPLEX_RING_OF_INT] THEN
  SUBGOAL_THEN
   `&(ideal_norm (ring_of_integers k) (j:A->bool)) pow 2 *
    real_of_int(number_field_discriminant k) =
    real_of_int(&(ideal_norm (ring_of_integers k) j) pow 2 *
                number_field_discriminant k)`
  SUBST1_TAC THENL [REWRITE_TAC[REAL_OF_INT_CLAUSES]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[GSYM COMPLEX_RING_POW] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC NUMBER_FIELD_DISCRIMINANT_HOMOMORPHISMS THEN
  ASM_SMT_TAC[FIELD_COMPLEX_RING; EXTENSIONAL_EQ]);;

(* The Gram matrix of sum_g |g x|^2 on the same basis (as in                 *)
(* NUMBER_FIELD_EMBEDDING_GRAM_DET for an integral basis).                   *)
let NUMBER_FIELD_IDEAL_EMBEDDING_GRAM_DET = prove
 (`!k j n (w:num->A) (e:num->A->complex).
        number_field k /\ ring_ideal (ring_of_integers k) j /\
        free_basis (subfield_generated k {},k) I n w /\
        {ring_sum k {i | i < n} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
         c IN (:num->int)} = j /\
        n = extension_degree (subfield_generated k {},k) I /\
        (!i. i < n ==> e i IN complex_embeddings k) /\
        (!i i'. i < n /\ i' < n /\ e i = e i' ==> i = i')
        ==> ring_det real_ring {i | i < n}
              (\i i'. Re(vsum {l | l < n} (\l. cnj(e l (w i)) * e l (w i'))))
            pow 2 =
            (&(ideal_norm (ring_of_integers k) j) pow 2 *
             real_of_int(number_field_discriminant k)) pow 2`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC
   `n = extension_degree (subfield_generated k {},k:A ring) I` THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `IMAGE (e:num->A->complex) {i | i < n} = complex_embeddings k`
  ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
    ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
    MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; CARD_NUMSEG_LT] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < n ==> (w:num->A) i IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[FREE_BASIS_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i i'. i < n /\ i' < n
          ==> Cx(Re(vsum {l | l < n}
                     (\l. cnj((e:num->A->complex) l (w i)) * e l (w i')))) =
              vsum {l | l < n} (\l. cnj(e l (w i)) * e l (w i'))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL] THEN
    SUBGOAL_THEN
     `vsum {l | l < n} (\l. cnj((e:num->A->complex) l (w i)) * e l (w i')) =
      vsum (complex_embeddings k) (\g. cnj(g((w:num->A) i)) * g(w i'))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th -> REWRITE_TAC[SYM th]) THEN
      W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o rand o snd) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]];
      MATCH_MP_TAC COMPLEX_EMBEDDINGS_VSUM_CNJ_REAL THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(ring_det real_ring {i | i < n}
        (\i i'. Re(vsum {l | l < n}
                 (\l. cnj((e:num->A->complex) l (w i)) * e l (w i'))))) =
    cnj(ring_det complex_ring {i | i < n} (\l i'. e l ((w:num->A) i'))) *
    ring_det complex_ring {i | i < n} (\l i'. e l (w i'))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`real_ring`; `complex_ring`; `Cx`; `{i:num | i < n}`;
      `\i i'. Re(vsum {l | l < n}
                 (\l. cnj((e:num->A->complex) l (w i)) * e l ((w:num->A) i')))`]
     RING_DET_HOMOMORPHISM) THEN
    REWRITE_TAC[RING_HOMOMORPHISM_CX; FINITE_NUMSEG_LT;
                REAL_RING_CLAUSES; IN_UNIV] THEN
    DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_det complex_ring {i | i < n}
        (\i i'. vsum {l | l < n}
                 (\l. cnj((e:num->A->complex) l (w i)) * e l
                  ((w:num->A) i')))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_DET_EQ];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`complex_ring`; `{i:num | i < n}`;
      `\i l. cnj((e:num->A->complex) l ((w:num->A) i))`;
      `\l i'. (e:num->A->complex) l ((w:num->A) i')`] RING_DET_MUL) THEN
    ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; FINITE_NUMSEG_LT;
      COMPLEX_RING_SUM] THEN
    DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`complex_ring`; `complex_ring`; `cnj`; `{i:num | i < n}`;
      `\i l. (e:num->A->complex) l ((w:num->A) i)`] RING_DET_HOMOMORPHISM) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_CNJ; FINITE_NUMSEG_LT; COMPLEX_RING_CLAUSES;
      RING_DET_TRANSP];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[COMPLEX_MUL_CNJ; GSYM CX_POW; CX_INJ] o
    check (fun th -> free_in `cnj` (concl th) && is_eq(concl th) &&
                     is_comb(lhs(concl th)))) THEN
  ASM_SMT_TAC[NUMBER_FIELD_IDEAL_DISCRIMINANT_EMBEDDINGS; COMPLEX_NORM_POW;
    COMPLEX_NORM_CX; REAL_POW2_ABS]);;

let NUMBER_FIELD_IDEAL_HERMITE_NORM_ARITH = prove
 (`!n P S M D N:real.
        &0 <= P /\ &0 <= S /\
        &n pow n * P pow 2 <= S pow n /\
        S pow (2 * n) <= M * (N pow 2 * D) pow 2
        ==> &n pow (2 * n) * P pow 4 <= M * D pow 2 * N pow 4`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&n pow (2 * n) * (P:real) pow 4 = (&n pow n * P pow 2) pow 2 /\
    (S:real) pow (2 * n) = (S pow n) pow 2 /\
    (M:real) * ((N:real) pow 2 * (D:real)) pow 2 = M * D pow 2 * N pow 4`
  (REPEAT_TCL CONJUNCTS_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                                        REWRITE_TAC[th])) THENL
   [ASM_SMT_TAC[REAL_POW_POW];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `((S:real) pow n) pow 2` THEN
  ASM_SMT_TAC[REAL_POW_LE2; REAL_LE_MUL; REAL_POW_LE]);;

(* ------------------------------------------------------------------------- *)
(* The Hermite norm bound in an ideal.                                       *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_IDEAL_HERMITE_NORM = prove
 (`!k j:A->bool.
        number_field k /\
        ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k})
        ==> ?x. x IN j /\ ~(x = ring_0 k) /\
                &(extension_degree (subfield_generated k {},k) I) pow
                (2 * extension_degree (subfield_generated k {},k) I) *
                &(ideal_norm (ring_of_integers k)
                    (ideal_generated (ring_of_integers k) {x})) pow 4 <=
                (&4 / &3) pow
                (extension_degree (subfield_generated k {},k) I *
                 (extension_degree (subfield_generated k {},k) I - 1)) *
                real_of_int(number_field_discriminant k) pow 2 *
                &(ideal_norm (ring_of_integers k) j) pow 4`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 <= ideal_norm (ring_of_integers k) (j:A->bool)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IDEAL_NORM_POS; RING_OF_INTEGERS_FINITE_QUOTIENT];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_DISCRIMINANT_NONZERO) THEN
  SUBGOAL_THEN `ring_char(k:A ring) = 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[number_field]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_IDEAL_INTEGRAL_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_DEGREE_POS) THEN
  MP_TAC(SPEC_ALL COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `n = extension_degree (subfield_generated k {},k:A ring) I` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `FINITE(complex_embeddings (k:A ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[HAS_SIZE]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HAS_SIZE_INDEX) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->A->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!i i'. i < n /\ i' < n /\ (e:num->A->complex) i = e i' ==> i = i'`
  MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun einj ->
  SUBGOAL_THEN `!i. i < n ==> (w:num->A) i IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[FREE_BASIS_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. l < n ==> ring_homomorphism(k,complex_ring) ((e:num->A->complex) l)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `!m. m < n ==> (e:num->A->complex) m IN complex_embeddings k` THEN
    SIMP_TAC[complex_embeddings; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{i:num | i < n}`;
    `\i i'. Re(vsum {l | l < n}
               (\l. cnj((e:num->A->complex) l ((w:num->A) i)) * e l (w i')))`]
   HERMITE_INEQUALITY) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      EXISTS_TAC `0` THEN ASM_ARITH_TAC;
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM RE_CNJ] THEN AP_TERM_TAC THEN
      SIMP_TAC[CNJ_VSUM; FINITE_NUMSEG_LT; CNJ_MUL; CNJ_CNJ] THEN
      MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[COMPLEX_MUL_SYM];
      X_GEN_TAC `c:num->real` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(BETA_RULE(ISPECL
       [`{l:num | l < n}`; `{i':num | i' < n}`;
        `\l i'. (e:num->A->complex) l ((w:num->A) i')`; `c:num->real`]
       COMPLEX_NORM_POW_2_VSUM_FORM)) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(x = &0) ==> &0 < x:real`) THEN
      SIMP_TAC[SUM_POS_LE; REAL_LE_POW_2] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`\l. norm(vsum {i' | i' < n}
                   (\i'. Cx(c i') * (e:num->A->complex) l ((w:num->A) i')))
             pow 2`;
        `{l:num | l < n}`] SUM_POS_EQ_0) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT; REAL_LE_POW_2; IN_ELIM_THM;
        REAL_POW_EQ_0; COMPLEX_NORM_ZERO] THEN
      CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
      MP_TAC(SPEC_ALL NUMBER_FIELD_IDEAL_DISCRIMINANT_EMBEDDINGS) THEN
      ASM_REWRITE_TAC[einj] THEN
      SUBGOAL_THEN
       `ring_det complex_ring {i | i < n}
          (\i i'. (e:num->A->complex) i ((w:num->A) i')) = Cx(&0)`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`complex_ring`; `{i:num | i < n}`;
                       `\l i'. (e:num->A->complex) l ((w:num->A) i')`;
                       `\i'. Cx((c:num->real) i')`]
          RING_DET_DEPENDENT_COLUMNS) THEN
        SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FIELD_COMPLEX_RING;
                 FINITE_NUMSEG_LT; COMPLEX_RING_CLAUSES; IN_UNIV;
                 COMPLEX_RING_SUM] THEN
        ASM_SMT_TAC[CX_INJ; VSUM_EQ; COMPLEX_MUL_SYM];
        ASM_SMT_TAC[COMPLEX_POW_ZERO; CX_INJ; REAL_ENTIRE; REAL_POW_EQ_0]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->int` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_IDEAL_EMBEDDING_GRAM_DET) THEN
  ASM_REWRITE_TAC[einj] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  ABBREV_TAC
   `x = ring_sum k {i | i < n}
          (\i. ring_mul k (ring_of_int k ((c:num->int) i)) ((w:num->A) i))` THEN
  SUBGOAL_THEN `(x:A) IN j` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `j:A->bool`)) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN EXISTS_TAC `c:num->int` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPEC `\i. ring_of_int k ((c:num->int) i):A`
     (CONJUNCT2(CONJUNCT2(GEN_REWRITE_RULE I [free_basis]
       (ASSUME `free_basis (subfield_generated k {},k) I n
                  (w:num->A)`))))) THEN
    ASM_REWRITE_TAC[I_THM; NOT_IMP] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_OF_INT; RING_OF_INT_SUBFIELD_GENERATED];
      ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED); RING_OF_INT_EQ_0;
        INTEGER_RULE `!x:int. &0 divides x <=> x = &0`; NOT_FORALL_THM;
        NOT_IMP] THEN
      EXISTS_TAC `i:num` THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. l < n
        ==> (e:num->A->complex) l x =
            vsum {i' | i' < n} (\i'. Cx(real_of_int((c:num->int) i')) *
                                     e l ((w:num->A) i'))`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN EXPAND_TAC "x" THEN
    MP_TAC(ISPECL [`k:A ring`; `complex_ring`;
                   `(e:num->A->complex) l`; `{i:num | i < n}`;
                   `\i. ring_of_int k ((c:num->int) i):A`; `w:num->A`]
      RING_HOMOMORPHISM_SUM_MUL) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; COMPLEX_RING_SUM;
                 RING_OF_INT] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM; COMPLEX_RING_CLAUSES] THEN
    X_GEN_TAC `i':num` THEN DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `(e:num->A->complex) l`]
      RING_HOMOMORPHISM_RING_OF_INT) THEN
    ASM_SIMP_TAC[COMPLEX_RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum (complex_embeddings k) (\g. norm((g:A->complex) x) pow 2) =
    sum {i | i < n} (\i. sum {i | i < n} (\i'.
      Re(vsum {l | l < n} (\l. cnj(e l ((w:num->A) i)) * e l (w i'))) *
      real_of_int((c:num->int) i) * real_of_int(c i')))`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `sum {l | l < n} (\l. norm((e:num->A->complex) l x) pow 2)` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `complex_embeddings (k:A ring) = IMAGE (e:num->A->complex) {i | i < n}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      ASM_SMT_TAC[SUM_IMAGE; o_DEF];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `sum {l | l < n} (\l. norm(vsum {i' | i' < n}
        (\i'. Cx(real_of_int((c:num->int) i')) *
              (e:num->A->complex) l ((w:num->A) i'))) pow 2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_NORM_POW_2_VSUM_FORM; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  EXISTS_TAC `x:A` THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IDEAL_NORM_PRINCIPAL_EMBEDDINGS] THEN
  SUBGOAL_THEN
   `product (complex_embeddings k) (\g. norm((g:A->complex) x) pow 2) =
    product (complex_embeddings k) (\g. norm((g:A->complex) x)) pow 2`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_2; PRODUCT_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_embeddings(k:A ring)`;
                 `\g:A->complex. norm(g x) pow 2`; `n:num`] AGM_ROOT) THEN
  ASM_REWRITE_TAC[REAL_LE_POW_2] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ABBREV_TAC
   `P = product (complex_embeddings k) (\g. norm((g:A->complex) x))` THEN
  ABBREV_TAC
   `S = sum (complex_embeddings k) (\g. norm((g:A->complex) x) pow 2)` THEN
  SUBGOAL_THEN `&0 <= (P:real) /\ &0 <= (S:real)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRODUCT_POS_LE; SUM_POS_LE; NORM_POS_LE; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&n pow n * (P:real) pow 2 <= (S:real) pow n` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_ROOT; REAL_LE_POW_2;
     REAL_POW_LE2; ROOT_POS_LE; REAL_POW_DIV; REAL_LE_RDIV_EQ; REAL_POW_LT];
    ALL_TAC] THEN
  MATCH_MP_TAC NUMBER_FIELD_IDEAL_HERMITE_NORM_ARITH THEN EXISTS_TAC `S:real`
    THEN ASM_REWRITE_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* Class-group consequences.                                                 *)
(* ------------------------------------------------------------------------- *)

(* Every ideal class contains an integral ideal j with n^(2n) N(j)^4 <=      *)
(* (4/3)^(n(n-1)) d_K^2: the Hermite version of                              *)
(* NUMBER_FIELD_IDEAL_CLASS_MINKOWSKI, by the same route.                    *)
let NUMBER_FIELD_IDEAL_CLASS_HERMITE = prove
 (`!k j:A->bool.
        number_field k /\
        ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k})
        ==> ?j'. j' IN ideal_class (ring_of_integers k) j /\
                 &(extension_degree (subfield_generated k {},k) I) pow
                 (2 * extension_degree (subfield_generated k {},k) I) *
                 &(ideal_norm (ring_of_integers k) j') pow 4 <=
                 (&4 / &3) pow
                 (extension_degree (subfield_generated k {},k) I *
                  (extension_degree (subfield_generated k {},k) I -
                   1)) *
                 real_of_int(number_field_discriminant k) pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `j:A->bool`]
    DEDEKIND_IDEAL_HAS_PRINCIPAL_MULTIPLE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:A->bool` (X_CHOOSE_THEN `b:A`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `i:A->bool`]
    NUMBER_FIELD_IDEAL_HERMITE_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier(ring_of_integers k) /\
    ~(ideal_generated (ring_of_integers k) {a:A} = {ring_0 k})`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; IN_IDEAL_GENERATED_SELF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?j'. ring_ideal (ring_of_integers k) j' /\
         ideal_prod (ring_of_integers k) i j' =
         ideal_generated (ring_of_integers k) {a:A}`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM DEDEKIND_IDEAL_SUBSET_IFF_DIVIDES;
      RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_MINIMAL; SING_SUBSET];
    ALL_TAC] THEN
  EXISTS_TAC `j':A->bool` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[IN_IDEAL_CLASS; RING_OF_INTEGERS; IDEAL_PROD_ASSOC;
      RING_IDEAL_IMP_SUBSET; IDEAL_PROD_COMM; IDEAL_PROD_EQ_ZERO];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN
  ASM_SMT_TAC[REAL_POW_LT; IDEAL_NORM_POS; RING_OF_INTEGERS_FINITE_QUOTIENT;
    NUMBER_FIELD_IDEAL_NORM_MUL_Q; REAL_OF_NUM_MUL; REAL_POW_MUL;
      IDEAL_PROD_EQ_ZERO; RING_OF_INTEGERS]);;

(* O_K is a PID if every nonzero prime P with n^(2n) N(P)^4 <=               *)
(* (4/3)^(n(n-1)) d_K^2 is principal: the Hermite version of                 *)
(* NUMBER_FIELD_PID_MINKOWSKI.                                               *)
let NUMBER_FIELD_PID_HERMITE = prove
 (`!k:A ring.
        number_field k /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             &(extension_degree (subfield_generated k {},k) I) pow
             (2 * extension_degree (subfield_generated k {},k) I) *
             &(ideal_norm (ring_of_integers k) P) pow 4 <=
             (&4 / &3) pow
             (extension_degree (subfield_generated k {},k) I *
              (extension_degree (subfield_generated k {},k) I - 1)) *
             real_of_int(number_field_discriminant k) pow 2
             ==> ?a. a IN ring_carrier(ring_of_integers k) /\
                     P = ideal_generated (ring_of_integers k) {a})
        ==> PID(ring_of_integers k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NUMBER_FIELD_PID_BOUND THEN
  EXISTS_TAC
   `\m. &(extension_degree (subfield_generated k {},k:A ring) I) pow
        (2 * extension_degree (subfield_generated k {},k) I) *
        &m pow 4 <=
        (&4 / &3) pow
        (extension_degree (subfield_generated k {},k) I *
         (extension_degree (subfield_generated k {},k) I - 1)) *
        real_of_int(number_field_discriminant k) pow 2` THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IDEAL_CLASS_HERMITE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `(x:real) <= c ==> y <= x ==> y <= c`)) THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_POW_LE; REAL_POW_LE2]);;
