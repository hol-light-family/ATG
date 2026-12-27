(* ========================================================================= *)
(* Product measures.                                                         *)
(*                                                                           *)
(* For m1:A measure_space and m2:B measure_space (FLT/measurespace.ml):      *)
(* prod_measure m1 m2 as the Caratheodory measure of the covering sums by    *)
(* measurable rectangles, the measure of a rectangle, the monotone           *)
(* convergence theorem with almost-everywhere hypotheses, sections of sets   *)
(* of finite product measure (the Tonelli property), Fubini's theorem        *)
(* PROD_FUBINI for real functions integrable on the product (no              *)
(* sigma-finiteness needed), the Tonelli converse PROD_TONELLI for           *)
(* sigma-finite factors, and the vector-valued Fubini theorem.               *)
(* ========================================================================= *)
(* Pruned for this repository: 69 of the 136 theorems of this file are kept. *)

needs "FLT/measureintegral.ml";;

(* ------------------------------------------------------------------------- *)
(* Covering sums by rectangles, the Caratheodory description of              *)
(* prod_measure; rectangles are measurable.                                  *)
(* ------------------------------------------------------------------------- *)

let MEASURE_VALUE_SPLIT = prove
 (`!m (a:A->bool) s.
        a IN measure_finite m /\ s IN measure_sets m
        ==> measure_value m a =
            measure_value m (a INTER s) + measure_value m (a DIFF s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `(a:A->bool) INTER s`;
                 `(a:A->bool) DIFF s`] MEASURE_VALUE_DISJOINT_UNION) THEN
  ASM_SIMP_TAC[MEASURE_FINITE_INTER; MEASURE_FINITE_DIFF] THEN
  ANTS_TAC THENL [SET_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN SET_TAC[]);;

let PROD_COSTS_POS = prove
 (`!(m1:A measure_space) (m2:B measure_space) z.
        z IN {z | ?s t. s IN measure_finite (m1:A measure_space) /\ t IN
          measure_finite (m2:B measure_space) /\ z = (s CROSS t,measure_value
            m1 s * measure_value m2 t)} ==> &0 <= SND z`,
  ASM_SMT_TAC[REAL_LE_MUL; MEASURE_VALUE_POS]);;

let PROD_COVERING_SUMS = prove
 (`!(m1:A measure_space) (m2:B measure_space) e.
        covering_sums {z | ?s t. s IN measure_finite (m1:A measure_space) /\ t
          IN measure_finite (m2:B measure_space) /\ z = (s CROSS
            t,measure_value m1 s * measure_value m2 t)} (e) =
        {r | ?a b. (!n. a n IN measure_finite m1 /\ b n IN measure_finite m2) /\
                   e SUBSET UNIONS {a n CROSS b n | n IN (:num)} /\
                   ((\n. measure_value m1 (a n) * measure_value m2 (b n))
                    real_sums r) (from 0)}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[covering_sums; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `r:real` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:num->(A#B->bool)#real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!n. ?s t. s IN measure_finite (m1:A measure_space) /\
                t IN measure_finite (m2:B measure_space) /\
                (c:num->(A#B->bool)#real) n =
                (s CROSS t,measure_value m1 s * measure_value m2 t)`
    MP_TAC THENL
     [GEN_TAC THEN FIRST_X_ASSUM(DISJ_CASES_TAC o SPEC `n:num`) THENL
       [FIRST_ASSUM ACCEPT_TAC;
        ASM_SMT_TAC[CROSS_EMPTY; MEASURE_VALUE_EMPTY; MEASURE_FINITE_EMPTY]];
      ALL_TAC] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num->A->bool`
     (X_CHOOSE_THEN `b:num->B->bool` ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `c = (\n. ((a:num->A->bool) n CROSS (b:num->B->bool) n,
                measure_value (m1:A measure_space) (a n) *
                measure_value (m2:B measure_space) (b n)))`
    SUBST_ALL_TAC THENL
     [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`a:num->A->bool`; `b:num->B->bool`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `a:num->A->bool`
     (X_CHOOSE_THEN `b:num->B->bool` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC
     `\n. ((a:num->A->bool) n CROSS (b:num->B->bool) n,
           measure_value (m1:A measure_space) (a n) *
           measure_value (m2:B measure_space) (b n))` THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]]);;

let PROD_COVERING_RECT = prove
 (`!(m1:A measure_space) (m2:B measure_space) s t e.
        s IN measure_finite m1 /\ t IN measure_finite m2 /\ e SUBSET s CROSS t
        ==> ~(covering_sums {z | ?s t. s IN measure_finite (m1:A measure_space)
          /\ t IN measure_finite (m2:B measure_space) /\ z = (s CROSS
            t,measure_value m1 s * measure_value m2 t)} (e) = {}) /\
            inf(covering_sums {z | ?s t. s IN measure_finite (m1:A
              measure_space) /\ t IN measure_finite (m2:B measure_space) /\ z =
                (s CROSS t,measure_value m1 s * measure_value m2 t)} (e)) <=
                  measure_value m1 s * measure_value m2 t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_value (m1:A measure_space) s * measure_value (m2:B measure_space) t
    IN covering_sums {z | ?s t. s IN measure_finite m1 /\ t IN measure_finite m2
    /\ z = (s CROSS t,measure_value m1 s * measure_value m2 t)} (e)`
  ASSUME_TAC THENL
   [REWRITE_TAC[PROD_COVERING_SUMS; IN_ELIM_THM] THEN
    EXISTS_TAC `\n:num. if n = 0 then s else {}:A->bool` THEN
    EXISTS_TAC `\n:num. if n = 0 then t else {}:B->bool` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[MEASURE_FINITE_EMPTY];
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `(s:A->bool) CROSS (t:B->bool)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(SET_RULE `(x:A#B->bool) IN u ==> x SUBSET UNIONS u`) THEN
      ASM_SMT_TAC[];
      MP_TAC(ISPECL [`measure_value (m1:A measure_space) s *
                      measure_value (m2:B measure_space) t`; `&0:real`]
        REAL_SUMS_PAIR_SEQ) THEN
      ASM_SMT_TAC[FUN_EQ_THM;
        MEASURE_VALUE_EMPTY]];
    ASM_SMT_TAC[COVERING_INF_LE; PROD_COSTS_POS]]);;

let PROD_MEASURE_CARA = prove
 (`!(m1:A measure_space) (m2:B measure_space).
        measure_carrier(prod_measure m1 m2) = measure_carrier (m1:A
          measure_space) CROSS measure_carrier (m2:B measure_space) /\
        (!s. s IN measure_sets(prod_measure m1 m2) <=>
             s SUBSET measure_carrier (m1:A measure_space) CROSS
               measure_carrier (m2:B measure_space) /\
             !e. e SUBSET measure_carrier (m1:A measure_space) CROSS
               measure_carrier (m2:B measure_space) /\ ~(covering_sums {z | ?s
                 t. s IN measure_finite (m1:A measure_space) /\ t IN
                   measure_finite (m2:B measure_space) /\ z = (s CROSS
                     t,measure_value m1 s * measure_value m2 t)} (e) = {})
                 ==> inf(covering_sums {z | ?s t. s IN measure_finite (m1:A
                   measure_space) /\ t IN measure_finite (m2:B measure_space)
                     /\ z = (s CROSS t,measure_value m1 s * measure_value m2
                       t)} (e INTER s)) + inf(covering_sums {z | ?s t. s IN
                         measure_finite (m1:A measure_space) /\ t IN
                           measure_finite (m2:B measure_space) /\ z = (s CROSS
                             t,measure_value m1 s * measure_value m2 t)} (e
                               DIFF s)) <= inf(covering_sums {z | ?s t. s IN
                                 measure_finite (m1:A measure_space) /\ t IN
                                   measure_finite (m2:B measure_space) /\ z =
                                     (s CROSS t,measure_value m1 s *
                                       measure_value m2 t)} (e))) /\
        (!s. s IN measure_finite(prod_measure m1 m2) <=>
             s IN measure_sets(prod_measure m1 m2) /\ ~(covering_sums {z | ?s
               t. s IN measure_finite (m1:A measure_space) /\ t IN
                 measure_finite (m2:B measure_space) /\ z = (s CROSS
                   t,measure_value m1 s * measure_value m2 t)} (s) = {})) /\
        (!s. s IN measure_finite(prod_measure m1 m2)
             ==> measure_value(prod_measure m1 m2) s = inf(covering_sums {z |
               ?s t. s IN measure_finite (m1:A measure_space) /\ t IN
                 measure_finite (m2:B measure_space) /\ z = (s CROSS
                   t,measure_value m1 s * measure_value m2 t)} (s)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `measure_carrier (m1:A measure_space) CROSS measure_carrier (m2:B
    measure_space)` (MATCH_MP CARATHEODORY_MEASURE
    (SPECL [`m1:A measure_space`; `m2:B measure_space`] PROD_COSTS_POS))) THEN
  REWRITE_TAC[GSYM prod_measure] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  GEN_REWRITE_TAC LAND_CONV [measure_carrier] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[UNIONS_SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    MATCH_MP_TAC(SET_RULE `(u:A#B->bool) IN s ==> u SUBSET UNIONS s`) THEN
    REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[SET_RULE
     `(e:A#B->bool) SUBSET u ==> e INTER u = e /\ e DIFF u = {}`] THEN
    ASM_SMT_TAC[COVERING_INF_EMPTY; PROD_COSTS_POS]]);;

(* A cost is a covering sum of its own set; and a set is Caratheodory        *)
(* measurable as soon as it splits every cost set within its cost.           *)

let COVERING_SUMS_COST_SELF = prove
 (`!(p:(A->bool)#real->bool) z. z IN p ==> SND z IN covering_sums p (FST z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[covering_sums] THEN
  GEN_REWRITE_TAC I [IN_ELIM_THM] THEN
  EXISTS_TAC `\i:num. if i = 0 then (z:(A->bool)#real) else ({},&0)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[COND_RAND] THEN
    MP_TAC(SPECL [`SND(z:(A->bool)#real)`; `&0`] REAL_SUMS_PAIR_SEQ) THEN
    REWRITE_TAC[REAL_ADD_RID; COND_ID]]);;

let CARATHEODORY_SETS_FROM_COSTS = prove
 (`!(u:A->bool) (p:(A->bool)#real->bool) s.
        (!z. z IN p ==> &0 <= SND z) /\ s SUBSET u /\
        (!z. z IN p
             ==> inf(covering_sums p (FST z INTER s)) +
                 inf(covering_sums p (FST z DIFF s)) <= SND z)
        ==> s IN measure_sets(caratheodory_measure u p)`,
  REPEAT GEN_TAC THEN INTRO_TAC "pos su cost" THEN
  USE_THEN "pos" (fun th -> REWRITE_TAC[MATCH_MP CARATHEODORY_MEASURE th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [USE_THEN "su" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `e:A->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_INF THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `r:real` THEN DISCH_THEN(LABEL_TAC "r") THEN
  USE_THEN "r" (MP_TAC o GEN_REWRITE_RULE I [IN_ELIM_THM] o
                REWRITE_RULE[covering_sums]) THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:num->(A->bool)#real`
   (CONJUNCTS_THEN2 (LABEL_TAC "cp")
     (CONJUNCTS_THEN2 (LABEL_TAC "cc") (LABEL_TAC "cs")))) THEN
  SUBGOAL_THEN
   `!n. ~(covering_sums (p:(A->bool)#real->bool)
            (FST((cv:num->(A->bool)#real) n)) = {})`
  (LABEL_TAC "ne") THENL
   [ASM_SMT_TAC[COVERING_SUMS_COST_SELF; COVERING_SUMS_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ~(covering_sums (p:(A->bool)#real->bool)
            (FST((cv:num->(A->bool)#real) n) INTER s) = {}) /\
        ~(covering_sums p (FST(cv n) DIFF s) = {})`
  (LABEL_TAC "ne2") THENL
   [ASM_SMT_TAC[COVERING_SUMS_NONEMPTY_MONO; INTER_SUBSET; SUBSET_DIFF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. &0 <= inf(covering_sums (p:(A->bool)#real->bool)
                   (FST((cv:num->(A->bool)#real) n) INTER s)) /\
        &0 <= inf(covering_sums p (FST(cv n) DIFF s)) /\
        inf(covering_sums p (FST(cv n) INTER s)) +
        inf(covering_sums p (FST(cv n) DIFF s)) <= SND(cv n)`
  (LABEL_TAC "le") THENL
   [ASM_SMT_TAC[COVERING_INF_POS; INTER_EMPTY; EMPTY_DIFF; COVERING_INF_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?l1 l2. ((\n. inf(covering_sums (p:(A->bool)#real->bool)
                   (FST((cv:num->(A->bool)#real) n) INTER s))) real_sums l1)
            (from 0) /\
            ((\n. inf(covering_sums p (FST(cv n) DIFF s))) real_sums l2)
            (from 0)`
  (X_CHOOSE_THEN `l1:real` (X_CHOOSE_THEN `l2:real`
    (CONJUNCTS_THEN2 (LABEL_TAC "s1") (LABEL_TAC "s2")))) THENL
   [ASM_SMT_TAC[real_summable;
      REAL_SUMMABLE_COMPARISON];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:(A->bool)#real->bool`;
                 `\n. FST((cv:num->(A->bool)#real) n) INTER s`; `l1:real`]
         COVERING_INF_COUNTABLE_UNIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u1") (LABEL_TAC "i1")) THEN
  MP_TAC(ISPECL [`p:(A->bool)#real->bool`;
                 `\n. FST((cv:num->(A->bool)#real) n) DIFF s`; `l2:real`]
         COVERING_INF_COUNTABLE_UNIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u2") (LABEL_TAC "i2")) THEN
  SUBGOAL_THEN
   `(e:A->bool) INTER s SUBSET
    UNIONS {FST((cv:num->(A->bool)#real) n) INTER s | n IN (:num)} /\
    e DIFF s SUBSET UNIONS {FST(cv n) DIFF s | n IN (:num)}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_INTER; IN_DIFF; UNIONS_GSPEC; IN_ELIM_THM;
                IN_UNIV] THEN
    CONJ_TAC THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    USE_THEN "cc" (MP_TAC o SPEC `y:A` o
      REWRITE_RULE[SUBSET; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:(A->bool)#real->bool`; `(e:A->bool) INTER s`;
    `UNIONS {FST((cv:num->(A->bool)#real) n) INTER s | n IN (:num)}`]
    COVERING_INF_MONO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "m1")) THEN
  MP_TAC(ISPECL [`p:(A->bool)#real->bool`; `(e:A->bool) DIFF s`;
    `UNIONS {FST((cv:num->(A->bool)#real) n) DIFF s | n IN (:num)}`]
    COVERING_INF_MONO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "m2")) THEN
  SUBGOAL_THEN `(l1:real) + l2 <= r` (LABEL_TAC "lr") THENL
   [ASM_SMT_TAC[REAL_SERIES_LE; REAL_SERIES_ADD];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let PROD_RECTANGLE_SETS = prove
 (`!(m1:A measure_space) (m2:B measure_space) s t.
        s IN measure_finite m1 /\ t IN measure_finite m2
        ==> s CROSS t IN measure_sets(prod_measure m1 m2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[prod_measure] THEN
  MATCH_MP_TAC CARATHEODORY_SETS_FROM_COSTS THEN
  REWRITE_TAC[PROD_COSTS_POS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CROSS_MONO THEN ASM_SIMP_TAC[MEASURE_FINITE_SUBSET_CARRIER];
    ALL_TAC] THEN
  X_GEN_TAC `z:(A#B->bool)#real` THEN
  GEN_REWRITE_TAC LAND_CONV [IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A->bool` (X_CHOOSE_THEN `b:B->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  REWRITE_TAC[INTER_CROSS] THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`]
    PROD_COSTS_POS) THEN
  MP_TAC(ISPECL
   [`m1:A measure_space`; `m2:B measure_space`; `(a:A->bool) INTER s`;
    `(b:B->bool) INTER t`; `((a:A->bool) INTER s) CROSS ((b:B->bool) INTER t)`]
   PROD_COVERING_RECT) THEN
  MP_TAC(ISPECL
   [`m1:A measure_space`; `m2:B measure_space`; `(a:A->bool) DIFF s`;
    `b:B->bool`; `((a:A->bool) DIFF s) CROSS (b:B->bool)`]
   PROD_COVERING_RECT) THEN
  MP_TAC(ISPECL
   [`m1:A measure_space`; `m2:B measure_space`; `(a:A->bool) INTER s`;
    `(b:B->bool) DIFF t`; `((a:A->bool) INTER s) CROSS ((b:B->bool) DIFF t)`]
   PROD_COVERING_RECT) THEN
  ASM_SIMP_TAC[MEASURE_FINITE_INTER; MEASURE_FINITE_DIFF;
               MEASURE_FINITE_IMP_SETS; SUBSET_REFL] THEN
  ABBREV_TAC
   `p = {z | ?s t. s IN measure_finite (m1:A measure_space) /\
                   t IN measure_finite (m2:B measure_space) /\
                   z = (s CROSS t,measure_value m1 s * measure_value m2 t)}`
  THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:(A#B->bool)#real->bool`;
    `((a:A->bool) CROSS (b:B->bool)) DIFF (s CROSS t)`;
    `(((a:A->bool) DIFF s) CROSS (b:B->bool)) UNION
     ((a INTER s) CROSS (b DIFF t))`]
   COVERING_INF_MONO) THEN
  ASM_SIMP_TAC[COVERING_INF_UNION] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_DIFF; IN_UNION; IN_CROSS;
                IN_INTER] THEN
    MESON_TAC[];
    STRIP_TAC] THEN
  ASM_SMT_TAC[MEASURE_VALUE_SPLIT; MEASURE_FINITE_IMP_SETS;
    COVERING_INF_UNION]);;

let PROD_MEASURE_SWAP = prove
 (`!(m1:A measure_space) (m2:B measure_space).
        pushforward_measure (\z. SND z,FST z)
          (measure_carrier m2 CROSS measure_carrier m1) (prod_measure m1 m2) =
        prod_measure m2 m1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[prod_measure] THEN
  MATCH_MP_TAC CARA_PUSHFORWARD_BIJ THEN
  EXISTS_TAC `\z:B#A. SND z,FST z` THEN
  REWRITE_TAC[PROD_COSTS_POS; IN_ELIM_THM; FORALL_PAIR_THM; IN_CROSS; PAIR_EQ;
    LEFT_IMP_EXISTS_THM] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[IN_CROSS; MEASURE_FINITE_SUBSET_CARRIER];
    ASM_SMT_TAC[IN_CROSS; MEASURE_FINITE_SUBSET_CARRIER];
    SIMP_TAC[];
    SIMP_TAC[]]);;

let CARATHEODORY_MEASURE_REFINE = prove
 (`!u (p:(A->bool)#real->bool) q.
        (!z. z IN p ==> &0 <= SND z) /\ (!z. z IN q ==> &0 <= SND z) /\
        p SUBSET q /\
        (!z. z IN q
             ==> ~(covering_sums p (FST z) = {}) /\
                 inf(covering_sums p (FST z)) <= SND z)
        ==> caratheodory_measure u p = caratheodory_measure u q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!e:A->bool. covering_sums p e SUBSET covering_sums q e`
  ASSUME_TAC THENL
   [REWRITE_TAC[covering_sums; SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(e:A->bool) r. r IN covering_sums q e
        ==> ~(covering_sums p e = {}) /\ inf(covering_sums p e) <= r`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [covering_sums] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->(A->bool)#real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!n. ~(covering_sums p (FST((c:num->(A->bool)#real) n)) = {}) /\
          &0 <= inf(covering_sums p (FST(c n))) /\
          inf(covering_sums p (FST(c n))) <= SND(c n)`
    ASSUME_TAC THENL
     [GEN_TAC THEN FIRST_ASSUM(DISJ_CASES_TAC o SPEC `n:num`) THENL
       [ASM_SMT_TAC[COVERING_INF_POS];
        ASM_SIMP_TAC[COVERING_INF_EMPTY; REAL_LE_REFL] THEN
        REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
        MESON_TAC[COVERING_SUMS_EMPTY]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\n. inf(covering_sums p (FST((c:num->(A->bool)#real) n)))`;
      `\n. SND((c:num->(A->bool)#real) n)`; `from 0`]
     REAL_SERIES_COMPARISON) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `0` THEN ASM_SIMP_TAC[real_abs];
      DISCH_THEN(X_CHOOSE_TAC `l:real`)] THEN
    SUBGOAL_THEN `(l:real) <= r` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_SERIES_LE THEN
      MAP_EVERY EXISTS_TAC
       [`\n. inf(covering_sums p (FST((c:num->(A->bool)#real) n)))`;
        `\n. SND((c:num->(A->bool)#real) n)`; `from 0`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`p:(A->bool)#real->bool`;
                   `\n. FST((c:num->(A->bool)#real) n)`; `l:real`]
     COVERING_INF_COUNTABLE_UNIONS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:(A->bool)#real->bool`; `e:A->bool`;
                   `UNIONS {FST((c:num->(A->bool)#real) n) | n IN (:num)}`]
     COVERING_INF_MONO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `inf(covering_sums p
       (UNIONS {FST((c:num->(A->bool)#real) n) | n IN (:num)}))` THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[REAL_LE_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e:A->bool. (covering_sums p e = {} <=> covering_sums q e = {}) /\
                inf(covering_sums p e) = inf(covering_sums q e)`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_CASES_TAC `covering_sums q (e:A->bool) = {}` THENL
     [ASM_MESON_TAC[SUBSET_EMPTY]; ALL_TAC] THEN
    SUBGOAL_THEN `~(covering_sums p (e:A->bool) = {})` ASSUME_TAC THENL
     [ASM_MESON_TAC[MEMBER_NOT_EMPTY]; ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INF THEN ASM_MESON_TAC[];
      MATCH_MP_TAC REAL_LE_INF_SUBSET THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[COVERING_SUMS_POS]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[caratheodory_measure]);;

let PUSHFORWARD_MEASURE_COMPOSE = prove
 (`!(f:A->B) (g:B->C) h u v (m:A measure_space).
        (!x. x IN measure_carrier m ==> f x IN u) /\
        (!y. y IN u ==> g y IN v) /\
        (!x. x IN measure_carrier m ==> g(f x) = h x)
        ==> pushforward_measure g v (pushforward_measure f u m) =
            pushforward_measure h v m`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [pushforward_measure] THEN
  GEN_REWRITE_TAC RAND_CONV [pushforward_measure] THEN
  ASM_SIMP_TAC[PUSHFORWARD_MEASURE; IN_ELIM_THM; SUBSET_RESTRICT] THEN
  SUBGOAL_THEN
   `!t. {x | x IN measure_carrier m /\
             (f:A->B) x IN u /\ (g:B->C)(f x) IN t} =
        {x | x IN measure_carrier m /\ h x IN t}`
   (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

let PUSHFORWARD_MEASURE_ID = prove
 (`!m:A measure_space. pushforward_measure (\x. x) (measure_carrier m) m = m`,
  GEN_TAC THEN MATCH_MP_TAC MEASURE_SPACE_EQ THEN
  SIMP_TAC[PUSHFORWARD_MEASURE] THEN
  SUBGOAL_THEN
   `!t. t SUBSET measure_carrier (m:A measure_space)
        ==> {x | x IN measure_carrier m /\ x IN t} = t`
  ASSUME_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER;
    MEASURE_FINITE_SUBSET_CARRIER; MEASURE_VALUE_NOT_FINITE]);;

(* ------------------------------------------------------------------------- *)
(* Markov's inequality, level sets of an increasing sequence, the           *)
(* premeasure inequality for rectangles and the measure of a rectangle.      *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRAL_STEPS = prove
 (`!m (e:I->A->bool) c k.
        FINITE k /\ (!i. i IN k ==> e i IN measure_finite m /\ &0 <= c i)
        ==> measure_real_integrable m
              (\x. sum k (\i. if x IN e i then c i else &0)) /\
            measure_real_integral m
              (\x. sum k (\i. if x IN e i then c i else &0)) =
            sum k (\i. c i * measure_value m (e i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!f:I->real. (!i. i IN k /\ (c:I->real) i = &0 ==> f i = &0)
                ==> sum k f = sum {i | i IN k /\ &0 < c i} f`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_SUPERSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COND_ID; REAL_MUL_LZERO] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. &0:real`; `e:I->A->bool`;
                 `c:I->real`; `{i | i IN k /\ &0 < (c:I->real) i}`]
    MEASURE_REAL_INTEGRAL_POS_STEPS) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM; MEASURE_REAL_INTEGRAL_ZERO;
               REAL_ADD_LID; REAL_LE_REFL]);;

let REAL_LE_FROM_FRACTIONS = prove
 (`!x r:real. &0 <= r /\ (!d. &0 < d /\ d < &1 ==> d * x <= r) ==> x <= r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (x:real) /\ ~(x = &0)` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(x + r) / (&2 * x)`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_LDIV_EQ; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH;
    REAL_ARITH `&0 < (x:real) /\ &0 <= r ==> &0 < x + r`;
    REAL_FIELD `~(x = &0) ==> (x + r) / (&2 * x) * x = (x + r) / &2`] THEN
  ASM_REAL_ARITH_TAC);;

let MEASURE_REAL_MARKOV_POS = prove
 (`!m (f:A->real) t.
        measure_real_integrable m f /\
        (!x. x IN measure_carrier m ==> &0 <= f x) /\ &0 < t
        ==> {x | x IN measure_carrier m /\ t < f x} IN measure_finite m /\
            t * measure_value m {x | x IN measure_carrier m /\ t < f x}
            <= measure_real_integral m f`,
  ASM_SMT_TAC[MEASURE_REAL_INTEGRABLE_POS; MEASURE_REAL_INTEGRAL_POS;
    REAL_INTEGRAL_DECREASING_POS_MARKOV; MEASURE_VALUE_POS;
    MEASURE_LEVEL_DECREASING]);;

let MEASURE_LEVEL_UNIONS_BOUND = prove
 (`!m (f:num->A->real) b t.
        (!n. measure_real_integrable m (f n)) /\
        (!n x. x IN measure_carrier m
               ==> &0 <= f n x /\ f n x <= f (SUC n) x) /\
        (!n. measure_real_integral m (f n) <= b) /\ &0 < t
        ==> UNIONS {{x | x IN measure_carrier m /\ t < f n x} | n IN (:num)}
            IN measure_finite m /\
            t * measure_value m
                 (UNIONS {{x | x IN measure_carrier m /\ t < f n x} |
                          n IN (:num)})
            <= b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. {x | x IN measure_carrier m /\ t < (f:num->A->real) n x} IN
        measure_finite m /\
        t * measure_value m {x | x IN measure_carrier m /\ t < f n x} <= b`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`m:A measure_space`; `(f:num->A->real) n`; `t:real`]
      MEASURE_REAL_MARKOV_POS) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\n. {x | x IN measure_carrier m /\ t < (f:num->A->real) n x}`]
   MEASURE_INCREASING_UNIONS) THEN
  ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[REAL_LTE_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c. !n. measure_value m
             {x | x IN measure_carrier m /\ t < (f:num->A->real) n x} <= c`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXISTS_TAC `(b:real) / t` THEN ASM_SMT_TAC[REAL_LE_RDIV_EQ];
    STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UBOUND) THEN
  EXISTS_TAC
   `\n. t * measure_value m
             {x | x IN measure_carrier m /\ t < (f:num->A->real) n x}` THEN
  ASM_SIMP_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; REALLIM_LMUL; ALWAYS_EVENTUALLY]);;

let PROD_PREMEASURE = prove
 (`!(m1:A measure_space) (m2:B measure_space) s t a b r.
        s IN measure_finite m1 /\ t IN measure_finite m2 /\
        (!n. a n IN measure_finite m1 /\ b n IN measure_finite m2) /\
        s CROSS t SUBSET UNIONS {a n CROSS b n | n IN (:num)} /\
        ((\n. measure_value m1 (a n) * measure_value m2 (b n)) real_sums r)
        (from 0)
        ==> measure_value m1 s * measure_value m2 t <= r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!N. sum(0..N) (\n. measure_value (m1:A measure_space)
    ((a:num->A->bool) n) * measure_value (m2:B measure_space) ((b:num->B->bool)
      n)) <= r` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_PARTIAL_SUMS_LE_INFSUM; REAL_INFSUM_UNIQUE;
     REAL_SUMS_SUMMABLE; FROM_0; INTER_UNIV; REAL_LE_MUL;
     MEASURE_VALUE_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (r:real)` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_POS_LE_NUMSEG; REAL_LE_MUL;
      MEASURE_VALUE_POS];
    ALL_TAC] THEN
  ASM_CASES_TAC `measure_value (m2:B measure_space) t = &0` THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN
  SUBGOAL_THEN `&0 < measure_value (m2:B measure_space) t` ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_VALUE_POS]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_FROM_FRACTIONS THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `d:real` THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[REAL_ARITH `d * s * t:real = (d * t) * s`] THEN
  SUBGOAL_THEN
   `&0 < d * measure_value (m2:B measure_space) t /\
    d * measure_value m2 t < measure_value m2 t`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `c = d * measure_value (m2:B measure_space) t` THEN
  ABBREV_TAC
   `g = \N x. sum(0..N) (\n. if x IN (a:num->A->bool) n
                             then measure_value (m2:B measure_space) (b n)
                             else &0)` THEN
  SUBGOAL_THEN
   `!N. (!x. &0 <= (g:num->A->real) N x /\ g N x <= g (SUC N) x) /\
        measure_real_integrable m1 (g N) /\
        measure_real_integral m1 (g N) <= r`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "g" THEN CONJ_TAC THENL
     [ASM_SMT_TAC[SUM_POS_LE_NUMSEG; MEASURE_VALUE_POS; SUM_CLAUSES_NUMSEG];
      MP_TAC(ISPECL [`m1:A measure_space`; `a:num->A->bool`;
                     `\n:num. measure_value (m2:B measure_space)
                                            ((b:num->B->bool) n)`; `0..N`]
        MEASURE_REAL_INTEGRAL_STEPS) THEN
      ASM_SMT_TAC[FINITE_NUMSEG; MEASURE_VALUE_POS; SUM_EQ_NUMSEG]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `g:num->A->real`; `r:real`; `c:real`]
    MEASURE_LEVEL_UNIONS_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `v = UNIONS {{x | x IN measure_carrier (m1:A measure_space) /\
                     c < (g:num->A->real) n x} | n IN (:num)}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(s:A->bool) SUBSET v` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN
    REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    PURE_REWRITE_TAC[NOT_EXISTS_THM; REAL_NOT_LT] THEN EXPAND_TAC "g" THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`\n. if (x:A) IN a n then measure_value (m2:B measure_space)
                                              ((b:num->B->bool) n) else &0`;
                   `0`; `c:real`]
      REAL_SUMMABLE_POS_PARTIAL_BOUND) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[MEASURE_VALUE_POS; MEASURE_FINITE_SUBSET_CARRIER];
      DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[GSYM REAL_SUMS_INFSUM])] THEN
    SUBGOAL_THEN
     `(\n. measure_value (m2:B measure_space)
             (if (x:A) IN a n then (b:num->B->bool) n else {})) =
      (\n. if x IN a n then measure_value m2 (b n) else &0)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[MEASURE_VALUE_EMPTY];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`m2:B measure_space`;
      `\n. if (x:A) IN a n then (b:num->B->bool) n else {}`;
      `real_infsum (from 0)
        (\n. if (x:A) IN a n then measure_value (m2:B measure_space)
                                  ((b:num->B->bool) n) else &0)`]
     MEASURE_VALUE_COUNTABLE_SUBADDITIVE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[MEASURE_FINITE_EMPTY];
      DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[])] THEN
    SUBGOAL_THEN
     `t SUBSET UNIONS {(if (x:A) IN a n then (b:num->B->bool) n else {})
                       | n IN (:num)}`
    ASSUME_TAC THENL
     [MP_TAC(ASSUME `s CROSS t SUBSET UNIONS {(a:num->A->bool) n CROSS
                                              (b:num->B->bool) n
                                              | n IN (:num)}`) THEN
      REWRITE_TAC[UNIONS_GSPEC; SUBSET; IN_ELIM_THM; IN_UNIV; FORALL_PAIR_THM;
        IN_CROSS] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[MEASURE_VALUE_MONO; MEASURE_FINITE_IMP_SETS];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `c * measure_value m1 (v:A->bool)` THEN
  ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LT_IMP_LE; MEASURE_VALUE_MONO;
               MEASURE_FINITE_IMP_SETS]);;

let PROD_MEASURE_FINITE = prove
 (`!(m1:A measure_space) (m2:B measure_space) s.
        s IN measure_finite(prod_measure m1 m2) <=>
        s IN measure_sets(prod_measure m1 m2) /\ ~(covering_sums {z | ?s t. s
          IN measure_finite (m1:A measure_space) /\ t IN measure_finite (m2:B
            measure_space) /\ z = (s CROSS t,measure_value m1 s * measure_value
              m2 t)} (s) = {})`,
  SMT_TAC[PROD_MEASURE_CARA]);;

let PROD_MEASURE_VALUE = prove
 (`!(m1:A measure_space) (m2:B measure_space) s.
        s IN measure_finite(prod_measure m1 m2)
        ==> measure_value(prod_measure m1 m2) s = inf(covering_sums {z | ?s t.
          s IN measure_finite (m1:A measure_space) /\ t IN measure_finite (m2:B
            measure_space) /\ z = (s CROSS t,measure_value m1 s * measure_value
              m2 t)} (s))`,
  SMT_TAC[PROD_MEASURE_CARA]);;

let PROD_MEASURE_RECTANGLE = prove
 (`!(m1:A measure_space) (m2:B measure_space) s t.
        s IN measure_finite m1 /\ t IN measure_finite m2
        ==> s CROSS t IN measure_finite(prod_measure m1 m2) /\
            measure_value(prod_measure m1 m2) (s CROSS t) =
            measure_value m1 s * measure_value m2 t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `s:A->bool`;
                 `t:B->bool`; `(s:A->bool) CROSS (t:B->bool)`]
    PROD_COVERING_RECT) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PROD_MEASURE_VALUE; GSYM REAL_LE_ANTISYM; PROD_MEASURE_FINITE;
    PROD_RECTANGLE_SETS] THEN
  ASM_SIMP_TAC[REAL_LE_INF; PROD_COVERING_SUMS; IN_ELIM_THM; PROD_PREMEASURE]);;

(* ------------------------------------------------------------------------- *)
(* Integrals zero, changes on null sets and monotone convergence with       *)
(* almost-everywhere hypotheses.                                             *)
(* ------------------------------------------------------------------------- *)

let REAL_ARCH_INV_SUC_EXISTS = prove
 (`!e. &0 < e ==> ?k. inv(&(SUC k)) < e`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `e:real` REAL_ARCH_INV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `PRE n` THEN
  ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> SUC(PRE n) = n`]);;

let REAL_POS_MUL_LE_ZERO = prove
 (`!c v. &0 < (c:real) /\ &0 <= v /\ c * v <= &0 ==> v = &0`,
  ASM_SMT_TAC[REAL_LT_MUL]);;

let MEASURE_REAL_INTEGRAL_POS_EQ_0 = prove
 (`!m (f:A->real).
        measure_real_integrable m f /\
        (!x. x IN measure_carrier m ==> &0 <= f x) /\
        measure_real_integral m f = &0
        ==> measure_ae m (\x. f x = &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[measure_ae] THEN
  EXISTS_TAC
   `UNIONS {{x | x IN measure_carrier m /\ inv(&(SUC k)) < (f:A->real) x} |
            k IN (:num)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN
    ASM_SMT_TAC[MEASURE_REAL_MARKOV_POS; REAL_LT_INV_EQ; measure_null;
      REAL_POS_MUL_LE_ZERO; MEASURE_VALUE_POS];
    REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV; NOT_EXISTS_THM] THEN
    ASM_SMT_TAC[REAL_ARCH_INV_SUC_EXISTS]]);;

let MEASURE_REAL_INTEGRAL_EQ_OFF_NULL = prove
 (`!m (f:A->real) g n.
        measure_real_integrable m f /\ measure_null m n /\
        (!x. x IN measure_carrier m /\ ~(x IN n) ==> g x = f x)
        ==> measure_real_integrable m g /\
            measure_real_integral m g = measure_real_integral m f`,
  ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_AE_EQ; measure_ae]);;

let MEASURE_MONOTONE_CONVERGENCE_POS = prove
 (`!m (f:num->A->real) b.
        (!n. measure_real_integrable m (f n)) /\
        (!n x. x IN measure_carrier m
               ==> &0 <= f n x /\ f n x <= f (SUC n) x) /\
        (!n. measure_real_integral m (f n) <= b)
        ==> ?g. measure_real_integrable m g /\
                measure_ae m (\x. ((\n. f n x) ---> g x) sequentially) /\
                ((\n. measure_real_integral m (f n)) --->
                 measure_real_integral m g) sequentially`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `L = \k. UNIONS {{x | x IN measure_carrier m /\
                         &(SUC k) < (f:num->A->real) n x} | n IN (:num)}` THEN
  SUBGOAL_THEN
   `!k. (L:num->A->bool) k IN measure_finite m /\
        &(SUC k) * measure_value m (L k) <= b`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_LEVEL_UNIONS_BOUND];
    ALL_TAC] THEN
  ABBREV_TAC `N = INTERS {(L:num->A->bool) k | k IN (:num)}` THEN
  SUBGOAL_THEN `!k. (N:A->bool) SUBSET (L:num->A->bool) k` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_null m (N:A->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(N:A->bool) IN measure_finite m` ASSUME_TAC THENL
     [ASM_SMT_TAC[MEASURE_FINITE_SUBSET; MEASURE_SETS_INTERS_SEQ;
        MEASURE_FINITE_IMP_SETS];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[measure_null] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= (v:real) /\ ~(&0 < v) ==> v = &0`) THEN
    REWRITE_TAC[MEASURE_VALUE_POS] THEN
    DISCH_THEN(MP_TAC o SPEC `b:real` o MATCH_MP REAL_ARCH) THEN
    DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
    SUBGOAL_THEN `&(SUC k) * measure_value m (N:A->bool) <= b` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      ASM_SMT_TAC[REAL_LE_LMUL; MEASURE_VALUE_MONO; MEASURE_FINITE_IMP_SETS];
      ALL_TAC] THEN
    ASM_SMT_TAC[MEASURE_VALUE_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN measure_carrier m /\ ~(x IN N)
        ==> ?l. ((\n. (f:num->A->real) n x) ---> l) sequentially`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `?k. ~((x:A) IN (L:num->A->bool) k)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~((x:A) IN N)` THEN EXPAND_TAC "N" THEN
      REWRITE_TAC[INTERS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CONVERGENT_REAL_BOUNDED_MONOTONE THEN
    ASM_SIMP_TAC[real_bounded; FORALL_IN_IMAGE; IN_UNIV] THEN
    EXISTS_TAC `&(SUC k):real` THEN X_GEN_TAC `n:num` THEN
    UNDISCH_TAC `~((x:A) IN (L:num->A->bool) k)` THEN EXPAND_TAC "L" THEN
    REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV; NOT_EXISTS_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\x. if x IN N then &0
        else @l. ((\n. (f:num->A->real) n x) ---> l) sequentially` THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\n x. if x IN N then &0 else (f:num->A->real) n x`;
    `\x. if x IN N then &0
         else @l. ((\n. (f:num->A->real) n x) ---> l) sequentially`;
    `b:real`] MEASURE_REAL_INTEGRAL_POS_MONOTONE) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!n. measure_real_integrable m
          (\x. if x IN N then &0 else (f:num->A->real) n x) /\
        measure_real_integral m (\x. if x IN N then &0 else f n x) =
        measure_real_integral m (f n)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_EQ_OFF_NULL];
    ALL_TAC] THEN
  ASM_SMT_TAC[REALLIM_CONST; measure_ae]);;

let MEASURE_MONOTONE_CONVERGENCE = prove
 (`!m (f:num->A->real) b.
        (!n. measure_real_integrable m (f n)) /\
        measure_ae m (\x. !n. &0 <= f n x /\ f n x <= f (SUC n) x) /\
        (!n. measure_real_integral m (f n) <= b)
        ==> ?g. measure_real_integrable m g /\
                measure_ae m (\x. ((\n. f n x) ---> g x) sequentially) /\
                ((\n. measure_real_integral m (f n)) --->
                 measure_real_integral m g) sequentially`,
  REPEAT GEN_TAC THEN REWRITE_TAC[measure_ae] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `z:A->bool` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`m:A measure_space`;
    `\n x. if x IN z then &0 else (f:num->A->real) n x`; `b:real`]
    MEASURE_MONOTONE_CONVERGENCE_POS) THEN
  REWRITE_TAC[measure_ae] THEN
  SUBGOAL_THEN
   `!n. measure_real_integrable m
          (\x. if x IN z then &0 else (f:num->A->real) n x) /\
        measure_real_integral m (\x. if x IN z then &0 else f n x) =
        measure_real_integral m (f n)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_EQ_OFF_NULL];
    ALL_TAC] THEN
  ASM_SMT_TAC[MEASURE_NULL_UNION]);;

(* The goal measure_ae m Q from the assumptions measure_ae m P1, ..,          *)
(* measure_ae m Pk: it becomes !x. x IN measure_carrier m /\ P1 x /\ .. /\   *)
(* Pk x ==> Q x. Conjuncts of assumptions count, and !n. measure_ae m (P n)  *)
(* counts with the predicate \x. !n. P n x.                                  *)

let MEASURE_AE_ASSUMS_TAC : tactic =
  fun (asl,w) ->
    let m = rand(rator w) in
    let split (_,th) =
      let vs = fst(strip_forall(concl th)) in
      map (GENL vs) (CONJUNCTS(SPECL vs th)) in
    let ae th =
      let th' = PURE_REWRITE_RULE[GSYM MEASURE_AE_COUNTABLE] th in
      let c = concl th' in
      if is_comb c && is_comb(rator c) && is_const(rator(rator c)) &&
         fst(dest_const(rator(rator c))) = "measure_ae" &&
         aconv (rand(rator c)) m
      then th' else failwith "MEASURE_AE_ASSUMS_TAC" in
    let th = REWRITE_RULE[GSYM MEASURE_AE_AND]
              (end_itlist CONJ (mapfilter ae (flat(map split asl)))) in
    (MATCH_MP_TAC MEASURE_AE_MONO THEN EXISTS_TAC (rand(concl th)) THEN
     CONJ_TAC THENL [ACCEPT_TAC th; REWRITE_TAC[]]) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Sections of sets of finite product measure: boxes, unions, differences,   *)
(* monotone limits, approximation by countable unions of boxes, null         *)
(* sections.                                                                 *)
(* ------------------------------------------------------------------------- *)

let PROD_MEASURE_CARRIER = prove
 (`!m1 m2. measure_carrier (prod_measure (m1:A measure_space) (m2:B
   measure_space)) =
           measure_carrier (m1:A measure_space) CROSS
           measure_carrier (m2:B measure_space)`,
  REWRITE_TAC[PROD_MEASURE_CARA]);;

let TP_AE_EQ = prove
 (`!m1 m2 (e:A#B->bool) g.
        e IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space)) /\
        measure_ae m1 (\x. {y | (x:A,y:B) IN (e)} IN measure_finite m2 /\
                           measure_value m2 {y | (x:A,y:B) IN (e)} = g x) /\
        measure_real_integrable m1 g /\
        measure_real_integral m1 g = measure_value (prod_measure (m1:A
          measure_space) (m2:B measure_space)) e
        ==> (e) IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (e)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `g:A->real`;
                 `\x. measure_value (m2:B measure_space) {y | (x:A,y:B) IN
                   (e)}`]
    MEASURE_REAL_INTEGRAL_AE_EQ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MEASURE_AE_ASSUMS_TAC THEN ASM_SIMP_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MEASURE_AE_ASSUMS_TAC THEN
    ASM_SIMP_TAC[]]);;

let TP_RECT = prove
 (`!m1 m2 (s:A->bool) (t:B->bool).
        s IN measure_finite m1 /\ t IN measure_finite m2 ==> (s CROSS t) IN
          measure_finite (prod_measure (m1:A measure_space) (m2:B
            measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (s CROSS t)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (s CROSS t)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (s CROSS t)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (s CROSS t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC TP_AE_EQ THEN
  EXISTS_TAC `\x:A. if x IN s then measure_value (m2:B measure_space) t
                    else &0` THEN
  ASM_SIMP_TAC[PROD_MEASURE_RECTANGLE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_CROSS] THEN ASM_CASES_TAC `(x:A) IN s` THEN
    ASM_REWRITE_TAC[EMPTY_GSPEC; MEASURE_FINITE_EMPTY; MEASURE_VALUE_EMPTY;
      SET_RULE `{y:B | y IN t} = t`];
    MP_TAC(ISPECL [`m1:A measure_space`; `(\i:num. s):num->A->bool`;
                   `(\i:num. measure_value (m2:B measure_space) t)`;
                   `{0}`] MEASURE_REAL_INTEGRAL_STEPS) THEN
    ASM_REWRITE_TAC[FINITE_SING; SUM_SING; MEASURE_VALUE_POS] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC]);;

let TP_UNION = prove
 (`!m1 m2 (e:A#B->bool) f.
        (e) IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (e)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (e) /\ (f) IN measure_finite (prod_measure (m1:A measure_space) (m2:B
            measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (f)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (f)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (f)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (f) /\ DISJOINT e f ==> (e UNION f) IN measure_finite (prod_measure
            (m1:A measure_space) (m2:B measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (e UNION f)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e UNION f)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e UNION f)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (e UNION f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC TP_AE_EQ THEN
  EXISTS_TAC `\x. measure_value (m2:B measure_space) {y | (x:A,y:B) IN (e)} +
                  measure_value m2 {y | (x:A,y:B) IN (f)}` THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_ADD; MEASURE_FINITE_UNION;
    MEASURE_VALUE_DISJOINT_UNION] THEN
  MEASURE_AE_ASSUMS_TAC THEN X_GEN_TAC `x:A` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `{y | (x:A,y:B) IN (e UNION f)} = {y | (x:A,y:B) IN (e)} UNION
    {y | (x:A,y:B) IN (f)}`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_FINITE_UNION] THEN
  MATCH_MP_TAC MEASURE_VALUE_DISJOINT_UNION THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `DISJOINT (e:A#B->bool) f` THEN SET_TAC[]);;

let TP_DIFF = prove
 (`!m1 m2 (e:A#B->bool) f.
        (e) IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (e)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (e) /\ (f) IN measure_finite (prod_measure (m1:A measure_space) (m2:B
            measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (f)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (f)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (f)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (f) /\ e SUBSET f ==> (f DIFF e) IN measure_finite (prod_measure
            (m1:A measure_space) (m2:B measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (f DIFF e)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (f DIFF e)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (f DIFF e)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (f DIFF e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC TP_AE_EQ THEN
  EXISTS_TAC `\x. measure_value (m2:B measure_space) {y | (x:A,y:B) IN (f)} -
                  measure_value m2 {y | (x:A,y:B) IN (e)}` THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_SUB; MEASURE_FINITE_DIFF;
    MEASURE_FINITE_IMP_SETS; MEASURE_VALUE_DIFF_SUBSET] THEN
  MEASURE_AE_ASSUMS_TAC THEN X_GEN_TAC `x:A` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `{y | (x:A,y:B) IN (f DIFF e)} = {y | (x:A,y:B) IN (f)} DIFF {y
    | (x:A,y:B) IN (e)}`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[MEASURE_FINITE_DIFF; MEASURE_FINITE_IMP_SETS;
    MEASURE_VALUE_DIFF_SUBSET]);;

let TP_INCREASING = prove
 (`!m1 m2 (e:num->A#B->bool) u.
        (!n. (e n) IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (e n)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e n)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e n)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (e n)) /\ (!n. e n SUBSET e(SUC n)) /\
        UNIONS {e n | n IN (:num)} = u /\ u IN measure_finite (prod_measure
          (m1:A measure_space) (m2:B measure_space))
        ==> (u) IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (u)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (u)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (u)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x n. x IN measure_carrier (m1:A measure_space) /\
          (!n. {y | (x:A,y:B) IN (e n)} IN measure_finite (m2:B measure_space))
          ==> measure_value m2 {y | (x:A,y:B) IN (e n)} <=
              measure_value m2 {y | (x:A,y:B) IN (e(SUC n))}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_VALUE_MONO; MEASURE_FINITE_IMP_SETS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m1:A measure_space`;
    `\n x. measure_value (m2:B measure_space) {y | (x:A,y:B) IN
      ((e:num->A#B->bool) n)}`;
    `measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
      (u:A#B->bool)`] MEASURE_MONOTONE_CONVERGENCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MEASURE_AE_ASSUMS_TAC THEN ASM_SIMP_TAC[MEASURE_VALUE_POS];
      ASM_SMT_TAC[MEASURE_VALUE_MONO; MEASURE_FINITE_IMP_SETS;
        MEASURE_SEQ_SUBSET_UNIONS]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `u:A#B->bool`;
                 `g:A->real`] TP_AE_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [MEASURE_AE_ASSUMS_TAC THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{y | (x:A,y:B) IN (u)} = UNIONS {{y | (x:A,y:B) IN ((e:num->A#B->bool)
       n)} | n IN (:num)}`
    SUBST1_TAC THENL
     [EXPAND_TAC "u" THEN
      REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m2:B measure_space`;
                   `\n. {y | (x:A,y:B) IN ((e:num->A#B->bool) n)}`]
      MEASURE_INCREASING_UNIONS) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[MEASURE_FINITE_IMP_SETS];
      ALL_TAC] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `UNIONS {{y | (x:A,y:B) IN ((e:num->A#B->bool) n)} | n IN (:num)} IN
      measure_finite (m2:B measure_space)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `(g:A->real) x` THEN GEN_TAC THEN
      MP_TAC(ISPECL
       [`\n. measure_value (m2:B measure_space)
               {y | (x:A,y:B) IN ((e:num->A#B->bool) n)}`;
        `(g:A->real) x`; `n:num`] REALLIM_INCREASING_LE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[REALLIM_UNIQUE; TRIVIAL_LIMIT_SEQUENTIALLY];
    ASM_SMT_TAC[MEASURE_INCREASING_UNIONS; MEASURE_FINITE_IMP_SETS;
      REALLIM_UNIQUE; TRIVIAL_LIMIT_SEQUENTIALLY]]);;

let TP_DECREASING = prove
 (`!m1 m2 (e:num->A#B->bool) u.
        (!n. (e n) IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (e n)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e n)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e n)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (e n)) /\ (!n. e(SUC n) SUBSET e n) /\
        INTERS {e n | n IN (:num)} = u
        ==> (u) IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (u)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (u)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (u)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. (e:num->A#B->bool) n SUBSET e 0` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `v = UNIONS {(e:num->A#B->bool) 0 DIFF e n | n IN (:num)}` THEN
  SUBGOAL_THEN `(v:A#B->bool) SUBSET e 0 /\ u = e 0 DIFF v`
  (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THENL
   [MAP_EVERY EXPAND_TAC ["u"; "v"] THEN SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC TP_DIFF THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TP_INCREASING THEN
  EXISTS_TAC `\n. (e:num->A#B->bool) 0 DIFF e n` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC TP_DIFF THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[];
    MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
    EXISTS_TAC `(e:num->A#B->bool) 0` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "v" THEN MATCH_MP_TAC MEASURE_SETS_UNIONS_SEQ THEN
    ASM_SIMP_TAC[MEASURE_SETS_DIFF; MEASURE_FINITE_IMP_SETS]]);;

let TP_FINITE_UNIONS = prove
 (`!m1 m2 N (a:num->A->bool) (b:num->B->bool).
        (!n. n < N ==> a n IN measure_finite m1 /\ b n IN measure_finite m2)
        ==> (UNIONS {a n CROSS b n | n < N}) IN measure_finite (prod_measure
          (m1:A measure_space) (m2:B measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (UNIONS {a n
          CROSS b n | n < N})} IN measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (UNIONS {a n CROSS b n | n < N})}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (UNIONS {a n CROSS b n | n < N})}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (UNIONS {a n CROSS b n | n < N})`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `UNIONS {(a:num->A->bool) n CROSS (b:num->B->bool) n | n < 0} = {}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; LT; NOT_IN_EMPTY];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `{}:A->bool`; `{}:B->bool`] TP_RECT) THEN
    SIMP_TAC[CROSS_EMPTY; MEASURE_FINITE_EMPTY];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "H") THEN
  ABBREV_TAC
   `v = UNIONS {(a:num->A->bool) n CROSS (b:num->B->bool) n | n < N}` THEN
  ABBREV_TAC `r = (a:num->A->bool) N CROSS (b:num->B->bool) N` THEN
  SUBGOAL_THEN
   `UNIONS {(a:num->A->bool) n CROSS (b:num->B->bool) n | n < SUC N} =
    v UNION (r DIFF (r INTER v))`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["v"; "r"] THEN
    REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; IN_UNION; IN_DIFF;
                IN_INTER; LT; RIGHT_OR_DISTRIB; EXISTS_OR_THM;
                UNWIND_THM2] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`a:num->A->bool`; `b:num->B->bool`]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LT]; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `(a:num->A->bool) N`; `(b:num->B->bool) N`] TP_RECT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LT]; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  MATCH_MP_TAC TP_UNION THEN
  ASM_REWRITE_TAC[SET_RULE `!v r:C->bool. DISJOINT v (r DIFF (r INTER v))`] THEN
  MATCH_MP_TAC TP_DIFF THEN ASM_REWRITE_TAC[INTER_SUBSET] THEN
  ABBREV_TAC `a' = \n. (a:num->A->bool) N INTER a n` THEN
  ABBREV_TAC `b' = \n. (b:num->B->bool) N INTER b n` THEN
  SUBGOAL_THEN
   `(r:A#B->bool) INTER v =
    UNIONS {(a':num->A->bool) n CROSS (b':num->B->bool) n | n < N}`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["v"; "r"; "a'"; "b'"] THEN
    REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; UNIONS_GSPEC; IN_ELIM_THM;
                IN_INTER; IN_CROSS] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[MEASURE_FINITE_INTER; MEASURE_FINITE_IMP_SETS]);;

let TP_RECT_SEQ = prove
 (`!m1 m2 (a:num->A->bool) (b:num->B->bool) u.
        (!n. a n IN measure_finite m1 /\ b n IN measure_finite m2) /\
        UNIONS {a n CROSS b n | n IN (:num)} = u /\
        u IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space))
        ==> (u) IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (u)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (u)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (u)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC TP_INCREASING THEN
  EXISTS_TAC
   `\N. UNIONS {(a:num->A->bool) n CROSS (b:num->B->bool) n | n < N}` THEN
  ASM_SIMP_TAC[TP_FINITE_UNIONS] THEN CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM] THEN
    MESON_TAC[ARITH_RULE `!n N. n < N ==> n < SUC N`];
    EXPAND_TAC "u" THEN
    REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
    MESON_TAC[ARITH_RULE `!n. n < SUC n`]]);;

let TP_RECT_COUNTABLE = prove
 (`!m1 m2 (c:(A#B->bool)->bool) u.
        COUNTABLE c /\
        (!r. r IN c ==> ?s t. s IN measure_finite m1 /\
                              t IN measure_finite m2 /\ r = s CROSS t) /\
        UNIONS c = u /\ u IN measure_finite (prod_measure (m1:A measure_space)
          (m2:B measure_space))
        ==> (u) IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (u)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (u)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (u)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `({}:A#B->bool) INSERT c` COUNTABLE_AS_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COUNTABLE_INSERT; NOT_INSERT_EMPTY]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `q:num->A#B->bool`) THEN
  SUBGOAL_THEN
   `!n. ?s t. s IN measure_finite (m1:A measure_space) /\
              t IN measure_finite (m2:B measure_space) /\
              (q:num->A#B->bool) n = s CROSS t`
  MP_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `(q:num->A#B->bool) n IN {} INSERT c` MP_TAC THENL
     [ASM_REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`{}:A->bool`; `{}:B->bool`] THEN
      ASM_REWRITE_TAC[CROSS_EMPTY; MEASURE_FINITE_EMPTY];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->A->bool`
    (X_CHOOSE_THEN `b:num->B->bool` ASSUME_TAC)) THEN
  MATCH_MP_TAC TP_RECT_SEQ THEN
  MAP_EVERY EXISTS_TAC [`a:num->A->bool`; `b:num->B->bool`] THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "u" THEN
  TRANS_TAC EQ_TRANS `UNIONS(({}:A#B->bool) INSERT c)` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[UNIONS_IMAGE; UNIONS_GSPEC];
    REWRITE_TAC[UNIONS_INSERT; UNION_EMPTY]]);;

(* ------------------------------------------------------------------------- *)
(* A set of finite product measure lies, up to a null set, in the            *)
(* intersection of a decreasing sequence of countable unions of rectangles   *)
(* of finite measure, and that intersection has the Tonelli property.        *)
(* ------------------------------------------------------------------------- *)

let TP_APPROX_RECT_SEQ = prove
 (`!m1 m2 (e:A#B->bool).
        e IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space))
        ==> ?d:num->(A#B->bool)->bool.
              (!k. COUNTABLE (d k) /\
                   (!r. r IN d k ==> ?s t. s IN measure_finite m1 /\
                                           t IN measure_finite m2 /\
                                           r = s CROSS t)) /\
              (!k. UNIONS (d (SUC k)) SUBSET UNIONS (d k)) /\
              e SUBSET INTERS {UNIONS (d k) | k IN (:num)} /\
              measure_null (prod_measure m1 m2)
                (INTERS {UNIONS (d k) | k IN (:num)} DIFF e) /\
              INTERS {UNIONS (d k) | k IN (:num)} IN
              measure_finite (prod_measure m1 m2) /\
              measure_ae m1
               (\x. {y | (x,y) IN INTERS {UNIONS (d k) | k IN (:num)}} IN
                    measure_finite m2) /\
              measure_real_integrable m1
               (\x. measure_value m2
                     {y | (x,y) IN INTERS {UNIONS (d k) | k IN (:num)}}) /\
              measure_real_integral m1
               (\x. measure_value m2
                     {y | (x,y) IN INTERS {UNIONS (d k) | k IN (:num)}}) =
              measure_value (prod_measure m1 m2)
               (INTERS {UNIONS (d k) | k IN (:num)})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k. ?c. COUNTABLE c /\ (!r. r IN c ==> ?s t. s IN measure_finite (m1:A
    measure_space) /\ t IN measure_finite (m2:B measure_space) /\ r = s CROSS t)
    /\ e SUBSET UNIONS c /\ UNIONS c IN measure_finite (prod_measure m1 m2) /\
    measure_value (prod_measure m1 m2) (UNIONS c) <= measure_value (prod_measure
    m1 m2) e + inv(&(SUC k))`
  MP_TAC THENL
   [X_GEN_TAC `k:num` THEN
    MP_TAC(ISPECL [`covering_sums {z | ?s t. s IN measure_finite (m1:A
      measure_space) /\ t IN measure_finite (m2:B measure_space) /\ z = (s
        CROSS t,measure_value m1 s * measure_value m2 t)} (e)`;
                   `measure_value (prod_measure (m1:A measure_space) (m2:B
                     measure_space)) e + inv(&(SUC k))`] INF_APPROACH) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[PROD_MEASURE_VALUE; PROD_MEASURE_FINITE; COVERING_SUMS_POS;
        PROD_COSTS_POS; REAL_LT_INV_EQ];
      ALL_TAC] THEN
    REWRITE_TAC[PROD_COVERING_SUMS; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `a:num->A->bool` (X_CHOOSE_THEN `b:num->B->bool`
        STRIP_ASSUME_TAC)) ASSUME_TAC)) THEN
    EXISTS_TAC `{(a:num->A->bool) n CROSS (b:num->B->bool) n | n IN (:num)}`
      THEN
    MP_TAC(ISPECL [`(prod_measure (m1:A measure_space) (m2:B measure_space))`;
                   `\n. (a:num->A->bool) n CROSS (b:num->B->bool) n`;
                   `r:real`] MEASURE_VALUE_COUNTABLE_SUBADDITIVE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[PROD_MEASURE_RECTANGLE]; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[]) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[SIMPLE_IMAGE; COUNTABLE_IMAGE; NUM_COUNTABLE];
      REWRITE_TAC[FORALL_IN_GSPEC; IN_UNIV] THEN ASM_MESON_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->(A#B->bool)->bool` ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!k. ?d. COUNTABLE d /\
            (!r. r IN d ==> ?s t. s IN measure_finite (m1:A measure_space) /\
                                  t IN measure_finite (m2:B measure_space) /\
                                  r = s CROSS t) /\
            INTERS {UNIONS((c:num->(A#B->bool)->bool) j) | j <= k} =
            UNIONS d`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [EXISTS_TAC `(c:num->(A#B->bool)->bool) 0` THEN ASM_REWRITE_TAC[LE;
        INTERS_GSPEC; EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `d:(A#B->bool)->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `{(r:A#B->bool) INTER s |
                 r IN d /\ s IN (c:num->(A#B->bool)->bool)(SUC k)}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COUNTABLE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[INTER_CROSS; MEASURE_FINITE_INTER;
        MEASURE_FINITE_IMP_SETS];
      SUBGOAL_THEN
       `INTERS {UNIONS((c:num->(A#B->bool)->bool) j) | j <= SUC k} =
        INTERS {UNIONS(c j) | j <= k} INTER UNIONS(c(SUC k))`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; INTERS_GSPEC; IN_ELIM_THM; IN_INTER; LE] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM SUBST1_TAC THEN
      REWRITE_TAC[EXTENSION; UNIONS_GSPEC] THEN
      REWRITE_TAC[IN_UNIONS; IN_ELIM_THM; IN_INTER] THEN MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num->(A#B->bool)->bool` ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!k. UNIONS((d:num->(A#B->bool)->bool) k) SUBSET UNIONS(c k) /\
        UNIONS(d(SUC k)) SUBSET UNIONS(d k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_ASSUM(fun th -> MAP_EVERY (fun k ->
      SUBST1_TAC(SYM(CONJUNCT2(CONJUNCT2(SPEC k th))))) [`SUC k`; `k:num`]) THEN
    REWRITE_TAC[SUBSET; INTERS_GSPEC; IN_ELIM_THM] THEN
    MESON_TAC[LE_REFL; LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. UNIONS((d:num->(A#B->bool)->bool) k) IN measure_finite (prod_measure
     (m1:A measure_space) (m2:B measure_space))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
    EXISTS_TAC `UNIONS((c:num->(A#B->bool)->bool) k)` THEN
    ASM_SMT_TAC[MEASURE_SETS_UNIONS; PROD_RECTANGLE_SETS];
    ALL_TAC] THEN
  ABBREV_TAC
   `f = INTERS {UNIONS((d:num->(A#B->bool)->bool) k) | k IN (:num)}` THEN
  MP_TAC(ISPECL
   [`m1:A measure_space`; `m2:B measure_space`;
    `\k. UNIONS((d:num->(A#B->bool)->bool) k)`; `f:A#B->bool`]
   TP_DECREASING) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[TP_RECT_COUNTABLE];
    STRIP_TAC] THEN
  SUBGOAL_THEN `(e:A#B->bool) SUBSET f` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET_INTERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
    (f:A#B->bool) <= measure_value (prod_measure m1 m2) e + inv(&(SUC k))`
  ASSUME_TAC THENL
   [GEN_TAC THEN TRANS_TAC REAL_LE_TRANS `measure_value (prod_measure (m1:A
      measure_space) (m2:B measure_space)) (UNIONS((c:num->(A#B->bool)->bool)
      k))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_VALUE_MONO THEN
    ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN
    TRANS_TAC SUBSET_TRANS `UNIONS((d:num->(A#B->bool)->bool) k)` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "f" THEN
    REWRITE_TAC[SUBSET; INTERS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `d:num->(A#B->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[measure_null; MEASURE_FINITE_DIFF; MEASURE_FINITE_IMP_SETS;
    MEASURE_VALUE_DIFF_SUBSET; MEASURE_VALUE_MONO; REAL_ARCH_INV_SUC_EXISTS;
    REAL_SUB_LT]);;

let TP_APPROX = prove
 (`!m1 m2 (e:A#B->bool).
        e IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space))
        ==> ?f. (f) IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (f)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (f)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (f)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (f) /\ e SUBSET f /\ measure_null (prod_measure (m1:A measure_space)
            (m2:B measure_space)) (f DIFF e)`,
  ASM_SMT_TAC[TP_APPROX_RECT_SEQ]);;

let PROD_NULL_SECTIONS = prove
 (`!m1 m2 (e:A#B->bool).
        measure_null (prod_measure (m1:A measure_space) (m2:B measure_space)) e
        ==> measure_ae m1 (\x. measure_null m2 {y | (x:A,y:B) IN (e)})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TP_APPROX) THEN
  ASM_SIMP_TAC[MEASURE_NULL_IMP_FINITE] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A#B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `measure_value (prod_measure (m1:A measure_space) (m2:B
    measure_space)) (f:A#B->bool) = &0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(prod_measure (m1:A measure_space) (m2:B measure_space))`;
     `f:A#B->bool`; `e:A#B->bool`]
      MEASURE_VALUE_SPLIT) THEN
    ASM_SIMP_TAC[MEASURE_NULL_IMP_SETS] THEN
    SUBGOAL_THEN `(f:A#B->bool) INTER e = e` SUBST1_TAC THENL
     [MP_TAC(ASSUME `(e:A#B->bool) SUBSET f`) THEN SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[measure_null];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m1:A measure_space`;
                 `\x. measure_value (m2:B measure_space) {y | (x:A,y:B) IN
                   (f)}`]
    MEASURE_REAL_INTEGRAL_POS_EQ_0) THEN
  ASM_REWRITE_TAC[MEASURE_VALUE_POS] THEN DISCH_TAC THEN
  MEASURE_AE_ASSUMS_TAC THEN
  ASM_SMT_TAC[MEASURE_NULL_SUBSET; measure_null]);;

let TONELLI_SETS = prove
 (`!m1 m2 (e:A#B->bool). e IN measure_finite (prod_measure (m1:A measure_space)
   (m2:B measure_space)) ==> (e) IN measure_finite (prod_measure (m1:A
     measure_space) (m2:B measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (e)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TP_APPROX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A#B->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PROD_NULL_SECTIONS) THEN DISCH_TAC THEN
  MATCH_MP_TAC TP_AE_EQ THEN
  EXISTS_TAC `\x. measure_value (m2:B measure_space) {y | (x:A,y:B) IN (f)}`
    THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MEASURE_AE_ASSUMS_TAC THEN X_GEN_TAC `x:A` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`m2:B measure_space`; `{y | (x:A,y:B) IN (f)}`; `{y |
      (x:A,y:B) IN (e)}`;
                   `{y | (x:A,y:B) IN (f DIFF e)}`] MEASURE_NULL_DIFF_EQ) THEN
    ASM_SMT_TAC[MEASURE_FINITE_IMP_SETS; MEASURE_SETS_SUBSET_CARRIER];
    MP_TAC(ISPECL [`(prod_measure (m1:A measure_space) (m2:B measure_space))`;
      `f:A#B->bool`; `e:A#B->bool`]
      MEASURE_VALUE_SPLIT) THEN
    ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN
    SUBGOAL_THEN `(f:A#B->bool) INTER e = e` SUBST1_TAC THENL
     [MP_TAC(ASSUME `(e:A#B->bool) SUBSET f`) THEN SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[measure_null]]);;

(* ------------------------------------------------------------------------- *)
(* Fubini's theorem for real functions integrable on the product.            *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRAL_POS_LE = prove
 (`!m (f:A->real).
        measure_real_integrable m f /\
        (!x. x IN measure_carrier m ==> &0 <= f x)
        ==> &0 <= measure_real_integral m f`,
  ASM_SMT_TAC[MEASURE_REAL_INTEGRABLE_POS_MONO; MEASURE_REAL_INTEGRAL_ZERO;
    MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE]);;

let MEASURE_REAL_INTEGRAL_SUM = prove
 (`!m (f:I->A->real) s.
        FINITE s /\ (!i. i IN s ==> measure_real_integrable m (f i))
        ==> measure_real_integrable m (\x. sum s (\i. f i x)) /\
            measure_real_integral m (\x. sum s (\i. f i x)) =
            sum s (\i. measure_real_integral m (f i))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[SUM_CLAUSES; MEASURE_REAL_INTEGRAL_ZERO; FORALL_IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`a:I`; `t:I->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[SUM_CLAUSES] THEN
  ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_ADD]);;

let MEASURE_AE_FINITE_FORALL = prove
 (`!m (P:I->A->bool) s.
        FINITE s /\ (!i. i IN s ==> measure_ae m (P i))
        ==> measure_ae m (\x. !i. i IN s ==> P i x)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT] THEN
  ASM_SMT_TAC[MEASURE_AE_TRIVIAL; MEASURE_AE_AND]);;

let PROD_FUBINI_STEPS = prove
 (`!m1 m2 (e:I->A#B->bool) c s.
        FINITE s /\
        (!i. i IN s ==> e i IN measure_finite (prod_measure (m1:A
          measure_space) (m2:B measure_space)) /\ &0 <= c i)
        ==> measure_ae m1
              (\x. measure_real_integrable m2
                     (\y. sum s (\i. if (x,y) IN e i then c i else &0))) /\
            measure_real_integrable m1
              (\x. measure_real_integral m2
                     (\y. sum s (\i. if (x,y) IN e i then c i else &0))) /\
            measure_real_integral m1
              (\x. measure_real_integral m2
                     (\y. sum s (\i. if (x,y) IN e i then c i else &0))) =
            sum s (\i. c i * measure_value (prod_measure (m1:A measure_space)
              (m2:B measure_space)) (e i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_ae (m1:A measure_space)
     (\x. !i. i IN s ==> {y | (x:A,y:B) IN ((e:I->A#B->bool) i)} IN
                         measure_finite (m2:B measure_space))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_AE_FINITE_FORALL THEN ASM_SIMP_TAC[TONELLI_SETS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_ae (m1:A measure_space)
     (\x. measure_real_integrable (m2:B measure_space)
           (\y. sum s (\i. if (x,y) IN (e:I->A#B->bool) i then c i else &0)) /\
          measure_real_integral m2
           (\y. sum s (\i. if (x,y) IN e i then c i else &0)) =
          sum s (\i. c i * measure_value m2 {y | (x:A,y:B) IN (e i)}))`
  ASSUME_TAC THENL
   [MEASURE_AE_ASSUMS_TAC THEN X_GEN_TAC `x:A` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`m2:B measure_space`; `\i. {y | (x:A,y:B) IN
      ((e:I->A#B->bool) i)}`;
                   `c:I->real`; `s:I->bool`] MEASURE_REAL_INTEGRAL_STEPS) THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m1:A measure_space`;
    `\i x. (c:I->real) i *
           measure_value (m2:B measure_space) {y | (x:A,y:B) IN
             ((e:I->A#B->bool) i)}`;
    `s:I->bool`] MEASURE_REAL_INTEGRAL_SUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_LMUL; TONELLI_SETS];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`m1:A measure_space`;
    `\x. sum s (\i. (c:I->real) i *
                    measure_value (m2:B measure_space)
                      {y | (x:A,y:B) IN ((e:I->A#B->bool) i)})`;
    `\x. measure_real_integral (m2:B measure_space)
           (\y. sum s (\i. if (x,y) IN (e:I->A#B->bool) i then (c:I->real) i
                           else &0))`]
    MEASURE_REAL_INTEGRAL_AE_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MEASURE_AE_ASSUMS_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL;
    TONELLI_SETS] THEN
  MEASURE_AE_ASSUMS_TAC THEN ASM_SIMP_TAC[]);;

let PROD_FUBINI_MONOTONE = prove
 (`!m1 m2 (s:num->A#B->real) f l.
        (!n z. z IN measure_carrier (prod_measure (m1:A measure_space) (m2:B
          measure_space))
               ==> &0 <= s n z /\ s n z <= s (SUC n) z) /\
        (!z. z IN measure_carrier (prod_measure (m1:A measure_space) (m2:B
          measure_space))
             ==> ((\n. s n z) ---> f z) sequentially) /\
        (!n. measure_ae m1 (\x. measure_real_integrable m2 (\y. s n (x,y)))) /\
        (!n. measure_real_integrable m1
               (\x. measure_real_integral m2 (\y. s n (x,y)))) /\
        ((\n. measure_real_integral m1
                (\x. measure_real_integral m2 (\y. s n (x,y)))) ---> l)
        sequentially
        ==> measure_ae m1 (\x. measure_real_integrable m2 (\y. f(x,y))) /\
            measure_real_integrable m1
              (\x. measure_real_integral m2 (\y. f(x,y))) /\
            measure_real_integral m1
              (\x. measure_real_integral m2 (\y. f(x,y))) = l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN measure_carrier (m1:A measure_space) /\
        (!n. measure_real_integrable (m2:B measure_space)
               (\y. (s:num->A#B->real) n (x,y)))
        ==> !n. &0 <= measure_real_integral m2 (\y. s n (x,y)) /\
                measure_real_integral m2 (\y. s n (x,y)) <=
                measure_real_integral m2 (\y. s (SUC n) (x,y))`
  (LABEL_TAC "M") THENL
   [ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS_LE; PROD_MEASURE_CARRIER; IN_CROSS;
      MEASURE_REAL_INTEGRABLE_POS_MONO; MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?b. !n. measure_real_integral (m1:A measure_space)
              (\x. measure_real_integral (m2:B measure_space)
                     (\y. (s:num->A#B->real) n (x,y))) <= b`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP REAL_CONVERGENT_IMP_BOUNDED) THEN
    REWRITE_TAC[real_bounded; FORALL_IN_IMAGE; IN_UNIV] THEN
    MESON_TAC[REAL_ARITH `!x b. abs(x:real) <= b ==> x <= b`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m1:A measure_space`;
                 `\n x. measure_real_integral (m2:B measure_space)
                          (\y. (s:num->A#B->real) n (x,y))`;
                 `b:real`] MEASURE_MONOTONE_CONVERGENCE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MEASURE_AE_ASSUMS_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->real` (STRIP_ASSUME_TAC o BETA_RULE)) THEN
  SUBGOAL_THEN `measure_real_integral m1 (g:A->real) = l` ASSUME_TAC THENL
   [ASM_SMT_TAC[REALLIM_UNIQUE; TRIVIAL_LIMIT_SEQUENTIALLY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_ae (m1:A measure_space)
     (\x. measure_real_integrable (m2:B measure_space)
           (\y. (f:A#B->real)(x,y)) /\
          measure_real_integral m2 (\y. f(x,y)) = (g:A->real) x)`
  ASSUME_TAC THENL
   [MEASURE_AE_ASSUMS_TAC THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    USE_THEN "M" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`m2:B measure_space`; `\n y. (s:num->A#B->real) n (x,y)`;
                   `\y. (f:A#B->real)(x,y)`; `(g:A->real) x`]
      MEASURE_REAL_INTEGRAL_POS_MONOTONE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[PROD_MEASURE_CARRIER; IN_CROSS] THEN
     ASM_SMT_TAC[REALLIM_INCREASING_LE];
      ASM_SMT_TAC[REALLIM_UNIQUE; TRIVIAL_LIMIT_SEQUENTIALLY]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MEASURE_AE_ASSUMS_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `g:A->real`;
                 `\x. measure_real_integral (m2:B measure_space)
                        (\y. (f:A#B->real)(x,y))`]
    MEASURE_REAL_INTEGRAL_AE_EQ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MEASURE_AE_ASSUMS_TAC THEN ASM_SIMP_TAC[];
    SIMP_TAC[]]);;

let PROD_FUBINI_POS = prove
 (`!m1 m2 (f:A#B->real).
        measure_real_integrable (prod_measure (m1:A measure_space) (m2:B
          measure_space)) f /\
        (!z. z IN measure_carrier (prod_measure (m1:A measure_space) (m2:B
          measure_space)) ==> &0 <= f z)
        ==> measure_ae m1 (\x. measure_real_integrable m2 (\y. f(x,y))) /\
            measure_real_integrable m1
              (\x. measure_real_integral m2 (\y. f(x,y))) /\
            measure_real_integral m1
              (\x. measure_real_integral m2 (\y. f(x,y))) =
            measure_real_integral (prod_measure (m1:A measure_space) (m2:B
              measure_space)) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(GEN `n:num` (ISPECL
   [`m1:A measure_space`; `m2:B measure_space`;
    `\k. {w | w IN measure_carrier (prod_measure (m1:A measure_space)
                                                 (m2:B measure_space)) /\
               &k * inv(&2 pow n) <= (f:A#B->real) w}`;
    `\k:num. inv(&2 pow n)`; `1..n * 2 EXP n`] PROD_FUBINI_STEPS)) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; REAL_LE_INV_EQ; REAL_POW_LE;
               REAL_POS; MEASURE_REAL_DYADIC_STEPS] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC PROD_FUBINI_MONOTONE THEN
  EXISTS_TAC
   `\n z. sum(1..n * 2 EXP n)
           (\k. if z IN {w | w IN measure_carrier (prod_measure (m1:A
             measure_space) (m2:B measure_space)) /\
                             &k * inv(&2 pow n) <= (f:A#B->real) w}
                then inv(&2 pow n) else &0)` THEN
  ASM_SIMP_TAC[MEASURE_REAL_DYADIC_STEPS]);;

(* Measurability and integrals on prod_measure m2 m1 from those on           *)
(* prod_measure m1 m2, by PROD_MEASURE_SWAP.                                 *)

let PROD_MEASURE_SWAP_REAL_INTEGRAL = prove
 (`!(m1:A measure_space) (m2:B measure_space) (f:A#B->real).
        (measure_measurable (prod_measure m2 m1)
           (lift o (\z. f(SND z,FST z))) <=>
         measure_measurable (prod_measure m1 m2) (lift o f)) /\
        (measure_real_integrable (prod_measure m2 m1) (\z. f(SND z,FST z)) <=>
         measure_real_integrable (prod_measure m1 m2) f) /\
        measure_real_integral (prod_measure m2 m1) (\z. f(SND z,FST z)) =
        measure_real_integral (prod_measure m1 m2) f`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!x. x IN measure_carrier (prod_measure (m1:A measure_space)
                                           (m2:B measure_space))
        ==> (\z. SND z,FST z) x IN
            measure_carrier m2 CROSS measure_carrier m1`
  (fun th -> REWRITE_TAC(map
    (fun l -> REWRITE_RULE[PROD_MEASURE_SWAP] (MATCH_MP l th))
    [MEASURE_MEASURABLE_PUSHFORWARD; MEASURE_REAL_INTEGRAL_PUSHFORWARD]))
  THENL
   [SIMP_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS];
    REWRITE_TAC[o_DEF; ETA_AX]]);;

let PROD_FUBINI_POS_SWAP = prove
 (`!m1 m2 (f:A#B->real).
        measure_real_integrable (prod_measure m1 m2) f /\
        (!z. z IN measure_carrier (prod_measure m1 m2) ==> &0 <= f z)
        ==> measure_ae m2 (\y. measure_real_integrable m1 (\x. f(x,y))) /\
            measure_real_integrable m2
              (\y. measure_real_integral m1 (\x. f(x,y))) /\
            measure_real_integral m2
              (\y. measure_real_integral m1 (\x. f(x,y))) =
            measure_real_integral (prod_measure m1 m2) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m2:B measure_space`; `m1:A measure_space`;
                 `\z:B#A. (f:A#B->real)(SND z,FST z)`] PROD_FUBINI_POS) THEN
  ASM_REWRITE_TAC[PROD_MEASURE_SWAP_REAL_INTEGRAL] THEN
  ASM_SMT_TAC[PROD_MEASURE_CARRIER; IN_CROSS]);;

let PROD_FUBINI = prove
 (`!m1 m2 (f:A#B->real).
        measure_real_integrable (prod_measure (m1:A measure_space) (m2:B
          measure_space)) f
        ==> measure_ae m1 (\x. measure_real_integrable m2 (\y. f(x,y))) /\
            measure_real_integrable m1
              (\x. measure_real_integral m2 (\y. f(x,y))) /\
            measure_real_integral m1
              (\x. measure_real_integral m2 (\y. f(x,y))) =
            measure_real_integral (prod_measure (m1:A measure_space) (m2:B
              measure_space)) f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MEASURE_REAL_INTEGRAL_POSNEG) THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `\z. max ((f:A#B->real) z) (&0)`] PROD_FUBINI_POS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `\z. max (--((f:A#B->real) z)) (&0)`] PROD_FUBINI_POS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_ae (m1:A measure_space)
     (\x. measure_real_integrable (m2:B measure_space)
           (\y. (f:A#B->real)(x,y)) /\
          measure_real_integral m2 (\y. f(x,y)) =
          measure_real_integral m2 (\y. max (f(x,y)) (&0)) -
          measure_real_integral m2 (\y. max (--(f(x,y))) (&0)))`
  ASSUME_TAC THENL
   [MEASURE_AE_ASSUMS_TAC THEN X_GEN_TAC `x:A` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`m2:B measure_space`;
                   `\y. max ((f:A#B->real)(x,y)) (&0)`;
                   `\y. max (--((f:A#B->real)(x,y))) (&0)`]
      MEASURE_REAL_INTEGRAL_SUB) THEN
    ASM_REWRITE_TAC[REAL_ARITH `max (x:real) (&0) - max (--x) (&0) = x`];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MEASURE_AE_ASSUMS_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m1:A measure_space`;
    `\x. measure_real_integral (m2:B measure_space)
           (\y. max ((f:A#B->real)(x,y)) (&0)) -
         measure_real_integral m2 (\y. max (--(f(x,y))) (&0))`;
    `\x. measure_real_integral (m2:B measure_space)
           (\y. (f:A#B->real)(x,y))`]
    MEASURE_REAL_INTEGRAL_AE_EQ) THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_SUB] THEN ANTS_TAC THENL
   [MEASURE_AE_ASSUMS_TAC THEN ASM_SIMP_TAC[];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Sigma-finite factors: measurable boxes, the Tonelli converse and the      *)
(* vector-valued Fubini theorem.                                             *)
(* ------------------------------------------------------------------------- *)

let PROD_RECTANGLE_SETS_SIGMA = prove
 (`!m1 m2 (s:A->bool) (t:B->bool).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        s IN measure_sets m1 /\ t IN measure_sets m2
        ==> s CROSS t IN measure_sets (prod_measure (m1:A measure_space) (m2:B
          measure_space))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sigma_finite_measure] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `c1:(A->bool)->bool` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c2:(B->bool)->bool` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(s:A->bool) CROSS (t:B->bool) =
    UNIONS {(s INTER u) CROSS (t INTER v) | u IN c1 /\ v IN c2}`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(s:A->bool) SUBSET UNIONS c1 /\ (t:B->bool) SUBSET UNIONS c2`
    MP_TAC THENL [ASM_SIMP_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_UNIONS] THEN STRIP_TAC THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS] THEN
      MAP_EVERY X_GEN_TAC [`x:A`; `y:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `?u:A->bool. u IN c1 /\ x IN u` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `?v:B->bool. v IN c2 /\ y IN v` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`u:A->bool`; `v:B->bool`] THEN
      ASM_REWRITE_TAC[IN_CROSS; IN_INTER];
      ASM_SMT_TAC[UNIONS_SUBSET; CROSS_MONO]];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_SETS_UNIONS THEN CONJ_TAC THENL
   [MATCH_MP_TAC COUNTABLE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[PROD_RECTANGLE_SETS;
      MEASURE_FINITE_INTER]]);;

let MEASURE_MEASURABLE_EQ_ON = prove
 (`!m (f:A->real^N) g.
        measure_measurable m f /\
        (!x. x IN measure_carrier m ==> f x = g x)
        ==> measure_measurable m g`,
  REWRITE_TAC[measure_measurable] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN measure_carrier m /\ (g:A->real^N) x IN u} =
    {x | x IN measure_carrier m /\ f x IN u}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SIMP_TAC[]]);;

(* A pointwise limit of a sequence of measurable functions is measurable.    *)

let MEASURE_MEASURABLE_SEQUENTIAL_LIMIT = prove
 (`!(m:A measure_space) (f:num->A->real^N) (g:A->real^N).
     (!n. measure_measurable m (f n)) /\
     (!x. x IN measure_carrier m ==> ((\n. f n x) --> g x) sequentially)
     ==> measure_measurable m g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{x:A | x IN measure_carrier m /\ t < (g x:real^N)$i} =
    UNIONS {UNIONS {INTERS {{x | x IN measure_carrier m /\
                  t + inv(&(SUC k)) < (f:num->A->real^N) (N + n) x$i}
                  | n IN (:num)} | N IN (:num)} | k IN (:num)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; UNIONS_GSPEC; INTERS_GSPEC; IN_UNIV;
                IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `&0 < ((g:A->real^N) x$i - t) / &2` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; ONCE_REWRITE_TAC[REAL_ARCH_INV]] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `k - 1` THEN
      SUBGOAL_THEN `SUC(k - 1) = k` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
      ASM_REWRITE_TAC[LIM_SEQUENTIALLY] THEN
      DISCH_THEN(MP_TAC o SPEC `((g:A->real^N) x$i - t) / &2`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
      ASM_SMT_TAC[dist; COMPONENT_LE_NORM; VECTOR_SUB_COMPONENT];
      DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_TAC `N:num`)) THEN
      FIRST_ASSUM(MP_TAC o SPEC `0`) THEN
      REWRITE_TAC[ADD_CLAUSES] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
      ASM_REWRITE_TAC[LIM_SEQUENTIALLY] THEN
      DISCH_THEN(MP_TAC o SPEC `inv(&(SUC k))`) THEN
      REWRITE_TAC[REAL_LT_INV_EQ; REAL_OF_NUM_LT; LT_0] THEN
      DISCH_THEN(X_CHOOSE_THEN `M:num` (MP_TAC o SPEC `N + M:num`)) THEN
      ASM_SMT_TAC[dist; COMPONENT_LE_NORM; VECTOR_SUB_COMPONENT]];
    MATCH_MP_TAC MEASURE_SETS_UNIONS_SEQ THEN X_GEN_TAC `k:num` THEN
    MATCH_MP_TAC MEASURE_SETS_UNIONS_SEQ THEN X_GEN_TAC `N:num` THEN
    MATCH_MP_TAC MEASURE_SETS_INTERS_SEQ THEN
    ASM_SMT_TAC[MEASURE_MEASURABLE_COMPONENTWISE]]);;

let MEASURE_REAL_INTEGRAL_LE_AE = prove
 (`!m (f:A->real) g.
        measure_real_integrable m f /\ measure_real_integrable m g /\
        measure_ae m (\x. f x <= g x)
        ==> measure_real_integral m f <= measure_real_integral m g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[measure_ae] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `z:A->bool` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x. (g:A->real) x - f x`;
                 `\x. if x IN z then &0 else (g:A->real) x - f x`;
                 `z:A->bool`] MEASURE_REAL_INTEGRAL_EQ_OFF_NULL) THEN
  ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_POS_LE; MEASURE_REAL_INTEGRAL_SUB]);;

(* A measurable function >= 0 on a product of sigma-finite spaces is the     *)
(* pointwise limit of an increasing sequence of integrable functions (its    *)
(* truncations by n on increasing rectangles of finite measure).             *)

let PROD_SECTION_INTEGRAL_MEASURABLE_PROD_TRUNCATION = prove
 (`!(m1:A measure_space) (m2:B measure_space) (f:A#B->real).
      sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
      measure_measurable (prod_measure m1 m2) (lift o f) /\
      (!z. z IN measure_carrier (prod_measure m1 m2) ==> &0 <= f z)
      ==> ?h:num->A#B->real.
            (!n z. z IN measure_carrier (prod_measure m1 m2)
                   ==> &0 <= h n z /\ h n z <= h (SUC n) z /\
                       h n z <= f z) /\
            (!z. z IN measure_carrier (prod_measure m1 m2)
                 ==> ((\n. h n z) ---> f z) sequentially) /\
            (!n. measure_real_integrable (prod_measure m1 m2) (h n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SIGMA_FINITE_MEASURE_INCREASING] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `a:num->A->bool` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:num->B->bool` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!m n. m <= n ==> (a:num->A->bool) m SUBSET a n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m n. m <= n ==> (b:num->B->bool) m SUBSET b n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `h = \n z. if z IN (a:num->A->bool) n CROSS (b:num->B->bool) n
              then min ((f:A#B->real) z) (&n) else &0` THEN
  SUBGOAL_THEN
   `!n z. z IN measure_carrier (prod_measure (m1:A measure_space) (m2:B
     measure_space))
          ==> &0 <= (h:num->A#B->real) n z /\ h n z <= h (SUC n) z /\
              h n z <= f z`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= (f:A#B->real) z` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(z:A#B) IN (a:num->A->bool) n CROSS (b:num->B->bool) n
      ==> z IN a (SUC n) CROSS b (SUC n)`
    MP_TAC THENL
     [MATCH_MP_TAC(SET_RULE `!s t (x:A#B). s SUBSET t ==> x IN s ==> x IN t`)
       THEN
      MATCH_MP_TAC CROSS_MONO THEN ASM_SIMP_TAC[ARITH_RULE `n <= SUC n`];
      ALL_TAC] THEN
    MP_TAC(SPEC `n:num` REAL_POS) THEN EXPAND_TAC "h" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
    ASM_CASES_TAC `(z:A#B) IN (a:num->A->bool) n CROSS
      (b:num->B->bool) n` THEN
    ASM_CASES_TAC
     `(z:A#B) IN (a:num->A->bool) (SUC n) CROSS (b:num->B->bool) (SUC n)` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN measure_carrier (prod_measure (m1:A measure_space) (m2:B
     measure_space))
        ==> ((\n. (h:num->A#B->real) n z) ---> f z) sequentially`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; PROD_MEASURE_CARRIER; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `?i. (x:A) IN (a:num->A->bool) i` (X_CHOOSE_TAC `i:num`)
    THENL
     [SUBGOAL_THEN `(x:A) IN UNIONS {(a:num->A->bool) n | n IN (:num)}`
      MP_TAC THENL
       [ASM_REWRITE_TAC[]; REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV]];
      ALL_TAC] THEN
    SUBGOAL_THEN `?j. (y:B) IN (b:num->B->bool) j` (X_CHOOSE_TAC `j:num`)
    THENL
     [SUBGOAL_THEN `(y:B) IN UNIONS {(b:num->B->bool) n | n IN (:num)}`
      MP_TAC THENL
       [ASM_REWRITE_TAC[]; REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV]];
      ALL_TAC] THEN
    X_CHOOSE_TAC `k:num` (SPEC `(f:A#B->real)(x,y)` REAL_ARCH_SIMPLE) THEN
    MATCH_MP_TAC REALLIM_EVENTUALLY THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
    EXISTS_TAC `MAX (MAX i j) k` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    EXPAND_TAC "h" THEN REWRITE_TAC[IN_CROSS] THEN
    SUBGOAL_THEN `(x:A) IN (a:num->A->bool) n /\ (y:B) IN (b:num->B->bool) n`
    (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THENL
       [SUBGOAL_THEN `(a:num->A->bool) i SUBSET a n` MP_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN
          UNDISCH_TAC `MAX (MAX i j) k <= n` THEN ARITH_TAC;
          ASM SET_TAC[]];
        SUBGOAL_THEN `(b:num->B->bool) j SUBSET b n` MP_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN
          UNDISCH_TAC `MAX (MAX i j) k <= n` THEN ARITH_TAC;
          ASM SET_TAC[]]];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
      `!a b c. (a:real) <= b /\ b <= c ==> min a c = a`) THEN
    EXISTS_TAC `&k:real` THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
    UNDISCH_TAC `MAX (MAX i j) k <= n` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. measure_real_integrable (prod_measure (m1:A measure_space)
    (m2:B measure_space)) ((h:num->A#B->real) n)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`(prod_measure (m1:A measure_space) (m2:B measure_space))`;
      `(h:num->A#B->real) n`;
      `\z. if z IN (a:num->A->bool) n CROSS (b:num->B->bool) n
           then &n else &0:real`] MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN
      EXISTS_TAC
       `lift o (\z. min ((f:A#B->real) z)
                       (if z IN (a:num->A->bool) n CROSS (b:num->B->bool) n
                        then &n else &0))` THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`(prod_measure (m1:A measure_space) (m2:B
         measure_space))`; `f:A#B->real`;
          `\z. if z IN (a:num->A->bool) n CROSS (b:num->B->bool) n
               then &n else &0:real`] MEASURE_MEASURABLE_REAL_MIN) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC MEASURE_MEASURABLE_REAL_INDICATOR THEN
        ASM_SIMP_TAC[PROD_RECTANGLE_SETS];
        X_GEN_TAC `z:A#B` THEN DISCH_TAC THEN
        SUBGOAL_THEN `&0 <= (f:A#B->real) z` MP_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        EXPAND_TAC "h" THEN REWRITE_TAC[o_THM; LIFT_EQ] THEN
        COND_CASES_TAC THEN REAL_ARITH_TAC];
      MP_TAC(ISPECL [`(prod_measure (m1:A measure_space) (m2:B
        measure_space))`;
        `(\i:num. (a:num->A->bool) n CROSS (b:num->B->bool) n)`;
        `(\i:num. &n:real)`; `{0:num}`] MEASURE_REAL_INTEGRAL_STEPS) THEN
      ASM_SIMP_TAC[FINITE_SING; IN_SING; SUM_SING; REAL_POS;
                   PROD_MEASURE_RECTANGLE];
      X_GEN_TAC `z:A#B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `&0 <= (f:A#B->real) z` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(SPEC `n:num` REAL_POS) THEN EXPAND_TAC "h" THEN
      COND_CASES_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `h:num->A#B->real` THEN ASM_REWRITE_TAC[]);;

let PROD_TONELLI = prove
 (`!m1 m2 (f:A#B->real).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_measurable (prod_measure (m1:A measure_space) (m2:B
          measure_space)) (lift o f) /\
        (!z. z IN measure_carrier (prod_measure (m1:A measure_space) (m2:B
          measure_space)) ==> &0 <= f z) /\
        measure_ae m1 (\x. measure_real_integrable m2 (\y. f(x,y))) /\
        measure_real_integrable m1
          (\x. measure_real_integral m2 (\y. f(x,y)))
        ==> measure_real_integrable (prod_measure (m1:A measure_space) (m2:B
          measure_space)) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL PROD_SECTION_INTEGRAL_MEASURABLE_PROD_TRUNCATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:num->A#B->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!n. measure_real_integral (prod_measure (m1:A measure_space) (m2:B
     measure_space)) ((h:num->A#B->real) n) <=
        measure_real_integral m1
         (\x. measure_real_integral m2 (\y. (f:A#B->real)(x,y)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `(h:num->A#B->real) n`] PROD_FUBINI_POS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (SUBST1_TAC o SYM))) THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN ASM_REWRITE_TAC[] THEN
    MEASURE_AE_ASSUMS_TAC THEN ASM_SMT_TAC[MEASURE_REAL_INTEGRABLE_POS_MONO;
      MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE; PROD_MEASURE_CARRIER; IN_CROSS];
    ALL_TAC] THEN
  ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_POS_MONOTONE]);;

let PROD_TONELLI_SWAP = prove
 (`!m1 m2 (f:A#B->real).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_measurable (prod_measure m1 m2) (lift o f) /\
        (!z. z IN measure_carrier (prod_measure m1 m2) ==> &0 <= f z) /\
        measure_ae m2 (\y. measure_real_integrable m1 (\x. f(x,y))) /\
        measure_real_integrable m2
          (\y. measure_real_integral m1 (\x. f(x,y)))
        ==> measure_real_integrable (prod_measure m1 m2) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m2:B measure_space`; `m1:A measure_space`;
                 `\z:B#A. (f:A#B->real)(SND z,FST z)`] PROD_TONELLI) THEN
  ASM_REWRITE_TAC[PROD_MEASURE_SWAP_REAL_INTEGRAL] THEN
  ASM_SMT_TAC[PROD_MEASURE_CARRIER; IN_CROSS]);;

let PROD_FUBINI_VECTOR = prove
 (`!m1 m2 (f:A#B->real^N).
        measure_integrable (prod_measure (m1:A measure_space) (m2:B
          measure_space)) f
        ==> measure_ae m1 (\x. measure_integrable m2 (\y. f(x,y))) /\
            measure_integrable m1 (\x. measure_integral m2 (\y. f(x,y))) /\
            measure_integral m1 (\x. measure_integral m2 (\y. f(x,y))) =
            measure_integral (prod_measure (m1:A measure_space) (m2:B
              measure_space)) f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= dimindex(:N) ==> measure_ae (m1:A measure_space) (\x.
    measure_real_integrable (m2:B measure_space) (\y. (f:A#B->real^N)(x,y)$i))
    /\ measure_real_integrable m1 (\x. measure_real_integral m2 (\y. f(x,y)$i))
    /\ measure_real_integral m1 (\x. measure_real_integral m2 (\y. f(x,y)$i)) =
    measure_real_integral (prod_measure m1 m2) (\z. f z$i)`
  (LABEL_TAC "R") THENL
   [ASM_SMT_TAC[PROD_FUBINI; measure_integrable];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_ae (m1:A measure_space)
     (\x. measure_integrable (m2:B measure_space) (\y. (f:A#B->real^N)(x,y)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[measure_integrable] THEN
    MP_TAC(ISPECL [`m1:A measure_space`;
      `\i x. measure_real_integrable (m2:B measure_space)
               (\y. (f:A#B->real^N)(x,y)$i)`; `1..dimindex(:N)`]
      MEASURE_AE_FINITE_FORALL) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= dimindex(:N) ==> measure_real_integrable (m1:A
    measure_space) (\x. measure_integral (m2:B measure_space) (\y.
    (f:A#B->real^N)(x,y))$i) /\ measure_real_integral m1 (\x. measure_integral
    m2 (\y. f(x,y))$i) = measure_real_integral (prod_measure m1 m2) (\z. f z$i)`
  (LABEL_TAC "C") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "R" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`m1:A measure_space`;
      `\x. measure_real_integral (m2:B measure_space)
             (\y. (f:A#B->real^N)(x,y)$i)`;
      `\x. measure_integral (m2:B measure_space)
             (\y. (f:A#B->real^N)(x,y))$i`] MEASURE_REAL_INTEGRAL_AE_EQ) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MEASURE_AE_ASSUMS_TAC THEN ASM_SMT_TAC[MEASURE_INTEGRAL_COMPONENT];
    ALL_TAC] THEN
  ASM_SMT_TAC[measure_integrable; MEASURE_INTEGRAL_EQ_COMPONENTS]);;

let COUNTABLE_RECTANGLES_OPEN_IN_PROD_TOPOLOGY = prove
 (`!(top1:A topology) (top2:B topology) w.
        second_countable top1 /\ second_countable top2 /\
        open_in (prod_topology top1 top2) w
        ==> ?c. COUNTABLE c /\
                (!z. z IN c
                     ==> ?u v. open_in top1 u /\ open_in top2 v /\
                               z = u CROSS v) /\
                UNIONS c = w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[second_countable] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `b1:(A->bool)->bool` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `b2:(B->bool)->bool` STRIP_ASSUME_TAC)
     ASSUME_TAC)) THEN
  EXISTS_TAC
   `{(u:A->bool) CROSS (v:B->bool) |
     u IN b1 /\ v IN b2 /\ u CROSS v SUBSET w}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COUNTABLE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\p:(A->bool)#(B->bool). FST p CROSS SND p) (b1 CROSS b2)` THEN
    ASM_SIMP_TAC[COUNTABLE_IMAGE; COUNTABLE_CROSS; SUBSET; FORALL_IN_GSPEC;
      IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
    MESON_TAC[];
    REWRITE_TAC[FORALL_IN_GSPEC] THEN ASM_MESON_TAC[];
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_UNIONS; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:B`] THEN EQ_TAC THENL
     [MESON_TAC[SUBSET]; ALL_TAC] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `open_in (prod_topology top1 top2) (w:A#B->bool)` THEN
    REWRITE_TAC[OPEN_IN_PROD_TOPOLOGY_ALT] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:A`; `y:B`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A->bool`
     (X_CHOOSE_THEN `v:B->bool` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`v:B->bool`; `y:B`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v':B->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`u:A->bool`; `x:A`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u':A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(u':A->bool) CROSS (v':B->bool)` THEN
    ASM_REWRITE_TAC[IN_CROSS] THEN
    MAP_EVERY EXISTS_TAC [`u':A->bool`; `v':B->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC SUBSET_TRANS `(u:A->bool) CROSS (v:B->bool)` THEN
    ASM_REWRITE_TAC[SUBSET_CROSS]]);;

let BOREL_IN_PROD_MEASURE_SETS = prove
 (`!(top1:A topology) (top2:B topology) (m1:A measure_space)
    (m2:B measure_space) s.
        second_countable top1 /\ second_countable top2 /\
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_carrier m1 = topspace top1 /\
        measure_carrier m2 = topspace top2 /\
        (!u. open_in top1 u ==> u IN measure_sets m1) /\
        (!v. open_in top2 v ==> v IN measure_sets m2) /\
        borel_in (prod_topology top1 top2) s
        ==> s IN measure_sets (prod_measure m1 m2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a1 /\ a2 /\ a3 /\ a4 /\ a5 /\ a6 /\ a7 /\ a8 /\ b ==> c
                    <=> a1 /\ a2 /\ a3 /\ a4 /\ a5 /\ a6 /\ a7 /\ a8
                        ==> b ==> c`] THEN
  STRIP_TAC THEN SPEC_TAC(`s:A#B->bool`,`s:A#B->bool`) THEN
  MATCH_MP_TAC borel_in_INDUCT THEN
  ASM_SMT_TAC[COUNTABLE_RECTANGLES_OPEN_IN_PROD_TOPOLOGY; MEASURE_SETS_UNIONS;
    PROD_RECTANGLE_SETS_SIGMA; TOPSPACE_PROD_TOPOLOGY;
    PROD_MEASURE_CARRIER; MEASURE_SETS_COMPL]);;

let PROD_MEASURE_SHEAR_LEFT_TRANSLATE = prove
 (`!G (m:A measure_space) a s.
        left_invariant_measure G m /\ a IN group_carrier G /\
        s SUBSET group_carrier G
        ==> (left_coset G a s IN measure_sets m <=> s IN measure_sets m) /\
            (left_coset G a s IN measure_finite m <=>
             s IN measure_finite m) /\
            measure_value m (left_coset G a s) = measure_value m s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[left_invariant_measure] THEN STRIP_TAC THEN
  SUBGOAL_THEN `left_coset G (a:A) s SUBSET group_carrier G` ASSUME_TAC THENL
   [REWRITE_TAC[LEFT_COSET_AS_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[GROUP_MUL; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier G /\
         group_mul G a x IN left_coset G a s} = (s:A->bool)`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    ASM_SMT_TAC[IN_LEFT_COSET; GROUP_MUL; GROUP_MUL_ASSOC;
      GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`group_mul G (a:A)`; `group_carrier G:A->bool`;
                 `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(a:A) IN group_carrier G`)) THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let th1,th23 = CONJ_PAIR th in
    let th2,th3 = CONJ_PAIR th23 in
    let tm = `left_coset G (a:A) s` in
    let inn = mk_comb(`(IN):(A->bool)->((A->bool)->bool)->bool`,tm) in
    MP_TAC(CONJ (AP_TERM inn th1) (CONJ (AP_TERM inn th2) (AP_THM th3 tm))))
  THEN ASM_REWRITE_TAC[IN_ELIM_THM]);;

let LEFT_INVARIANT_PI_MEASURE_PI_INV_FIN = prove
 (`!(f:A->A) (m:A measure_space) s.
        pushforward_measure f (measure_carrier m) m = m /\
        (!x. x IN measure_carrier m ==> f x IN measure_carrier m) /\
        s IN measure_finite m
        ==> {x | x IN measure_carrier m /\ f x IN s} IN measure_finite m /\
            measure_value m {x | x IN measure_carrier m /\ f x IN s} =
            measure_value m s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PUSHFORWARD_MEASURE) THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[FUN_EQ_THM] THEN
  ASM_SMT_TAC[IN]);;

let LEFT_INVARIANT_PI_MEASURE_PI_PROD_BIJ = prove
 (`!(m1:A measure_space) (m2:B measure_space) f1 g1 f2 g2.
        (!x. x IN measure_carrier m1
             ==> f1 x IN measure_carrier m1 /\ g1(f1 x) = x) /\
        (!x. x IN measure_carrier m1
             ==> g1 x IN measure_carrier m1 /\ f1(g1 x) = x) /\
        (!y. y IN measure_carrier m2
             ==> f2 y IN measure_carrier m2 /\ g2(f2 y) = y) /\
        (!y. y IN measure_carrier m2
             ==> g2 y IN measure_carrier m2 /\ f2(g2 y) = y) /\
        pushforward_measure f1 (measure_carrier m1) m1 = m1 /\
        pushforward_measure g1 (measure_carrier m1) m1 = m1 /\
        pushforward_measure f2 (measure_carrier m2) m2 = m2 /\
        pushforward_measure g2 (measure_carrier m2) m2 = m2
        ==> pushforward_measure (\z. f1(FST z),f2(SND z))
             (measure_carrier m1 CROSS measure_carrier m2)
             (prod_measure m1 m2) =
            prod_measure m1 m2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[prod_measure] THEN
  MATCH_MP_TAC CARA_PUSHFORWARD_BIJ THEN
  EXISTS_TAC `\z:A#B. (g1:A->A)(FST z),(g2:B->B)(SND z)` THEN
  REWRITE_TAC[PROD_COSTS_POS; IN_ELIM_THM; FORALL_PAIR_THM; IN_CROSS; PAIR_EQ;
    LEFT_IMP_EXISTS_THM] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`a:A#B->bool`; `b:real`; `s1:A->bool`; `s2:B->bool`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[IN_CROSS] THEN
    MAP_EVERY EXISTS_TAC
     [`{x | x IN measure_carrier m1 /\ (f1:A->A) x IN s1}`;
      `{y | y IN measure_carrier m2 /\ (f2:B->B) y IN s2}`] THEN
    MP_TAC(ISPECL [`f1:A->A`; `m1:A measure_space`; `s1:A->bool`]
      LEFT_INVARIANT_PI_MEASURE_PI_INV_FIN) THEN
    MP_TAC(ISPECL [`f2:B->B`; `m2:B measure_space`; `s2:B->bool`]
      LEFT_INVARIANT_PI_MEASURE_PI_INV_FIN) THEN
    ASM_SMT_TAC[IN_CROSS];
    MAP_EVERY X_GEN_TAC
     [`a:A#B->bool`; `b:real`; `s1:A->bool`; `s2:B->bool`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[IN_CROSS] THEN
    MAP_EVERY EXISTS_TAC
     [`{x | x IN measure_carrier m1 /\ (g1:A->A) x IN s1}`;
      `{y | y IN measure_carrier m2 /\ (g2:B->B) y IN s2}`] THEN
    MP_TAC(ISPECL [`g1:A->A`; `m1:A measure_space`; `s1:A->bool`]
      LEFT_INVARIANT_PI_MEASURE_PI_INV_FIN) THEN
    MP_TAC(ISPECL [`g2:B->B`; `m2:B measure_space`; `s2:B->bool`]
      LEFT_INVARIANT_PI_MEASURE_PI_INV_FIN) THEN
    ASM_SMT_TAC[IN_CROSS];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;

let MEASURE_REAL_INTEGRAL_ABS_BOUND =   prove
 (`!m (f:A->real).
        measure_real_integrable m f
        ==> measure_real_integrable m (\x. abs(f x)) /\
            abs(measure_real_integral m f) <=
            measure_real_integral m (\x. abs(f x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `measure_real_integrable (m:A measure_space)
                  (\x. abs((f:A->real) x))` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ]; ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPEC_ALL MEASURE_REAL_INTEGRAL_NEG) THEN
  ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_LE_AE; MEASURE_AE_TRIVIAL]);;

let MEASURE_MEASURABLE_OF_INTEGRABLE =   prove
 (`!m (f:A->real^N). measure_integrable m f ==> measure_measurable m f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[measure_integrable; MEASURE_MEASURABLE_COMPONENTWISE] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE) THEN
  REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; DIMINDEX_1] THEN
  DISCH_THEN(MP_TAC o SPECL [`1`; `t:real`]) THEN
  REWRITE_TAC[LE_REFL; LIFT_COMPONENT; o_THM]);;

let MEASURE_INTEGRABLE_NORM =   prove
 (`!m (f:A->real^N).
        measure_integrable m f
        ==> measure_real_integrable m (\x. norm(f x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x. norm((f:A->real^N) x)`;
    `\x. sum (1..dimindex(:N)) (\i. abs((f:A->real^N) x$i))`]
    MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `lift o (\x. norm((f:A->real^N) x)) = (lift o norm) o f`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_OF_INTEGRABLE; CONTINUOUS_AT_LIFT_NORM];
    MP_TAC(ISPECL [`m:A measure_space`;
      `\i x. abs((f:A->real^N) x$i)`; `1..dimindex(:N)`]
      MEASURE_REAL_INTEGRAL_SUM) THEN
    ASM_SMT_TAC[FINITE_NUMSEG; IN_NUMSEG; MEASURE_REAL_INTEGRAL_ABS_BOUND;
      measure_integrable];
    REWRITE_TAC[NORM_POS_LE; NORM_LE_L1]]);;

let MEASURE_REAL_INTEGRABLE_NORM_OF_INTEGRABLE = prove
 (`!m (f:A->real^N).
     measure_integrable m f ==> measure_real_integrable m (\x. norm(f x))`,
  MATCH_ACCEPT_TAC MEASURE_INTEGRABLE_NORM);;

let MEASURE_INTEGRAL_NORM_LE_INTEGRAL_NORM =   prove
 (`!m (f:A->real^N).
        measure_integrable m f
        ==> norm(measure_integral m f) <=
            measure_real_integral m (\x. norm(f x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MEASURE_INTEGRABLE_NORM) THEN
  ABBREV_TAC `v:real^N = measure_integral m (f:A->real^N)` THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= dimindex(:N)
        ==> measure_real_integrable m (\x. (f:A->real^N) x$i) /\
            (v:real^N)$i = measure_real_integral m (\x. f x$i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_INTEGRAL_COMPONENT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable m (\x. (v:real^N) dot (f:A->real^N) x) /\
    v dot v = measure_real_integral m (\x. v dot f x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[dot; MEASURE_REAL_INTEGRAL_SUM; FINITE_NUMSEG; IN_NUMSEG;
      MEASURE_REAL_INTEGRAL_LMUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(v:real^N) * norm v <=
    norm v * measure_real_integral m (\x. norm((f:A->real^N) x))`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_POW_2; NORM_POW_2; MEASURE_REAL_INTEGRAL_LMUL;
     MEASURE_REAL_INTEGRAL_LE_AE; MEASURE_AE_TRIVIAL; NORM_CAUCHY_SCHWARZ];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL_EQ; MEASURE_REAL_INTEGRAL_POS_LE; NORM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* The norm of an integrable vector valued function is integrable, and the   *)
(* norm of its integral is at most the integral of its norm: the two lemmas  *)
(* MEASURE_INTEGRABLE_NORM and MEASURE_INTEGRAL_NORM_LE_INTEGRAL_NORM in one *)
(* statement.                                                                *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_NORM_LE =
  prove
   (`!(m:A measure_space) (f:A->real^N).
        measure_integrable m f
        ==> measure_real_integrable m (\x. norm(f x)) /\
            norm(measure_integral m f) <=
            measure_real_integral m (\x. norm(f x))`,
    SIMP_TAC[MEASURE_INTEGRABLE_NORM; MEASURE_INTEGRAL_NORM_LE_INTEGRAL_NORM]);;

let PROD_FUBINI_SERIES_MP_L69_SPOS =   prove
 (`!m (g:num->A->real).
        (!n. measure_real_integrable m (g n)) /\
        (!n x. x IN measure_carrier m ==> &0 <= g n x) /\
        real_summable (from 0) (\n. measure_real_integral m (g n))
        ==> measure_ae m (\x. real_summable (from 0) (\n. g n x)) /\
            measure_real_integrable m
              (\x. real_infsum (from 0) (\n. g n x)) /\
            measure_real_integral m (\x. real_infsum (from 0) (\n. g n x)) =
            real_infsum (from 0) (\n. measure_real_integral m (g n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`;
    `\n x. sum(0..n) (\k. (g:num->A->real) k x)`;
    `real_infsum (from 0) (\n. measure_real_integral m ((g:num->A->real) n))`]
    MEASURE_MONOTONE_CONVERGENCE) THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_SUM; FINITE_NUMSEG] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[MEASURE_AE_TRIVIAL; SUM_POS_LE_NUMSEG; SUM_CLAUSES_NUMSEG];
      ASM_SMT_TAC[REAL_PARTIAL_SUMS_LE_INFSUM; FROM_INTER_NUMSEG;
        MEASURE_REAL_INTEGRAL_POS_LE]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:A->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `real_infsum (from 0) (\n. measure_real_integral m ((g:num->A->real) n)) =
    measure_real_integral m G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN
    ASM_REWRITE_TAC[real_sums; FROM_INTER_NUMSEG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_ae m (\x. real_summable (from 0) (\n. (g:num->A->real) n x) /\
                      real_infsum (from 0) (\n. g n x) = G x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC `\x. ((\n. sum(0..n) (\k. (g:num->A->real) k x)) ---> G x)
                    sequentially` THEN
    ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `((\n. (g:num->A->real) n x) real_sums G x) (from 0)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[real_sums; FROM_INTER_NUMSEG]; ALL_TAC] THEN
    ASM_SMT_TAC[real_summable; REAL_INFSUM_UNIQUE]; ALL_TAC] THEN
  ASM_SMT_TAC[MEASURE_AE_MONO; MEASURE_REAL_INTEGRAL_AE_EQ]);;
