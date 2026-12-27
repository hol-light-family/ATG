(* ========================================================================= *)
(* Covering measures: covering sums, measurability from the costs, and       *)
(* invariance under bijections.                                              *)
(*                                                                           *)
(* For a set p of costs (pairs of a set and a real number >= 0),             *)
(* covering_sums p e and caratheodory_measure u p are those of               *)
(* FLT/measurespace.ml. The cost of a member of p is a covering sum of its   *)
(* set (COVERING_SUMS_COST), the infimum of the covering sums of a finite    *)
(* union is at most the sum of the infima (COVERING_INF_FINITE_UNIONS), and  *)
(* a set s is measurable when for every cost z the infima for FST z INTER s  *)
(* and FST z DIFF s add up to at most SND z (CARA_FROM_COSTS). If mutually   *)
(* inverse maps f and g of u take the costs to costs under preimage, then    *)
(* the pushforward of the measure by f is the measure                        *)
(* (CARA_PUSHFORWARD_INVARIANT). Products of measure-preserving bijections   *)
(* preserve prod_measure (PROD_PUSHFORWARD_INVARIANT), and Lebesgue measure  *)
(* on real^N is invariant under translation (LEBESGUE_MEASURE_TRANSLATION).  *)
(* The file also has a small lemma on real sums (LF_SUM_MEMBER).             *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 72 theorems of this file are kept.   *)

needs "FLT/measurespace.ml";;
needs "FLT/measureproduct.ml";;
needs "FLT/localfield_topology.ml";;

(* ------------------------------------------------------------------------- *)
(* A term of a finite sum of nonnegative reals.                              *)
(* ------------------------------------------------------------------------- *)

let LF_SUM_MEMBER = prove
 (`!(g:B->real) s x. FINITE s /\ (!y. y IN s ==> &0 <= g y) /\ x IN s
                     ==> g x <= sum s g`,
  ASM_SMT_TAC[SUM_SUBSET_SIMPLE; SUM_SING]);;

(* ------------------------------------------------------------------------- *)
(* Covering sums and a criterion for measurability from the costs.           *)
(* ------------------------------------------------------------------------- *)

let COVERING_INF_FINITE_UNIONS = prove
 (`!(p:(A->bool)#real->bool) (e:B->A->bool).
        (!z. z IN p ==> &0 <= SND z)
        ==> !s. FINITE s
                ==> (!i. i IN s ==> ~(covering_sums p (e i) = {}))
                    ==> ~(covering_sums p (UNIONS (IMAGE e s)) = {}) /\
                        inf(covering_sums p (UNIONS (IMAGE e s))) <=
                        sum s (\i. inf(covering_sums p (e i)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[IMAGE_CLAUSES; UNIONS_0; SUM_CLAUSES; COVERING_INF_EMPTY;
     COVERING_SUMS_EMPTY];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN ASM_SMT_TAC[IMAGE_CLAUSES; UNIONS_INSERT;
    SUM_CLAUSES; COVERING_INF_UNION]);;

let COVERING_SUMS_COST = prove
 (`!(p:(A->bool)#real->bool) z. z IN p ==> SND z IN covering_sums p (FST z)`,
  MATCH_ACCEPT_TAC COVERING_SUMS_COST_SELF);;

let CARA_FROM_COSTS = prove
 (`!(u:A->bool) (p:(A->bool)#real->bool) s.
        (!z. z IN p ==> &0 <= SND z) /\ s SUBSET u /\
        (!z. z IN p
             ==> inf(covering_sums p (FST z INTER s)) +
                 inf(covering_sums p (FST z DIFF s)) <= SND z)
        ==> s IN measure_sets(caratheodory_measure u p)`,
  MATCH_ACCEPT_TAC CARATHEODORY_SETS_FROM_COSTS);;

(* ------------------------------------------------------------------------- *)
(* Invariance of covering measures under bijections; products; Lebesgue      *)
(* measure under translation.                                                *)
(* ------------------------------------------------------------------------- *)

(* A special case of CARA_PUSHFORWARD_BIJ (FLT/measurespace.ml). *)
let CARA_PUSHFORWARD_INVARIANT = prove
 (`!u p (f:A->A) g.
        (!z. z IN p ==> &0 <= SND z) /\
        (!z. z IN p ==> ({x | x IN u /\ f x IN FST z},SND z) IN p) /\
        (!z. z IN p ==> ({x | x IN u /\ g x IN FST z},SND z) IN p) /\
        (!x. x IN u ==> f x IN u /\ g(f x) = x) /\
        (!x. x IN u ==> g x IN u /\ f(g x) = x)
        ==> pushforward_measure f u (caratheodory_measure u p) =
            caratheodory_measure u p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CARA_PUSHFORWARD_BIJ THEN
  EXISTS_TAC `g:A->A` THEN ASM_REWRITE_TAC[]);;

let PROD_PUSHFORWARD_INVARIANT = prove
 (`!(m1:A measure_space) (m2:B measure_space) (f1:A->A) g1 (f2:B->B) g2.
      (!x. x IN measure_carrier m1 ==> f1 x IN measure_carrier m1 /\ g1(f1 x) =
        x) /\
      (!x. x IN measure_carrier m1 ==> g1 x IN measure_carrier m1 /\ f1(g1 x) =
        x) /\
      (!y. y IN measure_carrier m2 ==> f2 y IN measure_carrier m2 /\ g2(f2 y) =
        y) /\
      (!y. y IN measure_carrier m2 ==> g2 y IN measure_carrier m2 /\ f2(g2 y) =
        y) /\
      pushforward_measure f1 (measure_carrier m1) m1 = m1 /\
      pushforward_measure g1 (measure_carrier m1) m1 = m1 /\
      pushforward_measure f2 (measure_carrier m2) m2 = m2 /\
      pushforward_measure g2 (measure_carrier m2) m2 = m2
      ==> pushforward_measure (\z. (f1(FST z),f2(SND z)))
            (measure_carrier m1 CROSS measure_carrier m2) (prod_measure m1 m2) =
          prod_measure m1 m2`,
  MATCH_ACCEPT_TAC LEFT_INVARIANT_PI_MEASURE_PI_PROD_BIJ);;

let LEBESGUE_MEASURE_TRANSLATION = prove
 (`!a:real^N. pushforward_measure (\x. a + x) (:real^N) lebesgue_measure =
             lebesgue_measure`,
  GEN_TAC THEN MATCH_MP_TAC MEASURE_SPACE_EQ THEN
  SIMP_TAC[PUSHFORWARD_MEASURE; IN_UNIV; SUBSET_UNIV;
    LEBESGUE_MEASURE_COMPONENTS] THEN
  SUBGOAL_THEN `!t. {x | a + x IN t} = IMAGE (\x:real^N. --a + x) t`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    MESON_TAC[VECTOR_ARITH `--a + (a + x):real^N = x`;
              VECTOR_ARITH `a + (--a + x):real^N = x`];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; LEBESGUE_MEASURABLE_TRANSLATION];
    REWRITE_TAC[IN_ELIM_THM; MEASURABLE_TRANSLATION_EQ];
    REWRITE_TAC[FUN_EQ_THM; MEASURABLE_TRANSLATION_EQ] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[MEASURE_TRANSLATION]]);;
