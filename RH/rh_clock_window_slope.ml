(* ========================================================================= *)
(* Gradings of polarized series induced by a grading of the coefficient      *)
(* ring and weights on the colors; the slope support grading of matrices of  *)
(* cells (on either side of a threshold, graded by the number of slots);     *)
(* slope support of the two inverse factors rh_clock_window_fast and         *)
(* rh_clock_window_slow and of the actual factors                            *)
(* rh_clock_window_fast_factor and rh_clock_window_slow_factor, with the     *)
(* factorization of the polarized exponential                                *)
(* (RH_CLOCK_WINDOW_FACTORIZATION).                                          *)
(*                                                                           *)
(* Encoding. Series, multisets and the series sring are those of             *)
(* RH/rh_clock_window_series.ml; matrices, cuts, sides, the iteration and    *)
(* rh_clock_window_fast, rh_clock_window_slow those of                       *)
(* RH/rh_clock_formula_expr.ml, RH/rh_clock_window_definitions.ml and        *)
(* RH/rh_clock_window_newton.ml (coefficient srings r:R sring, cell sets     *)
(* c:C->bool, letters TT:A->C->C->R).                                        *)
(*  - Gradings. A grading is a function G:I->R->bool (additive subgroups     *)
(*    as sets) with weights w:(A->num)->I, the commutative monoid of the     *)
(*    degrees being given explicitly by its addition add:I->I->I and zero    *)
(*    z:I. The predicate rh_clock_window_series_grading r add z w G says:    *)
(*    (add, z) is a commutative monoid, w is additive on multisets (sums of  *)
(*    count functions) with w of the empty multiset z, and each G i is an    *)
(*    additive subgroup of the carrier of r. That the grading is             *)
(*    multiplicative is the predicate                                        *)
(*    rh_clock_window_series_graded_monoid r add z G (1 in G z, products of  *)
(*    G i and G j in G (add i j)).                                           *)
(*  - A series f is graded of degree d by rh_clock_window_series_graded add  *)
(*    G w d f (coefficients at multisets s in G (add (w s) d)).              *)
(*  - The possible displacements are rh_clock_window_side_possible; the      *)
(*    slope grading is the set rh_clock_window_slope r c side t u n of       *)
(*    matrices over c whose nonzero entries are possible displacements;      *)
(*    that it is a grading and multiplicative are                            *)
(*    RH_CLOCK_WINDOW_SLOPE_GRADING and                                      *)
(*    RH_CLOCK_WINDOW_SLOPE_GRADED_MONOID, the monoid being num with + and   *)
(*    0 and the weight being rh_clock_window_mset_card.                      *)
(*  - Slope support of a series is rh_clock_window_on_side r c side t u n    *)
(*    f; the actual factors are rh_clock_window_fast_factor r c t u TT and   *)
(*    rh_clock_window_slow_factor r c t u TT.                                *)
(*  - The theorems assume FINITE c, series in the carrier of the series      *)
(*    sring and letters TT x matrices over c where needed; the grading       *)
(*    lemmas assume the grading predicates.                                  *)
(*    RH_CLOCK_WINDOW_SLOPE_ON_SIDE_ITERATE is internal.                     *)
(*                                                                           *)
(* Priority: prioritize_num (degrees); reals and ring elements are typed.    *)
(* ========================================================================= *)
(* Pruned for this repository: 46 of the 50 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_clock_window_newton.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Gradings of the coefficient sring and graded series.                      *)
(* ------------------------------------------------------------------------- *)

let rh_clock_window_series_grading = new_definition
 `rh_clock_window_series_grading (r:R sring) (add:I->I->I) (z:I)
                                 (w:(A->num)->I) (G:I->R->bool) <=>
    (!a b c. add a (add b c) = add (add a b) c) /\
    (!a b. add a b = add b a) /\
    (!a. add z a = a) /\
    w rh_clock_window_mset_empty = z /\
    (!s t. rh_clock_window_multiset s /\ rh_clock_window_multiset t
           ==> w (\x. s x + t x) = add (w s) (w t)) /\
    (!i. G i SUBSET sring_carrier r /\ sring_0 r IN G i /\
         (!x y. x IN G i /\ y IN G i ==> sring_add r x y IN G i) /\
         (!x. x IN G i ==> sring_neg r x IN G i))`;;

let rh_clock_window_series_graded_monoid = new_definition
 `rh_clock_window_series_graded_monoid (r:R sring) (add:I->I->I) (z:I)
                                       (G:I->R->bool) <=>
    sring_1 r IN G z /\
    (!i j x y. x IN G i /\ y IN G j ==> sring_mul r x y IN G (add i j))`;;

let rh_clock_window_series_graded = new_definition
 `rh_clock_window_series_graded (add:I->I->I) (G:I->R->bool)
                                (w:(A->num)->I) (d:I) (f:(A->num)->R) <=>
    !s. rh_clock_window_multiset s
        ==> rh_clock_window_series_coeff s f IN G (add (w s) d)`;;

let RH_CLOCK_WINDOW_SLOPE_GRADING_FACTS = prove
 (`!(r:R sring) add (z:I) (w:(A->num)->I) G.
        rh_clock_window_series_grading r add z w G
        ==> (!i. G i SUBSET sring_carrier r) /\
            (!i. sring_0 r IN G i) /\
            (!i x y. x IN G i /\ y IN G i ==> sring_add r x y IN G i) /\
            (!i x y. x IN G i /\ y IN G i ==> sring_sub r x y IN G i) /\
            (!a. add z a = a) /\ (!a. add a z = a) /\
            w rh_clock_window_mset_empty = z`,
  ASM_SMT_TAC[rh_clock_window_series_grading; sring_sub]);;

let RH_CLOCK_WINDOW_SERIES_GRADED_SUB = prove
 (`!(r:R sring) add (z:I) (w:(A->num)->I) G d f g.
        rh_clock_window_series_grading r add z w G /\
        rh_clock_window_series_graded add G w d f /\
        rh_clock_window_series_graded add G w d g
        ==> rh_clock_window_series_graded add G w d
              (sring_sub (rh_clock_window_series r) f g)`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SLOPE_GRADING_FACTS; rh_clock_window_series_graded;
    RH_CLOCK_WINDOW_DEF_COEFF_SUB]);;

let RH_CLOCK_WINDOW_SERIES_GRADED_CONST = prove
 (`!(r:R sring) add (z:I) (w:(A->num)->I) G d x.
        rh_clock_window_series_grading r add z w G /\ x IN G d
        ==> rh_clock_window_series_graded add G w d
              (rh_clock_window_series_const r x)`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SLOPE_GRADING_FACTS; rh_clock_window_series_graded;
    RH_CLOCK_WINDOW_SERIES_COEFF_CONST]);;

let RH_CLOCK_WINDOW_SERIES_GRADED_ONE = prove
 (`!(r:R sring) add (z:I) (w:(A->num)->I) G.
        rh_clock_window_series_grading r add z w G /\
        rh_clock_window_series_graded_monoid r add z G
        ==> rh_clock_window_series_graded add G w z
              (sring_1 (rh_clock_window_series r))`,
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES; rh_clock_window_series_one;
    RH_CLOCK_WINDOW_SERIES_GRADED_CONST; rh_clock_window_series_graded_monoid]);;

let RH_CLOCK_WINDOW_SLOPE_OF_NUM_MUL_LEMMA = prove
 (`!(r:R sring) (G:R->bool) y.
        G SUBSET sring_carrier r /\ sring_0 r IN G /\
        (!x y. x IN G /\ y IN G ==> sring_add r x y IN G) /\ y IN G
        ==> !n. sring_mul r (sring_of_num r n) y IN G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  INDUCT_TAC THEN ASM_SMT_TAC[sring_of_num; SRING_MUL_LZERO; SRING_ADD_RDISTRIB;
    SRING_OF_NUM; SRING_1; SRING_MUL_LID]);;

let RH_CLOCK_WINDOW_SLOPE_MSET_ADD_LEMMA = prove
 (`!s t:A->num.
        rh_clock_window_multiset s /\ rh_clock_window_mset_le t s
        ==> s = (\x. t x + rh_clock_window_mset_sub s t x)`,
  REWRITE_TAC[rh_clock_window_mset_le; rh_clock_window_mset_sub; FUN_EQ_THM] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ARITH_TAC);;

let RH_CLOCK_WINDOW_SLOPE_GRADING_ADD_FACTS = prove
 (`!(r:R sring) add (z:I) (w:(A->num)->I) G.
        rh_clock_window_series_grading r add z w G
        ==> (!a b d e. add (add a d) (add b e) = add (add a b) (add d e)) /\
            (!s t. rh_clock_window_multiset s /\ rh_clock_window_multiset t
                   ==> w (\x. s x + t x) = add (w s) (w t))`,
  ASM_SMT_TAC[rh_clock_window_series_grading]);;

let RH_CLOCK_WINDOW_SERIES_GRADED_MUL = prove
 (`!(r:R sring) add (z:I) (w:(A->num)->I) G d e f g.
        rh_clock_window_series_grading r add z w G /\
        rh_clock_window_series_graded_monoid r add z G /\
        f IN sring_carrier (rh_clock_window_series r) /\
        g IN sring_carrier (rh_clock_window_series r) /\
        rh_clock_window_series_graded add G w d f /\
        rh_clock_window_series_graded add G w e g
        ==> rh_clock_window_series_graded add G w (add d e)
              (sring_mul (rh_clock_window_series r) f g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_WINDOW_SLOPE_GRADING_FACTS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_CLOCK_WINDOW_SLOPE_GRADING_ADD_FACTS) THEN
  DISCH_THEN(fun th -> let ac,wadd = CONJ_PAIR th in
    REWRITE_TAC[rh_clock_window_series_graded] THEN
    X_GEN_TAC `s:A->num` THEN DISCH_TAC THEN
    REWRITE_TAC[RH_CLOCK_WINDOW_SERIES] THEN
    ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_MUL] THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL
     [`r:R sring`;
      `\x:R. x IN (G:I->R->bool) ((add:I->I->I) ((w:(A->num)->I) s) (add d e))`]
     SRING_SUM_CLOSED)) THEN
    ASM_SIMP_TAC[] THEN
    X_GEN_TAC `t:A->num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL RH_CLOCK_WINDOW_MSET_LE_MULTISET) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(w:(A->num)->I) s = add (w t) (w (rh_clock_window_mset_sub s t))`
    SUBST1_TAC THENL
     [MP_TAC(SPEC_ALL RH_CLOCK_WINDOW_SLOPE_MSET_ADD_LEMMA) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
      MATCH_MP_TAC wadd THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM(SPECL [`(w:(A->num)->I) t`;
                            `(w:(A->num)->I) (rh_clock_window_mset_sub s t)`;
                            `d:I`; `e:I`] ac)] THEN
    MP_TAC(ISPECL
     [`r:R sring`;
      `(G:I->R->bool) ((add:I->I->I) (add ((w:(A->num)->I) t) d)
                           (add (w (rh_clock_window_mset_sub s t)) e))`;
      `sring_mul r (rh_clock_window_series_coeff t (f:(A->num)->R))
                   (rh_clock_window_series_coeff
                      (rh_clock_window_mset_sub s t) g)`]
     RH_CLOCK_WINDOW_SLOPE_OF_NUM_MUL_LEMMA) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC
     `rh_clock_window_series_graded_monoid (r:R sring) add (z:I)
        (G:I->R->bool)` THEN
    REWRITE_TAC[rh_clock_window_series_graded_monoid] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[rh_clock_window_series_graded]) THEN
    ASM_SIMP_TAC[]));;

let RH_CLOCK_WINDOW_SERIES_GRADED_MUL_LEFT = prove
 (`!(r:R sring) add (z:I) (w:(A->num)->I) G d f g.
        rh_clock_window_series_grading r add z w G /\
        rh_clock_window_series_graded_monoid r add z G /\
        f IN sring_carrier (rh_clock_window_series r) /\
        g IN sring_carrier (rh_clock_window_series r) /\
        rh_clock_window_series_graded add G w z f /\
        rh_clock_window_series_graded add G w d g
        ==> rh_clock_window_series_graded add G w d
              (sring_mul (rh_clock_window_series r) f g)`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SLOPE_GRADING_FACTS;
    RH_CLOCK_WINDOW_SERIES_GRADED_MUL]);;

let RH_CLOCK_WINDOW_SERIES_GRADED_MUL_RIGHT = prove
 (`!(r:R sring) add (z:I) (w:(A->num)->I) G d f g.
        rh_clock_window_series_grading r add z w G /\
        rh_clock_window_series_graded_monoid r add z G /\
        f IN sring_carrier (rh_clock_window_series r) /\
        g IN sring_carrier (rh_clock_window_series r) /\
        rh_clock_window_series_graded add G w d f /\
        rh_clock_window_series_graded add G w z g
        ==> rh_clock_window_series_graded add G w d
              (sring_mul (rh_clock_window_series r) f g)`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SLOPE_GRADING_FACTS;
    RH_CLOCK_WINDOW_SERIES_GRADED_MUL]);;

let RH_CLOCK_WINDOW_SLOPE_INVERSE_ID_LEMMA = prove
 (`!r f g p:X.
        f IN sring_carrier r /\ g IN sring_carrier r /\ p IN sring_carrier r /\
        sring_mul r f g = sring_1 r
        ==> sring_sub r g
              (sring_sub r (sring_1 r)
                 (sring_mul r (sring_sub r f (sring_1 r)) p)) =
            sring_mul r (sring_sub r (sring_1 r) f) (sring_sub r g p)`,
  REPEAT STRIP_TAC THEN RH_CLOCK_WINDOW_NEWTON_EXPAND_TAC THEN
  RH_CLOCK_WINDOW_NEWTON_ADDITIVE_TAC `r:X sring`);;

let RH_CLOCK_WINDOW_SERIES_GRADED_INVERSE = prove
 (`!(r:R sring) add (z:I) (w:(A->num)->I) G f g.
        rh_clock_window_series_grading r add z w G /\
        rh_clock_window_series_graded_monoid r add z G /\
        f IN sring_carrier (rh_clock_window_series r) /\
        g IN sring_carrier (rh_clock_window_series r) /\
        rh_clock_window_series_graded add G w z f /\
        rh_clock_window_series_coeff rh_clock_window_mset_empty f =
        sring_1 r /\
        sring_mul (rh_clock_window_series r) f g =
        sring_1 (rh_clock_window_series r)
        ==> rh_clock_window_series_graded add G w z g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. ?p:(A->num)->R.
            p IN sring_carrier (rh_clock_window_series (r:R sring)) /\
            rh_clock_window_series_graded (add:I->I->I) (G:I->R->bool)
              (w:(A->num)->I) (z:I) p /\
            rh_clock_window_series_vanishes r n
              (sring_sub (rh_clock_window_series r) (g:(A->num)->R) p)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_SMT_TAC[RH_CLOCK_WINDOW_SERIES_VANISHES_ZERO];
      ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `p:(A->num)->R` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `sring_sub (rh_clock_window_series r)
        (sring_1 (rh_clock_window_series r))
        (sring_mul (rh_clock_window_series r)
           (sring_sub (rh_clock_window_series r) f
              (sring_1 (rh_clock_window_series r))) p):(A->num)->R` THEN
    REPEAT CONJ_TAC THENL
     [SRING_CARRIER_TAC;
      MP_TAC(SPEC_ALL RH_CLOCK_WINDOW_SERIES_GRADED_ONE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:R sring`; `add:I->I->I`; `z:I`; `w:(A->num)->I`;
                     `G:I->R->bool`; `z:I`;
                     `sring_sub (rh_clock_window_series r) f
                        (sring_1 (rh_clock_window_series r)):(A->num)->R`;
                     `p:(A->num)->R`]
        RH_CLOCK_WINDOW_SERIES_GRADED_MUL_LEFT) THEN
      ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_GRADED_SUB] THEN
      ANTS_TAC THENL [SRING_CARRIER_TAC; DISCH_TAC] THEN
      ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_GRADED_SUB];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RH_CLOCK_WINDOW_SLOPE_INVERSE_ID_LEMMA;
      ARITH_RULE `SUC n = 1 + n`] THEN
    MATCH_MP_TAC RH_CLOCK_WINDOW_SERIES_VANISHES_MUL THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [SRING_CARRIER_TAC; SRING_CARRIER_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[RH_CLOCK_WINDOW_SERIES_VANISHES_ONE; RH_CLOCK_WINDOW_DEF_COEFF_SUB;
      RH_CLOCK_WINDOW_MULTISET_CLAUSES; RH_CLOCK_WINDOW_DEF_COEFF_SRING_ONE;
      SRING_SUB_REFL; SRING_1];
    ALL_TAC] THEN
  REWRITE_TAC[rh_clock_window_series_graded] THEN
  X_GEN_TAC `s:A->num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `p:(A->num)->R` STRIP_ASSUME_TAC o
    SPEC `rh_clock_window_mset_card (s:A->num) + 1`) THEN
  ASM_SMT_TAC[rh_clock_window_series_vanishes; RH_CLOCK_WINDOW_DEF_COEFF_SUB;
    SRING_SUB_EQ_0; RH_CLOCK_WINDOW_NEWTON_COEFF_IN;
    rh_clock_window_series_graded]);;

(* ------------------------------------------------------------------------- *)
(* Possible displacements and the slope support grading.                     *)
(* ------------------------------------------------------------------------- *)

let rh_clock_window_side_possible = new_definition
 `rh_clock_window_side_possible (side:rh_clock_window_side) (u:real) (n:num)
                                (d:real) <=>
    rh_clock_window_side_allows side u n d \/ (n = 0 /\ d = &0)`;;

let RH_CLOCK_WINDOW_SIDE_POSSIBLE_ADD = prove
 (`!side u n n' (d:real) d'.
        rh_clock_window_side_possible side u n d /\
        rh_clock_window_side_possible side u n' d'
        ==> rh_clock_window_side_possible side u (n + n') (d + d')`,
  REWRITE_TAC[rh_clock_window_side_possible] THEN
  MATCH_MP_TAC rh_clock_window_side_INDUCT THEN
  ASM_SMT_TAC[rh_clock_window_side_allows]);;

let rh_clock_window_slope = new_definition
 `rh_clock_window_slope (r:R sring) (c:C->bool) (side:rh_clock_window_side)
                        (t:C->real) (u:real) (n:num) =
    {M:C->C->R | M IN rh_clock_matrix r c /\
                 !i j. i IN c /\ j IN c /\ ~(M i j = sring_0 r)
                       ==> rh_clock_window_side_possible side u n
                             (t i - t j)}`;;

let RH_CLOCK_WINDOW_SLOPE_CARD_ADD_LEMMA = prove
 (`!s t:A->num.
        rh_clock_window_multiset s /\ rh_clock_window_multiset t
        ==> rh_clock_window_multiset (\x. s x + t x) /\
            rh_clock_window_mset_card (\x. s x + t x) =
            rh_clock_window_mset_card s + rh_clock_window_mset_card t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_clock_window_multiset (\x:A. s x + t x)` ASSUME_TAC THENL
   [UNDISCH_TAC `rh_clock_window_multiset (s:A->num)` THEN
    UNDISCH_TAC `rh_clock_window_multiset (t:A->num)` THEN
    REWRITE_TAC[rh_clock_window_multiset] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{x:A | ~(s x = 0)} UNION {x | ~(t x = 0)}` THEN
    ASM_SMT_TAC[FINITE_UNION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\x:A. s x + t x`; `s:A->num`]
    RH_CLOCK_WINDOW_NEWTON_CARD_SUB) THEN
  ASM_REWRITE_TAC[rh_clock_window_mset_le] THEN
  ANTS_TAC THENL [ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[rh_clock_window_mset_sub; FUN_EQ_THM] THEN ARITH_TAC);;

let RH_CLOCK_WINDOW_SLOPE_CARD_CONS_LEMMA = prove
 (`!(x:A) s.
        rh_clock_window_multiset s
        ==> rh_clock_window_mset_card (rh_clock_window_mset_cons x s) =
            rh_clock_window_mset_card s + 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rh_clock_window_mset_cons (x:A) s`; `s:A->num`]
    RH_CLOCK_WINDOW_NEWTON_CARD_SUB) THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_MULTISET_CLAUSES] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_clock_window_mset_le; rh_clock_window_mset_cons];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN
   `rh_clock_window_mset_sub (rh_clock_window_mset_cons x s) s =
    (\y:A. if y = x then 1 else 0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[rh_clock_window_mset_sub; rh_clock_window_mset_cons;
                FUN_EQ_THM] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[rh_clock_window_mset_card] THEN
  SUBGOAL_THEN `{y:A | ~((if y = x then 1 else 0) = 0)} = {x}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[NSUM_SING]]);;

let RH_CLOCK_WINDOW_SLOPE_GRADING = prove
 (`!(r:R sring) (c:C->bool) side t u.
        FINITE c
        ==> rh_clock_window_series_grading (rh_clock_matrix_sring r c)
              ((+):num->num->num) 0
              (rh_clock_window_mset_card:(A->num)->num)
              (rh_clock_window_slope r c side t u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_clock_window_series_grading] THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC; ARITH_TAC; ARITH_TAC;
    REWRITE_TAC[rh_clock_window_mset_card; rh_clock_window_mset_empty;
                EMPTY_GSPEC; NSUM_CLAUSES];
    SIMP_TAC[RH_CLOCK_WINDOW_SLOPE_CARD_ADD_LEMMA];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN ASM_SIMP_TAC[RH_CLOCK_MATRIX_SRING] THEN
  REWRITE_TAC[rh_clock_window_slope; SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    SIMP_TAC[RH_CLOCK_MATRIX_OPS_IN];
    SIMP_TAC[IMP_CONJ; RH_CLOCK_MATRIX_APPLY];
    ASM_SMT_TAC[RH_CLOCK_MATRIX_OPS_IN; RH_CLOCK_MATRIX_APPLY; RH_CLOCK_MATRIX_IN;
      SRING_ADD_LZERO];
    X_GEN_TAC `M:C->C->R` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RH_CLOCK_MATRIX_OPS_IN] THEN
    ASM_SMT_TAC[RH_CLOCK_MATRIX_APPLY; SRING_NEG_0]]);;

let RH_CLOCK_WINDOW_SLOPE_GRADED_MONOID = prove
 (`!(r:R sring) (c:C->bool) side t u.
        FINITE c
        ==> rh_clock_window_series_graded_monoid (rh_clock_matrix_sring r c)
              ((+):num->num->num) 0 (rh_clock_window_slope r c side t u)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rh_clock_window_series_graded_monoid;
    RH_CLOCK_MATRIX_SRING; rh_clock_window_slope; IN_ELIM_THM;
    RH_CLOCK_MATRIX_OPS_IN] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_MATRIX_APPLY; rh_clock_window_side_possible];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `n':num`; `M:C->C->R`; `N:C->C->R`] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?l:C. l IN c /\ ~((M:C->C->R) i l = sring_0 r) /\
          ~((N:C->C->R) l j = sring_0 r)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `~(rh_clock_matrix_mul r c (M:C->C->R) N i j = sring_0 r)` THEN
    ASM_SIMP_TAC[RH_CLOCK_MATRIX_APPLY] THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[NOT_EXISTS_THM; DE_MORGAN_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL [`r:R sring`; `\x:R. x = sring_0 r`]
      SRING_SUM_CLOSED)) THEN
    ASM_SMT_TAC[SRING_ADD_LZERO; RH_CLOCK_MATRIX_IN; SRING_MUL_LZERO;
      SRING_MUL_RZERO];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SIDE_POSSIBLE_ADD]);;

let RH_CLOCK_WINDOW_ALLOWS_OF_MEM_SLOPE = prove
 (`!(r:R sring) (c:C->bool) side t u n M i j.
        M IN rh_clock_window_slope r c side t u n /\ ~(n = 0) /\
        i IN c /\ j IN c /\ ~(M i j = sring_0 r)
        ==> rh_clock_window_side_allows side u n (t i - t j)`,
  REWRITE_TAC[rh_clock_window_slope; IN_ELIM_THM;
              rh_clock_window_side_possible] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Slope support of a series.                                                *)
(* ------------------------------------------------------------------------- *)

let rh_clock_window_on_side = new_definition
 `rh_clock_window_on_side (r:R sring) (c:C->bool) (side:rh_clock_window_side)
                          (t:C->real) (u:real) (n:num)
                          (f:(A->num)->C->C->R) <=>
    rh_clock_window_series_graded ((+):num->num->num)
      (rh_clock_window_slope r c side t u) rh_clock_window_mset_card n f`;;

let RH_CLOCK_WINDOW_SLOPE_COEFF_MATRIX_LEMMA = prove
 (`!(r:R sring) (c:C->bool) (f:(A->num)->C->C->R) s.
        FINITE c /\
        f IN sring_carrier
               (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
        rh_clock_window_multiset s
        ==> rh_clock_window_series_coeff s f IN rh_clock_matrix r c`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_NEWTON_COEFF_IN; RH_CLOCK_MATRIX_SRING]);;

let RH_CLOCK_WINDOW_ON_SIDE_CUT = prove
 (`!(r:R sring) (c:C->bool) side t u n (f:(A->num)->C->C->R).
        FINITE c /\
        f IN sring_carrier (rh_clock_window_series (rh_clock_matrix_sring r c))
        ==> rh_clock_window_on_side r c side t u n
              (rh_clock_window_cut r c side t u n f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_clock_window_on_side; rh_clock_window_series_graded] THEN
  X_GEN_TAC `s:A->num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_COEFF_CUT; rh_clock_window_slope; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RH_CLOCK_MASK;
    RH_CLOCK_WINDOW_SLOPE_COEFF_MATRIX_LEMMA; RH_CLOCK_MASK_APPLY;
    rh_clock_window_side_possible]);;

let RH_CLOCK_WINDOW_ON_SIDE_DERIVATIVE = prove
 (`!(r:R sring) (c:C->bool) side t u (f:(A->num)->C->C->R) x.
        rh_clock_window_on_side r c side t u 0 f
        ==> rh_clock_window_on_side r c side t u 1
              (rh_clock_window_series_d x f)`,
  ASM_SMT_TAC[rh_clock_window_on_side; rh_clock_window_series_graded;
    RH_CLOCK_WINDOW_SERIES_COEFF_D; RH_CLOCK_WINDOW_MULTISET_CLAUSES;
    RH_CLOCK_WINDOW_SLOPE_CARD_CONS_LEMMA]);;

let RH_CLOCK_WINDOW_ON_SIDE_CUT_EQ = prove
 (`!(r:R sring) (c:C->bool) side t u (f:(A->num)->C->C->R).
        FINITE c /\
        f IN sring_carrier
               (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
        rh_clock_window_on_side r c side t u 1 f
        ==> rh_clock_window_cut r c side t u 1 f = f`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_SERIES_EXT THEN
  EXISTS_TAC `rh_clock_matrix_sring (r:R sring) (c:C->bool)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_WINDOW_CUT_ADDITIVE; RH_CLOCK_WINDOW_SERIES];
    ASM_SMT_TAC[RH_CLOCK_WINDOW_SERIES];
    ALL_TAC] THEN
  X_GEN_TAC `s:A->num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_COEFF_CUT] THEN
  ASM_SMT_TAC[RH_CLOCK_MATRIX_EQ_ENTRIES; RH_CLOCK_WINDOW_SLOPE_COEFF_MATRIX_LEMMA;
    RH_CLOCK_MASK; RH_CLOCK_MASK_APPLY; RH_CLOCK_WINDOW_ALLOWS_OF_MEM_SLOPE;
    rh_clock_window_on_side; rh_clock_window_series_graded]);;

let RH_CLOCK_WINDOW_ON_SIDE_CUT_FAST = prove
 (`!(r:R sring) (c:C->bool) t u (f:(A->num)->C->C->R).
        FINITE c /\
        f IN sring_carrier
               (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
        rh_clock_window_on_side r c rh_clock_window_side_slow t u 1 f
        ==> rh_clock_window_cut r c rh_clock_window_side_fast t u 1 f =
            sring_0 (rh_clock_window_series (rh_clock_matrix_sring r c))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `t:C->real`; `u:real`; `1`;
                 `f:(A->num)->C->C->R`] RH_CLOCK_WINDOW_CUT_FAST_ADD_SLOW) THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_ON_SIDE_CUT_EQ; RH_CLOCK_WINDOW_CUT_ADDITIVE;
    SRING_ADD_EQ_RIGHT]);;

let RH_CLOCK_WINDOW_ON_SIDE_CUT_SLOW = prove
 (`!(r:R sring) (c:C->bool) t u (f:(A->num)->C->C->R).
        FINITE c /\
        f IN sring_carrier
               (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
        rh_clock_window_on_side r c rh_clock_window_side_fast t u 1 f
        ==> rh_clock_window_cut r c rh_clock_window_side_slow t u 1 f =
            sring_0 (rh_clock_window_series (rh_clock_matrix_sring r c))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `t:C->real`; `u:real`; `1`;
                 `f:(A->num)->C->C->R`] RH_CLOCK_WINDOW_CUT_FAST_ADD_SLOW) THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_ON_SIDE_CUT_EQ; RH_CLOCK_WINDOW_CUT_ADDITIVE;
    SRING_ADD_EQ_LEFT]);;

(* ------------------------------------------------------------------------- *)
(* The actual factors.                                                       *)
(* ------------------------------------------------------------------------- *)

let rh_clock_window_fast_factor = new_definition
 `rh_clock_window_fast_factor (r:R sring) (c:C->bool) (t:C->real) (u:real)
                              (TT:A->C->C->R) =
    sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
      (rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT)
      (rh_clock_window_slow r c t u TT)`;;

let rh_clock_window_slow_factor = new_definition
 `rh_clock_window_slow_factor (r:R sring) (c:C->bool) (t:C->real) (u:real)
                              (TT:A->C->C->R) =
    sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
      (rh_clock_window_fast r c t u TT)
      (rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT)`;;

let RH_CLOCK_WINDOW_SLOPE_FACTOR_CARRIER_LEMMA = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R).
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> rh_clock_window_fast r c t u TT IN
            sring_carrier (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
            rh_clock_window_slow r c t u TT IN
            sring_carrier (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
            rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT IN
            sring_carrier (rh_clock_window_series (rh_clock_matrix_sring r c))`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_ITERATE_CARRIER; RH_CLOCK_WINDOW_SERIES;
    RH_CLOCK_WINDOW_SERIES_CLOSED; RH_CLOCK_MATRIX_SRING]);;

let RH_CLOCK_WINDOW_FAST_MUL_FAST_FACTOR = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R).
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
              (rh_clock_window_fast r c t u TT)
              (rh_clock_window_fast_factor r c t u TT) =
            sring_1 (rh_clock_window_series (rh_clock_matrix_sring r c))`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SLOPE_FACTOR_CARRIER_LEMMA;
    rh_clock_window_fast_factor; SRING_MUL_ASSOC; RH_CLOCK_WINDOW_SANDWICH]);;

let RH_CLOCK_WINDOW_FAST_FACTOR_MUL_FAST = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R).
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
              (rh_clock_window_fast_factor r c t u TT)
              (rh_clock_window_fast r c t u TT) =
            sring_1 (rh_clock_window_series (rh_clock_matrix_sring r c))`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SLOPE_FACTOR_CARRIER_LEMMA;
    RH_CLOCK_WINDOW_SERIES_LEFT_RIGHT_INVERSE; RH_CLOCK_WINDOW_FAST_MUL_FAST_FACTOR;
    RH_CLOCK_WINDOW_COEFF_FAST_EMPTY; RH_CLOCK_MATRIX_SRING;
    rh_clock_window_fast_factor; SRING_MUL]);;

let RH_CLOCK_WINDOW_SLOW_FACTOR_MUL_SLOW = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R).
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
              (rh_clock_window_slow_factor r c t u TT)
              (rh_clock_window_slow r c t u TT) =
            sring_1 (rh_clock_window_series (rh_clock_matrix_sring r c))`,
  ASM_SMT_TAC[rh_clock_window_slow_factor; RH_CLOCK_WINDOW_SANDWICH]);;

let RH_CLOCK_WINDOW_SLOW_MUL_SLOW_FACTOR = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R).
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
              (rh_clock_window_slow r c t u TT)
              (rh_clock_window_slow_factor r c t u TT) =
            sring_1 (rh_clock_window_series (rh_clock_matrix_sring r c))`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SLOPE_FACTOR_CARRIER_LEMMA;
    RH_CLOCK_WINDOW_SERIES_LEFT_RIGHT_INVERSE; RH_CLOCK_WINDOW_SLOW_FACTOR_MUL_SLOW;
    rh_clock_window_slow_factor; SRING_MUL; RH_CLOCK_WINDOW_DEF_COEFF_MUL_EMPTY;
    RH_CLOCK_WINDOW_COEFF_FAST_EMPTY; RH_CLOCK_WINDOW_SERIES_COEFF_EXPO_EMPTY;
    RH_CLOCK_MATRIX_SRING; SRING_MUL_LID; SRING_1]);;

let RH_CLOCK_WINDOW_FACTORIZATION = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R).
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT =
            sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
              (rh_clock_window_fast_factor r c t u TT)
              (rh_clock_window_slow_factor r c t u TT)`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SLOPE_FACTOR_CARRIER_LEMMA;
    rh_clock_window_fast_factor; SRING_MUL; rh_clock_window_slow_factor;
    SRING_MUL_ASSOC; RH_CLOCK_WINDOW_FAST_FACTOR_MUL_FAST; SRING_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Slope support of the factors.                                             *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_WINDOW_SLOPE_STEP_CUT_LEMMA = prove
 (`!(r:R sring) (c:C->bool) side t u (e:(A->num)->C->C->R).
        FINITE c /\
        e IN sring_carrier (rh_clock_window_series (rh_clock_matrix_sring r c))
        ==> sring_sub (rh_clock_window_series (rh_clock_matrix_sring r c))
              (sring_1 (rh_clock_window_series (rh_clock_matrix_sring r c)))
              (rh_clock_window_cut r c side t u 0 e) IN
            sring_carrier
              (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
            rh_clock_window_on_side r c side t u 0
              (sring_sub (rh_clock_window_series (rh_clock_matrix_sring r c))
                 (sring_1 (rh_clock_window_series (rh_clock_matrix_sring r c)))
                 (rh_clock_window_cut r c side t u 0 e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `side:rh_clock_window_side`;
                 `t:C->real`; `u:real`; `0`] RH_CLOCK_WINDOW_CUT_ADDITIVE) THEN
  ASM_SMT_TAC[SRING_SUB; SRING_1; rh_clock_window_on_side;
    RH_CLOCK_WINDOW_SERIES_GRADED_SUB; RH_CLOCK_WINDOW_SLOPE_GRADING;
    RH_CLOCK_WINDOW_SERIES_GRADED_ONE; RH_CLOCK_WINDOW_SLOPE_GRADED_MONOID;
    RH_CLOCK_WINDOW_ON_SIDE_CUT]);;

let RH_CLOCK_WINDOW_SLOPE_STEP_LEFT_LEMMA = prove
 (`!(r:R sring) (c:C->bool) side t u (e:(A->num)->C->C->R) g.
        FINITE c /\
        e IN sring_carrier
               (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
        g IN sring_carrier
               (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
        rh_clock_window_on_side r c side t u 0 g
        ==> rh_clock_window_on_side r c side t u 0
              (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
                 (sring_sub (rh_clock_window_series (rh_clock_matrix_sring r c))
                    (sring_1 (rh_clock_window_series
                                (rh_clock_matrix_sring r c)))
                    (rh_clock_window_cut r c side t u 0 e)) g)`,
  ASM_SMT_TAC[rh_clock_window_on_side; RH_CLOCK_WINDOW_SLOPE_STEP_CUT_LEMMA;
    RH_CLOCK_WINDOW_SERIES_GRADED_MUL_LEFT; RH_CLOCK_WINDOW_SLOPE_GRADING;
    RH_CLOCK_WINDOW_SLOPE_GRADED_MONOID]);;

let RH_CLOCK_WINDOW_SLOPE_STEP_RIGHT_LEMMA = prove
 (`!(r:R sring) (c:C->bool) side t u (e:(A->num)->C->C->R) g.
        FINITE c /\
        e IN sring_carrier
               (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
        g IN sring_carrier
               (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
        rh_clock_window_on_side r c side t u 0 g
        ==> rh_clock_window_on_side r c side t u 0
              (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c)) g
                 (sring_sub (rh_clock_window_series (rh_clock_matrix_sring r c))
                    (sring_1 (rh_clock_window_series
                                (rh_clock_matrix_sring r c)))
                    (rh_clock_window_cut r c side t u 0 e)))`,
  ASM_SMT_TAC[rh_clock_window_on_side; RH_CLOCK_WINDOW_SLOPE_STEP_CUT_LEMMA;
    RH_CLOCK_WINDOW_SERIES_GRADED_MUL_LEFT; RH_CLOCK_WINDOW_SLOPE_GRADING;
    RH_CLOCK_WINDOW_SLOPE_GRADED_MONOID]);;

let RH_CLOCK_WINDOW_SLOPE_ON_SIDE_ITERATE = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R).
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> !n. rh_clock_window_on_side r c rh_clock_window_side_fast t u 0
                  (FST(rh_clock_window_iterate r c t u TT n)) /\
                rh_clock_window_on_side r c rh_clock_window_side_slow t u 0
                  (SND(rh_clock_window_iterate r c t u TT n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_CLOCK_WINDOW_ITERATE_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  INDUCT_TAC THENL
   [ASM_SMT_TAC[rh_clock_window_iterate; rh_clock_window_on_side;
     RH_CLOCK_WINDOW_SERIES_GRADED_ONE; RH_CLOCK_WINDOW_SLOPE_GRADING;
     RH_CLOCK_WINDOW_SLOPE_GRADED_MONOID];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_clock_window_iterate; RH_CLOCK_WINDOW_SLOPE_STEP_LEFT_LEMMA;
    RH_CLOCK_WINDOW_SLOPE_STEP_RIGHT_LEMMA;
    SRING_SUB; SRING_MUL; RH_CLOCK_WINDOW_SLOPE_FACTOR_CARRIER_LEMMA]);;

let RH_CLOCK_WINDOW_ON_SIDE_FAST = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R).
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> rh_clock_window_on_side r c rh_clock_window_side_fast t u 0
              (rh_clock_window_fast r c t u TT)`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SLOPE_ON_SIDE_ITERATE; rh_clock_window_on_side;
    rh_clock_window_series_graded; rh_clock_window_fast;
    RH_CLOCK_WINDOW_SERIES_COEFF_OF_COEFF]);;

let RH_CLOCK_WINDOW_ON_SIDE_SLOW = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R).
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> rh_clock_window_on_side r c rh_clock_window_side_slow t u 0
              (rh_clock_window_slow r c t u TT)`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SLOPE_ON_SIDE_ITERATE; rh_clock_window_on_side;
    rh_clock_window_series_graded; rh_clock_window_slow;
    RH_CLOCK_WINDOW_SERIES_COEFF_OF_COEFF]);;

let RH_CLOCK_WINDOW_ON_SIDE_FAST_FACTOR = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R).
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> rh_clock_window_on_side r c rh_clock_window_side_fast t u 0
              (rh_clock_window_fast_factor r c t u TT)`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SLOPE_FACTOR_CARRIER_LEMMA;
    rh_clock_window_fast_factor; SRING_MUL; RH_CLOCK_WINDOW_ON_SIDE_FAST;
    rh_clock_window_on_side; RH_CLOCK_WINDOW_SERIES_GRADED_INVERSE;
    RH_CLOCK_WINDOW_SLOPE_GRADING; RH_CLOCK_WINDOW_SLOPE_GRADED_MONOID;
    RH_CLOCK_WINDOW_FAST_MUL_FAST_FACTOR; RH_CLOCK_WINDOW_COEFF_FAST_EMPTY;
    RH_CLOCK_MATRIX_SRING]);;

let RH_CLOCK_WINDOW_ON_SIDE_SLOW_FACTOR = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R).
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> rh_clock_window_on_side r c rh_clock_window_side_slow t u 0
              (rh_clock_window_slow_factor r c t u TT)`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SLOPE_FACTOR_CARRIER_LEMMA;
    rh_clock_window_slow_factor; SRING_MUL; RH_CLOCK_WINDOW_ON_SIDE_SLOW;
    rh_clock_window_on_side; RH_CLOCK_WINDOW_SERIES_GRADED_INVERSE;
    RH_CLOCK_WINDOW_SLOPE_GRADING; RH_CLOCK_WINDOW_SLOPE_GRADED_MONOID;
    RH_CLOCK_WINDOW_SLOW_MUL_SLOW_FACTOR; RH_CLOCK_WINDOW_COEFF_SLOW_EMPTY;
    RH_CLOCK_MATRIX_SRING]);;
